# Symbolic Necessity (⊙) — Lean 4 Formalization

Formal verification of an extended modal logic with a novel operator ⊙ ("symbolic necessity") that is provably independent of □ (necessity) and ◇ (possibility).

**Paper:** [Symbolic Necessity: A Formally Verified Extension of Modal Logic](symbolic_necessity_paper.md)

## What this is

An extension of Kripke semantics with a measure function μ and a transcendental truth predicate τ. The new operator ⊙ captures a structural property that □ and ◇ cannot express: truth that is exact and inexhaustible but not perfectly verifiable by any finite process.

The formalization proves this isn't hand-waving — the operator is well-defined, independent, has specific interaction laws, and the system is consistent.

## Verify it yourself

```bash
# Install Lean 4 version manager
curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh

# Clone this repo
git clone [repo-url]
cd symbolic-necessity

# Build — this checks every proof
lake build
```

If `lake build` succeeds with no errors, every theorem has been machine-checked. That's the whole test.

## Files

| File | What it contains |
|------|-----------------|
| `Basic.lean` | Core modal logic. Definitions, interaction laws, independence countermodels, composition/non-composition, consistency, resolution framework. **All proofs unconditional.** |
| `Complete.lean` | Everything in Basic + the structural axiom, seven theorems (transcendence, uncomputability, measurement bound, etc.), instances (τ, π, Ω), conjectures. **Structural theorems depend on four stated axioms.** |
| `symbolic_necessity_paper.md` | The paper explaining what the Lean files prove and what it means. |

## What's proven (no axioms — from definitions only)

| Result | Statement |
|--------|-----------|
| Exclusion | ⊙φ → ¬□φ |
| Contrapositive | □φ → ¬⊙φ |
| ⊙ ↛ □ | Countermodel: two worlds, μ = 0.9, V = 0 |
| □ ↛ ⊙ | Countermodel: one world, V = 1, τ = 0 |
| Composition | ⊙φ ∧ □ψ → ⊙(φ∧ψ) |
| Non-composition | ⊙φ ∧ ⊙ψ ↛ ⊙(φ∧ψ) — countermodel |
| Consistency | Model exists satisfying ⊙P ∧ ¬□P ∧ ¬⊙Q |
| Observer independence | \|μ₁ − μ₂\| ≤ 1/R₁ + 1/R₂ |
| Resolution-truth | 1/R < ε → \|μ − V\| < ε |
| ⊙ from strict error | V = 1 ∧ (∀o, error > 0) → ⊙ |

## What's proven from axioms

| Result | Depends on |
|--------|-----------|
| ⊙-reals are transcendental | `algebraic_is_finite` |
| No halting algorithm completes ⊙-content | ⊙ definition |
| μ(o, S) < 1 for all observers | Bridge hypothesis |
| ⊙-content is not finitely completable | ⊙ definition |

## The four axioms

These are the assumptions. Everything else follows.

1. **`algebraic_is_finite`** — Algebraic numbers are finitely completable (their specification is a polynomial + root index).
2. **`tau_inexhaustible`** — τ's decimal content is inexhaustible.
3. **`no_global_section_from_sun`** — Bundle non-triviality from ⊙-existence. *Conjecture.*
4. **`extended_completeness_conjecture`** — Every truth is either provable or ⊙. *Conjecture.*

Axioms 1–2 are the load-bearing claims. Axioms 3–4 are flagged as conjectures in the source.

## The non-composition result

The most distinctive property of ⊙: it does **not** distribute over conjunction. Standard □ satisfies □φ ∧ □ψ → □(φ∧ψ). Symbolic necessity does not: ⊙φ ∧ ⊙ψ ↛ ⊙(φ∧ψ). This is proven by explicit countermodel and is what makes ⊙ genuinely novel — it's not □ in disguise.

## Author

Timothy Solomon — Independent Researcher, London

## License

[Choose one — MIT, CC-BY-4.0, or similar]
