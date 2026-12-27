module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Law.StatementsP8LawTheorem


set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Law

open Abelian Conductor

def five : Nat.Primes := ⟨5, by decide⟩

/-- The 5-Selmer group is a line and x gives a generator. -/
def SelLine {F : Type} [Field F] [NumberField F] (A : Points F)
    (C : Completions F) (x : A.rational) : Prop :=
  ∃ u : Sel A C (A.ntors 5), Kummer x u ∧ addOrderOf u = 5 ∧ ∀ v, ∃ n : ℤ, v = n • u

/-- Properties of E = F₁ and x = (13,33), with P the chosen
autoduality. Includes the general conclusions explicitly (in
particular the valuation gap), and the primitive lift as
well as multiples. -/
structure Quintic (E : Points ℚ) (P : BiLine E E) (x : E.rational) : Prop where
  dim : E.dim = 1
  rank : E.rank = 1
  basis : BasisModTorsion (fun _ : Fin 1 => x)
  applies : Hypotheses E five P
  general : Conclusions E five P
  all : eligible E five = {q | 5 ∣ q.val - 1}

  -- Primitive lift: use general.pass with multiplier one.
  primitive : ∃ C : LiftChart E 1, C.Covers P (fun _ => x) 1 ∧
    ∀ q : Nat.Primes, 5 ∣ q.val - 1 → C.Good q

  -- At each q ≡ 1 mod 5, we also have these equivalent tests:
  line (q : Nat.Primes) : 5 ∣ q.val - 1 → ∀ C,
    SelLine (E.over (K q 5)) C (includePts E _ x) ↔ Minimal E five q
  theta_test (q : Nat.Primes) : 5 ∣ q.val - 1 →
    ∀ (χ : Character q 5) (ζ : ℂ), IsPrimitiveRoot ζ 5 →
      ∀ i : ℂ →+* PadicAlgCl five.val,
      ‖i (χ.theta E ζ)‖ ^ 4 = 1 / 5 ↔ Minimal E five q

  density : HasConditionalDensity {q | 5 ∣ q.val - 1} {q | Minimal E five q} (119 / 150)
  by_class : ∀ σ, FixesMu five σ →
    HasConditionalDensity (linear E five σ) {q | Minimal E five q}
      (open Classical in if ∀ x : Tors E five, E.act σ x.val = x.val then 0 else 4 / 5)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Law
