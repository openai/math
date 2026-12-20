module

public import OAI.NumberTheory.BSD.RADCOM.C02.Witt.Base
public import OAI.NumberTheory.RankCircuits.WTag

set_option autoImplicit false
noncomputable section
@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.Witt
open OAI.NumberTheory.RankCircuits NumberField

variable {p : Nat.Primes} {F : Type} [Field F]

/-- Evaluation to the untilt integers is RankCircuits.W.branchEval,
with kernel RankCircuits.W.branch.
Its q-th thickening, truncated by θ(a), at an attained depth. -/
def jetAt (σ : F →+* Cp p) (j : ℤ) (q : ℕ) (a : ℝ) : Ideal (Over F (Ainf p)) :=
  W.branch σ j ^ q ⊔ Ideal.span {Over.ofL F (theta p a)}

/-- At arbitrary depths, impose every attained truncation up to a. -/
def jetIdeal (σ : F →+* Cp p) (j : ℤ) (q : ℕ) (a : ℝ) : Ideal (Over F (Ainf p)) :=
  ⨅ b ≤ a, ⨅ (_ : Attain p b), jetAt σ j q b

/-- Scalar kernel of the truncated branch test. -/
def jet (σ : F →+* Cp p) (j : ℤ) (q : ℕ) (a : ℝ) : Lat p (𝓞 F) :=
  (jetIdeal σ j q a).restrictScalars (Ainf p)

lemma mem_jet {σ : F →+* Cp p} {j : ℤ} {q : ℕ} {a : ℝ} {x} :
    x ∈ jet σ j q a ↔ x ∈ jetIdeal σ j q a := Iff.rfl

end OAI.NumberTheory.BSD.RADCOM.Witt
