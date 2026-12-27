module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Frac.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Filling.Spray
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canister.Flask
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canister.Plan
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Close
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Seal

/-!
# Seal interface
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canister
open Landing

open _root_.CategoryTheory CategoryTheory Limits Category Preadditive Subobject
open SharedCat Adic
universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]
-- Uniform hypotheses across the disk calculation.
variable [HasLimitsOfShape ℕᵒᵖ C]
  [HasLimitsOfShape (Discrete ℕ) C] [HasExactLimitsOfShape (Discrete ℕ) C]
  [HasColimitsOfShape ℕ C] [HasExactColimitsOfShape ℕ C] [SubobjectComplete C]

open Local Filling P3.Paired _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex

variable {p : Nat.Primes} {r : Radius p} {j : ℕ}
  {H : Pair C ℤ} {A : PairedSlot p H}

variable {R : CochainComplex C ℤ} {W : C}

abbrev Well (r : Radius p) (j : ℕ) (A : PairedSlot p H) (R : CochainComplex C ℤ) :=
  Seal H.complex A.term R r.cut (r.high j)

structure Spring (s : Well r j A R) (L : ∀ i, Subobject (R.X i)) : Prop where
  secure : s.Secure r.q
  close : Close p (↑) s.M L
  mute (i) (hi : i ≤ 0) : IsZero (H.R i)
  blank (i) (hi : i < 0) : L i = ⊥

/-- Hypotheses for recovering a puncture class by a jet test. The
spy kills boundaries from stage at cutoff 0; detects the test; and for
integral residues it verifies low level, in the sense needed to
check the cycle upstairs. -/
def Glance (s : Well r j A R)
    (δ : W ⟶ (down.obj H.complex).homology 1) (ζ : W ⟶ R.X 1) : Prop :=
  ζ ≫ R.d 1 2 = 0 ∧ (∃ n : ℕ, MapsTo (p.val ^ n • ζ) ⊤ (s.M 1)) ∧
  ∃ test, Pitch H.complex A.term r test δ ∧
    ∃ spy : R.X 1 ⟶ R.X 1,
      (∃ b : ℤ, MapsTo spy (s.M 1) (scale p b (s.M 1))) ∧
      s.boundary 0 1 ≫ spy = 0 ∧
      (∀ n v, test n (v ≫ ((A.term 1).U r.cut 0).arrow) →
        (v ≫ s.boundary r.cut 1 + p.val ^ n • ζ) ≫ spy = 0) ∧
      (∀ z : W ⟶ (s.M 1 : C), z ≫ (s.M 1).arrow ≫ spy = 0 →
        imageSubobject (z ≫ s.incl 1 ≫ s.MC.d 1 2) ≤ imageSubobject (s.incl 2))

abbrev melt (p : ℕ) := (Frac.functor (C := C) (some p)).mapHomologicalComplex (ComplexShape.up ℤ)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canister
