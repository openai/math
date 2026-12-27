module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.KIso
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Gaussian

/-!
# Gaussian twists and templates

The Betti template of a coefficient system extends just its conjugation
through the quadratic quotient cutting out the Gaussian field.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open BSD.Common
namespace BSD.P4.Coeff

variable {A B : Coeff}

/-- Action factors through Gal(ℚ(i)/ℚ). -/
def KTrivial (A : Coeff) : Prop :=
  ∀ ℓ, ∀ g ∈ gaussSub, A.act ℓ g = 1

theorem kTrivial_triv (ι : Shape) : (triv ι).KTrivial :=
  fun _ _ _ => rfl

theorem KTrivial.act_notMem (h : A.KTrivial) (ℓ : Nat.Primes) {g : GalAbs ℚ}
    (hg : g ∉ gaussSub) : A.act ℓ g = A.conj.castInt _ := by
  have h' := (gaussSub_cases g).resolve_left hg
  calc
    _ = A.act ℓ qbarConj * A.act ℓ (qbarConj * g) := by
      rw [← map_mul, ← mul_assoc, qbarConj_mul_qbarConj, one_mul]
    _ = _ := by rw [h ℓ _ h', mul_one, act_conj]

theorem KTrivial.isKEquivariant (h : A.KTrivial) (h' : B.KTrivial)
    (f : Matrix B.ι A.ι ℤ) : A.IsKEquivariant B f := by
  intro ℓ g hg
  rw [h ℓ g hg, h' ℓ g hg, Matrix.one_mul, Matrix.mul_one]

theorem isEquivariant_iff {f : Matrix B.ι A.ι ℤ} :
    A.IsEquivariant B f ↔ A.IsKEquivariant B f ∧ B.conj * f = f * A.conj := by
  refine ⟨fun h => ⟨h.isKEquivariant, h.conj⟩, ?_⟩
  rintro ⟨h, hc⟩ ℓ g
  rcases gaussSub_cases g with hg | hg
  · exact h ℓ g hg
  · rw [show g = qbarConj * (qbarConj * g) by
      rw [← mul_assoc, qbarConj_mul_qbarConj, one_mul]]
    rw [map_mul, map_mul (A.act ℓ), act_conj, act_conj,
      Matrix.mul_assoc, h ℓ _ hg, ← Matrix.mul_assoc, ← Matrix.castInt_mul, hc,
      Matrix.castInt_mul, Matrix.mul_assoc]

theorem KTrivial.isEquivariant (h : A.KTrivial) (h' : B.KTrivial)
    {f : Matrix B.ι A.ι ℤ} (hf : B.conj * f = f * A.conj) : A.IsEquivariant B f :=
  isEquivariant_iff.mpr ⟨h.isKEquivariant h' f, hf⟩

def KTrivial.kIso (h : A.KTrivial) : A.KIso (triv A.ι) :=
  ⟨1, h.isKEquivariant (kTrivial_triv _) _⟩

section Invol
variable (ι : Shape) (M : Matrix ι ι ℤ) (hM : M * M = 1)

include hM

/-- Extend an involution to a coefficient system via the Gaussian quotient. -/
@[instance_reducible]
def invol : Coeff where
  ι := ι
  conj := M
  act ℓ :=
    { toFun := fun g => if gaussChar g = 1 then 1 else M.castInt ℤ_[ℓ]
      map_one' := by simp
      map_mul' := by
        intro g h
        rw [map_mul]
        rcases Int.units_eq_one_or (gaussChar g) with e|e <;>
          rcases Int.units_eq_one_or (gaussChar h) with f|f <;>
          simp [e, f, ← Matrix.castInt_mul, hM] }
  continuous_act ℓ :=
    (gaussChar_isLocallyConstant.comp (fun x => if x = 1 then 1 else M.castInt ℤ_[ℓ])).continuous
  act_conj ℓ := _root_.ite_eq_right (by simp)

@[simp] theorem invol_conj : (invol ι M hM).conj = M := rfl

theorem invol_act (ℓ : Nat.Primes) (g : GalAbs ℚ) :
    (invol ι M hM).act ℓ g = if gaussChar g = 1 then 1 else M.castInt ℤ_[ℓ] := rfl

theorem kTrivial_invol : (invol ι M hM).KTrivial :=
  fun _ g hg => _root_.ite_eq_left ((gaussChar_eq_one g).mpr hg)

end Invol

/-- Betti template. -/
abbrev template (A : Coeff) : Coeff :=
  invol _ A.conj A.conj_mul_conj

@[simp] theorem template_conj (A : Coeff) : A.template.conj = A.conj := rfl

theorem kTrivial_template (A : Coeff) : A.template.KTrivial :=
  kTrivial_invol _ _ _

theorem KTrivial.template (h : A.KTrivial) : A.template = A := by
  refine ext rfl (heq_of_eq (funext fun ℓ => MonoidHom.ext fun g => ?_))
  unfold Coeff.template
  rw [invol_act]
  split_ifs with hg
  · exact (h ℓ g ((gaussChar_eq_one g).mp hg)).symm
  · exact (h.act_notMem ℓ (mt (gaussChar_eq_one g).mpr hg)).symm

@[simps]
def Hom.template (f : A ⟶ B) : A.template ⟶ B.template :=
  ⟨f.matrix, A.kTrivial_template.isEquivariant B.kTrivial_template f.conj⟩

def gaussOdd : OddChar where
  val ℓ :=
    { toFun := fun g => (gaussChar g).val
      map_one' := by simp
      map_mul' := by simp
      continuous_toFun :=
        (gaussChar_isLocallyConstant.comp (fun x => (x.val : ℤ_[ℓ]))).continuous }
  odd ℓ := by
    change ((gaussChar _).val : ℤ_[ℓ]) = _
    simp

/-- Twist by the Gaussian sign character. -/
@[instance_reducible]
def gauss (A : Coeff) : Coeff :=
  A.twistBy gaussOdd

@[simp] theorem gauss_conj (A : Coeff) : A.gauss.conj = -A.conj := rfl

section
variable (A) (ℓ : Nat.Primes)

theorem gauss_act (g : GalAbs ℚ) :
    A.gauss.act ℓ g = ((gaussChar g).val : ℤ_[ℓ]) • A.act ℓ g := rfl

theorem gauss_act_mem {g : GalAbs ℚ} (hg : g ∈ gaussSub) :
    A.gauss.act ℓ g = A.act ℓ g := by
  simp [gauss_act, (gaussChar_eq_one g).mpr hg]

theorem gauss_act_notMem {g : GalAbs ℚ} (hg : g ∉ gaussSub) :
    A.gauss.act ℓ g = -A.act ℓ g := by
  have := (Int.units_eq_one_or (gaussChar g)).resolve_left (mt (gaussChar_eq_one g).mp hg)
  simp [gauss_act, this]

def gaussKIso : A.gauss.KIso A :=
  ⟨1, fun ℓ g hg => by
    rw [gauss_act_mem A ℓ hg, MIso.val_one, Matrix.castInt_one, Matrix.mul_one, Matrix.one_mul]⟩

theorem gauss_gauss : A.gauss.gauss = A := by
  refine ext rfl (heq_of_eq (funext fun ℓ => MonoidHom.ext fun g => ?_))
  by_cases h : g ∈ gaussSub
  · rw [gauss_act_mem _ _ h, gauss_act_mem _ _ h]; rfl
  · rw [gauss_act_notMem _ _ h, gauss_act_notMem _ _ h, neg_neg]; rfl

end

theorem IsEquivariant.gauss {f : Matrix B.ι A.ι ℤ} (h : A.IsEquivariant B f) :
    A.gauss.IsEquivariant B.gauss f :=
  h.twistBy gaussOdd

@[simps]
def Hom.gauss (f : A ⟶ B) : A.gauss ⟶ B.gauss :=
  ⟨f.matrix, f.isEquivariant.gauss⟩

/-- Gaussian sign line. -/
@[instance_reducible]
def sign : Coeff := unit.gauss

@[simp] theorem sign_conj : sign.conj = (-1 : Matrix Unit Unit ℤ) := rfl

theorem sign_act (ℓ : Nat.Primes) (g : GalAbs ℚ) :
    sign.act ℓ g = ((gaussChar g).val : ℤ_[ℓ]) • (1 : Matrix Unit Unit ℤ_[ℓ]) := rfl

theorem kTrivial_sign : sign.KTrivial :=
  fun ℓ _ hg => gauss_act_mem unit ℓ hg

abbrev tensorSignIso (A : Coeff) : A.tensor sign ≅ A.gauss :=
  tensorTwistIso A gaussOdd

end BSD.P4.Coeff

end OAI.NumberTheory.BirchSwinnertonDyer
