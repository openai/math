module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Gaussian

/-!
# Archimedean sector for a Galois frame

Given a Galois representative `g` of a sector (`g` carries the
reference place to the sector's place), `ofRep g` is the element
of `ArchSector` with underlying element `g⁻¹` or `qbarConj * g⁻¹`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchSector
open Common

/-- The correction at ∞ according to an element's action on the Gaussian field. -/
def reflect (g : GalAbs ℚ) : GalAbs ℚ :=
  if gaussChar g = 1 then 1 else qbarConj

def ofRep (g : GalAbs ℚ) : ArchSector :=
  ⟨reflect g * g⁻¹, by
    rw [← gaussChar_eq_one]
    rcases Int.units_eq_one_or (gaussChar g) with h|h <;> simp [reflect, h]⟩

variable (g h : GalAbs ℚ)

theorem gal_ofRep : (ofRep g).gal = reflect g * g⁻¹ := rfl

@[simp] theorem reflect_one : reflect 1 = 1 := by simp [reflect]
@[simp] theorem reflect_qbarConj : reflect qbarConj = qbarConj := by simp [reflect]

@[simp] theorem gaussChar_reflect : gaussChar (reflect g) = gaussChar g := by
  rcases Int.units_eq_one_or (gaussChar g) with h|h <;> simp [reflect, h]

@[simp] theorem reflect_inv : reflect g⁻¹ = reflect g := by simp [reflect]

@[simp] theorem inv_reflect : (reflect g)⁻¹ = reflect g := by
  unfold reflect
  split <;> simp

theorem reflect_mul : reflect (g*h) = reflect g * reflect h := by
  rcases Int.units_eq_one_or (gaussChar g) with hg|hg <;>
  rcases Int.units_eq_one_or (gaussChar h) with hh|hh <;>
  simp [reflect, hg, hh]

@[simp] theorem reflect_gal (γ : ArchSector) : reflect γ.gal = 1 := by
  rw [reflect, _root_.ite_eq_left]
  exact (gaussChar_eq_one _).mpr γ.property

@[simp] theorem ofRep_gal (γ : ArchSector) : ofRep γ.gal = γ⁻¹ := by
  apply Subtype.ext
  change (ofRep γ.gal).gal = γ.gal⁻¹
  rw [gal_ofRep, reflect_gal, one_mul]

@[simp] theorem ofRep_inv_gal (γ : ArchSector) : ofRep (γ.gal⁻¹) = γ :=
  (ofRep_gal (γ⁻¹)).trans (inv_inv γ)

theorem surjective_ofRep : Function.Surjective ofRep :=
  fun γ => ⟨_, ofRep_inv_gal γ⟩

@[simp] theorem ofRep_one : ofRep 1 = 1 := by
  simpa using ofRep_gal 1

/-- Color rule on an edge, labels x and y matched by g. -/
theorem ofRep_mul : (ofRep (g*h)).gal * g = reflect g * (ofRep h).gal := by
  rw [gal_ofRep, gal_ofRep, reflect_mul, mul_inv_rev]
  simp only [mul_assoc, inv_mul_cancel, mul_one]

theorem ofRep_div : (ofRep g).gal * (g/h) = reflect (g/h) * (ofRep h).gal := by
  simpa using ofRep_mul (g/h) h

@[simp] theorem ofRep_mul_qbarConj : ofRep (g * qbarConj) = ofRep g := by
  apply Subtype.ext
  change (ofRep _).gal = (ofRep _).gal
  rw [gal_ofRep, gal_ofRep, reflect_mul, reflect_qbarConj, mul_inv_rev,
    mul_assoc, mul_inv_cancel_left]

theorem norm_emb_ofRep (x : AlgebraicClosure ℚ) :
    ‖(ofRep g).emb x‖ = ‖qbarComplex (g⁻¹ x)‖ := by
  change ‖qbarComplex (reflect g (g⁻¹ x))‖ = _
  unfold reflect
  split
  · rfl
  · simp

theorem lc_reflect : IsLocallyConstant reflect :=
  gaussChar_isLocallyConstant.comp (fun s => if s = 1 then 1 else qbarConj)

@[fun_prop] theorem continuous_ofRep : Continuous ofRep :=
  (lc_reflect.continuous.mul continuous_inv).subtype_mk _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchSector
