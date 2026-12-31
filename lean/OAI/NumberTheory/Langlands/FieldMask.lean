module

public import OAI.NumberTheory.Langlands.ClosureHom.RangeEquiv
public import OAI.NumberTheory.Langlands.Mask
public import OAI.NumberTheory.Langlands.FieldMotionGroups

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F)

/-- Galois mask corresponding to a number field. -/
abbrev fieldMask : OpenSubgroup (AbsGal ℚ) := e.openRange e.finite

lemma mem_galMask_fieldMask (k : K) :
    k ∈ galMask K (fieldMask e) ↔ k ∈ KF K e :=
  (mem_KF K e k).symm

lemma galMask_fieldMask : galMask K (fieldMask e) = KF K e := by
  ext
  exact mem_galMask_fieldMask ..

namespace fieldMask

/-- Identification on Galois side. -/
abbrev toAbs : fieldMask e ≃ₜ* AbsGal F := (e.openRangeEquiv e.finite).symm

/-- Identification on compact side. -/
def toKF : galMask K (fieldMask e) ≃ₜ* KF K e where
  toFun k := ⟨k, (mem_galMask_fieldMask ..).mp k.property⟩
  invFun k := ⟨k, (mem_galMask_fieldMask ..).mpr k.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

@[simp] lemma galMap_toAbs (σ) : e.galMap (toAbs e σ) = σ :=
  e.galMap_openRangeEquiv_symm e.finite σ
@[simp] lemma coe_toAbs_symm (τ) : ((toAbs e).symm τ : AbsGal ℚ) = e.galMap τ := rfl

@[simp] lemma coe_toKF (k) : (toKF K e k : K) = k := rfl
@[simp] lemma coe_toKF_symm (k) : ((toKF K e).symm k : K) = k := rfl

lemma gal_toKF (k) :
    KF.gal K e (toKF K e k) = toAbs e (galMask.gal K _ k) := by
  apply e.injective_galMap e.finite
  rw [KF.galMap_gal, coe_toKF, galMap_toAbs, galMask.gal_coe]

lemma gal_toKF_symm (k) :
    galMask.gal K _ ((toKF K e).symm k) = (toAbs e).symm (KF.gal K e k) :=
  Subtype.ext (KF.galMap_gal K e k).symm

end OAI.NumberTheory.Langlands.fieldMask
