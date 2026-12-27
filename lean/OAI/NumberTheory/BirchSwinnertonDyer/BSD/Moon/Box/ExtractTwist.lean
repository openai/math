module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CycloDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ExtractProduct
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.TensorTwist
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Cyclo

/-! Extraction of twists in the canonical root coordinates of `Box.Tate`. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

open Plate CategoryTheory Function
open scoped TensorProduct

section

variable {X : Land} {p : Nat.Primes} (v : X.Inv p) (d : ℤ) (x : X.Pt)
variable {A B : Box X}

theorem cofin_Tate : Cofin p ((Tate v d).stalk x).H := unit_cofin p x

/-- Twist in coordinates. -/
def vtwist (A : Box X) : V p x A →ₗ[ℚ_[p]] V p x (twist v d A) :=
  vpair p x (Tate v d) A (vunit p x)

variable {x}

theorem vtwist_bijective (ha : primary p (A.stalk x).H) :
    Bijective (vtwist v d x A) := by
  let e := TensorProduct.congr (vunitEquiv p x).symm
    (LinearEquiv.refl ℚ_[p] (V p x A))
  convert ((vpair_bijective (cofin_Tate v d x) ha).comp (e.bijective.comp
    (TensorProduct.lid _ _).symm.bijective)) using 1
  funext a
  simp only [comp_apply,TensorProduct.lid_symm_apply,e,TensorProduct.congr_tmul]
  erw [TensorProduct.lift.tmul]

theorem vtwist_graded (ha : primary p (A.stalk x).H) :
    DG.Graded _ _ (vtwist v d x A) := by
  intro _ _ da
  simpa only [zero_add] using! vpair_deg (cofin_Tate v d x) ha (deg_vunit p x) da

theorem vm_vtwist (ha : primary p (A.stalk x).H) (hb : primary p (B.stalk x).H)
    (f : A ⟶ B) (a) :
    vm p x (Tate v d ◁[p] f) (vtwist v d x A a) = vtwist v d x B (vm p x f a) := by
  induction f using hom_induction with
  | add f g h i => simp [h,i]
  | deg i f df =>
    unfold vtwist
    erw [vpair_right (cofin_Tate v d x) ha hb df,(deg_vunit p x).par,mul_zero,tw_zero_apply]

theorem schi_twist (ha : primary p (A.stalk x).H) (f : A ⟶ A) :
    schi p x (Tate v d ◁[p] f) = schi p x f :=
  (DG.supertrace_iso (vtwist_graded v d ha) (vtwist_bijective v d ha)
    (fun a => (vm_vtwist v d ha ha f a).symm)).symm

end

open Common Modular.Auto

section
variable {p : Nat.Primes} {k : Type} [Field k] [Countable k]
variable (v : (spec k).Inv p) (d : ℤ) (s : Pin k) (σ : Gabs k)

private theorem vgal_Tate_aux (r : ℤ_[p])
    (h : ∀ t : PMod p, (Tate v d).gal s σ t = r • t) (a) :
    vgal p s (Tate v d) σ a = (r : ℚ_[p]) • a := by
  have e := vm_scale s.pt (primary_U p (spec k)) r a
  rw [scale_U,(closed_uScale r).vm_dcl] at e
  have : (Tate v d).gal s σ =
      (closed_uScale (X:=spec k) r).hom s.pt := DFunLike.ext _ _ (fun t =>
        (h t).trans (uScale_apply r s.pt t).symm)
  change Vdg.mh p ((Tate v d).gal s σ).H a = _
  erw [this]
  exact e

theorem vgal_Tate (a) :
    vgal p s (Tate v d) σ a = ((cyc k p σ).val : ℚ_[p]) ^ d • a := by
  have h : ∀ t : PMod p, (Tate v d).gal s σ t = ((cyc k p σ ^ d).val) • t := gal_Tate v d s σ
  rw [vgal_Tate_aux v d s σ _ h]
  congr 1
  exact map_zpow ((algebraMap ℤ_[p] ℚ_[p]).toMonoidHom.comp (Units.coeHom _)) (cyc k p σ) d

theorem vgal_vtwist {A : Box (spec k)} (ha : primary p (A.stalk s.pt).H) (a) :
    vgal p s (twist v d A) σ (vtwist v d s.pt A a) =
      ((cyc k p σ).val : ℚ_[p]) ^ d • vtwist v d s.pt A (vgal p s A σ a) := by
  unfold vtwist
  erw [vgal_vpair s σ (cofin_Tate v d s.pt) ha, vgal_Tate, map_smul]
  rfl

end

variable {p : Nat.Primes} {k : Type} [Field k] [Finite k]
variable (v : (spec k).Inv p) (d : ℤ) (x : (spec k).Pt) {A : Box (spec k)}

include v in
private theorem cyc_fr_pow :
    ((cyc k p (fr k)).val : ℚ_[p]) ^ d = (Nat.card k : ℚ_[p]) ^ (-d) := by
  have e : ((cyc k p (fr k))⁻¹).val = Nat.card k := cyc_fr v
  have s := map_inv ((algebraMap ℤ_[p] ℚ_[p]).toMonoidHom.comp (Units.coeHom _)) (cyc k p (fr k))
  change (algebraMap _ _) ((cyc k p (fr k))⁻¹).val = (((cyc k p (fr k)).val) : ℚ_[p])⁻¹ at s
  rw [e,map_natCast] at s
  rw [s,inv_zpow,zpow_neg,inv_inv]

theorem phi_Tate (a) :
    phi p x (Tate v d) a = (Nat.card k : ℚ_[p]) ^ (-d) • a := by
  rw [← cyc_fr_pow v d]
  exact vgal_Tate v d (Pin.onPt x) (fr k) _

theorem chi_Tate : chi p (𝟙 (Tate v d)) = (Nat.card k : ℚ_[p]) ^ (-d) := by
  rw [chi_eq p (pt k),vm_id,LinearMap.comp_id]
  erw [DG.supertrace_line (vunitEquiv p (pt k)) (vunit p (pt k))
    (vunitEquiv_vunit ..) (V_unit_single p (pt k)),phi_Tate]
  simp

variable {x}

theorem phi_vtwist (ha : primary p (A.stalk x).H) (a) :
    phi p x (twist v d A) (vtwist v d x A a) =
      (Nat.card k : ℚ_[p]) ^ (-d) • vtwist v d x A (phi p x A a) := by
  rw [← cyc_fr_pow v d]
  exact vgal_vtwist v d (Pin.onPt x) (fr k) ha _

theorem chi_twist (ha : primary p (A.stalk x).H) (f : A ⟶ A) :
    chi p (Tate v d ◁[p] f) = (Nat.card k : ℚ_[p]) ^ (-d) * chi p f := by
  rw [chi_eq p x,chi_eq p x, ← smul_eq_mul,← map_smul]
  symm
  refine DG.supertrace_iso (vtwist_graded v d ha) (vtwist_bijective v d ha) (fun a => ?_)
  simp only [LinearMap.smul_apply,map_smul,LinearMap.comp_apply]
  exact ((congrArg _ (vm_vtwist v d ha ha f a)).trans (phi_vtwist v d ha _)).symm

theorem chi_twist_id (ha : primary p (A.stalk x).H) :
    chi p (𝟙 (twist v d A)) = (Nat.card k : ℚ_[p]) ^ (-d) * chi p (𝟙 A) := by
  rw [← chi_twist v d ha,whiskerLeft_id]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
