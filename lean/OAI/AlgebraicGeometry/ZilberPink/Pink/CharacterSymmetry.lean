module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.CharacterKernel
public import OAI.AlgebraicGeometry.ZilberPink.Pink.PureWeights

/-!
# Rational characters are symmetric on a real Deligne circle
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix QGrp

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Deligne circle. -/
def arc : ℂˣ →* SDel := (MonoidHom.id _).prod (invMonoidHom (α := ℂˣ))

lemma regular_arc : Regular arc := regular_id.prodMk regular_id.inv

lemma iDel_cc : twist cc iDel.swap = iDel := by
  ext
  · change (starRingEnd ℂ) (-Complex.I) = Complex.I
    simp
  · exact Complex.conj_I

lemma iDel_arc : iDel = arc iDel.1 := by
  exact Prod.ext rfl (Units.ext Complex.inv_I.symm)

lemma iDel_sq : iDel * iDel = (-1,-1) := by
  ext
  · exact Complex.I_mul_I
  · change -Complex.I * -Complex.I = -1
    rw [neg_mul_neg,Complex.I_mul_I]

lemma split_arc (t : SDel) : ∃ z w, t = (z,z) * arc w := by
  obtain ⟨z,h⟩ := gm_root (n := 2) (by norm_num) (t.1 * t.2)
  refine ⟨z,z⁻¹*t.1,Prod.ext (mul_inv_cancel_left _ _).symm ?_⟩
  change t.2 = z * (z⁻¹*t.1)⁻¹
  rw [mul_inv,inv_inv,← mul_assoc,← pow_two,h,mul_comm t.1,mul_inv_cancel_right]

namespace Hodge.PureWeights
variable {G : QGrp} {h : Hodge G} (s : h.PureWeights)
include s

lemma real_i : G.gal cc (h iDel) = h iDel := by rw [s.bright,iDel_cc]

lemma sq_i : h iDel * h iDel ∈ Subgroup.center G := by
  rw [← map_mul,iDel_sq]; exact s.diag _

lemma char_arc (χ : G.Char) (z : ℂˣ) : χ (h (arc z)) = 1 := by
  obtain ⟨k,hk⟩ := (regular_scalar.comp (χ.regular.comp
    (h.regular.comp (regular_id.prodMk (regular_const (y := 1)))))).exists_zpow_units
    (show scalar (χ (h 1)) = 1 by rw [map_one,map_one,map_one])
  change ∀ t, scalar (χ (h (t,1))) = t ^ k at hk
  have k' (t : ℂˣ) : scalar (χ (h (1,t))) = t ^ k := by
    apply twist_cc_invol.injective
    rw [← scalar_gal,← χ.gal,s.bright,twist_zpow]
    change scalar (χ (h (twist cc t,twist cc (1 : ℂˣ)))) = _
    rw [twist_one,hk]
  apply scalar.injective
  have e : arc z = (z,1) * (1,z⁻¹) := Prod.ext (mul_one _).symm (one_mul _).symm
  rw [map_one,e,map_mul,map_mul,map_mul,hk,k',inv_zpow,mul_inv_cancel]

lemma charter_arc (z) : h (arc z) ∈ G.charter.inside := by
  let f := h.rep.comp arc
  have hf : IsTorus f.range :=
    IsTorus.range_cochar f (regular_subtype_val.comp (h.regular.comp regular_arc))
  have le : f.range ≤ G.charterAll.sub := by
    rintro _ ⟨t,rfl⟩
    exact (mem_charterAll (h (arc t))).mpr fun χ => s.char_arc χ t
  exact (hf.connected.le_zIdentityComponent le) ⟨z,rfl⟩

lemma charter_i : h iDel ∈ G.charter.inside := by rw [iDel_arc]; exact s.charter_arc _
