module

public import OAI.AlgebraicGeometry.Langlands.CFF.Sites
public import OAI.AlgebraicGeometry.Langlands.CFF.Branch
public import OAI.AlgebraicGeometry.Langlands.Stability.StabilityAPI

/-! # Branches are exactly the classical points on an affine constant curve -/

@[expose] public section

noncomputable section
open Set

namespace OAI.AlgebraicGeometry.Langlands.CFF.Branch

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Curve k F] [IsAlgClosed k]
  {K : Type*} [NormedField K] [Algebra k K]
  (b : Branch K k F) {S : Set (Place k F)}

theorem norm_lt_of_has {x : F} (hx : b.w.Has x 1) : ‖b.eval x‖ < 1 := by
  obtain rfl | h := eq_or_ne x 0
  · rw [b.eval_of_mem (zero_mem _), show b.ρ ⟨0, _⟩ = 0 from map_zero b.ρ, norm_zero]
    exact zero_lt_one
  rw [b.norm_eval h]
  have hn : 0 < b.w.ord x := lt_of_lt_of_le zero_lt_one (hx.le h)
  obtain hz | hp := b.paramNorm_nonneg.eq_or_lt
  · simp [← hz, zero_zpow _ hn.ne']
  exact zpow_lt_one₀ hp b.paramNorm_lt_one hn

theorem norm_residue_lt (x : b.w.ring) :
    ‖b.ρ x - algebraMap k K (b.w.residue x)‖ < 1 := by
  rw [← b.ρ.commutes, ← map_sub, ← b.eval_coe]
  exact b.norm_lt_of_has ((b.w.residue_zero _).mp (by simp))

theorem eval_le_iff (hp : 0 < b.paramNorm) (x : F) :
    ‖b.eval x‖ ≤ 1 ↔ x ∈ b.w.ring := by
  constructor
  · intro h
    by_contra h'
    have hn : b.w.ord x < 0 := lt_of_not_ge (mt b.w.mem.mpr h')
    have hx : x ≠ 0 := by rintro rfl; simp at hn
    apply h.not_gt
    rw [b.norm_eval hx, ← zpow_zero b.paramNorm]
    exact zpow_right_strictAnti₀ hp b.paramNorm_lt_one hn
  · intro h; rw [b.eval_of_mem h]; exact b.le_one _

theorem residue_of_paramNorm_zero (hz : b.paramNorm = 0) (x : b.w.ring) :
    b.ρ x = algebraMap k K (b.w.residue x) := by
  rw [← b.ρ.commutes, ← sub_eq_zero, ← map_sub]
  let y := x - algebraMap k _ (b.w.residue x)
  change b.ρ y = 0
  obtain h|h := eq_or_ne (y:F) 0
  · rw [show y = 0 from Subtype.ext h, map_zero]
  have hh := (b.w.residue_zero y).mp (by simp [y])
  have hn : b.w.ord y ≠ 0 := (lt_of_lt_of_le zero_lt_one (hh.le h)).ne'
  rw [← b.eval_coe, ← norm_eq_zero, b.norm_eval h, hz, zero_zpow _ hn]

private theorem ker_evalAffine (hb : b.Valid S) (hz : b.paramNorm = 0) :
    ∃ hw : b.w ∉ S, RingHom.ker (b.evalAffine hb) = ideal hw := by
  have hw : b.w ∉ S := fun h => (hb h).ne' hz
  use hw
  ext x
  rw [RingHom.mem_ker, b.evalAffine_apply, b.eval_of_mem (affine_le hw x.property),
    b.residue_of_paramNorm_zero hz, map_eq_zero]
  rfl

theorem injective_iff (hs : S.Nonempty) (hb : b.Valid S) :
    Function.Injective (b.evalAffine hb) ↔ 0 < b.paramNorm := by
  constructor
  · intro h
    obtain hz|hp := b.paramNorm_nonneg.eq_or_lt
    · obtain ⟨hw, he⟩ := b.ker_evalAffine hb hz.symm
      exact (ideal_ne_bot hs hw (he.symm.trans ((RingHom.injective_iff_ker_eq_bot _).mp h))).elim
    exact hp
  · intro hp x y h
    apply Subtype.ext
    apply (b.evalField hp).injective
    simpa [b.evalField_apply, b.evalAffine_apply] using h

private theorem eq_zero (c : Branch K k F) (hz : b.paramNorm = 0) (hz' : c.paramNorm = 0)
    (h : b.w = c.w) : b = c := by
  have hb := b.residue_of_paramNorm_zero hz
  have hc := c.residue_of_paramNorm_zero hz'
  cases b; cases c; cases h
  congr
  exact AlgHom.ext fun x => (hb x).trans (hc x).symm

theorem eq_of_evalAffine (c : Branch K k F) (hs : S.Nonempty) {hb : b.Valid S}
    {hc : c.Valid S} (he : b.evalAffine hb = c.evalAffine hc) : b = c := by
  have iff : 0 < b.paramNorm ↔ 0 < c.paramNorm := by
    rw [← b.injective_iff hs hb, he, c.injective_iff hs hc]
  by_cases hp : 0 < b.paramNorm
  · have hp' := iff.mp hp
    have := fraction_affine hs
    have e : b.evalField hp = c.evalField hp' := by
      apply IsLocalization.algHom_ext (nonZeroDivisors (affine S))
      ext x
      change b.evalField hp x = c.evalField hp' x
      rw [evalField_apply, evalField_apply,
        ← b.evalAffine_apply hb, ← c.evalAffine_apply hc, he]
    have h : b.eval = c.eval :=
      funext fun x => by rw [← b.evalField_apply hp, ← c.evalField_apply hp', e]
    apply ext _ _ _ h
    ext
    rw [← b.eval_le_iff hp, h, c.eval_le_iff hp']
  · have hz := (not_lt.mp hp).antisymm b.paramNorm_nonneg
    have hz' := (not_lt.mp (mt iff.mpr hp)).antisymm c.paramNorm_nonneg
    obtain ⟨_, e⟩ := b.ker_evalAffine hb hz
    obtain ⟨_, e'⟩ := c.ker_evalAffine hc hz'
    rw [he] at e
    exact eq_zero b c hz hz' (eq_of_ideal hs (e.symm.trans e'))

omit [IsAlgClosed k] in
theorem kle (h : Stability.Represents k K) (c : k) :
    ‖algebraMap k K c‖ ≤ 1 := by
  obtain rfl|hc := eq_or_ne c 0
  · simp
  · exact (h.1 _ hc).le

/-- The zero-parameter point. -/
def center (h : Stability.Represents k K) (w : Place k F) : Branch K k F where
  w := w
  ρ := (Algebra.ofId k K).comp w.residue
  le_one _ := kle h _
  param := by
    have : w.residue w.param = 0 := (w.residue_zero _).mpr (.inr (by simp))
    simp [this]

variable [IsUltrametricDist K]

private theorem field_branch (h : Stability.Represents k K) (φ : F →ₐ[k] K) :
    ∃ b : Branch K k F, 0 < b.paramNorm ∧ b.eval = φ := by
  let R : Subalgebra k F :=
    { carrier := {x | ‖φ x‖ ≤ 1}
      add_mem' := fun ha hb => by
        rw [mem_ofPred, map_add]
        exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le ha hb)
      mul_mem' := fun ha hb => by
        rw [mem_ofPred, map_mul, norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans hb
      algebraMap_mem' := fun c => by rw [mem_ofPred, φ.commutes]; exact kle h _ }
  have hr : R ≠ ⊤ := by
    intro he
    have le (x) : ‖φ x‖ ≤ 1 := show x ∈ R from he.symm ▸ trivial
    obtain ⟨x, hx, _⟩ := Curve.exists_gen (k := k) (F := F)
    obtain ⟨c, hc⟩ := h.2 _ (le x)
    rw [← φ.commutes, ← map_sub] at hc
    have hne : x - algebraMap k F c ≠ 0 := by
      rw [sub_ne_zero]
      rintro rfl
      exact hx (isAlgebraic_algebraMap c)
    apply hc.not_ge
    simpa only [map_inv₀, norm_inv, inv_le_one₀ (norm_pos_iff.mpr ((map_ne_zero φ).mpr hne))] using
      le (x - algebraMap k F c)⁻¹
  let w : Place k F := ⟨R, hr, fun x => by
    change ‖φ x‖ ≤ 1 ∨ ‖φ x⁻¹‖ ≤ 1
    rw [map_inv₀, norm_inv]
    exact (le_total _ _).imp_right inv_le_one_of_one_le₀⟩
  have hp : ‖φ w.param‖ < 1 := by
    by_contra! h
    have h' : (w.param : F)⁻¹ ∈ w.ring := by
      change ‖φ _‖ ≤ 1
      simpa using inv_le_one_of_one_le₀ h
    simp [w.mem] at h'
  let b : Branch K k F := ⟨w, φ.comp w.ring.val, fun x => x.property, hp⟩
  refine ⟨b, norm_pos_iff.mpr ((map_ne_zero φ).mpr w.coe_param_ne_zero), funext fun x => ?_⟩
  unfold eval
  split
  · rfl
  · change (φ _)⁻¹ = φ x
    simp

theorem exists_evalAffine (h : Stability.Represents k K) (hs : S.Nonempty)
    (f : affine S →ₐ[k] K) :
    ∃ (b : Branch K k F) (hb : b.Valid S), b.evalAffine hb = f := by
  by_cases hf : Function.Injective f
  · have := fraction_affine hs
    let φ : F →ₐ[k] K := IsFractionRing.liftAlgHom hf
    obtain ⟨b, hb, he⟩ := field_branch h φ
    refine ⟨b, fun _ => hb, AlgHom.ext fun x => ?_⟩
    erw [evalAffine_apply, he]
    change φ (algebraMap (affine S) F x) = _
    unfold φ
    rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
    rfl
  · obtain ⟨w, hw, he⟩ := exists_site_of_not_injective f hf
    refine ⟨center h w, fun he => (hw he).elim, AlgHom.ext fun x => ?_⟩
    erw [he, evalAffine_apply, eval_of_mem (center h w) (affine_le hw x.property)]
    rfl

end OAI.AlgebraicGeometry.Langlands.CFF.Branch
