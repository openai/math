module

public import OAI.GeometricTopology.Shrinking.Iteration
public import Mathlib.Topology.UnitInterval

namespace OAI

@[expose] public section

namespace GeometricTopology.Shrinking
open Set Function Topology TopologicalSpace Filter Metric
open scoped unitInterval

set_option autoImplicit false
-- applications in finite dimensions (may include unused fin dim argument).
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {A : Set (Ball E)}

def movePoint (x : Ball E) (t : I) : Ball E := by
  refine ⟨t.val • x.val, mem_closedBall_zero_iff.mpr ?_⟩
  rw [norm_smul_of_nonneg t.prop.1]; simpa using mul_le_mul t.prop.2 (ball_bound x) (norm_nonneg _) zero_le_one

omit [FiniteDimensional ℝ E] in
lemma count_dist (x y : Ball E) (t : I) : dist (movePoint x t)
    (movePoint y t) = t.val * dist x y := by
  rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
  change ‖_ • x.val-t.val • y.val‖ = _; rw [← smul_sub, norm_smul_of_nonneg t.prop.1]

structure RadiallyClosed (A : Set (Ball E)) : Prop where
  compact : IsCompact A
  zero : center ∈ A
  radial (x y : Ball E) (t : I) : x ∈ A → t.val • x.val = y.val → y ∈ A

namespace RadiallyClosed

variable (s : RadiallyClosed A)

include s in
omit [FiniteDimensional ℝ E] in
theorem infDist_nonincreasing (x y : Ball E) (t : I) (c : t.val • x.val = y.val) :
    infDist y A ≤ infDist x A := by
  obtain ⟨z, v, b⟩ := s.compact.exists_infDist_eq_dist ⟨center, s.zero⟩ x
  rw [← show movePoint x t = y from Subtype.ext c, b]
  apply le_trans (infDist_le_dist_of_mem (s.radial z (movePoint z t) t v rfl))
  rw [count_dist]; simpa using mul_le_mul_of_nonneg_right t.prop.2 (show 0 ≤ dist x z from dist_nonneg)

structure RadialFactor where
  factor : Ball E → ℝ
  bound (x) : factor x ∈ Icc 0 1
  cont : Continuous factor
  one_on_rim (x) (h : x ∈ (rim : Set (Ball E))) : factor x = 1
  monotone_on_rays (x y : Ball E) (t : I) (c : t.val • x.val = y.val) : factor y ≤ factor x

namespace RadialFactor
variable (p : RadialFactor (E := E)) {x y : Ball E}
def move (x : Ball E) := movePoint x ⟨p.factor x, p.bound x⟩
omit [FiniteDimensional ℝ E] in
theorem move_val : (p.move x).val = p.factor x • x.val := rfl
omit [FiniteDimensional ℝ E] in
theorem continuous_move : Continuous p.move := (p.cont.smul continuous_subtype_val).subtype_mk _
omit [FiniteDimensional ℝ E] in
theorem move_center : p.move center = center := Subtype.ext (smul_zero ..)

omit [FiniteDimensional ℝ E] in
theorem surjective_move (y : Ball E) : ∃ x, p.move x = y := by
  by_cases m : y.val = 0
  · exact ⟨center, p.move_center.trans (Subtype.ext m.symm)⟩
  let α := ‖y.val‖
  have h : 0 < α := norm_pos_iff.mpr m
  have V : ‖α⁻¹ • y.val‖ = 1 := by rw [norm_smul_of_nonneg (inv_nonneg.mpr h.le)]; exact inv_mul_cancel₀ h.ne'
  let x : Ball E := ⟨α⁻¹ • y.val, mem_closedBall_zero_iff.mpr V.le⟩
  let f (s : I) : ℝ := p.factor (movePoint x s) * s.val
  have W : f 0 = 0 := mul_zero ..
  have i : movePoint x 1 = x := Subtype.ext (one_smul ..)
  have v : f 1 = 1 := by unfold f; rw [i, p.one_on_rim _ V]; simp
  obtain ⟨t, -, u⟩ := intermediate_value_Icc (show (0 : I) ≤ 1 from zero_le_one)
    (show ContinuousOn f _ from (p.cont.comp ((continuous_subtype_val.smul continuous_const).subtype_mk
      (fun t : I => (movePoint x t).prop)) |>.mul continuous_subtype_val).continuousOn)
    (show α ∈ Icc (f 0) _ from ⟨W.symm ▸ h.le, v.symm ▸ ball_bound y⟩)
  refine ⟨movePoint x t, Subtype.ext ?_⟩
  change _ • (t.val • (α⁻¹ • y.val)) = _; rw [smul_smul, (show p.factor (movePoint x t) * _ = _ from u), smul_inv_smul₀ h.ne']

-- use monotone factor, no angular-coordinate Lipschitz estimate necessary.
omit [FiniteDimensional ℝ E] in
theorem positive_cancel (a : 0 < p.factor x) (b : 0 < p.factor y) (f : p.move x = p.move y) :
    x = y := by
  have d (x y : Ball E) (a : 0 < p.factor x) (b : 0 < p.factor y) (f : p.move x = p.move y) (t : p.factor x ≤ p.factor y) : x = y := by
    have k : p.factor x • x.val = p.factor y • y.val := congrArg Subtype.val f
    let z : I := ⟨p.factor x/p.factor y, div_nonneg a.le b.le, (div_le_one b).mpr t⟩
    have u : z.val • x.val = y.val := by
      change (p.factor x/p.factor y) • x.val = _; rw [div_eq_inv_mul, mul_smul, k, inv_smul_smul₀ b.ne']
    obtain m : p.factor x = p.factor y := le_antisymm t (p.monotone_on_rays x y z u)
    rw [m] at k; exact Subtype.ext (smul_right_injective E b.ne' k)
  rcases le_total (p.factor x) (p.factor y) with t|t; exact d _ _ a b f t; exact (d _ _ b a f.symm t).symm
end RadialFactor

include s in
theorem collapsible (r : A ⊆ rimᶜ) : Collapsible A := by
  intro C c U u ε h
  let E' := ε/3
  have i : 0 < E' := by unfold E'; linarith
  obtain ⟨V, f, o, m, b⟩ := c.exists_small_neighborhood i (inter_mem u (rim_closed.isOpen_compl.mem_nhdsSet.mpr r))
  obtain ⟨a, d, F⟩ := (s.compact).exists_thickening_subset_open o (subset_of_mem_nhdsSet f)
  have w (x : Ball E) (k : infDist x A < a) : x ∈ V := F ((mem_thickening_iff_infDist_lt ⟨center, s.zero⟩).2 k)
  obtain ⟨φ, k, t, T, v, M, D⟩ := DisjointNullFamily.exists_oscillation_bound s.compact ⟨center, s.zero⟩ c d i
  let g (x : Ball E) := φ (infDist x A)
  have c (x) (m : x ∉ V) : g x = 1 := v _ (le_of_not_gt (fun t => m (w x t)))
  let p : RadialFactor (E := E) := {
    factor := g
    cont := k.comp (continuous_infDist_pt _)
    bound := fun x => ⟨T ▸ t infDist_nonneg, by
      by_cases h : infDist x A ≤ a
      · exact t h |>.trans (le_of_eq (v a le_rfl))
      exact le_of_eq (v _ (le_of_not_ge h))⟩
    one_on_rim := fun x h => c _ (fun t => (m t).2 h)
    monotone_on_rays := fun x y v a => t (infDist_nonincreasing s x y v a) }
  have fix (x) (e : x ∉ V) : p.move x = x := Subtype.ext (by rw [RadialFactor.move_val, show p.factor x = 1 from c x e, one_smul])
  have A0 x (u : x ∈ A) : p.factor x = 0 := (congrArg φ (infDist_zero_of_mem u)).trans T
  have P0 x (u : x ∉ A) : 0 < p.factor x := M _ ((s.compact.isClosed.notMem_iff_infDist_pos ⟨center, s.zero⟩).mp u)
  have N x : p.move x = center ↔ x ∈ A := by
    constructor
    · intro k; by_contra e
      apply e
      have i : p.factor x • x.val = 0 := congrArg Subtype.val k
      have d : x = center := Subtype.ext ((smul_right_injective E (P0 x e).ne') (i.trans (smul_zero ..).symm))
      exact d.symm ▸ s.zero
    intro k; exact Subtype.ext (by rw [RadialFactor.move_val, A0 _ k, zero_smul]; rfl)
  refine ⟨p.move, ⟨p.continuous_move, p.surjective_move,?_⟩, ?_, fun x e => fix x (fun t => e (m t).1),?_⟩
  · intro x y; constructor
    · intro u; have v : x ∈ A ↔ y ∈ A := by rw [← N,← N, u]
      by_cases t : y ∈ A; exact Or.inr ⟨v.mpr t, t⟩; exact Or.inl (p.positive_cancel (P0 _ (mt v.mp t)) (P0 _ t) u)
    rintro (rfl|h); rfl; rw [(N x).2 h.1, (N y).2 h.2]
  · intro ε h
    let δ := min 1 (ε/2)
    have δ0 : 0 < δ := lt_min zero_lt_one (half_pos h)
    have δ1 : δ ≤ 1 := min_le_left ..
    let q : RadialFactor (E := E) := {
      factor := fun x => max δ (p.factor x)
      cont := continuous_const.max p.cont
      bound := fun x => ⟨δ0.le.trans (le_max_left ..), max_le δ1 (p.bound x).2⟩
      one_on_rim := fun x t => by rw [p.one_on_rim x t, max_eq_right δ1]
      monotone_on_rays := fun x y t m => max_le_max le_rfl (p.monotone_on_rays x y t m) }
    have m0 (x) : 0 < q.factor x := δ0.trans_le (le_max_left ..)
    refine ⟨(Equiv.ofBijective _ ⟨fun x y => q.positive_cancel (m0 x) (m0 y), q.surjective_move⟩).toHomeomorphOfContinuousClosed
      q.continuous_move q.continuous_move.isClosedMap, fun x t => ?_, fun x => ?_⟩
    · have v := c x (fun k => t (m k).1)
      change q.move x = x; apply Subtype.ext; rw [RadialFactor.move_val, show q.factor x = 1 from by
        dsimp only [q, p]; rw [v, max_eq_right δ1], one_smul]
    change dist (q.move x) (p.move x) < ε
    have h' : 0 ≤ q.factor x - p.factor x := sub_nonneg.mpr (le_max_right ..)
    have d' : q.factor x - p.factor x ≤ δ := by
      apply sub_le_iff_le_add.mpr; exact max_le (le_add_of_nonneg_right (p.bound x).1) (le_add_of_nonneg_left δ0.le)
    rw [Subtype.dist_eq, dist_eq_norm, RadialFactor.move_val, RadialFactor.move_val,← sub_smul, norm_smul_of_nonneg h']
    apply lt_of_le_of_lt (mul_le_mul d' (ball_bound x) (norm_nonneg _) δ0.le)
    simpa only [mul_one] using lt_of_le_of_lt (min_le_right 1 (ε/2)) (half_lt_self h)
  intro S s'; by_cases a : Disjoint V S
  · exact Or.inr (fun x h => fix _ (disjoint_right.mp a h))
  refine Or.inl (fun x X y Y => ?_)
  have e1 (c : ℝ) (m : 0 ≤ c) : dist (c • x.val) (c • y.val) = c * dist x y := by
    rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm,← smul_sub, norm_smul_of_nonneg m]
  have i0 : dist (p.factor x • y.val) (p.factor y • y.val) ≤ E' := by
    rw [dist_eq_norm,← sub_smul, norm_smul, Real.norm_eq_abs]
    simpa using mul_le_mul (D S s' x X y Y) (ball_bound y) (norm_nonneg _) i.le
  rw [Subtype.dist_eq, RadialFactor.move_val, RadialFactor.move_val]
  apply lt_of_le_of_lt (dist_triangle _ (p.factor x • y.val) _)
  rw [e1 _ (p.bound x).1]
  have h1 : dist x y < E' := b S s' a x X y Y
  have h2 := mul_le_mul_of_nonneg_right (p.bound x).2 (show 0 ≤ dist x y from dist_nonneg)
  unfold E' at *; linarith

end RadiallyClosed

end
end GeometricTopology.Shrinking

end

end OAI
