module

public import OAI.GeometricTopology.Schoenflies.CellNeighborhood
public import OAI.AlgebraicTopology.OpenCell.PuncturedSphere

/-! Two radial maps send opposite sides of a collar to the one-point compactification. -/

namespace OAI

@[expose] public section
namespace GeometricTopology.Schoenflies
open Topology Filter Set Function Metric Bornology TopologicalSpace
abbrev Ray := Ici (0 : ℝ)
abbrev UnitSphere (E : Type*) [NormedAddCommGroup E] := sphere (0 : E) 1
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace RadialCollapse
variable {r : ℝ} (p : 0<r)
def rate (r : ℝ) (t : Ray) : ℝ := (r-t.val)/r
def inward (r : ℝ) (x : UnitSphere E × Ray) : OnePoint E :=
  OnePoint.some (max 0 (rate r x.2) • x.1.val)
def outward (r : ℝ) (x : UnitSphere E × Ray) : OnePoint E := if x.2.val<r then
  OnePoint.some ((rate r x.2)⁻¹ • x.1.val) else OnePoint.infty
omit [NormedSpace ℝ E] in
@[simp] theorem norm_eq_one (x : UnitSphere E) : ‖x.val‖= 1 := mem_sphere_zero_iff_norm.mp x.prop
theorem continuous_inward : Continuous
    (@inward E _ _ r) := by unfold inward rate; refine OnePoint.continuous_coe.comp ?_; fun_prop
include p
lemma rate_pos {t : Ray} (e : t.val<r) : 0 < rate r t := div_pos (sub_pos.mpr e) p
lemma rate_le_one (t : Ray) : rate r t ≤ 1 := (div_le_one p).mpr (sub_le_self _ t.prop)
lemma eq_zero_of_rate_eq_one (t : Ray) (e : 1 = rate r t) : t.val = 0 := by
 rw [rate, eq_div_iff (ne_of_gt p)] at e; linarith
lemma rate_injective {t t' : Ray} (e : rate r t = rate r t') : t = t' := by
 unfold rate at e; apply Subtype.ext; have : t.val = t'.val := by field_simp at e; linarith
 exact this

theorem continuous_outward : Continuous (@outward E _ _ r) := by
 apply continuous_iff_continuousAt.mpr; intro z
 by_cases h : z.2.val<r
 · apply ContinuousAt.congr_of_eventuallyEq (f := fun z : UnitSphere E × Ray =>
     OnePoint.some ((rate r z.2)⁻¹ • z.1.val))
   · apply OnePoint.continuous_coe.continuousAt.comp
     apply ContinuousAt.smul
     · apply ContinuousAt.inv₀
       · refine Continuous.continuousAt ?_; unfold rate; fun_prop
       exact (rate_pos p h).ne'
     fun_prop
   filter_upwards [((isOpen_lt (f := fun z : UnitSphere E × Ray => z.2.val) (by fun_prop) continuous_const).mem_nhds h)] with x hx
   exact ite_eq_left hx
 unfold ContinuousAt Tendsto
 rw [show outward r z = OnePoint.infty from ite_eq_right h]
 apply OnePoint.hasBasis_nhds_infty.ge_iff.mpr
 intro K v
 obtain ⟨R, e⟩ := (Metric.isBounded_iff_subset_closedBall 0).1 v.2.isBounded
 let d := max 1 (R+1)
 have b : 0 < d := lt_of_lt_of_le zero_lt_one (le_max_left ..)
 have u : R < d := lt_of_lt_of_le (lt_add_one _) (le_max_right ..)
 have t : rate r z.2 < (1/d) := lt_of_le_of_lt
     (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (not_lt.mp h)) p.le) (by positivity)
 have c : Continuous (fun z : UnitSphere E × Ray => rate r z.2) := by unfold rate; fun_prop
 change _ ∈ map (outward r) _
 rw [mem_map]
 have w := (isOpen_lt c (continuous_const (y := 1/d))).mem_nhds t
 filter_upwards [w] with x hx
 change outward r x ∈ OnePoint.some '' Kᶜ ∪ {OnePoint.infty}
 unfold outward; split_ifs with H
 · apply Or.inl; apply mem_image_of_mem
   intro k
   have q := mem_closedBall_zero_iff.mp (e k)
   rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by exact inv_pos.mpr (rate_pos p H)), norm_eq_one, mul_one] at q
   change rate r x.2<1/d at hx
   have I : d<(rate r x.2)⁻¹ := by
     rw [← one_div, lt_div_iff₀ (rate_pos p H), mul_comm]
     exact (lt_div_iff₀ b).mp hx
   exact q.not_gt (lt_trans u I)
 exact Or.inr rfl

@[simp] theorem outward_zero (x : UnitSphere E) : outward r (x, ⟨0, (show (0 : ℝ) ≤ 0 from le_rfl)⟩) = OnePoint.some x.val := by
 simp [outward, p, rate, p.ne']
@[simp] theorem inward_zero (x : UnitSphere E) : inward r (x, ⟨0, (show (0 : ℝ) ≤ 0 from le_rfl)⟩) = OnePoint.some x.val := by
 simp [inward, rate, p.ne']
theorem constant_tail_inward (x : UnitSphere E × Ray) (h : r ≤ x.2.val) :
    inward r x = OnePoint.some (0 : E) := by
 have e : rate r x.2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) p.le
 unfold inward; rw [max_eq_left e, zero_smul]
omit p in
theorem constant_tail_outward (x : UnitSphere E × Ray) (h : r ≤ x.2.val) :
    outward r x = OnePoint.infty := ite_eq_right h.not_gt

omit p in
theorem formula_outward (x : UnitSphere E × Ray) (e : outward r x ≠ OnePoint.infty) :
  outward r x = OnePoint.some ((rate r x.2)⁻¹ • x.1.val) ∧ x.2.val<r := by
 by_cases h : x.2.val<r; exact ⟨ite_eq_left h, h⟩
 exact (e (constant_tail_outward x (not_lt.mp h))).elim

theorem formula_inward (x : UnitSphere E × Ray) (e : inward r x ≠ OnePoint.some (0 : E)) :
  inward r x = OnePoint.some (rate r x.2 • x.1.val) ∧ x.2.val<r := by
 by_cases h : x.2.val<r
 · refine ⟨?_, h⟩; unfold inward; rw [max_eq_right (rate_pos p h).le]
 exact (e (constant_tail_inward p x (not_lt.mp h))).elim

omit p in
theorem polar_unique {x y : UnitSphere E} {a b : ℝ} (ha : 0<a) (hb : 0<b)
    (k : a • x.val = b • y.val) :
    a = b ∧ x = y := by
 have s := congrArg norm k
 rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ha, abs_of_pos hb, norm_eq_one, norm_eq_one, mul_one, mul_one] at s
 rcases s with rfl
 exact ⟨rfl, Subtype.ext (smul_right_injective E ha.ne' k)⟩

theorem outward_inj {x y : UnitSphere E × Ray} (e : outward r x = outward r y)
    (n : outward r x ≠ OnePoint.infty) : x = y := by
 obtain ⟨Q, w⟩ := formula_outward x n; obtain ⟨P, u⟩ := formula_outward y (e ▸ n)
 obtain ⟨j, k⟩ := polar_unique (inv_pos.mpr (rate_pos p w)) (inv_pos.mpr (rate_pos p u)) (OnePoint.coe_injective
    (Q.symm.trans (e.trans P)))
 exact Prod.ext k (rate_injective p (inv_injective j))
theorem inward_inj {x y : UnitSphere E × Ray} (e : inward r x = inward r y)
    (n : inward r x ≠ OnePoint.some (0 : E)) : x = y := by
 obtain ⟨Q, w⟩ := formula_inward p x n; obtain ⟨P, u⟩ := formula_inward p y (e ▸ n)
 obtain ⟨j, k⟩ := polar_unique (rate_pos p w) (rate_pos p u) (OnePoint.coe_injective (Q.symm.trans (e.trans P)))
 exact Prod.ext k (rate_injective p j)
omit p in
theorem inward_ne_infty (x : UnitSphere E × Ray) : inward r x ≠ OnePoint.infty :=
    OnePoint.coe_ne_infty _
theorem outward_ne_zero (x : UnitSphere E × Ray) : outward r x ≠ OnePoint.some (0 : E) := by
 by_cases n : outward r x = OnePoint.infty; rw [n]; exact OnePoint.infty_ne_coe _
 obtain ⟨Q, w⟩ := formula_outward x n
 rw [Q]; refine OnePoint.coe_injective.ne (smul_ne_zero (inv_pos.mpr (rate_pos p w)).ne' ?_)
 exact norm_pos_iff.mp (by rw [norm_eq_one]; exact zero_lt_one)

theorem overlap {x y : UnitSphere E × Ray} (e : outward r x = inward r y) :
  ∃ u : UnitSphere E, x = (u, ⟨0, (show (0 : ℝ) ≤ 0 from le_rfl)⟩) ∧ y = (u, ⟨0, (show (0 : ℝ) ≤ 0 from le_rfl)⟩) := by
 obtain ⟨Q, w⟩ := formula_outward x (e ▸ inward_ne_infty y)
 obtain ⟨P, v⟩ := formula_inward p y (e ▸ outward_ne_zero p x)
 obtain ⟨j, k⟩ := polar_unique (inv_pos.mpr (rate_pos p w)) (rate_pos p v) (OnePoint.coe_injective
    (Q.symm.trans (e.trans P)))
 have R : 1 ≤ (rate r x.2)⁻¹ := (by rw [← one_div]; exact (le_div_iff₀ (rate_pos p w)).mpr (by simpa using rate_le_one p x.2))
 have s : rate r y.2 = 1 := le_antisymm (rate_le_one p _) (j ▸ R)
 rw [s, inv_eq_one] at j
 exact ⟨_, Prod.ext k (Subtype.ext (eq_zero_of_rate_eq_one p _ j.symm)), Prod.ext rfl (Subtype.ext (eq_zero_of_rate_eq_one p _ s.symm))⟩

def direction {x : E} (h : 0<‖x‖) : UnitSphere E :=
 ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_cancel₀ h.ne'])⟩
omit p in
theorem norm_smul_direction {x : E} (h : 0<‖x‖) : ‖x‖ • (direction h).val = x := by
 rw [direction, smul_smul, mul_inv_cancel₀ h.ne', one_smul]

theorem inward_or_outward [Nonempty (UnitSphere E)] (v : OnePoint E) :
  v ∈ range (outward r) ∪ range (inward r) := by
 induction v using OnePoint.rec
 · exact Or.inl ⟨(Classical.arbitrary (UnitSphere E), ⟨r, p.le⟩), constant_tail_outward _ le_rfl⟩
 next x =>
   rcases le_or_gt ‖x‖ 1 with q|q
   · apply Or.inr
     by_cases b : x = 0
     · subst x; exact ⟨(Classical.arbitrary (UnitSphere E), ⟨r, p.le⟩), constant_tail_inward p _ le_rfl⟩
     let u := norm_pos_iff.mpr b
     let t := 1-‖x‖
     let y : UnitSphere E × Ray := (direction u, ⟨r*t, mul_nonneg p.le (sub_nonneg.mpr q)⟩)
     refine ⟨y,?_⟩
     have : rate r y.2 =‖x‖ := by change (r-r*(1-‖x‖))/r = _; field_simp; ring
     rw [inward, this, max_eq_right u.le, show y.1 = direction u from rfl, norm_smul_direction]
   let u := zero_lt_one.trans q
   let t := 1-‖x‖⁻¹
   have w : 0 < t := by apply sub_pos.mpr; simpa [← one_div] using one_div_lt_one_div_of_lt (zero_lt_one (α := ℝ)) q
   let y : UnitSphere E × Ray := (direction u, ⟨r*t, (mul_pos p w).le⟩)
   refine Or.inl ⟨y,?_⟩
   have : rate r y.2 =‖x‖⁻¹ := by change (r-r*(1-‖x‖⁻¹))/r = _; field_simp; ring
   have b : y.2.val<r := by
     change r*t<r
     exact mul_lt_of_lt_one_right p (sub_lt_self _ (by positivity))
   rw [outward, ite_eq_left b, this, inv_inv, show y.1 = direction u from rfl, norm_smul_direction]
end RadialCollapse
end
end GeometricTopology.Schoenflies

end

end OAI
