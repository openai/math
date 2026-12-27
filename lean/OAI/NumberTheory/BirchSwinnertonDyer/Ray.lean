module

public import OAI.NumberTheory.BirchSwinnertonDyer.CATBasic
import Mathlib.Topology.Algebra.Group.ContinuousDiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Set _root_.Filter Filter Topology

/-! # Directions at infinity

A direction is a nonexpanding flow with constant-speed ray orbits. In a complete
Busemann space every ray represents a unique direction. The metric on directions uses
`[Nonempty X]`.
-/

variable {X : Type*} [MetricSpace X]


theorem in_div {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : s/t ∈ Icc 0 1 := by
  refine ⟨div_nonneg hs (hs.trans hst), ?_⟩
  rcases (hs.trans hst).eq_or_lt with ht|ht
  · simp [← ht]
  exact (div_le_one ht).mpr hst

theorem cauchy_of_dist_small {f : ℝ → X}
    (h : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t ≥ s, dist (f s) (f t) < ε) :
    Cauchy (map f atTop) := by
  rw [cauchy_map_iff', Metric.uniformity_basis_dist.tendsto_right_iff]
  intro ε hε
  filter_upwards [tendsto_fst.eventually (h ε hε), tendsto_snd.eventually (h ε hε)] with ⟨s,t⟩ hs ht
  change dist (f s) (f t) < ε
  rcases le_total s t with a|a
  · exact hs _ a
  rw [dist_comm]
  exact ht _ a

theorem convergence_mono {f : ℝ → ℝ} {M : ℝ}
    (h : ∀ s > 0, ∀ t ≥ s, f s ≤ f t) (hM : ∀ t > 0, f t ≤ M) :
    ∃ a, Tendsto f atTop (𝓝 a) := by
  refine ⟨sSup (f '' Ioi 0), tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro b hb
    obtain ⟨_,⟨s,hs,rfl⟩,hbs⟩ := exists_lt_of_lt_csSup (nonempty_Ioi.image _) hb
    filter_upwards [eventually_ge_atTop s] with t ht using hbs.trans_le (h s hs t ht)
  · intro b hb
    have bd : BddAbove (f '' Ioi 0) := ⟨M, by rintro _ ⟨t,ht,rfl⟩; exact hM t ht⟩
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht using (le_csSup bd ⟨t,ht,rfl⟩).trans_lt hb

theorem slope_eq {f g : ℝ → ℝ} {C a : ℝ}
    (hf : Tendsto (fun t => f t / t) atTop (𝓝 a))
    (h : ∀ᶠ t in atTop, |f t - g t| ≤ C) :
    Tendsto (fun t => g t / t) atTop (𝓝 a) := by
  have hC : Tendsto (fun t => C / t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hl := hf.sub hC
  have hu := hf.add hC
  rw [sub_zero] at hl; rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_ <;>
    filter_upwards [h, eventually_ge_atTop (0:ℝ)] with t h ht
  · rw [← sub_div]
    exact div_le_div_of_nonneg_right (sub_le_iff_le_add'.mpr (by linarith [(abs_le.mp h).2])) ht
  · rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp h).1]) ht

/-- Constant speed geodesic ray. No conditions at negative times. -/
def Ray (v : ℝ → X) (speed : ℝ) : Prop :=
  ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → dist (v s) (v t) = |s-t| * speed

namespace Ray

variable {v : ℝ → X} {p : ℝ} (hv : Ray v p)
variable {s t : ℝ}
include hv

theorem dist_zero (ht : 0 ≤ t) : dist (v 0) (v t) = t * p := by
  rw [hv le_rfl ht, zero_sub, abs_neg, abs_of_nonneg ht]

theorem dist_one : dist (v 0) (v 1) = p := by rw [hv.dist_zero zero_le_one, one_mul]

theorem nonneg : 0 ≤ p := hv.dist_one ▸ dist_nonneg

theorem slope (x : X) :
    Tendsto (fun t => dist x (v t) / t) atTop (𝓝 p) := by
  apply slope_eq (f:=fun t => dist (v 0) (v t))
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    rw [hv.dist_zero ht.le, mul_div_cancel_left₀ _ ht.ne']
  · exact Eventually.of_forall fun t => abs_dist_sub_le (v 0) x (v t)

theorem shift (hs : 0 ≤ s) : Ray (fun t => v (s+t)) p := by
  intro t u ht hu
  rw [hv (add_nonneg hs ht) (add_nonneg hs hu), add_sub_add_left_eq_sub]

theorem radial (hs : s ∈ Icc 0 1) (ht : 0 ≤ t) :
    IsMix s (v 0) (v t) (v (s*t)) := by
  have hn := mul_nonneg hs.1 ht
  constructor
  · rw [hv.dist_zero hn, hv.dist_zero ht, mul_assoc]
  · rw [hv hn ht, abs_sub_comm, show t-s*t = (1-s)*t by ring,
      abs_of_nonneg (mul_nonneg (in_flip hs).1 ht), hv.dist_zero ht, mul_assoc]

theorem radial_div (hs : 0 ≤ s) (hst : s ≤ t) :
    IsMix (s/t) (v 0) (v t) (v s) := by
  rcases (hs.trans hst).eq_or_lt with rfl|ht
  · simp [hs.antisymm' hst]
  simpa only [div_mul_cancel₀ _ ht.ne'] using hv.radial (in_div hs hst) ht.le

variable [Busemann X]

/-- Two rays at bounded distance never get further apart. -/
theorem short {w : ℝ → X} {q C : ℝ} (hw : Ray w q)
    (h : ∀ᶠ t in atTop, dist (v t) (w t) ≤ C) (hs : 0 ≤ s) :
    dist (v s) (w s) ≤ dist (v 0) (w 0) := by
  have hu : Tendsto (fun t => s/t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hl := ((hu.const_sub 1).mul_const (dist (v 0) (w 0))).add (hu.mul_const C)
  rw [sub_zero, one_mul, zero_mul, add_zero] at hl
  apply ge_of_tendsto hl
  filter_upwards [h, eventually_ge_atTop s] with t h ht
  exact (Busemann.dist_mix_mix_le (in_div hs ht) (hv.radial_div hs ht) (hw.radial_div hs ht)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left h (in_div hs ht).1))

theorem unique {w : ℝ → X} {q C : ℝ} (hw : Ray w q) (h0 : v 0 = w 0)
    (h : ∀ᶠ t in atTop, dist (v t) (w t) ≤ C) (hs : 0 ≤ s) : v s = w s := by
  simpa [h0] using hv.short hw h hs

end Ray

structure Direction (X : Type*) [MetricSpace X] where
  flow (x : X) (t : ℝ) : X
  speed : ℝ
  ray (x : X) : Ray (flow x) speed
  start (x : X) {t} : t ≤ 0 → flow x t = x
  short (x y : X) (t : ℝ) : dist (flow x t) (flow y t) ≤ dist x y


namespace Direction

variable (D E : Direction X) {s t : ℝ}

@[simp] theorem flow_zero (x : X) : D.flow x 0 = x := D.start x le_rfl

@[simp] theorem flow_max (x : X) (t : ℝ) : D.flow x (max t 0) = D.flow x t := by
  rcases le_total 0 t with h|h
  · rw [max_eq_left h]
  rw [max_eq_right h, flow_zero, D.start x h]

theorem speed_nonneg [Nonempty X] : 0 ≤ D.speed := (D.ray (Classical.ofNonempty)).nonneg

theorem dist_flow (x : X) (ht : 0 ≤ t) : dist x (D.flow x t) = t * D.speed := by
  simpa using (D.ray x).dist_zero ht

@[simp] theorem dist_flow_one (x : X) : dist x (D.flow x 1) = D.speed := by
  simpa using D.dist_flow x zero_le_one

theorem flow_radial (x : X) (hs : s ∈ Icc 0 1) (ht : 0 ≤ t) :
    IsMix s x (D.flow x t) (D.flow x (s*t)) := by
  simpa using (D.ray x).radial hs ht

theorem flow_radial_div (x : X) (hs : 0 ≤ s) (hst : s ≤ t) :
    IsMix (s/t) x (D.flow x t) (D.flow x s) := by
  simpa using (D.ray x).radial_div hs hst

instance : Zero (Direction X) := ⟨{
  flow x _ := x
  speed := 0
  ray _ _ _ _ _ := by simp
  start _ _ _ := rfl
  short _ _ _ := le_rfl
}⟩

@[simp] theorem zero_flow (x : X) (t : ℝ) : (0 : Direction X).flow x t = x := rfl
@[simp] theorem zero_speed : (0 : Direction X).speed = 0 := rfl


variable [Busemann X]

theorem flow_add (x : X) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    D.flow x (s+t) = D.flow (D.flow x s) t := by
  refine ((D.ray x).shift hs).unique (D.ray _) (by simp)
    (C:=2*(s*D.speed)) ?_ ht
  filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu
  apply (dist_triangle _ (D.flow x u) _).trans
  rw [D.ray x (add_nonneg hs hu) hu, add_sub_cancel_right, abs_of_nonneg hs, two_mul]
  exact add_le_add le_rfl ((D.short ..).trans (D.dist_flow _ hs).le)

theorem ext (x : X) (h : ∀ t ≥ 0, D.flow x t = E.flow x t) : D = E := by
  have hs : D.speed = E.speed := by
    rw [← D.dist_flow_one x, ← E.dist_flow_one x, h 1 zero_le_one]
  have hf : D.flow = E.flow := by
    funext y t
    rcases le_total t 0 with ht|ht
    · rw [D.start _ ht, E.start _ ht]
    refine (D.ray y).unique (E.ray y) (by simp)
      (C:=dist y x + dist x y) ?_ ht
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    apply (dist_triangle _ (D.flow x t) _).trans
    apply add_le_add (D.short ..)
    rw [h _ ht]
    apply E.short
  cases D; cases E; congr

end Direction

variable [Busemann X]

theorem dist_mix_left_change (x x' y : X) (t : ℝ) :
    dist (mix t x y) (mix t x' y) ≤ dist x x' := by
  have h := dist_mix_mix_le (clip_mem t) x y x' y
  rw [mix_clip, mix_clip, dist_self, mul_zero, add_zero] at h
  exact h.trans (mul_le_of_le_one_left dist_nonneg (in_flip (clip_mem t)).2)

theorem dist_mix_right_le {t : ℝ} (ht : t ∈ Icc 0 1) (x y y' : X) :
    dist (mix t x y) (mix t x y') ≤ t * dist y y' := by
  simpa using dist_mix_mix_le ht x y x y'

/-- Approximate ray criterion. -/
def ApproxRay (o : X) (v : ℝ → X) : Prop :=
  ∀ ε > 0, ∀ᶠ s in atTop, ∀ t ≥ s, dist (v s) (mix (s/t) o (v t)) / s < ε

namespace ApproxRay

variable {o : X} {v : ℝ → X}

theorem of_cost (cost : ℝ → ℝ) {C : ℝ} (hC : ∀ t > 0, cost t ≤ C)
    (h : ∀ s > 0, ∀ t ≥ s,
      (dist (v s) (mix (s/t) o (v t)) / s)^2 ≤ cost t - cost s) :
    ApproxRay o v := by
  obtain ⟨c,hc⟩ := convergence_mono (fun s hs t ht =>
    sub_nonneg.mp ((sq_nonneg _).trans (h s hs t ht))) hC
  have ub (s : ℝ) (hs : 0 < s) : cost s ≤ c := by
    apply ge_of_tendsto hc
    filter_upwards [eventually_ge_atTop s] with t ht
    exact sub_nonneg.mp ((sq_nonneg _).trans (h s hs t ht))
  intro ε hε
  filter_upwards [hc.eventually (lt_mem_nhds (sub_lt_self c (pow_pos hε 2))),
    eventually_gt_atTop (0:ℝ)] with s hc hs t ht
  change c - ε^2 < cost s at hc
  apply (sq_lt_sq₀ (div_nonneg dist_nonneg hs.le) hε.le).mp
  exact (h s hs t ht).trans_lt (by linarith [ub t (hs.trans_le ht)])

theorem rebase (hv : ApproxRay o v) (x : X) : ApproxRay x v := by
  intro ε hε
  have hlim : Tendsto (fun s => dist o x / s) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [hv _ (half_pos hε), hlim.eventually (gt_mem_nhds (half_pos hε)),
    eventually_ge_atTop (0:ℝ)] with s hv h hs t ht
  calc
    _ ≤ (dist (v s) (mix (s/t) o (v t)) + dist o x) / s := by
      apply div_le_div_of_nonneg_right _ hs
      exact (dist_triangle ..).trans (add_le_add le_rfl (dist_mix_left_change ..))
    _ < _ := by
      rw [add_div]
      exact lt_of_lt_of_eq (add_lt_add (hv t ht) h) (add_halves ε)

variable [CompleteSpace X]

private theorem proj_limit (hv : ApproxRay o v) {r : ℝ} (hr : 0 ≤ r) :
    ∃ z, Tendsto (fun t => mix (r/t) o (v t)) atTop (𝓝 z) := by
  rcases hr.eq_or_lt with rfl|hr
  · exact ⟨o, by simp⟩
  apply cauchy_map_iff_exists_tendsto.mp
  apply cauchy_of_dist_small
  intro ε hε
  filter_upwards [hv _ (div_pos hε hr), eventually_ge_atTop r] with s hv hs t ht
  have hs' := hr.trans_le hs
  rw [show r/t = r/s * (s/t) by field_simp,
    ← mix_comp (in_div hr.le hs) (in_div hs'.le ht)]
  refine (dist_mix_right_le (in_div hr.le hs) ..).trans_lt ?_
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact (lt_div_iff₀' hr).mp (hv t ht)

theorem exists_direction (hv : ApproxRay o v) :
    ∃ D : Direction X, ∀ x r, 0 ≤ r →
      Tendsto (fun t => mix (r/t) x (v t)) atTop (𝓝 (D.flow x r)) := by
  choose f hf using fun x (r : ℝ) =>
    (hv.rebase x).proj_limit (le_max_right r 0)
  have hf' (x : X) (r : ℝ) (hr : 0 ≤ r) :
      Tendsto (fun t => mix (r/t) x (v t)) atTop (𝓝 (f x r)) :=
    by simpa only [max_eq_left hr] using hf x r
  let p := dist o (f o 1)
  have hp : Tendsto (fun t => dist o (v t) / t) atTop (𝓝 p) := by
    apply ((tendsto_const_nhds (x:=o)).dist (hf' o 1 zero_le_one)).congr'
    filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
    rw [dist_mix_left (in_div zero_le_one ht), div_mul_eq_mul_div, one_mul]
  refine ⟨⟨f, p, ?_, ?_, ?_⟩, hf'⟩
  · intro x r s hr hs
    have hx : Tendsto (fun t => dist x (v t) / t) atTop (𝓝 p) :=
      slope_eq hp (Eventually.of_forall fun t => abs_dist_sub_le o x (v t))
    apply tendsto_nhds_unique ((hf' x r hr).dist (hf' x s hs))
    apply (hx.const_mul |r-s|).congr'
    filter_upwards [eventually_ge_atTop r, eventually_ge_atTop s] with t ht ht'
    rw [dist_mix_mix (in_div hr ht) (in_div hs ht'), ← sub_div,
      abs_div, abs_of_nonneg (hr.trans ht), div_mul_eq_mul_div, mul_div_assoc]
  · intro x r hr
    apply tendsto_nhds_unique (hf x r)
    simp [max_eq_right hr]
  · intro x y r
    exact le_of_tendsto ((hf x r).dist (hf y r))
      (Eventually.of_forall fun _ => dist_mix_left_change ..)

def dir (hv : ApproxRay o v) : Direction X :=
  hv.exists_direction.choose

theorem project (hv : ApproxRay o v) (x : X) {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun t => mix (r/t) x (v t)) atTop (𝓝 (hv.dir.flow x r)) :=
  hv.exists_direction.choose_spec x r hr

theorem capture (hv : ApproxRay o v) (x : X) :
    Tendsto (fun t => dist (v t) (hv.dir.flow x t) / t) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun ε hε => ?_⟩
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact ha.trans_le (div_nonneg dist_nonneg ht)
  · filter_upwards [hv.rebase x _ (half_pos hε), eventually_ge_atTop (0:ℝ)] with s h hs
    apply lt_of_le_of_lt _ (half_lt_self hε)
    apply le_of_tendsto (((tendsto_const_nhds (x:=v s)).dist (hv.project x hs)).div_const s)
    filter_upwards [eventually_ge_atTop s] with t ht using (h t ht).le

end ApproxRay

variable {v : ℝ → X} {p : ℝ}

theorem Ray.approx (hv : Ray v p) : ApproxRay (v 0) v := by
  intro ε hε
  filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs t ht
  rw [← (hv.radial_div hs ht).eq_mix (in_div hs ht), dist_self, zero_div]
  exact hε

section
variable [CompleteSpace X]

/-- The direction represented by a ray. -/
def Ray.dir (hv : Ray v p) : Direction X :=
  hv.approx.dir

theorem Ray.dir_flow (hv : Ray v p) {t : ℝ} (ht : 0 ≤ t) :
    hv.dir.flow (v 0) t = v t := by
  apply tendsto_nhds_unique (hv.approx.project (v 0) ht)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop t] with s hs
  exact (hv.radial_div ht hs).eq_mix (in_div ht hs)

@[simp] theorem Ray.dir_speed (hv : Ray v p) : hv.dir.speed = p := by
  rw [← hv.dir.dist_flow_one (v 0), hv.dir_flow zero_le_one, hv.dist_one]

@[simp] theorem Direction.dir_ray (D : Direction X) (x : X) : (D.ray x).dir = D := by
  refine Direction.ext _ _ x fun t ht => ?_
  simpa only [flow_zero] using (D.ray x).dir_flow ht

end


namespace Direction

variable (D E : Direction X) {s t : ℝ}

theorem dist_project (x y : X) (hs : 0 ≤ s) (ht : s ≤ t) :
    dist (D.flow x s) (mix (s/t) x (D.flow y t)) ≤ (s/t) * dist x y := by
  rw [(D.flow_radial_div x hs ht).eq_mix (in_div hs ht)]
  exact (dist_mix_right_le (in_div hs ht) ..).trans
    (mul_le_mul_of_nonneg_left (D.short ..) (in_div hs ht).1)

theorem project (x y : X) (hs : 0 ≤ s) :
    Tendsto (fun t => mix (s/t) x (D.flow y t)) atTop (𝓝 (D.flow x s)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hu : Tendsto (fun t => (s/t) * dist x y) atTop (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x:=s)).div_atTop tendsto_id).mul_const (dist x y))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [eventually_ge_atTop s] with t ht
  rw [dist_comm]
  exact D.dist_project x y hs ht

theorem dist_div_mono (x : X) (hs : 0 < s) (ht : s ≤ t) :
    dist (D.flow x s) (E.flow x s) / s ≤ dist (D.flow x t) (E.flow x t) / t := by
  rw [div_le_iff₀' hs, ← mul_div_assoc, ← div_mul_eq_mul_div]
  simpa using Busemann.dist_mix_mix_le (in_div hs.le ht)
    (D.flow_radial_div x hs.le ht) (E.flow_radial_div x hs.le ht)


omit [Busemann X] in
theorem dist_perturb (x y x' y' : X) :
    |dist x y - dist x' y'| ≤ dist x x' + dist y y' := by
  refine (abs_sub_le _ (dist x' y) _).trans (add_le_add (abs_dist_sub_le ..) ?_)
  rw [dist_comm x', dist_comm x']
  exact abs_dist_sub_le ..

variable [Nonempty X]

theorem dist_exists :
    ∃ d, ∀ x y : X, Tendsto (fun t => dist (D.flow x t) (E.flow y t) / t) atTop (𝓝 d) := by
  let o : X := Classical.ofNonempty
  obtain ⟨d,h⟩ := convergence_mono (f:=fun t => dist (D.flow o t) (E.flow o t) / t)
    (fun _ hs _ ht => dist_div_mono D E o hs ht) (M:=D.speed+E.speed) (by
      intro t ht
      rw [div_le_iff₀' ht, mul_add, ← D.dist_flow o ht.le, ← E.dist_flow o ht.le, dist_comm o]
      exact dist_triangle ..)
  refine ⟨d, fun x y => slope_eq h (Eventually.of_forall fun t =>
    (dist_perturb ..).trans (add_le_add (D.short o x t) (E.short o y t)))⟩

instance : Dist (Direction X) where
  dist D E := (dist_exists D E).choose

/-- Asymptotic distance on directions. -/
theorem dist_lim (x y : X) :
    Tendsto (fun t => dist (D.flow x t) (E.flow y t) / t) atTop (𝓝 (dist D E)) :=
  (dist_exists D E).choose_spec x y

theorem dist_flow_le (x : X) (ht : 0 ≤ t) :
    dist (D.flow x t) (E.flow x t) ≤ t * dist D E := by
  rcases ht.eq_or_lt with rfl|ht
  · simp
  rw [← div_le_iff₀' ht]
  apply ge_of_tendsto (dist_lim D E x x)
  filter_upwards [eventually_ge_atTop t] with s hs using dist_div_mono D E x ht hs

theorem dist_le (x : X) {c : ℝ} (h : ∀ t > 0, dist (D.flow x t) (E.flow x t) ≤ t*c) :
    dist D E ≤ c := by
  apply le_of_tendsto (dist_lim D E x x)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht using (div_le_iff₀' ht).mpr (h t ht)

instance : MetricSpace (Direction X) where
  dist_self D := by
    let x : X := Classical.ofNonempty
    exact tendsto_nhds_unique (dist_lim D D x x) (by simp)
  dist_comm D E := by
    let x : X := Classical.ofNonempty
    apply tendsto_nhds_unique (dist_lim D E x x)
    exact (dist_lim E D x x).congr fun _ => by rw [dist_comm]
  dist_triangle D E F := by
    let x : X := Classical.ofNonempty
    refine dist_le D F x fun t ht => ?_
    rw [mul_add]
    exact (dist_triangle ..).trans (add_le_add (dist_flow_le D E x ht.le)
      (dist_flow_le E F x ht.le))
  eq_of_dist_eq_zero {D E} h := by
    let x : X := Classical.ofNonempty
    exact Direction.ext D E x fun t ht => by simpa [h] using dist_flow_le D E x ht


@[simp] theorem dist_zero : dist D 0 = D.speed := by
  let x : X := Classical.ofNonempty
  exact tendsto_nhds_unique (dist_lim D 0 x x) ((D.ray x).slope x |>.congr fun _ => by
    rw [dist_comm, zero_flow])

@[simp] theorem zero_dist : dist 0 D = D.speed := by rw [dist_comm, dist_zero]
@[simp] theorem speed_eq_zero : D.speed = 0 ↔ D = 0 := by rw [← dist_zero, dist_eq_zero]


theorem uniformContinuous_flow (x : X) (t : ℝ) :
    UniformContinuous (fun D : Direction X => D.flow x t) := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  rcases le_or_gt t 0 with h|h
  · exact ⟨_,hε, fun D E _ => by simpa [D.start x h, E.start x h]⟩
  exact ⟨_, div_pos hε h, fun D E hst =>
    (dist_flow_le D E x h.le).trans_lt ((lt_div_iff₀' h).mp hst)⟩

instance [CompleteSpace X] : CompleteSpace (Direction X) where
  complete := by
    intro l hl
    let x : X := Classical.ofNonempty
    have := hl.1
    choose v hv using fun t =>
      cauchy_map_iff_exists_tendsto.mp (hl.map (uniformContinuous_flow x t))
    have hz : v 0 = x := tendsto_nhds_unique (hv 0) (by simp)
    have hr : Ray v (dist x (v 1)) := by
      intro s t hs ht
      apply tendsto_nhds_unique ((hv s).dist (hv t))
      refine ((tendsto_const_nhds.dist (hv 1)).const_mul |s-t|).congr fun D => ?_
      rw [dist_flow_one, D.ray x hs ht]
    refine ⟨hr.dir, tendsto_id'.mp (Metric.tendsto_nhds.mpr ?_)⟩
    intro ε hε
    obtain ⟨S,hS,h⟩ := (Metric.cauchy_iff.mp hl).2 _ (half_pos hε)
    filter_upwards [hS] with D hD
    refine lt_of_le_of_lt (dist_le D hr.dir (v 0) ?_) (half_lt_self hε)
    intro t ht
    rw [hr.dir_flow ht.le, hz]
    apply le_of_tendsto ((tendsto_const_nhds (x:=D.flow x t)).dist (hv t))
    filter_upwards [hS] with E hE
    exact (dist_flow_le D E x ht.le).trans (mul_le_mul_of_nonneg_left (h D hD E hE).le ht.le)


theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.Filter.Tendsto.directionFlow {ι : Type*} {l : Filter ι}
    {d : ι → Direction X} {f : ι → X} {r : ι → ℝ} {D : Direction X} {x : X} {t : ℝ}
    (hd : Tendsto d l (𝓝 D)) (hf : Tendsto f l (𝓝 x)) (hr : Tendsto r l (𝓝 t)) :
    Tendsto (fun i => (d i).flow (f i) (r i)) l (𝓝 (D.flow x t)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hm := hr.max (tendsto_const_nhds (x:=(0:ℝ)))
  have hu := (hf.dist (tendsto_const_nhds (x:=x))).add
    ((hm.mul (hd.dist (tendsto_const_nhds (x:=D)))).add
      ((hm.sub_const (max t 0)).abs.mul_const D.speed))
  simp only [dist_self, mul_zero, sub_self, abs_zero, zero_mul, add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun _ => dist_nonneg) (fun i => ?_)
  rw [← flow_max _ _ (r i), ← flow_max _ _ t]
  refine (dist_triangle ..).trans (add_le_add ((d i).short ..) ?_)
  refine (dist_triangle ..).trans (add_le_add
    (dist_flow_le _ D x (le_max_right ..))
    (D.ray x (le_max_right ..) (le_max_right ..)).le)

@[fun_prop] theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.Continuous.directionFlow {ι : Type*} [TopologicalSpace ι]
    {d : ι → Direction X} {f : ι → X} {r : ι → ℝ}
    (hd : Continuous d) (hf : Continuous f) (hr : Continuous r) :
    Continuous (fun i => (d i).flow (f i) (r i)) :=
  continuous_iff_continuousAt.mpr fun i =>
    (hd.tendsto i).directionFlow (hf.tendsto i) (hr.tendsto i)

@[fun_prop] theorem continuous_speed : Continuous (fun D : Direction X => D.speed) := by
  simpa using (continuous_id' (X:=Direction X)).dist (continuous_const (y:=0))

end Direction

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT
