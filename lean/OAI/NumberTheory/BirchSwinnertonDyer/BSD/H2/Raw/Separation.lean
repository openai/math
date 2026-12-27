module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.System
public import Mathlib.Analysis.Real.Sqrt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Increment
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Near
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Mix

/-!
# Asymptotic separation along a grading ray

For a two-block grading in a tight cone, let D denote the direction
with score one on the restriction block alone. At any bounded point x,
flow by t along D eventually *exactly* renders x as its two grades as long
as the two hulls on the second block differ by ≤ t. The argument is
order-theoretic and short: take a join with the flowed split lower hull.
For general points pass by density to see that flowing x or its render
along D gives asymptotically indistinguishable points.

Via increment comparison this computes a difference of pairings. In
particular one can recover pairing against either grade by limits of
differences against expressions built using direct sums and shifts.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.Filter Filter Topology

namespace BSD.H2.Raw
open CAT

variable {G : Rig} {X : Raw G} {A B C : G} (s : SumFrame A B C)

/-- Rendered point (on the same array). -/
def render (x : X.pt C) := s⟬prj s x, rst s x⟭

@[simp] theorem render_blk (x : X.pt A) (y : X.pt B) :
    render s s⟬x,y⟭ = s⟬x,y⟭ := by simp [render]

@[simp] theorem vol_render (x : X.pt C) : vol (render s x) = vol x := by
  rw [render,vol_blk,vol_grade]

theorem dist_render_le (x y : X.pt C) : dist (render s x) (render s y) ≤ dist x y := by
  apply le_of_sq_le_sq _ dist_nonneg
  rw [render,render,dist_blk_sq]
  exact dist_grade_sq ..

theorem render_right {D : G} (x : X.pt C) (y : X.pt D) :
    render (s.right D) (x ⊗ₛ y) = render s x ⊗ₛ y := by
  rw [render,proj_right,restr_right,render,X.blk_ten]

variable [X.Geo] [X.Conical]

private theorem grade_scale (t : ℝ) (x : X.pt C) :
    prj s (scale t x) = scale t (prj s x) ∧ rst s (scale t x) = scale t (rst s x) :=
  grade_map s s (scale t) (scale t) (scale t) (scale_sup t) (scale_inf t)
    (fun _ _ => (blk_scale ..).symm) x

theorem proj_scale (t : ℝ) (x : X.pt C) : prj s (scale t x) = scale t (prj s x) :=
  (grade_scale ..).1

theorem restr_scale (t : ℝ) (x : X.pt C) : rst s (scale t x) = scale t (rst s x) :=
  (grade_scale ..).2

theorem render_scale (t : ℝ) (x : X.pt C) : render s (scale t x) = scale t (render s x) := by
  rw [render,proj_scale,restr_scale,render,blk_scale]

theorem flag_blk (t : ℝ) (x : X.pt A) (y : X.pt B) :
    plus s⟬0,shift t 0⟭ s⟬x,y⟭ = s⟬x,shift t y⟭ := by
  rw [← blk_plus,plus_zero_left,plus_shift_left,plus_zero_left]

theorem scale_flag (X : Raw G) [X.Geo] [X.Conical] {t : ℝ} (ht : 0 ≤ t) :
    scale t (X.blk s 0 (shift 1 0)) = s⟬0,shift t 0⟭ := by
  rw [← blk_scale,scale_shift ht,mul_one]
  simp

variable [X.AllTight]

/-- Once the grade gap on the second block is covered, rendering is exact. -/
theorem separate_exact (x : X.pt C) {t : ℝ} (ht : 0 ≤ t)
    (gap : prj s.swap x ≤ shift t (rst s x)) :
    plus s⟬0,shift t 0⟭ x = plus s⟬0,shift t 0⟭ (render s x) := by
  symm
  refine (near _ _).eq_of_vol ?_ (by simp [vol_plus])
  have hx : rst s.swap x ≤ prj s x := by
    simpa using X.proj_mono s (X.lower_le s x)
  rw [render,flag_blk,← sup_blk s hx gap]
  apply sup_le
  · have h0 : 0 ≤ X.blk s 0 (shift t 0) := by
      rw [← show X.blk s 0 0 = (0 : X.pt C) from X.blk_zero _]
      apply blk_mono _ le_rfl
      simpa using shift_mono ht (le_refl (0 : X.pt B))
    simpa using plus_mono h0 (le_refl x)
  · rw [← flag_blk]
    exact plus_mono le_rfl (X.lower_le ..)

theorem separate_limit (x : X.pt C) :
    Tendsto (fun t => dist (plus s⟬0,shift t 0⟭ x)
      (plus s⟬0,shift t 0⟭ (render s x))) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨y,hy,hxy⟩ := Metric.mem_closure_iff.mp (near 0 x) (ε/2) (by positivity)
  obtain ⟨r,hr,h₁,h₂⟩ := hy
  have l : shift (-r) 0 ≤ rst s y := by simpa using X.restr_mono s h₁
  have u : prj s.swap y ≤ shift r 0 := by simpa using X.proj_mono s.swap h₂
  filter_upwards [eventually_ge_atTop (2*r)] with t ht
  have g : prj s.swap y ≤ shift t (rst s y) := by
    apply u.trans
    have h := shift_mono (le_refl t) l
    rw [shift_shift] at h
    exact (shift_mono (by linarith : r ≤ t + -r) le_rfl).trans h
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
  apply (dist_triangle _ (plus s⟬0,shift t 0⟭ y) _).trans_lt
  apply lt_of_lt_of_le (add_lt_add (b:=ε/2) (d:=ε/2) ?_ ?_) (by linarith)
  · apply (dist_plus_plus_le ..).trans_lt
    simpa using hxy
  · rw [separate_exact s y (by linarith) g,dist_comm]
    apply (dist_plus_plus_le ..).trans_lt
    simpa using lt_of_le_of_lt (dist_render_le s x y) hxy

theorem separation (x : X.pt C) (L : ℝ) (_hL : 0 ≤ L) :
    Tendsto (fun t => dist (plus s⟬0,shift t 0⟭ (scale L x))
      (plus s⟬0,shift t 0⟭ (scale L (render s x)))) atTop (𝓝 0) := by
  simpa only [render_scale] using separate_limit s (scale L x)

omit [X.AllTight] in
theorem pair_le_render (x : X.pt C) (u : X.pt A) (v : X.pt B) :
    pair x s⟬u,v⟭ ≤ pair (render s x) s⟬u,v⟭ := by
  by_contra! h
  have hpos := sub_pos.mpr h
  obtain ⟨t,ht⟩ := exists_gt (dist 0 x ^ 2 / (pair x s⟬u,v⟭ - pair (render s x) s⟬u,v⟭))
  have h0 : 0 ≤ t := (div_nonneg (sq_nonneg _) hpos.le).trans ht.le
  rw [div_lt_iff₀ hpos] at ht
  have d := pow_le_pow_left₀ dist_nonneg (dist_render_le s x (scale t s⟬u,v⟭)) 2
  rw [render_scale,render_blk,dist_sq_pair,dist_sq_pair x,
    pair_scale_right h0,pair_scale_right h0] at d
  linarith only [d,ht,sq_nonneg (dist 0 (render s x)),sq_nonneg (dist 0 x)]

section
omit [X.Geo] [X.Conical] [X.AllTight]

theorem flag_dist (u : X.pt A) (v : X.pt B) (t : ℝ) :
    dist s⟬u,shift t v⟭ s⟬0,shift t 0⟭ = dist s⟬u,v⟭ 0 := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [← X.blk_zero s,dist_blk_sq,dist_blk_sq,dist_shift_shift]

theorem flag_ray (u : X.pt A) (v : X.pt B) :
    Ray (fun t => s⟬u,shift t v⟭) (Real.sqrt (share B A)) := by
  intro r t hr ht
  apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
  rw [dist_blk_sq,dist_shift_line,mass_eq,Real.sqrt_one,mul_one,dist_self,
    mul_pow |r-t|, Real.sq_sqrt (share_pos _ _).le]
  ring

end

/-- Pairing grade recovery, both blocks simultaneously. -/
theorem pair_grade_limit (x : X.pt C) (u : X.pt A) (v : X.pt B) :
    Tendsto (fun t => pair x s⟬u,shift t v⟭ - pair x s⟬0,shift t 0⟭)
      atTop (𝓝 (share A B * pair (prj s x) u + share B A * pair (rst s x) v)) := by
  let c := share A B * pair (prj s x) u + share B A * pair (rst s x) v
  have h := Solar.pair_increment (separation s x)
    (Eventually.of_forall fun t => (flag_dist s u v t).le)
  have h' := h.add_const c
  rw [zero_add] at h'
  apply h'.congr
  intro t
  unfold c render
  rw [pair_blk,pair_blk,pair_shift_right,pair_shift_right]
  simp
  ring

end BSD.H2.Raw

end OAI.NumberTheory.BirchSwinnertonDyer
