module

public import OAI.Geometry.PlaneColoring.Cover.ShapeGeometry.CircularCap

/-!
# Two unit circles

Crossings, a cap test, and an antipodal gap.
-/

@[expose] public section
noncomputable section

open Set Filter _root_.Topology

namespace OAI.Geometry.PlaneColoring.Cover.ShapeGeometry

open scoped RealInnerProductSpace

variable {x y z u v : ℂ}

def Hits (x y u : ℂ) : Prop := dist x u = 1 ∧ dist y u = 1

structure Cross (x y u v : ℂ) : Prop where
  left : Hits x y u
  right : Hits x y v
  sum : u + v = x + y
  ne : u ≠ v

lemma sum_sq (h : u + v = x + y) (z : ℂ) :
    dist u z ^ 2 + dist v z ^ 2 = dist x z ^ 2 + dist y z ^ 2 +
      dist x u ^ 2 + dist y u ^ 2 - dist x y ^ 2 := by
  have : v = x+y-u := by rw [← h, add_sub_cancel_left]
  subst v
  simp only [dist_eq_norm, norm_sub_sq_real, norm_add_sq_real, inner_add_left, inner_sub_left]
  ring

lemma reflected (x u z : ℂ) :
    dist u z ^ 2 + dist (x+(x-u)) z ^ 2 = 2 * dist x z ^ 2 + 2 * dist x u ^ 2 := by
  rw [sum_sq (show u + (x+(x-u)) = x+x by abel), dist_self]; ring

lemma Hits.diags (h : Hits x y u) (s : u+v=x+y) : dist u v ^ 2 + dist x y ^ 2 = 4 := by
  have := sum_sq s u
  rw [dist_self, dist_comm v, h.1, h.2] at this; linarith only [this]

lemma Hits.other (h : Hits x y u) (d : dist x y < 2) : ∃ v, Cross x y u v := by
  have s : u+(x+y-u)=x+y := by abel
  refine ⟨_,h,⟨?_,?_⟩,s,?_⟩
  · rw [dist_comm,dist_eq_norm,show x+y-u-x=y-u by abel,← dist_eq_norm,h.2]
  · rw [dist_comm,dist_eq_norm,show x+y-u-y=x-u by abel,← dist_eq_norm,h.1]
  · intro g
    have := h.diags s
    rw [← g,dist_self] at this
    linarith only [this,(sq_lt_sq₀ dist_nonneg (by norm_num : (0:ℝ) ≤ 2)).mpr d]

lemma crossing (ne : x ≠ y) (d : dist x y < 2) : ∃ u v, Cross x y u v := by
  obtain ⟨t,p,_⟩ := exists_pole ne 0
  have pos := dist_pos.mpr ne
  have lo : dist (x + ray t) y ≤ 1 := by
    rw [← sq_le_sq₀ dist_nonneg zero_le_one,p.sq,real_inner_self_eq_norm_sq,norm_ray]
    linarith only [mul_le_mul_of_nonneg_left d.le pos.le]
  have hi : 1 ≤ dist (x + ray (t+3)) y := by
    rw [← sq_le_sq₀ zero_le_one dist_nonneg,p.sq,ray_add_three,inner_neg_right,
      real_inner_self_eq_norm_sq,norm_ray]
    linarith only [pos,sq_nonneg (dist x y)]
  have c : Continuous (fun s => dist (x+ray s) y) :=
    (continuous_const.add continuous_ray).dist continuous_const
  obtain ⟨s,_,e⟩ := intermediate_value_Icc (show t ≤ t+3 by linarith only)
    c.continuousOn ⟨lo,hi⟩
  exact ⟨_,Hits.other ⟨dist_add_ray ..,(dist_comm _ _).trans e⟩ d⟩

lemma Hits.cap (h : Hits x y u) (ne : x ≠ y) :
    Terminal y (Metric.closedBall x 1) u :=
  let d := (dist_comm _ _).trans h.1
  ⟨d.le, (dist_comm _ _).trans h.2, x, ne.symm, fun _ hi => hi, d⟩

lemma antipode_sq (a : ShortArc) (hu : u ∈ a.trace x) (hv : v ∈ a.antipode.trace x) :
    3 < dist u v ^ 2 := by
  have e := reflected x u v
  rw [a.dist_mem hu, a.antipode.dist_mem hv] at e
  have d := a.antipode.dist_lt (a.antipode_mem hu) hv
  linarith only [e,(sq_lt_sq₀ dist_nonneg zero_le_one).mpr d]

lemma Cross.swap (h : Cross x y u v) : Cross x y v u :=
  ⟨h.right,h.left,(add_comm ..).trans h.sum,h.ne.symm⟩

lemma Cross.gap {x' u' v' : ℂ} (h : Cross x y u v) (h' : Cross x' y u' v')
    (d : dist x x' = 1) (lt : dist x' u < 1) (lt' : dist x u' < 1) : 1 < dist v v' := by
  have sub : v-v'=(x-x')-(u-u') := by
    have e : v = x+y-u := by rw [← h.sum]; abel
    have f : v' = x'+y-u' := by rw [← h'.sum]; abel
    rw [e,f]; abel
  have id : dist v v' ^ 2 = dist x x' ^ 2 + dist u u' ^ 2 +
      dist x u ^ 2 + dist x' u' ^ 2 - dist x' u ^ 2 - dist x u' ^ 2 := by
    simp only [dist_eq_norm, sub]
    simp only [norm_sub_sq_real,inner_sub_left,inner_sub_right]
    ring
  rw [← sq_lt_sq₀ zero_le_one dist_nonneg,id,d,h.left.1,h'.left.1]
  linarith only [(sq_lt_sq₀ dist_nonneg zero_le_one).mpr lt,
    (sq_lt_sq₀ dist_nonneg zero_le_one).mpr lt',sq_nonneg (dist u u')]

end OAI.Geometry.PlaneColoring.Cover.ShapeGeometry
