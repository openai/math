module

public import OAI.Geometry.PlaneColoring.CornerDisk.CarrierFan

/-!
# Cartesian layout of a tree with two junctions

In a disk of radius `r`, put the south slot below the diameter. The
upper half splits into three by verticals at offsets `±r/2`.
On the circle this agrees with the angle intervals of `Fan.model`.
-/

@[expose] public section
noncomputable section
open Set Filter _root_.Topology Metric
open scoped Real

namespace OAI.Geometry.PlaneColoring.CornerDisk
open Slot

def panel (v : ℂ) (r : ℝ) : Slot → Set ℂ
  | south => {x | x.im ≤ v.im}
  | east => {x | v.im ≤ x.im} ∩ {x | v.re + r/2 ≤ x.re}
  | north => {x | v.im ≤ x.im} ∩
      ({x | v.re - r/2 ≤ x.re} ∩ {x | x.re ≤ v.re + r/2})
  | west => {x | v.im ≤ x.im} ∩ {x | x.re ≤ v.re - r/2}

variable {v x : ℂ} {r : ℝ} {i : Slot}

lemma panel_cover (v x : ℂ) (r : ℝ) : ∃ i, x ∈ panel v r i := by
  rcases le_total x.im v.im with h|h
  · exact ⟨south,h⟩
  rcases le_total x.re (v.re - r/2) with h'|h'
  · exact ⟨west,h,h'⟩
  rcases le_total x.re (v.re + r/2) with k|k
  · exact ⟨north,h,h',k⟩
  · exact ⟨east,h,k⟩

lemma panel_disjoint (v) (hr : 0 < r) : Disjoint (panel v r east) (panel v r west) := by
  rw [disjoint_left]
  intro x
  simp only [panel,mem_inter_iff,mem_ofPred_eq]
  rintro ⟨_,h⟩ ⟨_,h'⟩
  linarith

lemma panel_closed (v r i) : IsClosed (panel v r i) := by
  cases i <;> simp only [panel]
  all_goals repeat' apply IsClosed.inter
  all_goals exact isClosed_le (by fun_prop) (by fun_prop)

lemma panel_connected (v) (hr : 0 < r) :
    IsConnected (panel v r south ∩ closedBall v r) :=
  ((convex_halfSpace_le Complex.imLm.isLinear v.im).inter
    (convex_closedBall v r)).isConnected ⟨v,le_refl v.im,mem_closedBall_self hr.le⟩

section Arc
variable (v : ℂ) {s t : ℝ}

private lemma scaled_le (h : s ≤ t) : s * (π/3) ≤ t * (π/3) :=
  mul_le_mul_of_nonneg_right h (by positivity)

private lemma point_re (v : ℂ) (r t : ℝ) :
    (along v r (ray t)).re = v.re + r * Real.cos (t * (π/3)) := by
  rw [← Complex.exp_ofReal_mul_I_re]
  simp [along,ray]

private lemma point_im (v : ℂ) (r t : ℝ) :
    (along v r (ray t)).im = v.im + r * Real.sin (t * (π/3)) := by
  rw [← Complex.exp_ofReal_mul_I_im]
  simp [along,ray]

lemma panel_along (hr : 0 < r) {z} (hz : z ∈ Fan.model.rays i) :
    along v r z ∈ panel v r i := by
  obtain ⟨t,ht,rfl⟩ := hz
  let x := fun s => (along v r (ray s)).re
  have mono {s t} (hs : 0 ≤ s) (ht : t ≤ 3) (hst : s ≤ t) : x t ≤ x s := by
    unfold x; rw [point_re,point_re]
    gcongr
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
      (by linarith [scaled_le ht]) (scaled_le hst)
  have x1 : x 1 = v.re + r/2 := by
    unfold x; rw [point_re,one_mul,Real.cos_pi_div_three]; ring
  have x2 : x 2 = v.re - r/2 := by
    unfold x; rw [point_re,show 2 * (π/3) = π - π/3 by ring,
      Real.cos_pi_sub,Real.cos_pi_div_three]; ring
  have y (ha : 0 ≤ t) (hb : t ≤ 3) : v.im ≤ (along v r (ray t)).im := by
    rw [point_im]
    exact le_add_of_nonneg_right (mul_nonneg hr.le
      (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [scaled_le hb])))
  cases i <;> norm_num [Fan.span,Fan.model,Fan.low,Fan.high] at ht
  · change (along v r (ray t)).im ≤ _
    rw [point_im]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hr.le
      (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [scaled_le ht.2])
        (by linarith [scaled_le ht.1])))
  · exact ⟨y ht.1 (by linarith), x1 ▸ mono ht.1 (by norm_num) ht.2⟩
  · exact ⟨y (by linarith) (by linarith),
      x2 ▸ mono (by linarith) (by norm_num) ht.2,
      x1 ▸ mono (by norm_num) (by linarith) ht.1⟩
  · exact ⟨y (by linarith) ht.2, x2 ▸ mono (by norm_num) ht.2 ht.1⟩

end Arc

section Chart

variable {α β : Type*} {P : ℂ → α → Prop} {Q : ℂ → β → Prop} {a l k : α}

/-- Canonical junction layout (southern, left, right). -/
def Chart (P : ℂ → α → Prop) (x : ℂ) (a l k : α) : Prop :=
  ∀ᶠ y in 𝓝 x, ∀ t, P y t ↔
    (t = a ∧ y.im ≤ x.im) ∨ (t = l ∧ x.im ≤ y.im ∧ y.re ≤ x.re) ∨
    (t = k ∧ x.im ≤ y.im ∧ x.re ≤ y.re)

/-- Canonical layout, either orientation. -/
def Cross (P : ℂ → α → Prop) (x : ℂ) (a l k : α) : Prop :=
  Chart P x a l k ∨ Chart P x a k l

lemma Cross.symm (h : Cross P x a l k) : Cross P x a k l :=
  Or.symm h

lemma Chart.map (h : Chart P x a l k) (f : α → β)
    (e : ∀ᶠ y in 𝓝 x, ∀ t, Q y t ↔ ∃ s, P y s ∧ t = f s) :
    Chart Q x (f a) (f l) (f k) := by
  unfold Chart at *
  filter_upwards [h,e] with y hy e t
  simp only [e,hy,or_and_right,exists_or,and_assoc, exists_eq_left]
  tauto

lemma Cross.map (h : Cross P x a l k) (f : α → β)
    (e : ∀ᶠ y in 𝓝 x, ∀ t, Q y t ↔ ∃ s, P y s ∧ t = f s) :
    Cross Q x (f a) (f l) (f k) :=
  Or.imp (fun h => Chart.map h f e) (fun h => Chart.map h f e) h

end Chart

/-- Junction point near east or west side. -/
def node (v : ℂ) (r : ℝ) (i : Slot) : ℂ :=
  v + (if i = east then r/2 else -(r/2) : ℝ)

lemma node_dist (v i) (hr : 0 < r) : dist (node v r i) v < r := by
  rw [node,dist_eq_norm,add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs]
  split <;> rw [abs_lt] <;> constructor <;> linarith

lemma panel_node (hr : 0 < r) (hi : i.Side) :
    (x ∈ panel v r south ∧ x ∈ panel v r north ∧ x ∈ panel v r i) ↔
    x = node v r i := by
  rcases hi with rfl|rfl <;>
    simp [panel,node,Complex.ext_iff] <;> constructor <;> intro h <;>
    repeat' first | constructor | linarith

lemma panel_cross (v) (hr : 0 < r) (hi : i.Side) :
    Cross (fun x j => x ∈ panel v r j) (node v r i) south north i := by
  rcases hi with rfl|rfl
  · left
    have h : ∀ᶠ y in 𝓝 (node v r east), v.re - r/2 < y.re :=
      (isOpen_lt continuous_const Complex.continuous_re).eventually_mem (by
        simp [node]; linarith)
    filter_upwards [h] with y hy j
    cases j <;> simp [panel,node,sub_le_iff_le_add.mp hy.le,not_le.mpr hy]
  · right
    have h : ∀ᶠ y in 𝓝 (node v r west), y.re < v.re + r/2 :=
      (isOpen_lt Complex.continuous_re continuous_const).eventually_mem (by
        simp [node]; linarith)
    filter_upwards [h] with y hy j
    cases j <;> simp [panel,node,hy.le,not_le.mpr hy,sub_eq_add_neg]

end OAI.Geometry.PlaneColoring.CornerDisk
