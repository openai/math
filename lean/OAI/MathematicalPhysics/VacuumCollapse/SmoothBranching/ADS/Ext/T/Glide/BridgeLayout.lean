module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Belt

/-!
# Separation of meridian boxes

Coordinates for two gliders differ by a fixed affine map, and one
can compare coordinates without any radial-domain hypothesis. We
give conclusions about `Belt.find` only: small coordinates alone do
*not* show that `send` inverts `find` (e.g. radius 1).

* `Belt.disk_apart`: distinct disks are disjoint even horizontally.
* `Belt.core_small`: the central disk fits in the main hole.
* `Belt.satellite_far`: on a satellite, main horizontal coordinate
  is outside an enlarged interval. The endpoints give fixed real
  slack (`Loop.padLeft_lt`, `Loop.lt_padRight`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Stage

namespace Loop

variable [Ridge] [Loop]

def padLeft : ℝ := (right 3 - r .main) / L .main
def padRight : ℝ := (left 2 - r .main) / L .main

variable [Layout]

lemma padLeft_lt : padLeft < xmin := by
  rw [padLeft, div_lt_iff₀ (Layout.L_pos _), mul_comm, sub_lt_iff_lt_add']
  exact Layout.satellite_L

lemma lt_padRight : xmax < padRight := by
  rw [padRight, lt_div_iff₀ (Layout.L_pos _), mul_comm, lt_sub_iff_add_lt']
  exact Layout.satellite_R

lemma left_lt_right (i : Center) : left i < right i := by
  have h : 0 < 10 * L (.disk i) := mul_pos (by norm_num) (Layout.L_pos _)
  exact (sub_lt_self _ h).trans (lt_add_of_pos_right _ h)

lemma disks_apart {i j : Center} (h : i ≠ j) : right i < left j ∨ right j < left i := by
  have h31 : right 3 < left 1 := by
    apply Layout.satellite_L.trans
    change r .main + L .main * xmin < r .main - _
    rw [sub_eq_add_neg]
    refine add_lt_add_right ?_ _
    apply lt_trans (mul_lt_mul_of_pos_left
      (show xmin < -(1/4) from Layout.xmin_bounds.2.trans (by norm_num)) (Layout.L_pos _))
    rw [mul_neg]
    exact neg_lt_neg Layout.core
  have h12 : right 1 < left 2 := by
    refine lt_trans ?_ Layout.satellite_R
    refine add_lt_add_right (Layout.core.trans ?_) _
    exact mul_lt_mul_of_pos_left
      ((show (1/4 : ℝ) < 0.9 by norm_num).trans Layout.xmax_bounds.1) (Layout.L_pos _)
  have h20 := Layout.large
  have h32 := h31.trans ((left_lt_right _).trans h12)
  have h10 := h12.trans ((left_lt_right _).trans h20)
  have h30 := h32.trans ((left_lt_right _).trans h20)
  fin_cases i <;> fin_cases j
  · exact (h rfl).elim
  · exact .inr h10
  · exact .inr h20
  · exact .inr h30
  · exact .inl h10
  · exact (h rfl).elim
  · exact .inl h12
  · exact .inr h31
  · exact .inl h20
  · exact .inr h12
  · exact (h rfl).elim
  · exact .inr h32
  · exact .inl h30
  · exact .inl h31
  · exact .inl h32
  · exact (h rfl).elim

lemma satellite {i : Center} (hi : i ≠ 1) : right i ≤ right 3 ∨ left 2 ≤ left i := by
  fin_cases i
  · exact .inr ((left_lt_right _).trans Layout.large).le
  · exact (hi rfl).elim
  · exact .inr le_rfl
  · exact .inl le_rfl

lemma real_L_pos [Zoom] (l : Lane) : 0 < K.real (L l) := by
  simpa only [map_zero] using K.real_strictMono (Layout.L_pos l)

end Loop

namespace Belt

variable [Request] [Design] [Block] [Ridge] [Loop] [Zoom] [Loop.Layout]

/-- Coordinates in common D units. -/
def common (m : Magnitude) (X : KV 4) : KV 2 :=
  m.D⁻¹ • m.unmer (vec2 (AxK.srad X) (AxK.latitude X))

variable {m : Magnitude} (hd : 0 < m.D)
include hd

lemma find_common (X : KV 4) (l : Lane) (k : Fin 2) :
    vec2 (K.real (Loop.r l)) 0 k + K.real (Loop.L l) * (mk m l).find X k = common m X k := by
  have hl := (Loop.real_L_pos l)
  simp only [find, ofPolar, z, origin, len, common, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  have e : vec2 (m.D * K.real (Loop.r l)) 0 k =
      m.D * vec2 (K.real (Loop.r l)) 0 k := by fin_cases k <;> simp
  rw [e]
  field_simp
  ring

variable {X : KV 4}

lemma disk_common {i : Center} (h : |(mk m (.disk i)).find X 0| ≤ 10) :
    K.real (Loop.left i) ≤ common m X 0 ∧ common m X 0 ≤ K.real (Loop.right i) := by
  have hl := (Loop.real_L_pos (.disk i)).le
  rw [← find_common hd X (.disk i)]
  simp only [Loop.left, Loop.right, map_sub, map_add, map_mul, map_ofNat]
  rw [mul_comm 10, sub_eq_add_neg, ← mul_neg]
  exact ⟨add_le_add_right (mul_le_mul_of_nonneg_left (abs_le.mp h).1 hl) _,
    add_le_add_right (mul_le_mul_of_nonneg_left (abs_le.mp h).2 hl) _⟩

lemma disk_apart {i j : Center} (ne : i ≠ j)
    (h : |(mk m (.disk i)).find X 0| ≤ 10) : 10 < |(mk m (.disk j)).find X 0| := by
  refine lt_of_not_ge fun h' => ?_
  rcases Loop.disks_apart ne with lt | lt
  · exact (K.real_strictMono lt).not_ge ((disk_common hd h').1.trans (disk_common hd h).2)
  · exact (K.real_strictMono lt).not_ge ((disk_common hd h).1.trans (disk_common hd h').2)

lemma core_small {k : Fin 2} (h : |(mk m (.disk 1)).find X k| ≤ 10) :
    |(mk m .main).find X k| < 1 / 4 := by
  have hm := Loop.real_L_pos .main
  have hi := Loop.real_L_pos (.disk 1)
  apply lt_of_mul_lt_mul_left _ hm.le
  have e := add_left_cancel
    ((find_common hd X .main k).trans (find_common hd X (.disk 1) k).symm)
  rw [← abs_of_pos hm, ← abs_mul, e, abs_mul, abs_of_pos hi, abs_of_pos hm]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left h hi.le) ?_
  rw [mul_comm _ 10]
  simpa only [map_mul, map_div₀, map_one, map_ofNat] using K.real_strictMono Loop.Layout.core

lemma satellite_far {i : Center} (hi : i ≠ 1) (h : |(mk m (.disk i)).find X 0| ≤ 10) :
    (mk m .main).find X 0 ≤ K.real Loop.padLeft ∨
    K.real Loop.padRight ≤ (mk m .main).find X 0 := by
  have e := find_common hd X .main 0
  rw [vec2_zero] at e
  rcases Loop.satellite hi with l | r
  · left
    rw [Loop.padLeft, map_div₀, map_sub, le_div_iff₀ (Loop.real_L_pos _), mul_comm,
      le_sub_iff_add_le', e]
    exact (disk_common hd h).2.trans (K.real_strictMono.monotone l)
  · right
    rw [Loop.padRight, map_div₀, map_sub, div_le_iff₀ (Loop.real_L_pos _), mul_comm,
      sub_le_iff_le_add', e]
    exact (K.real_strictMono.monotone r).trans (disk_common hd h).1

end Belt

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide
