module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Optic.Returns
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameSpheres

/-!
# Rays with offset

Geometry of propagation in the early period (ADS).
The previous file chained short steps, giving bounds for maps
between marked returns. Here we apply these to the transport
of phase points, in particular to exact rays from the offset surface.
After launching we want precision to scale of the offset near returns,
notably when varying ray angle.

* `near_energy`, `near_lip`: deterioration for all these rays
* `off_angle`: position Lipschitz gain at returns (there,
  varying direction doesn't move endpoint at all for an on-pole
  start; use the mixed derivative to gain the launch offset)
* `tube_path`: match a trajectory in the tube to its corresponding
  ray from the offset surface, at any early time
* `gauss_radial`, `z_launch`: incoming matching on the offset
  sheet. Its radial shift matches exactly through first order at
  launch by a symplectic pairing, so our vanishing coordinate z
  is only quadratic in the offset.
* `J_test`, `Z_test`: radial tests of transported observables
* `caustic`: small-scale profile for the incidence calculation
* `makeGeometry`: geometry contract
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Optic

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open scoped RealArith

open Set Filter Ultra Years WGeo
open scoped Topology ContDiff Real FastInstances FastInstances.Normed
open WGeo.Yard (time dome)
open WGeo.Ray (FlowTheory height EarlyMark Point pack Space frame coframe)

/-! ## Circular arcs -/

def arc (q : S3) (n : V 3) (s : ℝ) : S3 :=
  S3.exp (s • n) * q

section

variable (q : S3) {n n' : V 3}

lemma arc_zero : arc q n 0 = q := by rw [arc, zero_smul, S3.exp_zero, one_mul]

lemma arc_add (s t : ℝ) : arc q n (s+t) = arc (arc q n t) n s := by
  rw [arc, S3.exp_add_smul, mul_assoc]; rfl

lemma arc_edge (hn : rad n = 1) (s : ℝ) : rad ((arc q n s).1 - q.1) ≤ |s| := by
  have h := S3.chord_right (S3.exp (s • n)) 1 q
  rw [one_mul] at h
  refine (h.le.trans (S3.chord_exp_le _)).trans ?_
  rw [rad_smul, hn, mul_one]

lemma arc_val (hn : rad n = 1) (s : ℝ) :
    (arc q n s).1 = Real.sin s • frame q.1 n + Real.cos s • q.1 := by
  have h : S3.exp (s • n) = _ := (S3.polar_exp s ⟨n, rad_eq_one.mp hn⟩).symm
  rw [arc, h, S3.val_mul, S3.val_polar]
  have e : packQ (Real.sin s • n) (Real.cos s) =
      Real.sin s • packQ n 0 + Real.cos s • oneQ := by
    rw [oneQ, ← packQ_smul, ← packQ_smul, ← packQ_add,
      smul_zero, add_zero, mul_zero, zero_add, mul_one]
  rw [e, add_mulQ, smul_mulQ, smul_mulQ, one_mulQ]
  rfl

lemma arc_angle (hn : rad n = 1) (hn' : rad n' = 1) (s : ℝ) :
    rad ((arc q n s).1 - (arc q n' s).1) = |Real.sin s| * rad (n - n') := by
  have e : frame q.1 n - frame q.1 n' = frame q.1 (n-n') :=
    sub_eq_of_eq_add (by rw [← Ray.frame_add, sub_add_cancel])
  rw [arc_val q hn, arc_val q hn', add_sub_add_right_eq_sub, ← smul_sub, e,
    rad_smul, Ray.rad_frame]

lemma arc_quad (hn : rad n = 1) (s : ℝ) :
    rad ((arc q n s).1 - q.1 - s • frame q.1 n) ≤ |s| ^ 2 := by
  let f t := (arc q n t).1 - q.1 - t • frame q.1 n
  have hd (t) : HasDerivAt f (frame (arc q n t).1 n - frame q.1 n) t := by
    rw [← one_smul ℝ (frame q.1 n)]
    exact ((S3.hasDerivAt_exp_mul _ _ _).sub_const _).sub
      ((hasDerivAt_id' t).smul_const _)
  have hb t (ht : t ∈ uIcc 0 s) :
      rad (frame (arc q n t).1 n - frame q.1 n) ≤ |s| := by
    have hh := abs_sub_left_of_mem_uIcc ht
    rw [sub_zero, sub_zero] at hh
    rw [frame, frame, ← mulQ_sub, rad, dot_mulQ, dot_packQ, rad_eq_one.mp hn,
      zero_mul, add_zero, one_mul]
    exact (arc_edge q hn t).trans hh
  have h := rad_mvt _ (fun t _ => hd t) hb
  rw [show f 0 = 0 by simp [f, arc_zero], sub_zero, sub_zero] at h
  exact h.trans_eq (sq _).symm

end

section

variable [Request] [Design] [Moment] (a : Bool) {n n' : V 3}

lemma sheet_arc (t : ℝ) : sheet a n t = arc (arc (pole a) n t) n (-A) :=
  (congrArg (arc (pole a) n) (sub_eq_neg_add t A)).trans (arc_add ..)

lemma sheet_edge (hn : rad n = 1) (t : ℝ) :
    rad ((sheet a n t).1 - (arc (pole a) n t).1) ≤ A := by
  rw [sheet_arc]
  exact (arc_edge _ hn _).trans (by rw [abs_neg, abs_of_pos A_pos])

lemma start_arc : start a n = arc (pole a) n (-A) := by rw [start, sheet_arc, arc_zero]

lemma start_edge (hn : rad n = 1) : rad ((start a n).1 - (pole a).1) ≤ A := by
  rw [start_arc]
  exact (arc_edge _ hn _).trans (by rw [abs_neg, abs_of_pos A_pos])

lemma start_angle (hn : rad n = 1) (hn' : rad n' = 1) :
    rad ((start a n).1 - (start a n').1) ≤ A * rad (n-n') := by
  rw [start_arc, start_arc, arc_angle _ hn hn']
  exact mul_le_mul_of_nonneg_right (Real.abs_sin_le_abs.trans
    (by rw [abs_neg, abs_of_pos A_pos])) (rad_nonneg _)

end

lemma imQ_sub (x y : V 4) : imQ (x - y) = imQ x - imQ y := rfl

lemma negate_pole (a : Bool) : -(pole a) = pole (!a) := by
  cases a
  · rfl
  · exact Subtype.ext (neg_neg (1:S3).1)

lemma pole_apart {a b : Bool} (h : a ≠ b) :
    rad ((pole a).1 - (pole b).1) = 2 := by
  have e : b = !a := by cases a <;> cases b <;> simp_all
  rw [e, ← negate_pole]
  change rad ((pole a).1 - -(pole a).1) = _
  rw [sub_neg_eq_add, ← two_smul ℝ, rad_smul, sph, mul_one, abs_of_pos zero_lt_two]

lemma pole_mirror (a : Bool) (n : V 3) : Ray.mirror (pole a, n) = (pole (!a), -n) := by
  have e : (pole a)⁻¹ = pole a := by
    apply inv_eq_of_mul_eq_one_left
    cases a
    · exact one_mul (1:S3)
    · refine Subtype.ext ?_
      change mulQ (-oneQ) (-oneQ) = oneQ
      rw [neg_mulQ, one_mulQ, neg_neg]
  have r (v : V 4) : S3.adj (pole a) v = v := by
    rw [S3.adj, e]
    cases a
    · change mulQ (mulQ oneQ v) oneQ = v
      rw [one_mulQ, mulQ_one]
    · change mulQ (mulQ (-oneQ) v) (-oneQ) = v
      rw [neg_mulQ, one_mulQ, mulQ_neg, mulQ_one, neg_neg]
  unfold Ray.mirror
  rw [S3.mirror, e, negate_pole, Matrix.neg_mulVec, S3.rotate_mulVec, r, imQ_packQ]

/-! ## Two uses of second derivative control -/

lemma K_two : 2 ≤ K := K_eq ▸ (by decide : 2 ≤ (65536 : ℕ))

lemma K_one : 1 ≤ K := (by decide : 1 ≤ 2).trans K_two

lemma Stamp.two {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x : E} {B : ℝ} (h : Stamp K f x B) :
    ContDiffAt ℝ 2 f x ∧ jnorm 2 f x ≤ B :=
  ⟨(h.lower K_two).finite, (h.lower K_two).bound⟩

private lemma parallelogram {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {s : Set E} {B : ℝ} (hs : Convex ℝ s)
    (h : ∀ x ∈ s, Stamp K f x B) {x y d : E}
    (hx : x ∈ s) (hy : y ∈ s) (hxd : x + d ∈ s) (hyd : y + d ∈ s) :
    ‖(f (y + d) - f y) - (f (x + d) - f x)‖ ≤ B * ‖d‖ * ‖y-x‖ := by
  have hc : Convex ℝ {z | z ∈ s ∧ z + d ∈ s} :=
    hs.inter (hs.translate_preimage_left d)
  refine hc.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun z => f (z+d) - f z) (f' := fun z => fderiv ℝ f (z+d) - fderiv ℝ f z)
    (fun z hz => ?_) (fun z hz => ?_) ⟨hx, hxd⟩ ⟨hy, hyd⟩
  · exact without_expected_type
      (((h _ hz.2).diff.hasFDerivAt.comp z ((hasFDerivAt_id (𝕜 := ℝ) z).add_const d)).sub
        (h _ hz.1).diff.hasFDerivAt).hasFDerivWithinAt
  · simpa using (quadratic_bound hs (fun a ha => (h a ha).two) hz.1 hz.2).1

variable [Request] [Design] [Scene] [Pace] [UIdx]

/-- A box for jet bounds in ambient phase space, around a ray
with unit momentum. -/
def box (q : S3) (n : V 3) : Set Space :=
  Metric.closedBall q.1 (bill 4)⁻¹ ×ˢ Metric.closedBall n (1/8)

section

omit [Pace] in
lemma box_convex (q : S3) (n : V 3) : Convex ℝ (box q n) :=
  (convex_closedBall _ _).prod (convex_closedBall _ _)

variable [Bright] {a : Bool} {x q : S3} {n : V 3}

lemma box_mem (hx : rad (x.1 - q.1) ≤ 10 * rho) :
    (x.1, n) ∈ box q n :=
  ⟨Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact (norm_le_rad _).trans (by toll [hx])),
    Metric.mem_closedBall_self (by norm_num)⟩

omit [Pace] [Bright] in
lemma box_dir (hn : rad n = 1) {y : Space} (hy : y ∈ box q n) :
    1/2 ≤ rad y.2 ∧ rad y.2 ≤ 2 := by
  have h := Metric.mem_closedBall.mp hy.2
  rw [dist_eq_norm] at h
  have hr : rad (y.2 - n) ≤ 1/4 := by toll [h]
  have he := abs_le.mp (abs_rad_sub_rad_le y.2 n)
  constructor <;> rarith [hr, he.1, he.2, hn]

variable [Yard]

def Driven (s t : ℝ) (q : S3) (n : V 3) : Prop :=
  ∀ y ∈ box q n, Stamp K (liftTrip s t) y (bill 5)

variable {s t : ℝ}

omit [Pace] [Bright] in
lemma lift_trip (s t) (q : S3) (n : V 3) :
    liftTrip s t (q.1, n) = ((trip s t (q, n)).1.1, (trip s t (q, n)).2) :=
  Ray.liftFlow_pack dome .pos _ _ (q, n)

omit [Pace] [Bright] in
lemma Driven.lip (h : Driven s t q n) {x x' : S3} {v v' : V 3}
    (hx : (x.1, v) ∈ box q n) (hx' : (x'.1, v') ∈ box q n) :
    let b := 2 * bill 5 * max (rad (x.1 - x'.1)) (rad (v-v'))
    rad ((trip s t (x, v)).1.1 - (trip s t (x', v')).1.1) ≤ b ∧
    rad ((trip s t (x, v)).2 - (trip s t (x', v')).2) ≤ b := by
  have e := stamp_mvt K_one (box_convex q n) h hx' hx
  rw [lift_trip, lift_trip, Prod.norm_def] at e
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp e
  have hxv : ‖(x.1, v) - (x'.1, v')‖ ≤ max (rad (x.1-x'.1)) (rad (v-v')) :=
    pack_big (z := (x, v)) (w := (x', v')) (le_max_left ..) (le_max_right ..)
  rw [mul_assoc]
  have hb := mul_le_mul_of_nonneg_left hxv (h _ hx).nonneg
  exact ⟨(Toll.charge4 _).2.trans (mul_le_mul_of_nonneg_left (h₁.trans hb) zero_le_two),
    (Toll.charge3 _).2.trans (mul_le_mul_of_nonneg_left (h₂.trans hb) zero_le_two)⟩

omit [Pace] [Bright] in
lemma Driven.shift (h : Driven s t q n) {x x' : S3}
    (hx : (x.1, n) ∈ box q n) (hx' : (x'.1, n) ∈ box q n) :
    rad ((trip s t (x, n)).1.1 - (trip s t (x', n)).1.1) ≤ 2 * bill 5 * rad (x.1 - x'.1) ∧
    rad ((trip s t (x, n)).2 - (trip s t (x', n)).2) ≤ 2 * bill 5 * rad (x.1 - x'.1) := by
  simpa only [sub_self, rad_zero, max_eq_left (rad_nonneg _)] using h.lip hx hx'

omit [Yard] in
lemma edge_refl (q : S3) : rad (q.1 - q.1) ≤ 10 * rho := by
  rw [sub_self, rad_zero]; toll []

lemma Driven.arc_shift (h : Driven s t q n) (hn : rad n = 1) :
    rad ((trip s t (arc q n (-A), n)).1.1 - (trip s t (q, n)).1.1 -
      (-A) • (dTrip s t (q.1, n) (frame q.1 n, 0)).1) ≤ bill 6 * A ^ 2 := by
  let x := arc q n (-A)
  have he : rad (x.1-q.1) ≤ A :=
    (arc_edge q hn _).trans (by rw [abs_neg, abs_of_pos A_pos])
  have hx : (x.1, n) ∈ box q n := box_mem (by toll [he])
  have hq : (q.1, n) ∈ box q n := box_mem (edge_refl _)
  let v : Space := (frame q.1 n, 0)
  let d := (x.1, n) - (q.1, n)
  have hd : ‖d‖ ≤ A :=
    pack_big (z := (x, n)) (w := (q, n)) he (by simp [A_pos.le])
  have hv : ‖d - (-A) • v‖ ≤ A ^ 2 := by
    rw [Prod.norm_def]
    refine max_le ((norm_le_rad _).trans ((arc_quad q hn _).trans ?_)) ?_
    · rw [abs_neg, abs_of_pos A_pos]
    · change ‖(n-n) - (-A) • (0:V 3)‖ ≤ _
      rw [sub_self, smul_zero, sub_zero, norm_zero]
      exact sq_nonneg _
  let L := dTrip s t (q.1, n)
  have hL : ‖L‖ ≤ bill 5 := (h _ hq).dn K_one
  have h₁ : ‖liftTrip s t (x.1, n) - liftTrip s t (q.1, n) - (-A) • L v‖ ≤
      2 * bill 5 * A ^ 2 := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (L d) _).trans ?_
    rw [← map_smul, ← map_sub]
    toll [hd, hv, hL, L.le_opNorm (d - (-A) • v),
      (quadratic_bound (box_convex q n) (fun y hy => (h y hy).two) hq hx).2]
  rw [lift_trip, lift_trip] at h₁
  exact (Toll.charge4 _).2.trans
    ((mul_le_mul_of_nonneg_left ((norm_fst_le _).trans h₁) zero_le_two).trans (by toll []))

end

/-! ## Forward from the tube -/

variable [Bright]

/-- A start point in the launch tube. -/
def Near (a : Bool) (x : S3) : Prop := rad (x.1 - (pole a).1) ≤ 10 * rho

lemma pole_near (a : Bool) : Near a (pole a) := edge_refl _

lemma start_near (a : Bool) {n : V 3} (hn : rad n = 1) : Near a (start a n) :=
  (start_edge a hn).trans (by toll [])

lemma Near.unique {a b : Bool} {x : S3} (ha : Near a x) (hb : Near b x) : a = b := by
  by_contra h
  have hd := rad_tri (pole a).1 x.1 (pole b).1
  rw [pole_apart h, rad_sub_comm (pole a).1] at hd
  unfold Near at ha hb
  exact (lt_irrefl (2:ℝ)) (by toll [ha, hb, hd])

lemma Lit.step {t : ℝ} (ht : Lit t) : ∃ j, EarlyMark j ∧ |t - time j| ≤ 2 := by
  obtain ⟨j, hj, hd⟩ := ht.nearest
  exact ⟨j, hj, by rarith [hd, Real.pi_le_four]⟩

variable [Yard] [Sunny] [FlowTheory]

section

variable {a : Bool} {x x' : S3} {n : V 3} {j : ℤ} {t : ℝ}

lemma passage (hj : EarlyMark j) (a : Bool) (hn : rad n = 1) :
    Driven 0 (time j) (pole a) n := by
  rw [← time_zero]
  intro y hy
  have hp := box_dir hn hy
  exact long_return early_zero hj y (vertex_pole a)
    (by rw [← dist_eq_norm]; exact hy.1) ⟨by toll [hp], by toll [hp]⟩

omit [FlowTheory] in
lemma pole_pass (hj : EarlyMark j) (a : Bool) (hn : rad n = 1) :
    trip 0 (time j) (pole a, n) = (turn 0 j (pole a), bend 0 j n) := by
  simpa only [time_zero] using reaches early_zero hj (vertex_pole a) (nonzero_of_unit hn)

lemma near_pass (hj : EarlyMark j) (hx : Near a x) (hn : rad n = 1) :
    rad ((trip 0 (time j) (x, n)).1.1 - (turn 0 j (pole a)).1) ≤
      2 * bill 5 * rad (x.1 - (pole a).1) ∧
    rad ((trip 0 (time j) (x, n)).2 - bend 0 j n) ≤
      2 * bill 5 * rad (x.1 - (pole a).1) := by
  have h := (passage hj a hn).shift (box_mem hx) (box_mem (pole_near a))
  rwa [pole_pass hj a hn] at h

lemma near_pass_energy (hj : EarlyMark j) (hx : Near a x) (hn : rad n = 1) :
    let e := rad (trip 0 (time j) (x, n)).2
    ((height ^ 2)⁻¹ ≤ e ∧ e ≤ height ^ 2) ∧
      e ≤ 3/2 * Real.exp (-(sigma * time j)) := by
  have hlo := bend_lower early_zero hj (nonzero_of_unit hn)
  have hhi := bend_upper early_zero hj (nonzero_of_unit hn)
  have hr := bend_red early_zero hj hj.1 (nonzero_of_unit hn)
  rw [time_zero, sub_zero, hn, one_mul] at hr
  have h₁ : |rad (trip 0 (time j) (x, n)).2 - rad (bend 0 j n)| ≤ rad (bend 0 j n)/2 :=
    (abs_rad_sub_rad_le ..).trans ((near_pass hj hx hn).2.trans (by
      unfold Near at hx; toll [hx, hlo, hn]))
  obtain ⟨h₂, h₃⟩ := abs_le.mp h₁
  exact ⟨⟨(show (height ^ 2)⁻¹ ≤ rad (bend 0 j n)/2 by toll [hlo, hn]).trans
      (by rarith [h₂]),
    (show _ ≤ 3/2 * rad (bend 0 j n) by rarith [h₃]).trans (by toll [hhi, hn])⟩,
    by rarith [h₃, hr]⟩

lemma near_energy (ht : Lit t) (hx : Near a x) (hn : rad n = 1) :
    let e := rad (trip 0 t (x, n)).2
    ((height ^ 3)⁻¹ ≤ e ∧ e ≤ height ^ 3) ∧
      e ≤ 4 * Real.exp (-(sigma * t)) := by
  obtain ⟨j, hj, hd⟩ := ht.step
  have hv : (x, n).2 ≠ 0 := nonzero_of_unit hn
  have h := short_ratio (hd.trans (by norm_num)) (trip_ne 0 (time j) hv)
  rw [trip_comp _ _ _ hv] at h
  obtain ⟨he, hr⟩ := near_pass_energy hj hx hn
  exact ⟨⟨by toll [h, he], by toll [h, he]⟩, by
    toll [h, hr, solar_shift (by rarith [(abs_le.mp hd).2] : t ≤ time j + 2),
      Real.exp_pos (-(sigma*t)), Real.exp_pos (-(sigma * time j))]⟩

lemma near_energy_simple (ht : Lit t) (hx : Near a x) (hn : rad n = 1) :
    rho ≤ rad (trip 0 t (x, n)).2 ∧ rad (trip 0 t (x, n)).2 ≤ 4 * Real.exp (-(sigma*t)) := by
  have h := near_energy ht hx hn
  exact ⟨le_trans (by toll []) h.1.1, h.2⟩

private lemma compare_tail {n' : V 3} (hj : EarlyMark j) (hd : |t - time j| ≤ 2)
    (hx' : Near a x') (hn : rad n = 1) (hn' : rad n' = 1)
    {X P : ℝ}
    (hq : rad ((trip 0 (time j) (x, n)).1.1 - (trip 0 (time j) (x', n')).1.1) ≤ X)
    (hp : rad ((trip 0 (time j) (x, n)).2 - (trip 0 (time j) (x', n')).2) ≤ P) :
    rad ((trip 0 t (x, n)).1.1 - (trip 0 t (x', n')).1.1) ≤
      height ^ 6 * max X (|Real.sin t| * P) ∧
    rad ((trip 0 t (x, n)).2 - (trip 0 t (x', n')).2) ≤
      height ^ 6 * max X P := by
  rw [← trip_comp _ (time j) _ (p := (x, n)) (nonzero_of_unit hn),
    ← trip_comp _ (time j) _ (p := (x', n')) (nonzero_of_unit hn')]
  have hv := trip_ne 0 (time j) (p := (x, n)) (nonzero_of_unit hn)
  have hw := trip_ne 0 (time j) (p := (x', n')) (nonzero_of_unit hn')
  have he := (near_pass_energy hj hx' hn').1
  have hg := hd.trans (show (2:ℝ) ≤ 4 by norm_num)
  refine ⟨(short_pos hg hv hw).trans ?_, (short_mom hg hv hw).trans ?_⟩
  · toll [he, hq, hp, gap_floor hd,
      dir_pair (trip 0 (time j) (x, n)).2 (trip 0 (time j) (x', n')).2]
  · toll [he, hq, hp]

lemma near_lip (ht : Lit t) (hx : Near a x) (hx' : Near a x') (hn : rad n = 1) :
    rad ((trip 0 t (x, n)).1.1 - (trip 0 t (x', n)).1.1) ≤ bill 6 * rad (x.1 - x'.1) ∧
    rad ((trip 0 t (x, n)).2 - (trip 0 t (x', n)).2) ≤ bill 6 * rad (x.1 - x'.1) := by
  obtain ⟨j, hj, hd⟩ := ht.step
  have h := (passage hj a hn).shift (box_mem hx) (box_mem hx')
  obtain ⟨hx, hp⟩ := compare_tail hj hd hx' hn hn h.1 h.2
  exact ⟨hx.trans (by toll [Real.abs_sin_le_one t]), hp.trans (by toll [])⟩

lemma off_close (ht : Lit t) (a : Bool) (hn : rad n = 1) :
    rad ((off a n t).1.1 - (mark a n t).1.1) ≤ bill 7 * A ∧
    rad ((off a n t).2 - (mark a n t).2) ≤ bill 7 * A := by
  have h := near_lip ht (start_near a hn) (pole_near a) hn
  have e : bill 6 * rad ((start a n).1 - (pole a).1) ≤ bill 7 * A := by toll [start_edge a hn]
  exact ⟨h.1.trans e, h.2.trans e⟩

end

/-! ### Gain in position estimates when varying direction -/

section

variable {a : Bool} {x : S3} {n n' : V 3} {j : ℤ} {t : ℝ}

private lemma pass_angle (hj : EarlyMark j) (hx : Near a x) (hn : rad n = 1) (hn' : rad n' = 1) :
    rad ((trip 0 (time j) (x, n)).1.1 - (trip 0 (time j) (x, n')).1.1) ≤
      bill 6 * rad (x.1 - (pole a).1) * rad (n-n') ∧
    rad ((trip 0 (time j) (x, n)).2 - (trip 0 (time j) (x, n')).2) ≤ bill 6 * rad (n-n') := by
  by_cases hd : 1/8 ≤ rad (n-n')
  · constructor
    · refine (rad_tri _ (turn 0 j (pole a)).1 _).trans ?_
      rw [rad_sub_comm (turn ..).val]
      toll [hd, near_pass hj hx hn, near_pass hj hx hn']
    · refine (rad_sub_le ..).trans ?_
      toll [hd, (near_pass_energy hj hx hn).1, (near_pass_energy hj hx hn').1]
  have h := passage hj a hn'
  have pn' := box_mem (n := n') (pole_near a)
  have xn' := box_mem (n := n') hx
  have pn : ((pole a).1, n) ∈ box (pole a) n' :=
    ⟨pn'.1, Metric.mem_closedBall.mpr (by
      rw [dist_eq_norm]; exact (norm_le_rad _).trans (le_of_not_ge hd))⟩
  have xn : (x.1, n) ∈ box (pole a) n' := ⟨xn'.1, pn.2⟩
  refine ⟨?_, (h.lip xn xn').2.trans (by rw [sub_self, rad_zero]; toll [])⟩
  let d : Space := (x.1 - (pole a).1, 0)
  have e v : ((pole a).1, v) + d = (x.1, v) :=
    Prod.ext (add_sub_cancel ..) (add_zero _)
  have hh := parallelogram (box_convex (pole a) n') (fun y hy => (h y hy).fst)
    pn' pn ((e n').symm ▸ xn') ((e n).symm ▸ xn)
  rw [e, e, lift_trip, lift_trip, lift_trip, lift_trip, pole_pass hj a hn, pole_pass hj a hn',
    sub_sub_sub_cancel_right] at hh
  refine (Toll.charge4 _).2.trans ((mul_le_mul_of_nonneg_left hh zero_le_two).trans ?_)
  have hd : ‖d‖ ≤ rad (x.1 - (pole a).1) := by
    rw [Prod.norm_def]
    exact max_le (norm_le_rad _) ((norm_zero).le.trans (rad_nonneg _))
  have hn : ‖((pole a).1, n) - ((pole a).1, n')‖ ≤ rad (n-n') :=
    pack_big (z := (pole a, n)) (w := (pole a, n')) (by simpa using rad_nonneg (n-n')) le_rfl
  toll [hd, hn]

lemma off_angle (ht : Lit t) (a : Bool) (hn : rad n = 1) (hn' : rad n' = 1) :
    rad ((off a n t).1.1 - (off a n' t).1.1) ≤ nu * (A + |Real.sin t|) * rad (n-n') ∧
    rad ((off a n t).2 - (off a n' t).2) ≤ nu * rad (n-n') := by
  obtain ⟨j, hj, hd⟩ := ht.step
  have hx := start_near a hn
  have hp := pass_angle hj hx hn hn'
  have h₁ := compare_tail hj hd hx hn hn' hp.1 hp.2
  have h₂ := near_lip ht hx (start_near a hn') hn'
  refine ⟨(rad_tri _ (trip 0 t (start a n, n')).1.1 _).trans ?_,
    (rad_tri _ (trip 0 t (start a n, n')).2 _).trans ?_⟩
  · exact (add_le_add h₁.1 h₂.1).trans (by toll [start_angle a hn hn', start_edge a hn])
  · exact (add_le_add h₁.2 h₂.2).trans (by toll [start_angle a hn hn', start_edge a hn])

lemma off_latitude (ht : Lit t) (a : Bool) (hn : rad n = 1) :
    rad (S3.xyz (off a n t).1) ≤ nu * A + 4 * |Real.sin t| := by
  obtain ⟨j, hj, hd⟩ := ht.step
  have h := trip_chord 0 t (time j) (z := (pole a, n)) (nonzero_of_unit hn)
  rw [pole_pass hj a hn] at h
  have e := rad_im_le ((off a n t).1.1 - (turn 0 j (pole a)).1)
  rw [imQ_sub, ((vertex_pole a).turn ..).im, sub_zero] at e
  exact e.trans ((rad_tri _ (mark a n t).1.1 _).trans (add_le_add
    ((off_close ht a hn).1.trans (by toll [])) (h.trans (by toll [gap_floor hd]))))

end

/-! ### Estimates from any snapshot in tube -/

section

omit [Bright]

lemma seed_ne (t : ℝ) (x : S3) {p : V 3} (hp : p ≠ 0) :
    (seed t x p).2 ≠ 0 := trip_ne t 0 (p := (x, p)) hp

lemma aim_unit (t : ℝ) (x : S3) {p : V 3} (hp : p ≠ 0) :
    rad (aim t x p) = 1 := rad_dir (seed_ne t x hp)

lemma energy_pos (t : ℝ) (x : S3) {p : V 3} (hp : p ≠ 0) :
    0 < energy t x p := rad_pos_iff.mpr (seed_ne t x hp)

lemma seed_trip (t s : ℝ) (x : S3) {p : V 3} (hp : p ≠ 0) :
    let u := trip 0 s ((seed t x p).1, aim t x p)
    (trip t s (x, p)).1 = u.1 ∧ (trip t s (x, p)).2 = energy t x p • u.2 := by
  have e := (trip_comp t 0 s (p := (x, p)) hp).symm.trans (trip_dir 0 s (seed_ne t x hp))
  exact Prod.mk.inj e

lemma seed_self (t : ℝ) (x : S3) {p : V 3} (hp : p ≠ 0) :
    let u := trip 0 t ((seed t x p).1, aim t x p)
    x = u.1 ∧ p = energy t x p • u.2 := by
  have e := (trip_cancel t 0 (p := (x, p)) hp).symm.trans (trip_dir 0 t (seed_ne t x hp))
  exact Prod.mk.inj e

omit [Pace] [Sunny] [FlowTheory] in
lemma inTube.near {a t x p} (h : inTube a t x p) : Near a (seed t x p).1 := h.2

end

section

variable {a : Bool} {t s : ℝ} {x : S3} {p : V 3}

omit [Sunny] [FlowTheory] in
lemma inTube.unique {b : Bool} (ha : inTube a t x p) (hb : inTube b t x p) :
    a = b := Near.unique ha.near hb.near

lemma tube_path (hs : Lit s) (h : inTube a t x p) :
    rad ((trip t s (x, p)).1.1 - (off a (aim t x p) s).1.1) ≤ nu * rad (z a t x p) ∧
    rad ((trip t s (x, p)).2 - energy t x p • (off a (aim t x p) s).2) ≤
      energy t x p * nu * rad (z a t x p) := by
  have hn := aim_unit t x h.1
  have hx := near_lip hs h.near (start_near a hn) hn
  have e := seed_trip t s x h.1
  have he := energy_pos t x h.1
  rw [e.1, e.2, ← smul_sub, rad_smul, abs_of_pos he, mul_assoc]
  unfold z
  exact ⟨hx.1.trans (by toll []), mul_le_mul_of_nonneg_left (hx.2.trans (by toll [])) he.le⟩

lemma tube_now (ht : Lit t) (h : inTube a t x p) :
    rad (x.1 - (off a (aim t x p) t).1.1) ≤ nu * rad (z a t x p) ∧
    rad (p - energy t x p • (off a (aim t x p) t).2) ≤ energy t x p * nu * rad (z a t x p) := by
  have hx := tube_path ht h
  unfold trip at hx
  rwa [Sunny.good.flow_self _ _ h.1] at hx

lemma tube_energy (ht : Lit t) (h : inTube a t x p) :
    rho * energy t x p ≤ rad p ∧ rad p ≤ 4 * Real.exp (-(sigma * t)) * energy t x p := by
  have he := energy_pos t x h.1
  have e := congrArg rad (seed_self t x h.1).2
  rw [rad_smul, abs_of_pos he, mul_comm] at e
  have hx := near_energy_simple ht h.near (aim_unit t x h.1)
  rw [e]
  exact ⟨mul_le_mul_of_nonneg_right hx.1 he.le, mul_le_mul_of_nonneg_right hx.2 he.le⟩

end

/-! ## Incoming comparison -/

section

variable {q : S3} {n : V 3} {t : ℝ}

omit [FlowTheory] in
lemma gauss {j : ℤ} (hj : EarlyMark j) (hq : Vertex q)
    (hn : rad n = 1) (ht : |t-time j| ≤ 1/5) :
    trip (time j) t (q, n) = (arc q n (t-time j), n) := by
  have h := Sunny.returns.gauss (early_span hj) q hq _ ht ⟨n, rad_eq_one.mp hn⟩
  rwa [add_sub_cancel, S3.polar_exp] at h

omit [FlowTheory] in
lemma gauss_launch (a : Bool) (hn : rad n = 1) (ht : |t| ≤ 1/5) :
    trip 0 t (pole a, n) = (arc (pole a) n t, n) := by
  simpa only [time_zero, sub_zero] using
    gauss early_zero (vertex_pole a) hn (by simpa only [time_zero, sub_zero] using ht)

omit [Bright] in
lemma trip_mirror [Ray.GaugeTheory] (s t : ℝ) {w : Point} (hw : w.2 ≠ 0) :
    trip s t (Ray.mirror w) = Ray.mirror (trip s t w) :=
  Sunny.good.flow_mirror Sunny.good Sunny.setup.circ.mirror _ _ _ hw

lemma off_mirror [Ray.GaugeTheory] (a : Bool) (hn : rad n = 1) (t : ℝ) :
    off (!a) (-n) t = Ray.mirror (off a n t) := by
  have ht : |-A| ≤ 1/5 := by rw [abs_neg, abs_of_pos A_pos]; toll []
  have hp : (pole a, n).2 ≠ 0 := nonzero_of_unit hn
  have hn' : rad (-n) = 1 := by rw [rad_neg, hn]
  have h := trip_mirror 0 (-A) hp
  rw [pole_mirror, gauss_launch _ hn' ht, gauss_launch _ hn ht, ← start_arc, ← start_arc] at h
  exact (congrArg (trip 0 t) h).trans (trip_mirror _ _ hp)

lemma gauss_dir {j : ℤ} (hj : EarlyMark j) (hq : Vertex q) (ht : |t-time j| ≤ 1/5)
    {p : V 3} (hp : p ≠ 0) :
    trip (time j) t (q, p) = (arc q (dir p) (t-time j), p) := by
  have h := trip_dir (time j) t (z := (q, p)) hp
  rwa [gauss hj hq (rad_dir hp) ht, rad_smul_dir] at h

variable (a : Bool)

lemma gauss_back (hn : rad n = 1) (ht : |t| ≤ 1/5) :
    trip t 0 (arc (pole a) n t, n) = (pole a, n) := by
  rw [← gauss_launch a hn ht, trip_cancel _ _ (nonzero_of_unit hn)]

omit [Bright] in
lemma lift_cancel (s t : ℝ) (x : S3) {p : V 3} (hp : p ≠ 0) :
    liftTrip t s (liftTrip s t (x.1, p)) = (x.1, p) := by
  rw [lift_trip, lift_trip, trip_cancel _ _ hp]

/-- Momentum variations at launch, carried to the end of a Gauss leg. -/
lemma gauss_variation (hn : rad n = 1) (ht : |t| ≤ 1/5) (d : V 3) :
    ∃ v : Space, v.2 = d ∧ dTrip t 0 ((arc (pole a) n t).1, n) v = (0, d) := by
  have hp := nonzero_of_unit hn
  have e : liftTrip 0 t ((pole a).1, n) = ((arc (pole a) n t).1, n) := by
    rw [lift_trip, gauss_launch a hn ht]
  rw [← e]
  have hv : liftTrip 0 t ((pole a).1, n) ∈ Ray.valid := e.symm ▸ ⟨sph_ne _, hp⟩
  have h₁ := (HasTan.const _ _ (pole a).1).prod (HasTan.id n d)
  have h₂ := h₁.comp (dTrip_tan 0 t ⟨sph_ne _, hp⟩ _)
  refine ⟨_, Ray.tan_eq h₂.snd (HasTan.id n d) ?_,
    Ray.tan_eq (h₂.comp (dTrip_tan _ _ hv _)) h₁ ?_⟩
  · refine (eventually_ne_nhds hp).mono fun p hp => ?_
    change (liftTrip 0 t ((pole a).1, p)).2 = p
    have g := gauss_dir early_zero (vertex_pole a)
      (show |t-time 0| ≤ 1/5 by rwa [time_zero, sub_zero]) hp
    rw [time_zero] at g
    rw [lift_trip, g]
  · exact (eventually_ne_nhds hp).mono fun _ hp => lift_cancel _ _ _ hp

/-- Compare radial displacements to first order. -/
lemma gauss_radial (hn : rad n = 1) (ht : |t| ≤ 1/5) :
    let u := arc (pole a) n t
    (dTrip t 0 (u.1, n) (frame u.1 n, 0)).1 = frame (pole a).1 n := by
  intro u
  let w : Space := (frame u.1 n, 0)
  have hu : (u.1, n) ∈ Ray.valid := ⟨sph_ne _, nonzero_of_unit hn⟩
  have e : liftTrip t 0 (u.1, n) = ((pole a).1, n) := by
    rw [lift_trip, gauss_back a hn ht]
  suffices he : coframe (pole a).1 (dTrip t 0 (u.1, n) w).1 = n by
    have h := dTrip_frame t 0 hu w
    rw [e, he] at h
    exact h.symm
  refine Ray.eq_of_dot fun d => ?_
  obtain ⟨v, hv, hd⟩ := gauss_variation a hn ht d
  have h : Ray.dtaut (liftTrip t 0 (u.1, n))
      (dTrip t 0 (u.1, n) v) (dTrip t 0 (u.1, n) w) = Ray.dtaut (u.1, n) v w :=
    Sunny.good.dtaut_liftFlow _ _ _ hu v w
  rw [hd, e, Ray.dtaut_vertical] at h
  rw [dotProduct_comm _ d, h]
  simp only [Ray.dtaut, w, Ray.coframe_frame (sph_ne u), hv, zero_dotProduct, sub_zero]
  rw [dotProduct_comm n (cross3 _ _), cross3_dot, cross3_self, dotProduct_zero, mul_zero,
    add_zero, dotProduct_comm]

lemma gauss_box (hn : rad n = 1) (ht : |t| ≤ 1/5) :
    Driven t 0 (arc (pole a) n t) n := by
  intro y hy
  let u := arc (pole a) n t
  have hd : rad (y.1-u.1) ≤ 1/100 := by
    refine (Toll.charge4 _).2.trans ?_
    rw [← dist_eq_norm]
    exact (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hy.1) zero_le_two).trans
      (by toll [])
  have hu : rad (u.1-(pole a).1) ≤ 1/5 := (arc_edge _ hn _).trans ht
  have hx := abs_le.mp ((abs_rad_sub_rad_le y.1 u.1).trans hd)
  rw [sph] at hx
  have hv : y.1 ≠ 0 := rad_pos_iff.mp (by rarith [hx.1])
  have hp := box_dir hn hy
  refine ((short_smooth (by rw [zero_sub, abs_neg]; rarith [ht]) y
    ⟨by rarith [hx.1], by rarith [hx.2]⟩ ⟨by toll [hp], by toll [hp]⟩ ?_ ?_).lower
      (Nat.le_add_right ..)).mono (by toll [])
  · apply abs_pos.mp
    rarith [(vertex_pole a).away y.1, rad_tri y.1 u.1 (pole a).1, hd, hu]
  · let x := Ray.unit y.1
    let z := (trip t 0 (x, y.2)).1
    have h₁ : rad (x.1-u.1) ≤ 2/100 := by
      have h := dir_pair y.1 u.1
      rw [sph, dir_eq (sph u), ← Ray.unit_val hv, one_mul] at h
      exact h.trans (by rarith [hd])
    have h₂ : rad (z.1-x.1) ≤ 1/4 := by
      have hq : (x, y.2).2 ≠ 0 := rad_pos_iff.mp (by toll [hp])
      have h := trip_chord t 0 t hq
      have e : trip t t (x, y.2) = _ := Sunny.good.flow_self _ _ hq
      rw [e, zero_sub, abs_neg] at h
      exact h.trans (by rarith [ht])
    change 1/4 ≤ |reQ z.1|
    rarith [(vertex_pole a).away z.1, rad_tri z.1 x.1 u.1, rad_tri z.1 u.1 (pole a).1, h₁, h₂, hu]

lemma gauss_sheet (hn : rad n = 1) (ht : |t| ≤ 1/5) :
    rad ((seed t (sheet a n t) n).1.1 - (start a n).1) ≤ bill 7 * A ^ 2 := by
  have h := (gauss_box a hn ht).arc_shift hn
  rw [gauss_radial a hn ht, gauss_back a hn ht, ← sheet_arc] at h
  have g := arc_quad (pole a) hn (-A)
  rw [← start_arc, abs_neg, abs_of_pos A_pos] at g
  let w := (-A) • frame (pole a).1 n
  have e (x y z : V 4) : x - y = x - z - w - (y - z - w) := by abel
  rw [e _ _ (pole a).1]
  exact (rad_sub_le ..).trans ((add_le_add h g).trans (by toll []))

lemma z_launch (hn : rad n = 1) (ht₀ : |t| ≤ 0.15) (x : S3) :
    let δ := rad (x.1 - (sheet a n t).1)
    rad (z a t x n) ≤ nu * (A ^ 2 + δ) ∧
    radius a t x n ≤ nu * (A + δ) ∧
    rad ((seed t x n).2 - n) ≤ nu * (A + δ) ∧
    rad (aim t x n - n) ≤ nu * (A + δ) := by
  have ht : |t| ≤ 1/5 := ht₀.trans (by norm_num)
  have hg : |0-t| ≤ 4 := by rw [zero_sub, abs_neg]; rarith [ht]
  have hv := nonzero_of_unit hn
  intro δ
  have hδ : 0 ≤ δ := rad_nonneg _
  have hp : rad ((seed t x n).2 - n) ≤ bill 1 * (A + δ) := by
    have h := short_mom hg (z := (x, n)) (w := (arc (pole a) n t, n)) hv hv
    rw [gauss_back a hn ht, sub_self, rad_zero, hn] at h
    exact h.trans (by
      unfold δ; toll [rad_tri x.1 (sheet a n t).1 (arc (pole a) n t).1,
        sheet_edge a hn t, hδ])
  have ha : rad (aim t x n - n) ≤ bill 2 * (A + δ) := by
    have h := dir_pair (seed t x n).2 n
    rw [hn, dir_eq hn, one_mul] at h
    exact h.trans (by toll [hp, hδ])
  have hq : rad ((seed t x n).1.1 - (start a n).1) ≤ bill 8 * (A ^ 2 + δ) :=
    (rad_tri ..).trans ((add_le_add (short_horizontal hg x (sheet a n t) hv)
      (gauss_sheet a hn ht)).trans (by unfold δ; toll []))
  refine ⟨(rad_tri _ (start a n).1 _).trans ?_, (rad_tri _ (start a n).1 _).trans ?_,
    by toll [hδ, hp], by toll [hδ, ha]⟩
  · rw [rad_sub_comm (start a n).1]
    toll [hq, hδ, ha, start_angle a (aim_unit t x hv) hn]
  · toll [hq, hδ, start_edge a hn]

lemma off_launch (hn : rad n = 1) (ht₀ : |t| ≤ 0.15) :
    rad ((off a n t).1.1 - (sheet a n t).1) ≤ nu * A ∧
    rad ((off a n t).2 - n) ≤ nu * A := by
  have ht : |t| ≤ 1/5 := ht₀.trans (by norm_num)
  have h := off_close (day_short (ht.trans (by norm_num))).light a hn
  have e : mark a n t = _ := gauss_launch a hn ht
  rw [e] at h
  refine ⟨(rad_tri _ (arc (pole a) n t).1 _).trans ?_, h.2.trans (by toll [])⟩
  rw [rad_sub_comm (arc ..).val]
  exact (add_le_add h.1 (sheet_edge a hn t)).trans (by toll [])

end

/-! ### Tests on the incoming sheet -/

section

omit [Bright]

variable (a : Bool) (t : ℝ) (x : S3) {p : V 3} (hp : p ≠ 0) {k : ℝ} (hk : 0 < k)
include hp hk

lemma seed_smul :
    seed t x (k • p) = ((seed t x p).1, k • (seed t x p).2) := trip_smul _ _ _ hp hk

lemma energy_smul :
    energy t x (k • p) = k * energy t x p := by
  rw [energy, seed_smul t x hp hk, rad_smul, abs_of_pos hk]; rfl

lemma aim_smul :
    aim t x (k • p) = aim t x p := by
  rw [aim, seed_smul t x hp hk, dir_smul hk]; rfl

lemma z_smul :
    z a t x (k • p) = z a t x p := by
  rw [z, seed_smul t x hp hk, aim_smul t x hp hk]; rfl

lemma radius_smul :
    radius a t x (k • p) = radius a t x p := by
  rw [radius, seed_smul t x hp hk]; rfl

lemma iris_smul :
    iris a t x (k • p) = iris a t x p := by
  rw [iris, iris, ite_eq_right hp, ite_eq_right (smul_ne_zero hk.ne' hp), radius_smul a t x hp hk]

end

section

omit [Pace] [Bright] [Sunny] [FlowTheory] in
lemma iris_abs (a : Bool) (t : ℝ) (x : S3) (p : V 3) :
    |iris a t x p| ≤ 1 :=
  (abs_of_nonneg (iris_nonneg ..)).le.trans (iris_le_one ..)

lemma z_closest {t : ℝ} {x : S3} {p : V 3} {b : Bool} (h : iris b t x p ≠ 0) (a : Bool) :
    rad (z b t x p) ≤ rad (z a t x p) := by
  have ⟨hp, hb⟩ := iris_support h
  have hn := aim_unit t x hp
  have e : rad (z b t x p) ≤ 2 * rho + A :=
    (rad_tri _ (pole b).1 _).trans (add_le_add hb.le (by rw [rad_sub_comm]; exact start_edge b hn))
  rcases le_total (rad (z b t x p)) (rad (z a t x p)) with hz|hz
  · exact hz
  have ha : radius a t x p ≤ (2 * rho + A) + A :=
    (rad_tri ..).trans (add_le_add (hz.trans e) (start_edge a hn))
  rw [(iris_tube h).unique (b := a) ⟨hp, ha.trans (by rarith [show A ≤ rho by toll [], rho_pos])⟩]

variable {hard : Bool} {k : ℝ} {n : V 3} {t : ℝ}

section

omit [Bright]

lemma seed_short (ht : |t| ≤ 0.15) (x : S3) {p : V 3} (hp : p ≠ 0) :
    9/10 * rad p ≤ energy t x p ∧ energy t x p ≤ 11/10 * rad p :=
  short_ratio (z := (x, p)) (by rw [zero_sub, abs_neg]; exact ht.trans (by norm_num)) hp

lemma base_probe (hk : Probe hard k) (hn : rad n = 1) (ht : |t| ≤ 0.15)
    (x : S3) (a : Bool) :
    base hard a t x (k • n) = iris a t x n := by
  have hv := nonzero_of_unit hn
  have h := seed_short ht x (smul_ne_zero hk.pos.ne' hv)
  rw [rad_smul, abs_of_pos hk.pos, hn, mul_one] at h
  rw [base, iris_smul a t x hv hk.pos, band_one, mul_one]
  · rarith [h.1, hk.1, hk.pos]
  · rarith [h.2, hk.2, hk.pos]

lemma J_at_probe (f : Bool → V 3 → ℝ)
    (hk : Probe hard k) (hn : rad n = 1) (ht : |t| ≤ 0.15) (x : S3) :
    J hard f t x (k • n) = ∑ b, iris b t x n * f b (aim t x n) := by
  simp only [J, base_probe hk hn ht, aim_smul t x (nonzero_of_unit hn) hk.pos]

lemma Z_at_probe (a : Bool) (i : Fin 4)
    (hk : Probe hard k) (hn : rad n = 1) (ht : |t| ≤ 0.15) (x : S3) :
    Z hard a i t x (k • n) / k = iris a t x n * z a t x n i * energy t x n := by
  have hv := nonzero_of_unit hn
  rw [Z, base_probe hk hn ht, z_smul a t x hv hk.pos, energy_smul t x hv hk.pos,
    mul_comm k, ← mul_assoc, mul_div_cancel_right₀ _ hk.pos.ne']

end

lemma J_test (a : Bool) (hn : rad n = 1) (hk : Probe hard k) (ht : |t| ≤ 0.15)
    {f : Bool → V 3 → ℝ} {B : ℝ} (h : ∀ a v, |f a v| ≤ B)
    (hf : ∀ a v w, |f a v - f a w| ≤ B * ‖v - w‖) (x : S3) :
    |J hard f t x (k • n) - f a n| ≤ nu ^ 3 * B * (A + rad (x.1 - (sheet a n t).1)) := by
  rw [J_at_probe f hk hn ht]
  have hb := (abs_nonneg _).trans (h a n)
  have he := z_launch a hn ht x
  rcases le_total (radius a t x n) rho with hr|hr
  · have e := iris_one (nonzero_of_unit hn) hr
    rw [Finset.sum_eq_single a, e, one_mul]
    · exact (hf ..).trans (by toll [hb, he.2.2.2])
    · intro b _ hne
      have hz : iris b t x n = 0 := by
        by_contra hn
        exact hne ((iris_tube hn).unique (iris_tube (e ▸ one_ne_zero)))
      rw [hz, zero_mul]
    · exact fun h => (h (Finset.mem_univ _)).elim
  · have hm : |∑ b, iris b t x n * f b (aim t x n)| ≤ ∑ _b : Bool, B :=
      (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun b _ => by
        rw [abs_mul]; toll [iris_abs b t x n, h b (aim t x n)])
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_bool, two_smul] at hm
    exact (abs_sub ..).trans (by toll [hr, he.2.1, hm, h a n])

lemma Z_test (a b : Bool) (i : Fin 4) (hn : rad n = 1)
    (hk : Probe hard k) (ht : |t| ≤ 0.15) (x : S3) :
    |Z hard b i t x (k • n)| ≤ nu ^ 2 * k * (A ^ 2 + rad (x.1 - (sheet a n t).1)) := by
  rw [(div_eq_iff hk.pos.ne').mp (Z_at_probe b i hk hn ht x)]
  by_cases h : iris b t x n = 0
  · rw [h, zero_mul, zero_mul, zero_mul, abs_zero]
    toll [hk.pos]
  have hv := nonzero_of_unit hn
  have hi : |z b t x n i| ≤ rad (z a t x n) :=
    (norm_le_pi_norm _ _).trans ((norm_le_rad _).trans (z_closest h a))
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos hk.pos, abs_of_pos (energy_pos t x hv)]
  toll [hi, (z_launch a hn ht x).1, hk.pos, iris_abs b t x n, energy_pos t x hv,
    (seed_short ht x hv).2, hn]

end

/-! ## Profiles at returns

Here we prepare the incidence argument. Away from return times one
has crude separation at the sine scale (`mark_separation`), up to
the offset error for rays from the offset surface.

Very near a return, the position needs to be understood to first
order in both the offset and the time from the return. In tangent
coordinates this model position, relative to the return pole, is

`A ∇(r |p| − |bend j 0 p|)`,

where

* p is the marked arrival momentum (or any positive multiple),
* `r` is the time relative to return `j`, divided by `A`,
* tangent coordinates here and throughout are in the right frame,
* bars and gradient are Euclidean.

We state the result `caustic` by pairing with an arbitrary vector;
the proof amounts to differentiating in offset as in `bend_pairing`.
This avoids needing an exact generating function for the offset
surface; all later tests are on scales at which this first order
model suffices.
-/

def wheel (i j : ℤ) (p : V 3) := dir (bend i j p)
def swell (j : ℤ) (p : V 3) := rad (bend j 0 p)
def front (j : ℤ) (r : ℝ) (p : V 3) := r * rad p - swell j p

section

variable {p p' : V 3} {i j : ℤ}

omit [Bright] in
lemma wheel_unit (i j : ℤ) (hp : p ≠ 0) : rad (wheel i j p) = 1 :=
  rad_dir (bend_ne i j hp)

lemma bend_wheel (hi : EarlyMark i) (hj : EarlyMark j) (hp : p ≠ 0) :
    bend j i (wheel i j p) = (rad (bend i j p))⁻¹ • p := by
  have hv := bend_ne i j hp
  rw [wheel, dir, bend_smul _ _ hv (inv_pos.mpr (rad_pos_iff.mpr hv)), bend_cancel hi hj hp]

lemma wheel_cancel (hi : EarlyMark i) (hj : EarlyMark j) (hp : p ≠ 0) :
    wheel j i (wheel i j p) = dir p := by
  rw [wheel, bend_wheel hi hj hp, dir_smul (inv_pos.mpr (rad_pos_iff.mpr (bend_ne i j hp)))]

omit [Bright] in
lemma wheel_dir (i j : ℤ) (hp : p ≠ 0) :
    wheel i j (dir p) = wheel i j p := by
  have hr := inv_pos.mpr (rad_pos_iff.mpr hp)
  rw [dir, wheel, bend_smul _ _ hp hr, dir_smul hr]; rfl

lemma wheel_lip (hi : EarlyMark i) (hj : EarlyMark j) (hp : p ≠ 0) (hp' : p' ≠ 0) :
    rad p' * rad (wheel i j p - wheel i j p') ≤ height ^ 4 * rad (p-p') := by
  unfold wheel
  toll [bend_lower hi hj hp', bend_lip hi hj hp hp', dir_pair (bend i j p) (bend i j p')]

lemma swell_smooth (hj : EarlyMark j) (hp : p ≠ 0) : ContDiffAt ℝ ∞ (swell j) p :=
  (contDiffAt_rad (bend_ne j 0 hp)).comp p (bend_smooth hj early_zero hp)

lemma front_smooth (hj : EarlyMark j) (r : ℝ) (hp : p ≠ 0) : ContDiffAt ℝ ∞ (front j r) p :=
  (contDiffAt_const.mul (contDiffAt_rad hp)).sub (swell_smooth hj hp)

omit [Bright] in
lemma front_smul (j : ℤ) (r : ℝ) (hp : p ≠ 0) {c : ℝ} (hc : 0 < c) :
    front j r (c • p) = c * front j r p := by
  rw [front, swell, bend_smul _ _ hp hc, rad_smul, rad_smul, abs_of_pos hc,
    mul_left_comm r, ← mul_sub]
  rfl

lemma dswell (hj : EarlyMark j) (hp : p ≠ 0) (v : V 3) :
    fderiv ℝ (swell j) p v =
      fderiv ℝ (bend j 0) p v ⬝ᵥ wheel j 0 p := by
  have hv := bend_ne j 0 hp
  have h := (bend_tan hj early_zero hp v).comp (.of_diff (differentiableAt_rad hv))
  exact h.eq.trans ((fderiv_rad hv _).trans (dotProduct_comm ..))

lemma dfront (hj : EarlyMark j) (r : ℝ) (hp : p ≠ 0) (v : V 3) :
    fderiv ℝ (front j r) p v = r * (v ⬝ᵥ dir p) - fderiv ℝ (swell j) p v := by
  have hf := (swell_smooth hj hp).differentiableAt (by simp)
  have h := ((differentiableAt_rad hp).hasFDerivAt.const_mul r).sub hf.hasFDerivAt
  exact (DFunLike.congr_fun h.fderiv v).trans (by
    change r * fderiv ℝ rad p v - fderiv ℝ (swell j) p v = _
    rw [fderiv_rad hp, dotProduct_comm])

lemma euler_front (hj : EarlyMark j) (r : ℝ) (hp : p ≠ 0) :
    fderiv ℝ (front j r) p p = front j r p := by

  have h₁ : HasDerivAt (fun c : ℝ => front j r (c • p)) (fderiv ℝ (front j r) p p) 1 := by
    have hd : HasFDerivAt (front j r) (fderiv ℝ (front j r) p) ((1:ℝ) • p) := by
      rw [one_smul]
      exact ((front_smooth hj r hp).differentiableAt (by simp)).hasFDerivAt
    simpa only [one_smul] using! hd.comp_hasDerivAt (1:ℝ) ((hasDerivAt_id' 1).smul_const p)
  have h₂ := (hasDerivAt_id' (1:ℝ)).mul_const (front j r p)
  rw [one_mul] at h₂
  exact h₁.unique (h₂.congr_of_eventuallyEq (mem_of_superset (lt_mem_nhds zero_lt_one)
    (fun _ hc => front_smul j r hp hc)))

end

/-- Tangent coordinate, paired. -/
def shadow (q : S3) (v : V 3) : V 4 →ₗ[ℝ] ℝ where
  toFun x := v ⬝ᵥ coframe q.1 x
  map_add' x y := by rw [Ray.coframe_add, dotProduct_add]
  map_smul' c x := by rw [Ray.coframe_smul, dotProduct_smul]; rfl

section

omit [Request] [Design] [Scene] [Pace] [UIdx] [Bright] [Yard] [Sunny] [FlowTheory]

lemma shadow_le (q : S3) (v : V 3) (x : V 4) :
    |shadow q v x| ≤ rad v * rad x :=
  (abs_dotProduct_le ..).trans (mul_le_mul_of_nonneg_left (rad_coframe_le ..) (rad_nonneg _))

lemma shadow_vertex (q : S3) (v : V 3) : shadow q v q.1 = 0 := by
  change v ⬝ᵥ coframe _ _ = 0
  rw [Ray.coframe_self (sph_ne q), dotProduct_zero]

lemma shadow_arc (q : S3) (v : V 3) {n : V 3} (hn : rad n = 1) (s : ℝ) :
    |shadow q v (arc q n s).1 - s * (v ⬝ᵥ n)| ≤ rad v * |s| ^ 2 := by
  have e : shadow q v (frame q.1 n) = v ⬝ᵥ n :=
    congrArg (v ⬝ᵥ ·) (Ray.coframe_frame (sph_ne _) n)
  have h := (shadow_le q v _).trans
    (mul_le_mul_of_nonneg_left (arc_quad q hn s) (rad_nonneg _))
  rwa [map_sub, map_sub, shadow_vertex, sub_zero, map_smul, e] at h

end

section

variable {n p : V 3} {j : ℤ} {t : ℝ}

lemma caustic_zero (hj : EarlyMark j) (a : Bool) (hp : p ≠ 0) (v : V 3) :
    |shadow (turn 0 j (pole a)) v (off a (wheel j 0 p) (time j)).1.1 -
      -A * fderiv ℝ (swell j) p v| ≤
      rad v * (bill 6 * A ^ 2) := by
  let n := wheel j 0 p
  have hn : rad n = 1 := wheel_unit j 0 hp
  have h := (shadow_le (turn 0 j (pole a)) v _).trans
    (mul_le_mul_of_nonneg_left ((passage hj a hn).arc_shift hn) (rad_nonneg _))
  have e : shadow (turn 0 j (pole a)) v
      (dTrip 0 (time j) ((pole a).1, n) (frame (pole a).1 n, 0)).1 = fderiv ℝ (swell j) p v := by
    rw [← time_zero, dswell hj hp]
    refine (bend_pairing early_zero hj (vertex_pole a) (nonzero_of_unit hn) _ v).trans ?_
    unfold n
    rw [bend_wheel hj early_zero hp, dbend_smul hj early_zero hp
      (inv_pos.mpr (rad_pos_iff.mpr (bend_ne j 0 hp))),
      Ray.coframe_frame (sph_ne _)]
  rwa [← start_arc, pole_pass hj a hn, map_sub, map_sub, shadow_vertex, sub_zero, map_smul, e] at h

omit [FlowTheory] in
lemma mark_time (hj : EarlyMark j) (a : Bool) (hn : rad n = 1) :
    mark a n (time j) = (turn 0 j (pole a), bend 0 j n) := pole_pass hj a hn

lemma mark_leg (hj : EarlyMark j) (t : ℝ) (a : Bool) (hn : rad n = 1) :
    (mark a n t).1 =
      (trip (time j) t (turn 0 j (pole a), wheel 0 j n)).1 := by
  change (trip 0 t _).1 = _
  rw [← trip_comp _ (time j) _ (nonzero_of_unit hn), pole_pass hj a hn,
    trip_dir _ _ (z := (turn 0 j (pole a), bend 0 j n)) (bend_ne _ _ (nonzero_of_unit hn))]
  rfl

lemma mark_arc (hj : EarlyMark j) (ht : |t-time j| ≤ 1/5) (a : Bool) (hp : p ≠ 0) :
    (mark a (wheel j 0 p) t).1 = arc (turn 0 j (pole a)) (dir p) (t-time j) := by
  rw [mark_leg hj t a (wheel_unit j 0 hp), wheel_cancel hj early_zero hp,
    gauss hj ((vertex_pole a).turn ..) (rad_dir hp) ht]

lemma off_move (hj : EarlyMark j) (ht : |t-time j| ≤ 4) (a : Bool) (hn : rad n = 1) :
    rad (((off a n t).1.1 - (mark a n t).1.1) -
      ((off a n (time j)).1.1 - (mark a n (time j)).1.1)) ≤
      bill 6 * A * |t-time j| := by
  have hx := start_near a hn
  have hv (x : S3) : (x, n).2 ≠ 0 := nonzero_of_unit hn
  have h := short_move ht (trip_ne 0 (time j) (hv (start a n)))
    (trip_ne 0 (time j) (hv (pole a)))
  rw [trip_comp _ _ _ (hv _), trip_comp _ _ _ (hv _)] at h
  refine h.trans ?_
  rw [pole_pass hj a hn]
  toll [near_pass hj hx hn, start_edge a hn,
    dir_pair (trip 0 (time j) (start a n, n)).2 (bend 0 j n),
    hn, bend_lower early_zero hj (nonzero_of_unit hn)]

lemma caustic (hj : EarlyMark j) (ht : |t-time j| ≤ 1/5) (a : Bool) (hp : p ≠ 0) (v : V 3) :
    |shadow (turn 0 j (pole a)) v (off a (wheel j 0 p) t).1.1 -
      A * fderiv ℝ (front j ((t-time j)/A)) p v| ≤
      rad v * (bill 7 * (A + |t-time j|)^2) := by
  let q := turn 0 j (pole a)
  have hn := wheel_unit j 0 hp
  have h := (shadow_le q v _).trans (mul_le_mul_of_nonneg_left
    (off_move hj (ht.trans (by norm_num)) a hn) (rad_nonneg _))
  rw [mark_arc hj ht a hp, mark_time hj a hn, map_sub, map_sub, map_sub,
    shadow_vertex q v, sub_zero] at h
  rw [dfront hj _ hp, mul_sub, ← mul_assoc, mul_div_cancel₀ _ A_pos.ne']
  have step {x y z u w b c d : ℝ} (hx : |x-y-z| ≤ b) (hy : |y-u| ≤ c)
      (hz : |z - -A * w| ≤ d) : |x - (u - A * w)| ≤ b + c + d := by
    obtain ⟨x₁, x₂⟩ := abs_le.mp hx
    obtain ⟨y₁, y₂⟩ := abs_le.mp hy
    obtain ⟨z₁, z₂⟩ := abs_le.mp hz
    exact abs_le.mpr ⟨by rarith [x₁, y₁, z₁], by rarith [x₂, y₂, z₂]⟩
  exact (step h (shadow_arc q v (rad_dir hp) _) (caustic_zero hj a hp v)).trans (by toll [])

lemma mark_separation (ht : Lit t) (a : Bool) {n' : V 3} (hn : rad n = 1) (hn' : rad n' = 1) :
    |Real.sin t| * rad (n-n') ≤
      height ^ 6 * rad ((mark a n t).1.1 - (mark a n' t).1.1) := by
  obtain ⟨j, hj, hd⟩ := ht.step
  rw [mark_leg hj t a hn, mark_leg hj t a hn', ← sin_gap t j]
  have hu := wheel_unit 0 j (nonzero_of_unit hn)
  have hu' := wheel_unit 0 j (nonzero_of_unit hn')
  have h := (Sunny.occupancy (time j) t hd
    (turn 0 j (pole a), wheel 0 j n) (turn 0 j (pole a), wheel 0 j n') hu hu').lower
  rw [dist_self, zero_add, dist_eq_norm, Subtype.dist_eq, dist_eq_norm] at h
  have hr := wheel_lip hj early_zero (nonzero_of_unit hu) (nonzero_of_unit hu')
  rw [hu', wheel_cancel early_zero hj (nonzero_of_unit hn),
    wheel_cancel early_zero hj (nonzero_of_unit hn'), dir_eq hn, dir_eq hn'] at hr
  have hh : |t-time j| * ‖wheel 0 j n - wheel 0 j n'‖ ≤
      10 * rad ((trip (time j) t (turn 0 j (pole a), wheel 0 j n)).1.1 -
        (trip (time j) t (turn 0 j (pole a), wheel 0 j n')).1.1) :=
    h.trans (mul_le_mul_of_nonneg_left (norm_le_rad _) (by norm_num))
  toll [hh, hr, Real.abs_sin_le_abs (x := t-time j)]

end

/-! ## Geometry contract -/

theorem outlook [Ray.GaugeTheory] : Outlook where
  aim_unit := aim_unit
  energy_pos := energy_pos
  unique := inTube.unique
  ray_energy := trip_energy
  tube_energy ht := tube_energy ht.light
  tube_pos ht _ _ h := (tube_now ht.light h).1
  tube_mom ht _ _ h := (tube_now ht.light h).2
  off_energy a _ hn _ ht := near_energy_simple ht.light (start_near a hn) hn
  mark_energy a _ hn _ ht := near_energy_simple ht.light (pole_near a) hn
  off_mark a _ hn _ ht := by
    have h := off_close ht.light a hn
    exact ⟨h.1.trans (by toll []), h.2.trans (by toll [])⟩
  off_xyz a _ hn _ ht := off_latitude ht.light a hn
  off_pos a _ _ hn hn' _ ht := (off_angle ht.light a hn hn').1
  off_mom a _ _ hn hn' _ ht := (off_angle ht.light a hn hn').2
  off_mirror a _ hn := off_mirror a hn
  off_launch a _ hn _ ht := off_launch a hn ht
  energy_launch ht x _ hp := by
    rw [show (0.9:ℝ) = 9/10 by norm_num, show (1.1:ℝ) = 11/10 by norm_num]
    exact seed_short ht x hp
  z_launch a _ hn _ ht := z_launch a hn ht
  J_launch a _ hn _ _ hk _ ht _ _ h hf := J_test a hn hk ht h hf
  J_probe f _ _ _ hk hl _ hn _ ht x :=
    (J_at_probe f hk hn ht x).trans (J_at_probe f hl hn ht x).symm
  Z_launch a b i _ hn _ _ hk _ ht := Z_test a b i hn hk ht
  Z_probe a i _ _ _ hk hl _ hn _ ht x :=
    (Z_at_probe a i hk hn ht x).trans (Z_at_probe a i hl hn ht x).symm

omit [UIdx] [Bright] [Sunny] in
theorem makeGeometry [Sparse] [PaceOK] [YardOK] [YardOptics] [Ray.ShortTheory]
    [Ray.CrossTheory] [Ray.GaugeTheory] : Geometry where
  bounds := by
    filter_upwards [ev_bright, ev_sunny] with i hb hs
    exact outlook

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Front.Optic.makeGeometry

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Optic
