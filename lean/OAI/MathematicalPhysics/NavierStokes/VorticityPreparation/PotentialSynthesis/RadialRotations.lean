module

public import OAI.Analysis.VectorCalculus.PlanarTurns
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.PotentialSynthesis.Build.Setup
public import OAI.Analysis.Calculus.JetBounds.Special

/-! # Radial rotations — generating short cutoffs

We use exact profiles: a rotation tapers off by a radial cutoff.
This gives solidity directly. In a far excursion, we have specified
twist on the whole required exterior region; the other excursions
stop even earlier.

* `spin_excursion`: rotations as legal excursions, given explicit conditions
* `radial_wave`: Hartley mode in squared radius on a long spatial cutoff;
  pull back a far rotation by a cutoff twist
* `pilot_step`: generate a short rotation to high accuracy by Fourier synthesis
* `taper`, `tilt`: generate short rotations
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.PotentialSynthesis

open Set Metric Filter Analysis.AsymptoticField
open scoped ContDiff FastVector Topology

/-! ## The global twist -/

@[simp] theorem norm_twist (k : ℝ) (x : R3) :
    ‖twist k x‖ = ‖x‖ :=
  ISynth.norm_turn (norm_unitVec _) _ _

@[simp] theorem twist_angle_zero (x : R3) : twist 0 x = x := by
  rw [twist, zero_mul, ISynth.turn_angle_zero]

theorem twist_twist (k l : ℝ) (x : R3) :
    twist k (twist l x) = twist (k + l) x := by
  rw [twist, norm_twist, twist, twist, ISynth.turn_turn (norm_unitVec _), add_mul]

theorem dist_twist_le {P k : ℝ} (hP : 2 ≤ P) (hk : |k| ≤ P)
    {x y : R3} (hx : ‖x‖ ≤ P) (hy : ‖y‖ ≤ P) :
    dist (twist k x) (twist k y) ≤ P ^ 16 * dist x y := by
  have h : 1 ≤ P := le_trans (by norm_num) hP
  unfold twist
  apply (dist_triangle _ (ISynth.turn (unitVec 2) (k * ‖y‖ ^ 2) x) _).trans
  rw [ISynth.dist_turn (norm_unitVec _)]
  calc
    _ ≤ ‖x‖ * |k * ‖x‖ ^ 2 - k * ‖y‖ ^ 2| + dist x y :=
      add_le_add_left (ISynth.dist_turn_le (norm_unitVec _) _ _ _) _
    _ ≤ P * (P * ((P + P) * dist x y)) + dist x y := by
      rw [← mul_sub, sq_sub_sq, abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ ‖x‖ + ‖y‖ by positivity)]
      gcongr
      rw [dist_eq_norm]
      exact abs_norm_sub_norm_le ..
    _ = (2 * P ^ 3 + 1) * dist x y := by ring
    _ ≤ _ := by
      gcongr
      have h3 : 1 ≤ P ^ 3 := one_le_pow₀ h
      calc
        _ ≤ 3 * P ^ 3 := by linarith only [h3]
        _ ≤ P ^ 13 * P ^ 3 := by
          gcongr
          exact le_trans (by norm_num : (3 : ℝ) ≤ 2 ^ 13) (pow_le_pow_left₀ (by norm_num) hP _)
        _ = P ^ 16 := by rw [← pow_add]

/-! ## Turning, at controlled cost -/

namespace JGood

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {P : Rate} {f : RepresentativeSequence (E → ℝ)} {x : RepresentativeSequence E}
variable {a b : RepresentativeSequence (E → R3)}

theorem dot_good (ha : JGood P a x) (hb : JGood P b x) :
    JGood P (fun i y => dot (a i y) (b i y)) x :=
  ha.bilin (dotCLM ℝ) hb

theorem cross_good (ha : JGood P a x) (hb : JGood P b x) :
    JGood P (fun i y => cross (a i y) (b i y)) x :=
  ha.bilin (crossCLM ℝ) hb

theorem turning (ha : JGood P a x) (hf : JGood P f x) (hb : JGood P b x) :
    JGood P (fun i y => ISynth.turn (a i y) (f i y) (b i y)) x := by
  have trig (g : ℝ → ℝ) (h : ∀ k y, JetBoundAt k 2 1 g y 3) :
      JGood P (fun i y => g (f i y)) x :=
    hf.post (g := fun _ => g) (.of (.const 1) (.const 3) (holds_const.mpr zero_lt_one)
      (holds_of_all fun _ _ => by rw [inv_one]; exact h ..))
  have c := trig _ fun _ _ => jetAt_cos
  have s := trig _ fun _ _ => jetAt_sin
  exact ((c.smul hb).add (s.smul (ha.cross_good hb))).add
    ((((const (.const 1)).sub c).mul (ha.dot_good hb)).smul ha)

end JGood

namespace Build

/-- Hartley mode by a linear combination of two rotations. -/
theorem cas_smul {a b : R3} (ha : ‖a‖ = 1) (hb : dot a b = 0) (t : ℝ) :
    cas t • b = (2⁻¹ : ℝ) •
      (ISynth.turn a t (b - cross a b) + ISynth.turn a (-t) (b + cross a b)) := by
  rw [cross_skew a b, sub_neg_eq_add, ← sub_eq_add_neg]
  simp only [ISynth.turn, dot_add_right, dot_sub_right, hb, dot_cross_self_right, cross_add_right,
    cross_sub_right, transverse ha hb, Real.cos_neg, Real.sin_neg, cas]
  module

/-! ## Fixed radial profiles -/

def pole : R3 := unitVec 2
theorem pole_unit : ‖pole‖ = 1 := norm_unitVec _

/-- Probe the cutoff along an axis. Input typically radius squared. -/
def probe (w t : ℝ) : R3 := ((w⁻¹) ^ 2 * t) • pole

theorem probe_norm {w t : ℝ} (hw : 0 < w) (ht : 0 ≤ t) :
    ‖probe w t‖ = t / w ^ 2 := by
  rw [probe, norm_smul, Real.norm_of_nonneg (by positivity), pole_unit, mul_one,
    inv_pow, mul_comm, div_eq_mul_inv]

/-- Endpoints fixed in units of a radius w. -/
structure RadialCut where
  a : ℝ
  b : ℝ
  pos : 0 < a
  lt : a < b

namespace RadialCut

variable (c : RadialCut)

def bump : R3 → ℝ := cutBall 0 (c.a ^ 2) (c.b ^ 2)

/-- Compactly tapered angular velocity; argument t is squared radius. -/
def taper (w t : ℝ) := c.bump (probe w t)
/-- Compactly tapered twist rate. -/
def tilt (w t : ℝ) := c.taper w t * t

theorem lt_sq : c.a ^ 2 < c.b ^ 2 := pow_lt_pow_left₀ c.lt c.pos.le (by norm_num)

theorem bump_support : tsupport c.bump ⊆ closedBall 0 (c.b ^ 2) :=
  tsupport_cutBall (sq_nonneg _) c.lt_sq

theorem bump_bound : ∃ Z : ℝ, 1 ≤ Z ∧ ∀ x, JB Z c.bump x := by
  let r := (c.b ^ 2 - c.a ^ 2) / 8192
  have hr : 0 < r := div_pos (sub_pos.mpr c.lt_sq) (by norm_num)
  refine ⟨max r⁻¹ 36, le_max_of_le_right (by norm_num), fun x k =>
    ((jetAt_cutBall (sq_nonneg _) c.lt_sq).shrink ?_).weaken (le_max_right ..)⟩
  exact (inv_anti₀ (inv_pos.mpr hr) (le_max_left ..)).trans (inv_inv _).le

theorem taper_diff (w) : Differentiable ℝ (c.taper w) :=
  (contDiff_cutBall.differentiable (by simp)).comp
    ((differentiable_id.const_mul _).smul_const _)

theorem tilt_diff (w) : Differentiable ℝ (c.tilt w) :=
  (c.taper_diff w).mul differentiable_id

private theorem small {w t} (ht : ‖probe w t‖ ≤ c.a ^ 2) : c.taper w t = 1 :=
  cutBall_one c.lt_sq (by rwa [dist_zero_right])

private theorem large {w t} (ht : c.b ^ 2 ≤ ‖probe w t‖) : c.taper w t = 0 :=
  cutBall_zero (sq_nonneg _) c.lt_sq (by rwa [dist_zero_right])

variable {w : ℝ} {x : R3}

theorem taper_one (hw : 0 < w) (hx : ‖x‖ ≤ c.a * w) :
    c.taper w (dot x x) = 1 := by
  apply c.small
  rw [dot_self, probe_norm hw (sq_nonneg _), div_le_iff₀ (by positivity), ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hx _

theorem taper_zero (hw : 0 < w) (hx : c.b * w ≤ ‖x‖) :
    c.taper w (dot x x) = 0 := by
  apply c.large
  rw [dot_self, probe_norm hw (sq_nonneg _), le_div_iff₀ (by positivity), ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (c.pos.trans c.lt).le hw.le) hx _

theorem taper_support (hw : 0 < w) (v : R3) :
    tsupport (radial v (c.taper w)) ⊆ closedBall 0 (c.b * w) :=
  support_of_zero isClosed_closedBall fun _ hx => by
    rw [mem_closedBall_zero_iff] at hx
    rw [radial, c.taper_zero hw (not_le.mp hx).le, zero_smul]

theorem tilt_zero (hw : 0 < w) (hx : c.b * w ≤ ‖x‖) :
    c.tilt w (dot x x) = 0 := by rw [tilt, c.taper_zero hw hx, zero_mul]

theorem tilt_support (hw : 0 < w) (v : R3) :
    tsupport (radial v (c.tilt w)) ⊆ closedBall 0 (c.b * w) :=
  support_of_zero isClosed_closedBall fun _ hx => by
    rw [mem_closedBall_zero_iff] at hx
    rw [radial, c.tilt_zero hw (not_le.mp hx).le, zero_smul]

private theorem probe_cont : Continuous (fun t => ‖probe w t‖) :=
  ((continuous_const.mul continuous_id').smul continuous_const).norm

theorem deriv_one (hw : 0 < w) (hx : ‖x‖ < c.a * w) :
    deriv (c.tilt w) (dot x x) = 1 := by
  have h : ‖probe w (dot x x)‖ < c.a ^ 2 := by
    rw [dot_self, probe_norm hw (sq_nonneg _), div_lt_iff₀ (by positivity), ← mul_pow]
    exact pow_lt_pow_left₀ hx (norm_nonneg _) (by decide)
  have he : c.tilt w =ᶠ[𝓝 (dot x x)] id := by
    filter_upwards [probe_cont.continuousAt.eventually (gt_mem_nhds h)] with t ht
    rw [tilt, c.small ht.le, one_mul, id_eq]
  rw [he.deriv_eq, deriv_id]

theorem deriv_zero (hw : 0 < w) (hx : c.b * w < ‖x‖) :
    deriv (c.tilt w) (dot x x) = 0 := by
  have h : c.b ^ 2 < ‖probe w (dot x x)‖ := by
    rw [dot_self, probe_norm hw (sq_nonneg _), lt_div_iff₀ (by positivity), ← mul_pow]
    exact pow_lt_pow_left₀ hx (mul_nonneg (c.pos.trans c.lt).le hw.le) (by decide)
  have he : c.tilt w =ᶠ[𝓝 (dot x x)] fun _ => 0 := by
    filter_upwards [probe_cont.continuousAt.eventually (lt_mem_nhds h)] with t ht
    rw [tilt, c.large ht.le, zero_mul]
  rw [he.deriv_eq, deriv_const]

variable {w t : RepresentativeSequence ℝ} {P : Rate}

theorem taper_good (hw : Ev i, 1 ≤ w i) (ht : Cheap P t) :
    JGood P (fun i => c.taper (w i)) t := by
  have inv : Cheap P (fun i => (w i)⁻¹) :=
    (Cheap.const 1).of_le (hw.mono fun _ hi => ⟨inv_nonneg.mpr (zero_le_one.trans hi),
      inv_le_one_of_one_le₀ hi⟩)
  have h : JGood P (fun i => probe (w i)) t :=
    ((JGood.const (inv.pow 2)).mul (.id ht)).smul (.const (.const _))
  obtain ⟨Z, hZ, hzb⟩ := c.bump_bound
  exact h.post (g := fun _ => c.bump) (.of_jb (.const Z)
    (holds_const.mpr (zero_lt_one.trans_le hZ)) (holds_of_all fun _ => hzb _))

theorem tilt_good (hw : Ev i, 1 ≤ w i) (ht : Cheap P t) :
    JGood P (fun i => c.tilt (w i)) t :=
  (c.taper_good hw ht).mul (.id ht)

theorem deriv_good (hw : Ev i, 1 ≤ w i) (ht : Cheap P t) :
    JGood P (fun i => deriv (c.tilt (w i))) t :=
  (c.tilt_good hw ht).fderiv.clm_apply (.const (.const 1))

end RadialCut

/-! ## Excursion criterion -/

theorem back_diff {s : Scene} {v : s.Fields} {F : RepresentativeSequence (ℝ → VF)}
    (h : s.Excursion v (fun i _ => F i)) : Ev i, Differentiable ℝ (F i (-1)) := by
  apply holds_all.mpr
  intro x
  have g := h.spatial (fun _ => Classical.ofNonempty) x (fun _ => -1)
    (holds_const.mpr (by norm_num))
  filter_upwards [g.smooth] with i hi
  have hd := hi.differentiableAt (by simp)
  have H := (hd.add differentiableAt_snd).comp (x i)
    ((differentiableAt_const _).prodMk differentiableAt_id)
  simpa [Function.comp_def] using H

theorem axis_cheap {P : Rate} {a : RepresentativeSequence R3} (ha : Ev i, ‖a i‖ = 1) : Cheap P a :=
  (Cheap.const 1).of_norm_le (ha.mono fun _ hi => hi.le)

namespace Setup

variable {s : Scene} {r W : RepresentativeSequence ℝ} {R : s.Fields → Prop} (p : Setup s r W R)
include p

theorem spin_excursion {a : RepresentativeSequence R3} (ha : Ev i, ‖a i‖ = 1)
    (f : RepresentativeSequence (R3 → ℝ))
    (hinv : Ev i, ∀ t x, f i (ISynth.turn (a i) t x) = f i x)
    (hs : Ev i, ∀ x, 6 * W i < ‖x‖ → f i x = 0)
    (hg : ∀ x, Cheap (s.l.weight x) x → JGood (s.l.weight x) f x)
    (hex : Ev i, ∀ t : ℝ, |t| ≤ 1 → ∃ k, |k| ≤ s.l.K i ^ 8 ∧
      ∀ x, 3/2 * r i ≤ ‖x‖ → ‖x‖ ≤ 2 * W i → ISynth.spin (a i) (f i) t x = twist k x) :
    s.Excursion (fun i _ x => f i x • cross (a i) x)
      (fun i _ => ISynth.spin (a i) (f i)) where
  init := holds_of_all fun _ _ => ISynth.spin_zero ..
  ode := (ha.and hinv).mono fun _ hi _ x t => ISynth.spin_ode _ hi.1 hi.2 t x
  spatial _ x t ht := by
    rcases holds_em (fun i => ‖x i‖ ≤ 6 * W i) with hx | hx
    · have hc := p.cheap_point hx
      have h := JGood.id (((Cheap.const 1).of_norm_le (x := t) ht).prodMk hc)
      exact ((JGood.const (axis_cheap ha)).turning (h.fst.mul (h.snd.post (hg x hc))) h.snd).sub
        h.snd
    · refine JGood.zero.congr_germ ?_
      internal i
      filter_upwards [continuous_snd.norm.continuousAt.eventually (lt_mem_nhds
        (not_le.mp hx))] with q hq
      rw [ISynth.spin, hs _ hq, mul_zero, ISynth.turn_angle_zero, sub_self]
  exposed := by
    rw [p.rel]
    internal i
    intro _ t ht
    obtain ⟨k, hk, he⟩ := hex t ht
    exact ⟨k, hk, fun x => ⟨ISynth.norm_spin _ ha _ _, he x⟩⟩

/-! ## Solidity of radial rotations -/

private theorem radial_solid (a : R3) (h : RepresentativeSequence (ℝ → ℝ))
    (hd : ∀ i, Differentiable ℝ (h i))
    (hs : Ev i, ∀ x : R3, 6 * W i < ‖x‖ → h i (dot x x) = 0)
    (hg : ∀ P t, Cheap P t → JGood P h t) :
    s.Solid (fun i _ => radial a (h i)) where
  support := by
    rw [p.support]
    internal i
    intro _ x hx
    rw [mem_closedBall_zero_iff] at hx
    rw [radial, hs _ (not_le.mp hx), zero_smul]
  solenoidal := holds_of_all fun i _ => div_radial (hd i) _
  spatial _ x := by
    rcases holds_em (fun i => ‖x i‖ ≤ 6 * W i) with hx | hx
    · have X := JGood.id (p.cheap_point hx)
      exact ((X.dot_good X).post (hg _ _ (X.dot_good X).val)).smul
        ((JGood.const (.const a)).cross_good X)
    · refine JGood.zero.congr_germ ?_
      internal i
      filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds
        (not_le.mp hx))] with y hy
      rw [radial, hs _ hy, zero_smul]

theorem taper_solid (c : RadialCut) (a : R3) {w : RepresentativeSequence ℝ} (hw : Ev i, 1 ≤ w i)
    (hs : Ev i, c.b * w i ≤ 6 * W i) :
    s.Solid (fun i _ => radial a (c.taper (w i))) :=
  p.radial_solid _ _ (fun _ => c.taper_diff _) ((hw.and hs).mono fun _ h _ hx =>
    c.taper_zero (zero_lt_one.trans_le h.1) (h.2.trans hx.le)) (fun _ _ => c.taper_good hw)

end Setup

/-! ## Far rotations -/

def outer : RadialCut := ⟨2, 3, by norm_num, by norm_num⟩

def farther : RadialCut := ⟨3, 4, by norm_num, by norm_num⟩

/-- Twist phase. -/
def angle (W k : ℝ) (x : R3) := k * farther.tilt W (dot x x)

theorem angle_eq {W : ℝ} (hw : 0 < W) (k : ℝ) {x : R3} (hx : ‖x‖ ≤ 3 * W) :
    angle W k x = k * dot x x := by
  rw [angle, RadialCut.tilt, farther.taper_one hw hx, one_mul]

section Far

namespace Setup

variable {s : Scene} {r W : RepresentativeSequence ℝ} {R : s.Fields → Prop} (p : Setup s r W R)
include p

/-- Basic far rotation. -/
theorem outer_rotation (a : R3) : R (fun i _ => radial a (outer.taper (W i))) := by
  obtain ⟨v, hv, he⟩ := p.seed.rotation a
  refine p.correct (p.taper_solid _ _ p.W_one ?_) hv ?_
  · exact p.W_one.mono fun _ hw => mul_le_mul_of_nonneg_right (by norm_num [outer])
      (zero_le_one.trans hw)
  · filter_upwards [he, p.W_one] with i he hw x hx
    have hw₀ := zero_lt_one.trans_le hw
    have hx₂ := ball_subset_ball
      (le_mul_of_one_le_left hw₀.le one_le_two) hx
    rw [radial, he hx₂, outer.taper_one hw₀ (mem_ball_zero_iff.mp hx₂).le, one_smul]

/-- Radial twist with still farther cutoff. -/
theorem twist_field : R (fun i _ => radial pole (farther.tilt (W i))) := by
  obtain ⟨v, hv, he⟩ := p.seed.radial_mem pole
  refine p.correct (p.radial_solid _ _ (fun _ => farther.tilt_diff _) ?_
    (fun _ _ => farther.tilt_good p.W_one)) hv ?_
  · filter_upwards [p.W_one] with i hw x hx
    exact farther.tilt_zero (zero_lt_one.trans_le hw)
      ((mul_le_mul_of_nonneg_right (by norm_num [farther]) (zero_le_one.trans hw)).trans hx.le)
  · filter_upwards [he, p.W_one] with i he hw x hx
    have hw₀ := zero_lt_one.trans_le hw
    have hx₂ := ball_subset_ball (le_mul_of_one_le_left hw₀.le one_le_two) hx
    rw [he hx₂, radial, radial, RadialCut.tilt, farther.taper_one hw₀
      ((mem_ball_zero_iff.mp hx).le.trans
        (le_mul_of_one_le_left hw₀.le (by norm_num [farther]))), one_mul, id_eq]

/-- The excursion for generating radial waves. -/
theorem angle_spin {k : RepresentativeSequence ℝ} (hk : Ev i, |k i| ≤ s.l.K i ^ 8) :
    R (fun i _ x => angle (W i) (k i) x • cross pole x) ∧
      s.Excursion (fun i _ x => angle (W i) (k i) x • cross pole x)
        (fun i _ => ISynth.spin pole (angle (W i) (k i))) := by
  have hc : Cheap s.l.N k := (s.l.KN.pow 8).of_norm_le hk
  constructor
  · refine p.congr (p.scale p.twist_field hc)
      (holds_of_all fun _ => funext fun _ => funext fun _ => by
        rw [Pi.smul_apply, radial, angle, smul_smul])
  refine p.spin_excursion (holds_of_all fun _ => pole_unit) _ ?_ ?_ ?_ ?_
  · exact holds_of_all fun _ _ _ => by rw [angle, angle,
      dot_self, dot_self, ISynth.norm_turn pole_unit]
  · filter_upwards [p.W_one] with i hw x hx
    rw [angle, farther.tilt_zero (zero_lt_one.trans_le hw)
      ((mul_le_mul_of_nonneg_right (by norm_num [farther]) (zero_le_one.trans hw)).trans hx.le),
      mul_zero]
  · intro x hx
    have S := (JGood.id hx).dot_good (JGood.id hx)
    exact (JGood.const (hc.weaken s.l.N_weight)).mul
      (S.post (farther.tilt_good p.W_one S.val))
  · filter_upwards [p.W_one, hk] with i hw hk t ht
    refine ⟨t * k i, ?_, fun x _ hx => ?_⟩
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans hk
    · rw [ISynth.spin, angle_eq (zero_lt_one.trans_le hw) _ (hx.trans
        (mul_le_mul_of_nonneg_right (by norm_num) (zero_le_one.trans hw))),
        dot_self, ← mul_assoc]
      rfl

end Setup

/-! ## Radial waves -/

private theorem pull_outer (W k : ℝ) (a : R3) (hw : 0 < W)
    (h : Differentiable ℝ (ISynth.spin pole (angle W k) (-1))) (x : R3) :
    Scene.pull (ISynth.spin pole (angle W k)) (radial a (outer.taper W)) x =
      outer.taper W (dot x x) • cross (ISynth.turn pole (-(k * dot x x)) a) x := by
  rw [Scene.pull, radial, dot_self, ISynth.norm_spin _ pole_unit, ← dot_self, map_smul]
  rcases le_total (3 * W) ‖x‖ with hx | hx
  · rw [outer.taper_zero hw hx, zero_smul, zero_smul]
  · congr 1
    have hrad : ∀ y x, ‖y‖ = ‖x‖ → angle W k y = angle W k x :=
      fun y x e => by rw [angle, angle, dot_self, dot_self, e]
    rw [← angle_eq hw _ hx]
    obtain ⟨b, hb, he⟩ := exists_axis a
    rw [he, cross_smul_left, ISynth.turn_smul, cross_smul_left,
      map_smul, ISynth.spin_pull_cross _ pole_unit
      hb h hrad]

namespace Setup

variable {s : Scene} {r W : RepresentativeSequence ℝ} {R : s.Fields → Prop} (p : Setup s r W R)
include p

private theorem turned_outer {k : RepresentativeSequence ℝ}
    (hk : Ev i, |k i| ≤ s.l.K i ^ 8) (a : R3) :
    R (fun i _ x => outer.taper (W i) (dot x x) • cross
      (ISynth.turn pole (-(k i * dot x x)) a) x) := by
  obtain ⟨h, he⟩ := p.angle_spin hk
  apply p.congr (p.conjugate h (p.outer_rotation a) he)
  filter_upwards [back_diff he, p.W_one] with i hd hw
  exact funext fun _ => funext (pull_outer _ _ _ (zero_lt_one.trans_le hw) hd)

theorem radial_wave {k : RepresentativeSequence ℝ}
    (hk : Ev i, |k i| ≤ s.l.K i ^ 8) {a : R3} (ha : dot pole a = 0) :
    R (fun i _ x => cas (k i * dot x x) • radial a (outer.taper (W i)) x) := by
  have hn : Ev i, |-k i| ≤ s.l.K i ^ 8 := hk.mono fun _ hi => by rwa [abs_neg]
  apply p.congr (p.scale (p.add (p.turned_outer hn (a - cross pole a))
    (p.turned_outer hk (a + cross pole a))) (.const 2⁻¹))
  refine holds_of_all fun i => funext fun _ => funext fun x => ?_
  simp only [Pi.smul_apply, Pi.add_apply, neg_mul, neg_neg]
  rw [radial, ← smul_add, ← cross_add_left, smul_comm (2⁻¹ : ℝ), ← cross_smul_left,
    ← cas_smul pole_unit ha, cross_smul_left, smul_comm]

end Setup
end Far

/-!
## Generating short fields by radial synthesis

Truncate the bump in radial space. For convenience we use 3D
Fourier truncation here too, sampling the synthesis on an axis.
The far rotation retains the cutoff on the outside, so one only
needs precision over a finite radial interval. The error there is
tiny; since the long sum itself attained the necessary jet estimates
(this uses coefficient mass), we get the exact short rotation too.
-/

private def span (W : ℝ) := 100 * W ^ 2

private theorem span_lb {W : ℝ} (hw : 1 ≤ W) : 100 ≤ span W :=
  le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hw)

private theorem span_one {W : ℝ} (hw : 1 ≤ W) : 1 ≤ span W :=
  le_trans (by norm_num) (span_lb hw)

private theorem box {r W : ℝ} (hr : 1 ≤ r) (hw : 1 ≤ W)
    {x : R3} (hx : ‖x‖ ≤ 3 * W) : probe r (dot x x) ∈ perBox (span W) := by
  apply ball_subset_perBox
  rw [mem_ball_zero_iff, dot_self, probe_norm (zero_lt_one.trans_le hr) (sq_nonneg _)]
  apply lt_of_le_of_lt (div_le_self (sq_nonneg _) (one_le_pow₀ hr))
  apply lt_of_le_of_lt (pow_le_pow_left₀ (norm_nonneg _) hx _)
  rw [span, mul_pow, mul_div_right_comm]
  exact mul_lt_mul_of_pos_right (by norm_num) (pow_pos (zero_lt_one.trans_le hw) _)

/-- The truncation field. -/
private def pilot (c : RadialCut) (a : R3) (r W T : ℝ) (x : R3) : R3 :=
  perTrunc (span W) ⌊span W * T⌋₊ c.bump (probe r (dot x x)) •
    radial a (outer.taper W) x

private def freq (r W : ℝ) (k : Fin 3 → ℤ) :=
  (r⁻¹) ^ 2 * dot (perFreq (span W) k) pole

private def mode (a : R3) (r W : ℝ) (k : Fin 3 → ℤ) (x : R3) :=
  cas (freq r W k * dot x x) • radial a (outer.taper W) x

private theorem pilot_eq (c : RadialCut) (a : R3) (r W T : ℝ) :
    pilot c a r W T = ∑ k : Band (span W) T, perHartley (span W) c.bump k • mode a r W k := by
  funext x
  rw [pilot, perTrunc_modes, Finset.sum_smul, Finset.sum_apply]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [perCas_cas, probe, dot_smul_right, Pi.smul_apply, mode, freq,
    mul_right_comm ((r⁻¹) ^ 2), smul_smul, smul_eq_mul, mul_comm]

private theorem freq_le {r W T : ℝ} (hr : 1 ≤ r) (hw : 1 ≤ W) (ht : 1 ≤ T)
    (k : Band (span W) T) : |freq r W k| ≤ (3 * (2 * Real.pi)) * T := by
  rw [freq, abs_mul, inv_pow, abs_of_nonneg (by positivity : 0 ≤ (r ^ 2)⁻¹)]
  apply (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ (one_le_pow₀ hr))).trans
  rw [← Real.norm_eq_abs]
  apply (norm_dot_le _ _).trans
  rw [pole_unit, mul_one]
  exact band_freq (zero_lt_one.trans_le (span_one hw)) (zero_le_one.trans ht) k

variable {c : RadialCut}

theorem scaled_radius {r W : ℝ} (hc : c.b ≤ 3/2) (hr : 1 ≤ r) (hrw : r ≤ W) :
    c.b * r < 2 * W :=
  mul_lt_mul_of_lt_of_le_of_pos_of_nonneg (hc.trans_lt (by norm_num)) hrw
    (zero_lt_one.trans_le hr) zero_le_two

private theorem target_eq {r W : ℝ} (hc : c.b ≤ 3/2) (hr : 1 ≤ r) (hrw : r ≤ W) (a x : R3) :
    radial a (c.taper r) x = c.taper r (dot x x) • radial a (outer.taper W) x := by
  rcases le_total ‖x‖ (2 * W) with hx | hx
  · rw [radial, radial, outer.taper_one ((zero_lt_one.trans_le hr).trans_le hrw) hx, one_smul]
  · rw [radial, c.taper_zero (zero_lt_one.trans_le hr)
      ((scaled_radius hc hr hrw).le.trans hx), zero_smul, zero_smul]

private theorem pilot_error (hc : c.b ≤ 3/2) {Z : ℝ} (hZ : 1 ≤ Z)
    (h : ∀ y, JB Z c.bump y) {r W K : ℝ} (hr : 1 ≤ r) (hrw : r ≤ W) (hK : 1 ≤ K)
    (a x : R3) (p : ℕ) :
    ‖radial a (c.taper r) x - pilot c a r W (Z * K) x‖ ≤
      ‖radial a (outer.taper W) x‖ * err p (span W) Z K := by
  have hw := hr.trans hrw
  rw [target_eq hc hr hrw, pilot, ← sub_smul]
  rcases le_total ‖x‖ (3 * W) with hx | hx
  · have hb : c.b ^ 2 < span W / 2 :=
      lt_of_le_of_lt (pow_le_pow_left₀ (c.pos.trans c.lt).le hc _)
        (by linarith only [span_lb hw])
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_left
      (truncate (span_one hw) hZ hK h c.bump_support hb p _ (box hr hw hx)).norm_le
      (norm_nonneg _)
  · rw [radial, outer.taper_zero (zero_lt_one.trans_le hw) hx]
    simp

open _root_.MeasureTheory

private theorem integrable_bump (c : RadialCut) : Integrable c.bump :=
  contDiff_cutBall.continuous.integrable_of_hasCompactSupport
    ((isCompact_closedBall ..).of_isClosed_subset (isClosed_tsupport _) c.bump_support)

namespace Setup

variable {s : Scene} {r W : RepresentativeSequence ℝ} {R : s.Fields → Prop} (p : Setup s r W R)
include p

private theorem span_H : Cheap s.l.H (fun i => span (W i)) :=
  (Cheap.const _).mul ((p.WM.weaken s.l.MH).pow _)

private theorem pilot_step (c : RadialCut) {a : R3} (ha : dot pole a = 0)
    {Z : ℝ} (hZ : 1 ≤ Z) :
    R (fun i _ => pilot c a (r i) (W i) (Z * s.l.K i)) := by
  let T : RepresentativeSequence ℝ := fun i => Z * s.l.K i
  let L := fun i => span (W i)
  have ht : Cheap s.l.N T := (Cheap.const _).mul s.l.KN
  have ht₁ : Ev i, 1 ≤ T i :=
    holds_of_all fun i => one_le_mul_of_one_le_of_one_le hZ (s.l.K.one i)
  have hL : Ev i, 1 ≤ L i := p.W_one.mono fun _ => span_one
  have hl : Ev i, 1 ≤ L i * T i :=
    (hL.and ht₁).mono fun _ hi => one_le_mul_of_one_le_of_one_le hi.1 hi.2
  let : ∀ i, Nonempty (Band (L i) (T i)) := fun _ => modes_nonempty ..
  refine p.congr (p.sum_smul (α := fun i => Band (L i) (T i))
    (fun i k _ => mode a (r i) (W i) k)
    (fun i k => perHartley (L i) c.bump k)
    (cheap_band p.span_H (ht.weaken s.l.NH) hl) ?_ ?_)
    (holds_of_all fun i => funext fun _ => (pilot_eq c a (r i) (W i) (T i)).symm)
  · apply ((((Cheap.const 3).mul ht).pow 3).mul (Cheap.const
      (2 * ∫ x, ‖c.bump x‖))).of_le
    internal i
    refine ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
    simpa only [Real.norm_eq_abs] using
      band_mass (zero_lt_one.trans_le hL) hl (integrable_bump c) contDiff_cutBall.continuous
  · intro k
    refine p.radial_wave (k := fun i => freq (r i) (W i) (k i)) ?_ ha
    filter_upwards [p.r_one, p.W_one, ht₁,
      p.k_large ((3 * (2 * Real.pi)) * Z)] with i hr hw ht he
    have hk := s.l.K.one i
    apply (freq_le hr hw ht (k i)).trans
    change _ * (Z * _) ≤ _
    rw [← mul_assoc, pow_succ _ 7]
    exact mul_le_mul_of_nonneg_right (he.trans (le_self_pow₀ hk (by decide)))
      (zero_le_one.trans hk)

/-- Generate exact short taper at fixed horizontal axis. -/
private theorem taper_step (hc : c.b ≤ 3/2) {a : R3} (ha : dot pole a = 0) :
    R (fun i _ => radial a (c.taper (r i))) := by
  obtain ⟨Z, hZ, hb⟩ := c.bump_bound
  refine p.exact_of_approx (p.taper_solid c a p.r_one ?_)
    ⟨_, p.pilot_step c ha hZ, fun j x => ?_⟩
  · filter_upwards [p.r_one, p.rW, p.W_one] with i hr hrw hw
    exact (scaled_radius hc hr hrw).le.trans
      (mul_le_mul_of_nonneg_right (by norm_num) (zero_le_one.trans hw))
  · have hm := ((p.solid (p.outer_rotation a)).spatial j x).val.norm.weaken s.l.weight_H
    have he := err_faint p.late p.span_H (.const Z)
    refine (Faint.mul hm he).of_norm_le ?_
    filter_upwards [p.r_one, p.rW] with i hr hrw
    exact pilot_error hc hZ hb hr hrw (s.l.K.one i) a (x i) _

private theorem far_taper (hc : c.b ≤ 3/2) {v} (hv : Far R W v) {a : R3}
    (ha : R (fun i _ => radial a (c.taper (r i)))) :
    R (fun i _ => lieBracket v (radial a (c.taper (r i)))) := by
  obtain ⟨u, hu, he⟩ := hv
  apply p.congr (p.bracket hu ha)
  filter_upwards [he, p.r_one, p.rW] with i he hr hrw
  exact funext fun _ => bracket_replace_left isOpen_ball
    ((c.taper_support (zero_lt_one.trans_le hr) a).trans
      (closedBall_subset_ball (scaled_radius hc hr hrw))) he

/-- Exact short taper at any fixed axis. -/
theorem taper (hc : c.b ≤ 3/2) (a : R3) : R (fun i _ => radial a (c.taper (r i))) := by
  let b : R3 := unitVec 0
  have hab : dot pole b = 0 := by simp +decide [pole, b]
  have hb := p.taper_step hc hab
  apply p.congr (p.add (p.scale hb (.const (dot b a)))
    (p.far_taper hc (p.seed.rotation (cross a b)) hb))
  refine holds_of_all fun i => funext fun _ => ?_
  rw [Pi.add_apply, Pi.add_apply, cross_radial (c.taper_diff _)]
  exact (project_radial (norm_unitVec 0) _ _).symm

omit p in
private theorem bracket_tilt (c : RadialCut) (r : ℝ) (b a : R3) :
    lieBracket (radial b id) (radial a (c.taper r)) =
      radial (cross a b) (c.tilt r) := by
  funext x
  have hz : advect (radial b id) (fun y => c.taper r (dot y y)) x = 0 := by
    rw [advect_eq_fderiv, radial, map_smul, ← advect_eq_fderiv, adv_cross_radial (c.taper_diff _),
      smul_zero]
  change lieBracket _ (fun y => _ • cross a y) x = _
  rw [lieBracket_op.smul_right _ (angle_deriv (c.taper_diff _) x).differentiableAt
    (cross_deriv ..).differentiableAt, hz, zero_smul, zero_add, lieBracket_skew,
    cross_radial differentiable_id, Pi.neg_apply, radial, radial, cross_skew b a,
    cross_neg_left, smul_neg (id _), neg_neg, smul_smul, RadialCut.tilt, id_eq]

private theorem tilt_fixed (hc : c.b ≤ 3/2) (a : R3) :
    R (fun i _ => radial a (c.tilt (r i))) := by
  obtain ⟨b, d, rfl⟩ := exists_cross a
  exact p.congr (p.far_taper hc (p.seed.radial_mem d) (p.taper hc b))
    (holds_of_all fun _ => funext fun _ => bracket_tilt ..)

omit p in
private theorem radial_sum (h : ℝ → ℝ) (a : R3) :
    ∑ k, a k • radial (unitVec k) h = radial a h := by
  funext x
  let L := h (dot x x) • (crossCLM ℝ).flip x
  rw [Finset.sum_apply]
  change ∑ k, a k • L (unitVec k) = L a
  simp_rw [← map_smul]
  rw [← map_sum, sum_unitVec]

/-- With an extra squared radius factor; variable axis. -/
theorem tilt (hc : c.b ≤ 3/2) {a : RepresentativeSequence R3} (ha : Cheap s.l.N a) :
    R (fun i _ => radial (a i) (c.tilt (r i))) := by
  have hk (k : Fin 3) : Cheap s.l.N (fun i => a i k) :=
    ha.mono (holds_of_all fun _ => PiLp.norm_apply_le ..)
  apply p.congr (p.sum_std _ (fun k =>
    p.scale (p.tilt_fixed hc (unitVec k)) (hk k)))
  refine holds_of_all fun i => funext fun _ => ?_
  exact radial_sum ..

end Setup
end Build
end VorticityPreparation.PotentialSynthesis

end

end OAI.MathematicalPhysics.NavierStokes
