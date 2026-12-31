module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.GI.InteriorEstimates
import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalRecovery.PhysicalEstimates
import OAI.Analysis.Calculus.JetBounds.VectorCalculus
import OAI.MathematicalPhysics.NavierStokes.BoundedMild.Classical
import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.KernelCovariance
import Mathlib.Order.Interval.Set.Union

/-!
# Difference jets by the physical envelope method (V §13)

* Change coordinates in the mild equation so we can apply the
  probe method to individual epochs and their differences.
* Temporal regularity for pairs under the velocity test.
* Contraction at a seam.
* Improve the test after speed recovery.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Tropical
open OAI.Analysis.Calculus.JetBounds OAI.Analysis.HeatKernel OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

noncomputable section

/-!
## Covariance of mild equations

This allows the comparison to be done in two **different** static
frames and with different clock origins; never need to reparametrise
a PDE with variable speed.
-/

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.GI.Parabolic

open ReturningProfiles _root_.MeasureTheory Set
open scoped ContDiff Analysis.VectorCalculus.FastVector

variable {s t : ℝ}

open BoundedMild (tensor)

/-- Rotation in the pull-back direction. -/
def rot (F : Frame) : O3 where
  toLinearMap := (transp F.R).toLinearMap
  invFun := F.R
  left_inv := F.rot.apply_transpose
  right_inv := F.rot.transpose_apply
  norm_map' := F.rot.transpose.norm

def sim (F : Frame) : Sim3 := (F.l, rot F, rot F F.c)

lemma pull_eq (F : Frame) : F.pull = (sim F).act := by
  funext f x
  simp [sim, Sim3.act, add_comm _ F.c]
  rfl

lemma heat_pull (F : Frame) (ht : 0 < t) (f : R3 → R3) :
    heat t (F.pull f) = F.pull (heat (F.l ^ 2 * t) f) := by
  rw [pull_eq]
  exact heat_act (p := sim F) ht.le F.pos f

lemma stokes_pull (F : Frame) (ht : 0 < t) (f : R3 → R3) :
    stokes t (tensor (F.pull f)) =
      fun x => F.l ^ 2 • F.pull (stokes (F.l ^ 2 * t) (tensor f)) x := by
  rw [pull_eq]
  exact stokes_act (p := sim F) ht F.pos f

/-! ### For unforced trajectories -/

structure Fresh (ν : ℝ) (v : ℝ → R3 → R3) (a b : ℝ) : Prop
    extends Forced ν v (fun t => tensor (v t)) a b where
  pos : 0 < ν
  bounded : ∀ t ∈ Icc a b, ∃ C, ∀ x, ‖v t x‖ ≤ C

namespace Fresh

variable {ν a b a' b' : ℝ} {v w : ℝ → R3 → R3}

theorem of_drift {k} (hν : 0 < ν) (d : DriftRegularOn ν k 0 v 0 a b) :
    Fresh ν v a b := by
  have h := d.toForced
  simp only [Pi.zero_apply, add_zero] at h
  obtain ⟨C, hc⟩ := d.bc
  exact ⟨h, hν, fun t ht => ⟨C, fun x => (hc t ht x (mem_univ _)).norm_le⟩⟩

lemma mem (h : Fresh ν v a b) (ht : t ∈ Icc a b) : MemLp (v t) ⊤ volume := by
  obtain ⟨C, hc⟩ := h.bounded _ ht
  exact memLp_top_of_bound (h.smooth _ ht).continuous.aestronglyMeasurable C (ae_of_all _ hc)

lemma tensor_mem (h : Fresh ν v a b) (ht : t ∈ Icc a b) :
    MemLp (tensor (v t)) ⊤ volume :=
  BoundedMild.tensor_lp (h.mem ht).coeFn_toLp.symm

/-- Fix a spatial frame throughout; no boost. -/
theorem zoom (h : Fresh ν v a b) (F : Frame) (d : ℝ)
    (hsub : MapsTo (fun t => d + F.l ^ 2 * t) (Icc a' b') (Icc a b)) :
    Fresh ν (fun t => F.pull (v (d + F.l ^ 2 * t))) a' b' where
  pos := h.pos
  smooth _ ht := F.smooth_pull (h.smooth _ (hsub ht))
  bounded _ ht := by
    obtain ⟨C, hc⟩ := h.bounded _ (hsub ht)
    exact ⟨F.l * C, fun x => (F.norm_pull ..).trans_le
      (mul_le_mul_of_nonneg_left (hc _) F.pos.le)⟩
  mild s hs t ht hst x := by
    have c := pow_pos F.pos 2
    let τ r := d + F.l ^ 2 * r
    have mono : StrictMono τ :=
      fun _ _ h => add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left h c)
    have scale (r) : F.l ^ 2 * (ν * (t - r)) = ν * (τ t - τ r) := by
      unfold τ
      ring
    have hp (r) (hr : r < t) := mul_pos h.pos (sub_pos.mpr hr)
    have b := h.mild (τ s) (hsub hs) (τ t) (hsub ht) (mono hst) (F.space x)
    refine ((b.map (F.l • transp F.R)).clock hst.le c).congr ?_ ?_
    · rw [heat_pull F (hp s hst), scale]
      rfl
    · intro r hr
      dsimp only
      rw [stokes_pull F (hp r hr.2), scale]
      rfl

theorem slide (h : Fresh ν v a b) (d : ℝ)
    (hsub : MapsTo (fun t => d + t) (Icc a' b') (Icc a b)) :
    Fresh ν (fun t => v (d + t)) a' b' := by
  simpa using h.zoom (a' := a') (b' := b') .refl d (by simpa using hsub)

theorem sub (h : Fresh ν v a b) (g : Fresh ν w a b) :
    Forced ν (fun t => v t - w t) (fun t => tensor (v t) - tensor (w t)) a b where
  smooth t ht := (h.smooth t ht).sub (g.smooth t ht)
  mild s hs t ht hst x := by
    refine ((h.mild s hs t ht hst x).sub (g.mild s hs t ht hst x)).congr ?_ ?_
    · rw [heat_sub_of_memLp (mul_pos h.pos (sub_pos.mpr hst)) le_top (h.mem hs) (g.mem hs)]
      rfl
    · intro r hr
      dsimp only
      have hr' : r ∈ Icc a b := ⟨hs.1.trans hr.1.le, hr.2.le.trans ht.2⟩
      rw [BoundedMild.stokes_sub (mul_pos h.pos (sub_pos.mpr hr.2)) (h.tensor_mem hr') (g.tensor_mem hr')]
      rfl

theorem mono (h : Fresh ν v a b) (hsub : Icc a' b' ⊆ Icc a b) :
    Fresh ν v a' b' := by
  simpa using h.slide (a' := a') (b' := b') 0 (fun _ ht => by simpa using hsub ht)

end Fresh
end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.GI.Parabolic

/-! ## Additional probe API -/

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.GI.Parabolic

open Set

variable {k : ℕ} {c C : ℝ}

lemma Estimates.mono (e : PhysicalRecovery.Parabolic.Estimates k c) (h : c ≤ C) : PhysicalRecovery.Parabolic.Estimates k C where
  gain {r ν v F a b β M} subj start speed t ht x := (e.gain subj start speed t ht x).weaken (by
    gcongr
    · exact (r.pos x).le
    · exact subj.nonneg)
  lip {r ν v F a b β M} subj jet {s t} hs ht x :=
    (e.lip subj jet hs ht x).weaken (by
      have := r.pos x
      have := subj.visc
      have := subj.nonneg
      gcongr)

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.GI.Parabolic

/-!
## Radii and budgets

For individual estimates we get a larger cap (inheriting a
lab-unit cap). In particular, at epoch `e` we can take `2^e`
times the usual maximal cap. This will pay for a discrepancy
at the floor.

Kernel constants are eventually covered by `credit`, whose
square (or any modest fixed power) is covered by `growth`.
-/

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.GI

open Set GI Analysis.AsymptoticField StableCascade.PhysicalCascade StableCascade.Calendar Parabolic
open BoundedMild (tensor)
open scoped ContDiff Analysis.VectorCalculus.FastVector Real

variable {p : GeoBudget}

@[local trop_rule] lemma d_rate (x) : Trop.Trigger (PhysicalRecovery.d x) (1 ≤ PhysicalRecovery.d x) := PhysicalRecovery.one_le_d x

@[local trop_rule] lemma hill_rate (p : PhysicalRecovery.Param) (x) : Trop.Trigger (p.hill x) (1 ≤ p.hill x) :=
  (PhysicalRecovery.one_le_d x).trans (p.d_le x)

@[local trop_rule] lemma frame_l (F : Frame) : Trop.Trigger F.l (0 < F.l) := F.pos

variable [Scale] {i : ℕ}

lemma one_le_sqrt (i) : 1 ≤ √(ratio i) :=
  Real.one_le_sqrt.mpr (one_le_scalePower (by unfold HarmonicTransfer.Ex.N; norm_num) i)

lemma one_le_cap (i a) : 1 ≤ cap i a := one_le_pow₀ (one_le_sqrt i)

def rad (p : GeoBudget) (i a : ℕ) : PhysicalRecovery.Radius :=
  ⟨0, p.B ^ 4, cap i a, pow_pos p.B_pos _,
    zero_lt_one.trans_le (one_le_cap i a)⟩

lemma rad_eq (p i a x) : rad p i a x = min (cap i a) (p.hill x) := by
  simp [PhysicalRecovery.Radius.eq, rad, PhysicalRecovery.Param.hill]

lemma rad_hill (p i a x) : rad p i a x ≤ p.hill x := by
  rw [rad_eq]
  exact min_le_right ..

@[local trop_rule] lemma one_rad (p i a x) :
    Trop.Trigger (rad p i a x) (1 ≤ rad p i a x) := by
  unfold Trop.Trigger
  rw [rad_eq]
  pay [one_le_cap i a]

variable [w : Params]

abbrev credit := cash 1131
abbrev width := 3 * maxAge

section Cost

variable [Calendar]

lemma cap_width (hp : Cost i p) : cap i width = p.R := by
  rw [cap, hp.R]
  unfold ratio scalePower
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Scale.pos i).le,
    ← Real.rpow_mul_natCast (Scale.pos i).le]
  congr 1
  unfold width maxAge Expo.portWidth Params.B
  push_cast
  ring

lemma rad_le (hp : Cost i p) {a} (ha : a ≤ width) (x) :
    rad p i a x ≤ p.R := by
  rw [rad_eq, ← cap_width hp]
  exact (min_le_left ..).trans (pow_le_pow_right₀ (one_le_sqrt i) ha)

lemma rad_core (hp : Cost i p) {a} (ha : a ≤ width) (x) :
    rad p i a x ≤ p.core x := by
  rw [p.core_eq]
  exact le_min (rad_le hp ha x) (rad_hill ..)

lemma full (hp : Cost i p) (x) : rad p i width x = p.core x := by
  rw [rad_eq, cap_width hp, p.core_eq]

end Cost

lemma budget_succ (i a) : budget i (a+1) = budget i a * growth i := by
  rw [budget, budget, pow_succ, mul_assoc]

@[local trop_rule] lemma lower (a) :
    Trop.Trigger (budget i a) (high 951.4 i ≤ budget i a) :=
  le_mul_of_one_le_right (scalePower_pos ..).le (one_le_pow₀ (one_le_scalePower (w.S_pos _).le i))

lemma ultimate [Separated w] : budget i width ≤ high 951.41 i := by
  rw [budget]
  unfold growth cash
  rw [← Pi.pow_apply, ← scalePower_mul_natCast]
  have : (width : ℝ) = 3 * (w.B 1120 + 1) := by
    simp [width, maxAge, Expo.portWidth, Params.B]
  rw [this]
  unfold high vpow
  rw [← Pi.mul_apply, ← scalePower_add]
  exact scalePower_mono (by separate) i

/-! ### Probe interface -/

class Probe (i : ℕ) : Prop where
  both : PhysicalRecovery.Parabolic.Estimates (m + 6) (credit i)

variable [Calendar] [Almanac] [Markers] [Cinema]

/-!
## Individual estimates

History in epoch coordinates solves the exact equation; inherits
a laboratory-unit cap and hence large-radius control as well.
-/

section

variable {h : History i} (hh : h.Good p)

include hh

theorem equation (e) : Fresh p.ν (h.U e) 0 (h.span e) := by
  set F := (h.base e).f
  have htime (t) : (h.base e).timeLab t = (h.base e).t + F.l ^ 2 * t := by
    rw [Epoch.timeLab, mul_comm]
  unfold History.U Epoch.rescale
  simp_rw [htime]
  have d := hh.regular.reg _ (hh.step (e + 1)).nonneg (hh.step e).reached
  rw [hh.step_time] at d
  exact (Fresh.of_drift p.ν_pos d).zoom F _ (fun t ht => by
    simpa only [htime] using (hh.trace e).mem ht)

lemma length (e : ℕ) : (h.base e).f.l * 2 ^ e ≤ 1 := by
  induction e with
  | zero =>
    rw [hh.base_zero, pow_zero, mul_one]; exact le_rfl
  | succ e ih =>
    rw [pow_succ]
    pay [ih, (hh.step e).shrinks, show 0 ≤ (2 : ℝ)^e by positivity]

variable {e : ℕ} {s t : ℝ}

theorem long (ht : t ∈ Icc 0 (h.span e)) {n : ℕ} (hn : n ≤ e) {r x} (hr : 0 < r)
    (hc : r ≤ p.R * 2 ^ n) (hx : r ≤ p.hill x) :
    JetBoundAt (m + 8) 1 r (h.U e t) x (high 950.05 i / r) := by
  rw [← hh.cost.k, ← hh.cost.J]
  refine (hh.trace e).jet_long ht hr ?_ hx
  pay [hr, hc, p.one_le_R, pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn, length hh e]

variable [Separated w] [Funded i]

-- The Funded instance is used by `bank` even where its proof term
-- does not need it.
omit [Funded i] in
theorem solo (ht : t ∈ Icc 0 (h.span e)) {a} (ha : a ≤ width) :
    PhysicalRecovery.Parabolic.Bound (m + 6) (rad p i a) (β i) (high 950.05 i) (h.U e t) := by
  intro x
  have j := (hh.trace e).jet ht ((rad p i a).pos x) (rad_core hh.cost ha x)
  rw [hh.cost.k, hh.cost.J] at j
  exact (j.order (by decide)).shrink (by bank [])

omit [Funded i] in
theorem solo_inc (hs : s ∈ Icc 0 (h.span e)) (ht : t ∈ Icc 0 (h.span e))
    {a} (ha : a ≤ width) (x) :
    JetBoundAt (m + 6) 1 (β i * rad p i a x) (h.U e t - h.U e s) x
      (high 950.05 i * |t - s| / rad p i a x ^ 3) := by
  have j := (hh.trace e).time hs ht ((rad p i a).pos x) (rad_core hh.cost ha x)
  rw [hh.cost.k, hh.cost.J] at j
  exact j.shrink (by bank [])

end

/-!
## Difference estimates from the test

Time regularity of a pair. Compares **equal** time increments,
possibly at shifted clocks (so one solves an exact new equation on
the common interval). Consequently also compares increments at
nearby rates.

This whole set of estimates is pre-improvement: useful for pricing
other quantities whether or not we eventually improve.
-/

section

variable {h g : History i} {e f a : ℕ} {σ t u : ℝ}

omit [Almanac] [Markers] [Cinema] in
lemma test_iff :
    Test p h e g f σ ↔
    ∀ t ∈ Icc 0 (min (h.span e) (g.span f)), ∀ a ≤ width,
      PhysicalRecovery.Parabolic.Bound (m + 6) (rad p i a) (β i) (σ * budget i a) (h.U e t - g.U f t) := by
  simp only [Test, PhysicalRecovery.Parabolic.Bound, rad_eq, width]

structure Checked (p : GeoBudget) (h : History i) (e : ℕ)
    (g : History i) (f : ℕ) (σ : ℝ) : Prop where
  left : h.Good p
  right : g.Good p
  pos : 0 < σ
  test : Test p h e g f σ

variable [Separated w] [Funded i]

theorem start (hh : h.Good p) (hg : g.Good p) (e f) :
    Test p h e g f 1 := by
  refine test_iff.mpr (fun t ht a ha x => ?_)
  obtain ⟨ht0, ht⟩ := ht
  obtain ⟨ht, hu⟩ := le_min_iff.mp ht
  exact ((solo hh ⟨ht0, ht⟩ ha x).sub (solo hg ⟨ht0, hu⟩ ha x)).weaken (by bank [])

namespace Checked

variable (c : Checked p h e g f σ)
include c

omit [Funded i] in
/-- Transfer the test jet to offset clocks; only a constant loss. -/
theorem offset (ht : t ∈ Icc 0 (h.span e)) (hu : u ∈ Icc 0 (g.span f))
    (gap : |t - u| ≤ σ * high 951.1 i) (ha : a ≤ width) :
    PhysicalRecovery.Parabolic.Bound (m + 6) (rad p i a) (β i) (8 * σ * budget i a) (h.U e t - g.U f u) := by
  intro x
  rcases le_total t u with le | le
  · have ht' : t ∈ Icc 0 (g.span f) := ⟨ht.1, le.trans hu.2⟩
    have j := test_iff.mp c.test t ⟨ht.1, le_min ht.2 ht'.2⟩ a ha x
    rw [← sub_add_sub_cancel _ (g.U f t)]
    exact (j.add (solo_inc c.right hu ht' ha x)).weaken (by
      bank [c.pos, gap, abs_nonneg (t-u)])
  · have hu' : u ∈ Icc 0 (h.span e) := ⟨hu.1, le.trans ht.2⟩
    have j := test_iff.mp c.test u ⟨hu.1, le_min hu'.2 hu.2⟩ a ha x
    rw [← sub_add_sub_cancel _ (h.U e u)]
    exact ((solo_inc c.left hu' ht ha x).add j).weaken (by
      bank [c.pos, gap, abs_nonneg (t-u)])

/-- Stress payment with a reserve for improvement. Though stress
involves full test cost, the small relative scale `β` gives credit. -/
theorem stress (ht : t ∈ Icc 0 (h.span e)) (hu : u ∈ Icc 0 (g.span f))
    (gap : |t - u| ≤ σ * high 951.1 i) (ha : a ≤ width) {M : ℝ}
    (hc : σ * budget i a / credit i ^ 3 ≤ M) (x) :
    JetBoundAt (m + 6) 1 (β i / 2 * rad p i a x) (tensor (h.U e t) - tensor (g.U f u)) x
      (M * p.ν / β i / rad p i a x ^ 2) := by
  have j := BoundedMild.tensor_gap (solo c.left ht ha x) (solo c.right hu ha x)
    (c.offset ht hu gap ha x)
  exact (j.shrink (by bank [])).weaken (by bank [c.pos, hc, c.left.cost.ν])

lemma offset_full (ht : t ∈ Icc 0 (h.span e)) (hu : u ∈ Icc 0 (g.span f))
    (gap : |t - u| ≤ σ * high 951.1 i) (x) :
    JetBoundAt (m + 6) 1 (rad p i width x) (h.U e t - g.U f u) x
      (σ * high 951.5 i / rad p i width x) := by
  have j := (c.offset ht hu gap le_rfl x).scale (show 1 ≤ high 951.3 i by bank [])
  exact (j.shrink (by bank [])).weaken (by bank [c.pos, ultimate (i := i)])

variable [Probe i]

/-- The joint increment: common time increment at the two starting points. -/
theorem joint (ht : t ∈ Icc 0 (h.span e)) (hu : u ∈ Icc 0 (g.span f))
    (gap : |t - u| ≤ σ * high 951.1 i) {L} (hL : 0 ≤ L)
    (htL : t + L ≤ h.span e) (huL : u + L ≤ g.span f) (x) :
    JetBoundAt (m + 4) 1 (rad p i width x)
      ((h.U e (t + L) - g.U f (u + L)) - (h.U e t - g.U f u)) x
      (σ * high 951.5 i * L / rad p i width x ^ 3) := by
  have l : MapsTo (fun s => t + s) (Icc 0 L) (Icc 0 (h.span e)) :=
    fun _ hs => ⟨add_nonneg ht.1 hs.1, (add_le_add le_rfl hs.2).trans htL⟩
  have r : MapsTo (fun s => u + s) (Icc 0 L) (Icc 0 (g.span f)) :=
    fun _ hs => ⟨add_nonneg hu.1 hs.1, (add_le_add le_rfl hs.2).trans huL⟩
  have g' (s) : |(t+s) - (u+s)| ≤ σ * high 951.1 i := by simpa using gap
  have subj : PhysicalRecovery.Parabolic.Subject (m + 6) (rad p i width) p.ν
      (fun s => h.U e (t+s) - g.U f (u+s))
      (fun s => tensor (h.U e (t+s)) - tensor (g.U f (u+s)))
      0 L (β i) (8 * σ * budget i width) := {
    toForced := ((equation c.left e).slide _ l).sub ((equation c.right f).slide _ r)
    visc := p.ν_pos
    pos := by bank []
    le := by bank []
    nonneg := by bank [c.pos]
    stress s hs := c.stress (l hs) (r hs) (g' s) le_rfl (by bank [c.pos])
  }
  have j := (Probe.both (i := i)).lip subj
    (fun s hs => c.offset (l hs) (r hs) (g' s) le_rfl)
    (left_mem_Icc.mpr hL) (right_mem_Icc.mpr hL) x
  rw [sub_zero, abs_of_nonneg hL, add_zero, add_zero] at j
  have j' := j.scale (show 1 ≤ high 951.3 i by bank [])
  exact (j'.shrink (by bank [])).weaken (by bank [c.pos, hL, c.left.cost.ν, ultimate (i := i)])

theorem pair : Pair p h e g f σ where
  jet ht hu gap x := by
    rw [← full c.left.cost]
    exact (c.offset_full ht hu gap x).weaken (by bank [c.pos])
  inc {t u t' u'} ht hu gap ht' hu' herr x := by
    rw [← full c.left.cost]
    let L := min (t' - t) (u' - u)
    have ht0 := sub_nonneg.mpr ht'.1
    have hL : 0 ≤ L := le_min ht0 (sub_nonneg.mpr hu'.1)
    have hl : L ≤ t' - t := min_le_left ..
    have htL : t + L ∈ Icc 0 (h.span e) :=
      ⟨add_nonneg ht.1 hL, (le_sub_iff_add_le'.mp hl).trans ht'.2⟩
    have huL : u + L ∈ Icc 0 (g.span f) :=
      ⟨add_nonneg hu.1 hL, (le_sub_iff_add_le'.mp (min_le_right ..)).trans hu'.2⟩
    have j := c.joint ht hu gap hL htL.2 huL.2 x
    have r := rad_core c.left.cost le_rfl x
    have rp := (rad p i width).pos x
    have jl := (c.left.trace e).time htL ⟨ht.1.trans ht'.1, ht'.2⟩ rp r
    have jr := (c.right.trace f).time huL ⟨hu.1.trans hu'.1, hu'.2⟩ rp r
    rw [c.left.cost.k, c.left.cost.J] at jl jr
    change JetBoundAt _ _ _ (h.U e _ - h.U e _) _ _ at jl
    change JetBoundAt _ _ _ (g.U f _ - g.U f _) _ _ at jr
    rw [sub_sub_sub_comm, ← sub_add_sub_cancel _ (h.U e (t + L) - g.U f (u + L)),
      sub_sub_sub_comm (h.U e t')]
    refine (((jl.sub jr).order (by decide)).add j).weaken ?_
    have rem (a b : ℝ) : |a - min a b| ≤ |a - b| := by
      rcases le_total a b with h | h
      · rw [min_eq_left h, sub_self, abs_zero]
        exact abs_nonneg _
      · exact le_of_eq (by rw [min_eq_right h])
    have el : |t' - t - L| ≤ _ := (rem _ _).trans herr
    have er : |u' - u - L| ≤ σ * high 951.1 i * (t' - t) := by
      rw [abs_sub_comm] at herr
      unfold L
      rw [min_comm]
      exact (rem _ _).trans herr
    rw [sub_add_eq_sub_sub, sub_add_eq_sub_sub]
    bank [c.pos, el, er, ht0, hL, hl]

end Checked

end

/-!
## Seams of charts

Carry velocity difference jets across a seam. The radius with a
**given** cap in new coordinates fits, after scaling, under the
radius with **next smaller** cap in old coordinates. Thus we can pay
for the seam with a gain. (At the smallest cap, uniform radius 1,
we gain directly from the scale shift.)

A frame discrepancy can cost an unbounded displacement on the
global domain. For this we exploit stronger individual estimates out
to the growing cap (`long`): either we have the full spatial weight
for the displacement, or we have so much absolute savings compared
to the test that we even cover discrepancy at its floor.
-/

section

variable {h g : History i} {e f a : ℕ} {σ : ℝ}

variable [Separated w] [Funded i]

omit [Separated w] [Funded i] in
lemma hill_step (hh : h.Good p) (e x) :
    (h.out e).l * p.hill x ≤ p.hill ((h.out e).space x) := by
  have hc : dist (h.out e).c Frame.refl.c ≤ p.B ^ 3 * Frame.refl.l := by
    simpa [History.out] using (hh.rig e).shift
  have step := p.shift_le (hh.rig e).half hc ((h.out e).space x)
  rw [Frame.dist_space_center] at step
  rw [PhysicalRecovery.Param.hill, mul_add, mul_comm _ (p.B ^ 4)]
  simpa [PhysicalRecovery.Param.hill] using step

lemma smaller (hh : h.Good p) (e x a) :
    ∃ b ≤ a,
      (h.out e).l * rad p i a x ≤ rad p i b ((h.out e).space x) ∧
      (h.out e).l * (budget i b / rad p i b ((h.out e).space x)) ≤
        budget i a / rad p i a x / growth i := by
  have hl := (hh.out_len e).2
  have hc : rad p i a x ≤ cap i a := (rad p i a).le_cap x
  cases a with
  | zero =>
    rw [cap, pow_zero] at hc
    exact ⟨0, le_rfl, by bank [hc, hl], by bank [hc, hl]⟩
  | succ a =>
    rw [cap, pow_succ] at hc
    change _ ≤ cap i a * √(ratio i) at hc
    have r : (h.out e).l * rad p i (a+1) x ≤ rad p i a ((h.out e).space x) := by
      rw [rad_eq _ _ a]
      bank [hc, hl, hill_step hh e x, rad_hill p i (a+1) x, one_le_cap i a]
    exact ⟨a, Nat.le_succ _, r, by bank [r, budget_succ i a]⟩

namespace Checked

variable (c : Checked p h e g f σ) {x : R3}

include c
local notation "F" => h.out e
local notation "G" => g.out f
local notation "v" => h.U e (h.span e)
local notation "w₀" => g.U f (g.span f)

/-- Taking only the change of velocity, not frame, earns
essentially the full growth step. -/
lemma carry
    (span : |h.span e - g.span f| ≤ σ / high 951.05 i) (ha : a ≤ width) (x) :
    JetBoundAt (m + 6) 1 (β i * rad p i a x) ((F).pull v - (F).pull w₀) x
      (8 * σ * budget i a / rad p i a x / growth i) := by
  rw [← Frame.pull_sub]
  obtain ⟨b, hb, hr, gain⟩ := smaller c.left e x a
  have j := c.offset (show h.span e ∈ _ from c.left.time_mem _ le_rfl)
    (show g.span f ∈ _ from c.right.time_mem _ le_rfl)
    (span.trans (by bank [c.pos])) (hb.trans ha) ((F).space x)
  exact ((F).jet_pull (j.shrink (by bank [hr]))).weaken (by bank [gain, c.pos])

lemma turn
    (seam : Locks F G (σ / high 951.05 i))
    (le : σ ≤ 1)
    (near : p.hill x ≤ p.R * 2 ^ min e f) :
    JetBoundAt (m + 6) 1 (β i * rad p i a x) ((F).pull w₀ - (G).pull w₀) x
      (σ * high 951.2 i / rad p i a x) := by
  let s := (F).l * p.hill x / 2
  have dx : 1 + ‖x‖ ≤ p.hill x := p.d_le x
  have seg : segment ℝ ((G).space x) ((F).space x) ⊆ Metric.closedBall ((F).space x) s := by
    apply (convex_closedBall ..).segment_subset
    · rw [Metric.mem_closedBall', dist_eq_norm]
      exact (seam.space_gap x).trans (by bank [le, c.pos, dx])
    · exact Metric.mem_closedBall_self (by bank [])
  have js : JetBoundOn (m + 6 + 1) 1 s w₀ (segment ℝ ((G).space x) ((F).space x))
      (high 950.05 i / s) := by
    intro y hy
    have yd := Metric.mem_closedBall'.mp (seg hy)
    rw [dist_eq_norm] at yd
    apply JetBoundAt.order (k := m + 8) _ (by decide)
    refine long c.right (c.right.time_mem f le_rfl) (min_le_right e f) (by bank []) ?_ ?_
    · pay [near, show (F).l ≤ 1 / 2 from (c.left.rig e).half]
    · have h := hill_step c.left e x
      dsimp [s, PhysicalRecovery.Param.hill] at *
      linear_combination h + yd + norm_le_norm_sub_add ((F).space x) y
  have l₁ := (c.left.out_len e).1
  have l₂ := (c.right.out_len f).2
  have rh := rad_hill p i a x
  refine (seam.jet_pull_sub (by bank []) (by bank []) (by bank [rh])
    (by bank [rh, l₁, l₂]) js).weaken ?_
  have k : (((m + 6 : ℕ) : ℝ) + 1) = 1000007 := by norm_num [m]
  rw [k]
  bank [c.pos, dx, rh]

/-- Initial improvement for the next epoch. -/
theorem seed
    (floor : 1 / (2 : ℝ) ^ min e f ≤ σ)
    (le : σ ≤ 1)
    (seam : Locks F G (σ / high 951.05 i))
    (span : |h.span e - g.span f| ≤ σ / high 951.05 i)
    (ha : a ≤ width) :
    PhysicalRecovery.Parabolic.Bound (m + 6) (rad p i a) (β i) (σ * budget i a / credit i ^ 5)
      (h.U (e+1) 0 - g.U (f+1) 0) := by
  intro x
  rcases le_total (p.hill x) (p.R * 2 ^ min e f) with near | far
  · rw [c.left.U_out, c.right.U_out, ← sub_add_sub_cancel _ ((F).pull w₀)]
    exact ((c.carry span ha x).add (c.turn seam le near)).weaken (by bank [c.pos])
  · -- Beyond shared range of full decay; both individually cheap enough.
    have two : (1:ℝ) ≤ 2 ^ min e f := one_le_pow₀ (by norm_num)
    have pos : 0 < p.R * 2 ^ min e f := by pay [p.one_le_R, two]
    have jl := long c.left (left_mem_Icc.mpr (c.left.time_mem (e+1) le_rfl).1)
      (show min e f ≤ _ by omega) pos le_rfl far
    have jr := long c.right (left_mem_Icc.mpr (c.right.time_mem (f+1) le_rfl).1)
      (show min e f ≤ _ by omega) pos le_rfl far
    have r := rad_le c.left.cost ha x
    exact (((jl.sub jr).order (by decide)).shrink (by bank [r, two])).weaken
      (by bank [floor, c.pos, r, two])

end Checked
end

/-!
## Improving the difference test

Within one epoch, knowing improved entrance-time jets and velocity
recovery at knots. First improve speed everywhere (far from the
origin the knot estimates are not needed), then use the parabolic
estimates on the difference.
-/

section

variable {h g : History i} {e f a : ℕ} {σ t : ℝ}

variable [Separated w] [Funded i]

lemma finely (hh : h.Good p) (ht : t ∈ Icc 0 (h.span e)) :
    ∃ j ≤ K i, h.time e j ≤ t ∧ t - h.time e j ≤ 1 / high 952 i := by
  rcases ht.2.eq_or_lt with rfl|hlt
  · exact ⟨_, le_rfl, le_rfl, (sub_self _).trans_le (by bank [])⟩
  obtain ⟨j, hj, hjt, hlt⟩ := mem_iUnion₂.mp (Ico_subset_biUnion_Ico (K i) (h.time e)
    (show t ∈ Ico _ _ from ⟨by simpa using ht.1, hlt⟩))
  rw [h.time_succ] at hlt
  have hj' := (Finset.mem_range.mp hj).le
  exact ⟨j, hj', hjt, (sub_le_iff_le_add'.mpr hlt.le).trans
    ((hh.mesh e hj').trans (by rw [hh.cost.Lmesh]; bank []))⟩

namespace Checked

variable [Probe i] (c : Checked p h e g f σ)
include c

/-- Cost to propagate an improved speed bound forward over a
short-enough interval (which can be a full epoch). -/
lemma propagate (ha : a ≤ width)
    (ht : t ∈ Icc 0 (min (h.span e) (g.span f)))
    {x} {s} (hs : s ∈ Icc 0 t)
    (short : t - s ≤ rad p i width x ^ 2 / high 952 i)
    (good : ‖h.U e s x - g.U f s x‖ ≤ σ * budget i a / credit i ^ 5 / rad p i a x) :
    ‖h.U e t x - g.U f t x‖ ≤ σ * budget i a / credit i ^ 3 / rad p i a x := by
  have hstep : 0 ≤ t - s := sub_nonneg.mpr hs.2
  obtain ⟨hl, hr⟩ := le_min_iff.mp ht.2
  have j := c.joint ⟨hs.1, hs.2.trans hl⟩ ⟨hs.1, hs.2.trans hr⟩
    (by rw [sub_self, abs_zero]; bank [c.pos]) hstep (by simpa) (by simpa) x
  rw [add_sub_cancel] at j
  have scale : rad p i a x ≤ rad p i width x := by
    exact (rad_core c.left.cost ha x).trans_eq (full c.left.cost x).symm
  exact (norm_le_norm_sub_add _ (h.U e s x - g.U f s x)).trans
    ((add_le_add j.norm_le good).trans (by bank [short, hstep, c.pos, scale]))

lemma speed_gain
    (clock : ∀ j ≤ K i, |h.time e j - g.time f j| ≤ σ / high 951.05 i)
    (recovered : Recovered h e g f σ)
    (ha : a ≤ width)
    (seed : PhysicalRecovery.Parabolic.Bound (m + 6) (rad p i a) (β i) (σ * budget i a / credit i ^ 5)
      (h.U e 0 - g.U f 0))
    (ht : t ∈ Icc 0 (min (h.span e) (g.span f))) (x) :
    ‖h.U e t x - g.U f t x‖ ≤ σ * budget i a / credit i ^ 3 / rad p i a x := by
  obtain ⟨hl, hr⟩ := le_min_iff.mp ht.2
  rcases le_total (big 1106 i) (PhysicalRecovery.d x) with far | near
  · have full : big 1106 i ≤ rad p i width x := by
      rw [rad_eq, cap_width c.left.cost, c.left.cost.R]
      exact le_min (by bank []) (far.trans (p.d_le x))
    have short := hl.trans (c.left.span e).2
    exact c.propagate ha ht ⟨le_rfl, ht.1⟩
      (by rw [sub_zero]; bank [short, full, ht.1]) (seed x).norm_le
  · obtain ⟨j, hj, hjt, short⟩ := finely c.left ⟨ht.1, hl⟩
    have hj0 := (c.left.time_mem e hj).1
    refine c.propagate ha ht ⟨hj0, hjt⟩ (short.trans (by bank [])) ?_
    have inc := solo_inc c.right ⟨hj0, hjt.trans hr⟩ (c.right.time_mem f hj) ha x
    rw [abs_sub_comm] at inc
    have ratio : rad p i a x ≤ high 950 i * PhysicalRecovery.d x := (rad_hill ..).trans (by
      unfold PhysicalRecovery.Param.hill PhysicalRecovery.d; rw [c.left.cost.B]; bank [])
    exact (norm_sub_le_norm_sub_add_norm_sub _ (g.U f (g.time f j) x) _).trans
      ((add_le_add (recovered j hj x near) inc.norm_le).trans
        (by bank [ratio, c.pos, clock j hj]))

theorem improve
    (clock : ∀ j ≤ K i, |h.time e j - g.time f j| ≤ σ / high 951.05 i)
    (recovered : Recovered h e g f σ)
    (seed : ∀ a ≤ width, PhysicalRecovery.Parabolic.Bound (m + 6) (rad p i a) (β i)
      (σ * budget i a / credit i ^ 5) (h.U e 0 - g.U f 0)) :
    Test p h e g f (σ / 2) := by
  refine test_iff.mpr (fun t ht a ha => ?_)
  have subj : PhysicalRecovery.Parabolic.Subject (m + 6) (rad p i a) p.ν (fun t => h.U e t - g.U f t)
      (fun t => tensor (h.U e t) - tensor (g.U f t))
      0 (min (h.span e) (g.span f)) (β i) (σ * budget i a / credit i ^ 3) := {
    toForced := Fresh.sub
      ((equation c.left e).mono (Icc_subset_Icc_right (min_le_left ..)))
      ((equation c.right f).mono (Icc_subset_Icc_right (min_le_right ..)))
    visc := p.ν_pos
    pos := by bank []
    le := by bank []
    nonneg := by bank [c.pos]
    stress s hs := by
      obtain ⟨l, r⟩ := le_min_iff.mp hs.2
      exact c.stress ⟨hs.1, l⟩ ⟨hs.1, r⟩ (by rw [sub_self, abs_zero]; bank [c.pos]) ha le_rfl
  }
  have j := (Probe.both (i := i)).gain subj
    (fun x => (seed a ha x).weaken (by bank [c.pos]))
    (fun _ hs => c.speed_gain clock recovered ha (seed a ha) hs)
  exact fun x => (j t ht x).weaken (by bank [c.pos])

end Checked
end

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.GI

/-!
## Velocity estimates at common parameters
-/

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.GI

open GI Analysis.AsymptoticField StableCascade.PhysicalCascade

theorem proved [Scale] [w : Params] [Calendar] [Almanac] [Markers] [Cinema]
    [Separated w] {i : ℕ} [Funded i] [Probe i] :
    Spec i where
  start hh hg := start hh hg
  pair hh hg pos test := Checked.pair ⟨hh, hg, pos, test⟩
  improve {p h g e f σ} hh hg floor le prev seam span test clock recovered := by
    have pos : 0 < σ := lt_of_lt_of_le (by positivity) floor
    exact Checked.improve ⟨hh, hg, pos, test⟩ clock recovered
      (fun _ => Checked.seed ⟨hh, hg, pos, prev⟩ floor le seam span)

theorem probes [Scale] [w : Params] : Ev i, Probe i := by
  obtain ⟨D, _, both⟩ := PhysicalRecovery.parabolic_estimates (m + 6) (by decide)
  filter_upwards [holds_le_scalePower (w.S_pos 1131) D] with i d
  exact ⟨Parabolic.Estimates.mono both d⟩

public theorem agreement : WStep (Calendar Almanac Markers Cinema) (: Applies) := by
  filter_upwards [eventually_isSeparated] with w _
  intros
  constructor
  filter_upwards [eventually_funded, probes] with i _ _
  exact proved

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.GI
