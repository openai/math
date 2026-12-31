module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Donation.Tide

/-!
# Assembling the donation

An incoming transfer (with wash). Then as many mark-and-erase
moves as there are low-order bits to clear.
-/

open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.NormEstimates
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set Metric
open scoped ContDiff Topology

namespace VorticityPreparation.LocalizedVorticity.Donation
open scoped FastNormed FastVector

namespace DonationParameters

open scoped Finance Rent

open Moving Lens
open Wash (Grid)

/-!
## Transfer to the recipient

Use the paired long slide, with small phase width in the donation
axial shear, and splice in short displacements changing its phase
conditionally. The two transverse conditions are on different
axes. On wires this gives axial transfer and no other net shift.

For contamination: a backward path ending at a retained test
point, starting outside the original clean ball, requires *both*
a firing of the short middle yaw (else even through the
non-explicit transition of the paired slide we have good
cancellation), *and* a firing of the axial shear. Moreover, the
one-sided axial direction of the shear means this dirt stops
well short of the right edge of the corridor.
-/

section

abbrev offset (b : DonationParameters) := b.N ^ (-0.01 : ℝ)
abbrev halfGap (b : DonationParameters) := b.offset / 2
abbrev tickle (b : DonationParameters) := b.band * b.offset
abbrev shift (b : DonationParameters) : R3 := b.tickle • unitVec 1

/-- The long slide S and the tickle J. -/
structure Pair (b : DonationParameters) (S J : R3 ≃ R3) (f : ℝ → ℝ) : Prop where
  tick : b.Catch (fun x => x 2 / b.band) b.halfGap b.tickle 1 J
  bump : Bump b.halfGap b.T f
  still : b.Still S
  out : Carry.Runs b.p b.r b.T b.band S
  ret : Carry.Runs b.p b.r b.T b.band S.symm
  pull (x) : ‖x‖ ≤ 0.03 * b.T →
    S.symm x = x - f (x 1 / b.band) • unitVec 0

variable {b : DonationParameters} [b.Funds]

theorem shift_norm : ‖b.shift‖ = b.tickle := by
  rw [shift, norm_smul, Real.norm_of_nonneg (by pay), norm_unitVec, mul_one]

theorem pair : ∃ S J f, b.Pair S J f := by
  obtain ⟨J, j⟩ := latch (b := b) (i := 2) (j := 1) (d := b.tickle) (w := b.halfGap)
    (p := b.band) ⟨by pay, by pay⟩ ⟨by pay, by pay⟩ (by decide) ⟨by pay, by pay⟩ 0
  simp only [zero_add] at j
  obtain ⟨f, h⟩ := bump (w := b.halfGap) (p := b.T) ⟨by pay, by pay⟩ (by pay)
  obtain ⟨O, det, u, v⟩ := align (a := 0) (b := 1) (by decide)
  have pat : Carry.Pattern b.p b.r b.T b.band O f := by
    refine ⟨⟨by pay, by pay⟩, det, h.per, fun n x =>
      ((h.jet n x).shrink (by pay)).weaken (by pay), fun x => ?_⟩
    rw [abs_of_nonneg (h.val x).1]
    exact (h.val x).2.trans (by pay)
  obtain ⟨S, s, t⟩ := (Funds.twin (b := b)) pat b.T ⟨by pay, le_rfl⟩
  refine ⟨S, J, f, j, h, fun x hx hx' => s.quiet x (hx.trans (by pay)) (by rwa [v]),
    s.toRuns, t.toRuns, fun x hx => ?_⟩
  rw [t.donor x (hx.trans (by pay)), v, u, Pi.neg_apply, neg_smul, sub_eq_add_neg]
  rw [v]
  exact (le_abs_self _).trans ((PiLp.norm_apply_le ..).trans hx)

namespace Pair

variable {S J : R3 ≃ R3} {f : ℝ → ℝ} (h : b.Pair S J f)
include h

theorem slot {x} (hx : b.Slot x) :
    b.Line S (b.source x) x ∧
      b.Line J x (x + b.shift) ∧
      b.Line S.symm (x + b.shift) (x + b.shift) := by
  have phase (i) : ∃ k : ℤ, ∀ {e : R3}, ‖e‖ ≤ buffer b.p →
      |(x + e) i / b.band - k| ≤ b.halfGap / 2 := by
    obtain ⟨k, eq⟩ := hx.band i
    refine ⟨k, fun {e} he => ?_⟩
    rw [PiLp.add_apply, add_div, eq, mul_div_cancel_left₀ _ (by pay),
      add_sub_cancel_left, abs_div, abs_of_pos (by pay : 0 < b.band)]
    pay [show |e i| ≤ buffer b.p from (PiLp.norm_apply_le ..).trans he]
  obtain ⟨k, hk⟩ := phase 1
  obtain ⟨j, hj⟩ := phase 2
  have a : ‖x‖ ≤ 2 * b.T := by pay [hx.small]
  have d : ‖x + b.shift‖ ≤ 2 * b.T :=
    (norm_add_le ..).trans (by pay [shift_norm (b := b), hx.small])
  refine ⟨⟨hx.near, a, fun e he => ?_⟩, ⟨a, d, fun e he => ?_⟩, d, d, fun e he => ?_⟩
  · rw [← Equiv.eq_symm_apply,
      h.pull _ ((norm_add_le ..).trans (by pay [hx.small, he])), h.bump.high k (hk he)]
    unfold source; abel
  · rw [h.tick.high j (hj he) ((norm_add_le ..).trans (by pay [hx.small, he]))]
    exact add_right_comm ..
  · have r : ‖x + b.shift + e‖ ≤ 0.03 * b.T := (norm_add_le ..).trans
      (by pay [norm_add_le x b.shift, shift_norm (b := b), hx.small, he])
    rw [h.pull _ r, h.bump.low, zero_smul, sub_zero]
    refine trough (k := k) (δ := b.offset) (by pay) le_rfl ?_
    rw [add_right_comm x, PiLp.add_apply, add_div,
      show b.shift 1 / b.band = b.offset by
        simp [shift, tickle, mul_div_cancel_left₀ _ (by pay : b.band ≠ 0)],
      add_sub_add_right_eq_sub]
    exact (hk he).trans (by pay)

theorem swing (p) : ‖J p - p‖ ≤ b.mesh / 10000 :=
  (h.tick.swing p).trans (by pay)

theorem slope {p q} (hp : ‖p‖ ≤ b.r.aperture)
    (hq : ‖q‖ ≤ b.r.aperture) (d : ‖p - q‖ ≤ 4 * fuzz b.p) :
    ‖S.symm p - S.symm q‖ ≤ b.T / 1000 :=
  ((convex_closedBall (0 : R3) b.r.aperture).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => h.ret.diff x)
    (fun x hx => h.ret.slope _ (mem_closedBall_zero_iff.mp hx))
    (mem_closedBall_zero_iff.mpr hq) (mem_closedBall_zero_iff.mpr hp)).trans
      (by pay [d])

/-- If the middle yaw fires, its location forces us into the
both-ways explicit donor band. Perturbed paths can be used directly:
the fuzz and tickle errors are small enough on the **mesh** scale. -/
theorem trace {z p q x y}
    (active : J p ≠ p)
    (inlet : ‖x - S.symm z‖ ≤ fuzz b.p) (dz : ‖z - p‖ ≤ 2 * fuzz b.p)
    (dq : ‖J p - q‖ ≤ 2 * fuzz b.p)
    (outlet : ‖y - S.symm q‖ ≤ b.mesh / 1000) (dirty : ¬ b.Initial x) :
    b.Trace 0 y := by
  have small : ‖p‖ ≤ 0.01 * b.T := le_of_not_gt fun h0 => active (h.tick.far p h0)
  have dp := trail (flip dq) (h.swing p)
  have hz : ‖z‖ ≤ 0.03 * b.T := by pay [chain_norm dz, small]
  have hq : ‖q‖ ≤ 0.02 * b.T := by pay [chain_norm dp, small]
  rw [h.pull _ hz] at inlet
  rw [h.pull _ (hq.trans (by pay))] at outlet
  have fires : f (z 1 / b.band) ≠ 0 := by
    intro e
    rw [e, zero_smul, sub_zero] at inlet
    exact dirty ((chain_norm inlet).trans (by pay [hz]))
  have agreement (i) (ne : i ≠ 0) : |y i - q i| ≤ b.mesh / 1000 := by
    simpa [ne] using axis outlet i
  have lane {v} (lat : LatticePoint b.mesh v) (cube : y ∈ Wash.Cube b.mesh v)
      (i) (ne : i ≠ 0) : Grid b.band (v i) := by
    have probe : ∃ a : ℝ, |p i - a| ≤ 2 * fuzz b.p ∧
        ¬ ∀ k : ℤ, b.halfGap ≤ |a / b.band - k| := by
      fin_cases i
      · contradiction
      · exact ⟨z 1, axis (flip dz) 1, fun miss => fires (h.bump.low miss)⟩
      · exact ⟨p 2, show |p 2 - p 2| ≤ _ by rw [sub_self, abs_zero]; pay,
          fun miss => active (h.tick.low _ miss)⟩
    obtain ⟨a, d, n⟩ := probe
    push Not at n
    obtain ⟨k, hk⟩ := n
    rw [div_sub' (by pay), abs_div, abs_of_pos (by pay : 0 < b.band),
      div_lt_iff₀ (by pay)] at hk
    refine ⟨k, capture lat cube ?_ ?_⟩
    · exact Grid.of_double ⟨k, rfl⟩
    · exact (join (agreement i ne) (join (axis dp i) (join d hk.le))).trans (by pay)
  have tiny : b.mesh / 1000 ≤ 0.01 * b.T := by pay
  refine ⟨fun i => ?_, fun lat cube => ⟨lane lat cube, fun _ i => ?_⟩⟩
  · have mono : 0 ≤ (f (q 1 / b.band) • unitVec 0 : R3) i := by
      rcases eq_or_ne i 0 with rfl | ne
      · simpa using (h.bump.val (q 1 / b.band)).1
      · simp [ne]
    -- No drift to the right.
    refine (sub_le_iff_le_add.mp (abs_le.mp (axis outlet i)).2).trans ?_
    refine (add_le_add tiny ((sub_le_self _ mono).trans ((le_abs_self _).trans
      ((PiLp.norm_apply_le q i).trans hq)))).trans_eq ?_
    ring
  · simpa [Grid, stride] using lat.grid i

theorem back {z p q x y}
    (inlet : ‖x - S.symm z‖ ≤ fuzz b.p) (dz : ‖z - p‖ ≤ 2 * fuzz b.p)
    (dq : ‖J p - q‖ ≤ 2 * fuzz b.p)
    (outlet : ‖y - S.symm q‖ ≤ b.mesh / 1000) (scope : ‖q‖ ≤ 0.9 * b.r.scope)
    (good : b.Off 1 (b.Trace 0) y) : b.Initial x := by
  by_cases active : J p = p
  · rw [active] at dq
    have d := trail dz dq
    have hz : ‖z‖ ≤ b.r.aperture := by pay [chain_norm d, scope]
    have m := h.slope hz (show ‖q‖ ≤ b.r.aperture by pay [scope]) (by linarith only [d])
    have t : ‖x - y‖ ≤ 0.03 * b.T := (trail inlet (trail m (flip outlet))).trans (by pay)
    exact (chain_norm t).trans (by linarith only [box_norm good.1])
  by_contra bad
  exact good.2 (h.trace active inlet dz dq outlet bad)

theorem path {u v w t : Word} (a : b.Hop S u) (j : b.Hop J v)
    (c : b.Hop S.symm w) (d : b.Hop J.symm t) :
    b.Path 0 b.Initial (b.Off 1 (b.Trace 0)) (((u.seq v).seq w).seq t) := by
  have len : (((u.seq v).seq w).seq t).len ≤ 32 :=
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add a.len j.len) c.len) d.len).trans (by decide)
  refine ⟨len, ?_, ?_⟩
  · intro y good
    have hy := box_norm good.1
    rw [Word.Clear]
    apply d.passes good.near
    rintro y₃ ⟨r, hr, hy'⟩
    have sw := h.swing (J.symm r)
    rw [J.apply_symm_apply] at sw
    have path := trail hy' (trail (flip sw) (flip hr))
    rw [Word.Clear]
    apply c.passes (by pay [chain_norm (flip path), hy])
    rintro y₂ ⟨q, hq, h₃⟩
    have outlet : ‖y - S.symm q‖ ≤ b.mesh / 1000 := (trail path h₃).trans (by pay)
    have q0 := chain_norm (flip outlet)
    have m := h.out.disp (S.symm q) (by pay [q0, hy])
    rw [S.apply_symm_apply] at m
    have small {z} (hz : ‖z - q‖ ≤ b.T) : ‖z‖ ≤ 0.9 * b.r.scope :=
      (chain_norm (trail hz m)).trans (by
        have h0 : b.T + ‖S.symm q‖ ≤ 0.4 * b.r.scope := by pay [q0, hy]
        linarith only [h0])
    rw [Word.Clear]
    apply j.passes (small (hq.trans (by pay)))
    intro y₁ s
    apply a.passes (small ((trail (h.tick.toLocal.near s) hq).trans (by pay)))
    obtain ⟨p, h₁, h₂⟩ := s
    rintro x ⟨m, hx, s⟩
    exact h.back (z := S m) (p := p) (by simpa)
      (by rw [two_mul]; exact trail (flip s) h₁) (by rw [two_mul]; exact trail (flip h₂) hq)
      outlet (small (by rw [sub_self, norm_zero]; pay)) good
  · intro y hy
    have sa := h.still.line hy
    have sj := h.tick.toLocal.still.line hy
    exact clean len hy ⟨y, ⟨y, ⟨y, a.ferry sa, j.ferry sj⟩, c.ferry sa.rev⟩, d.ferry sj.rev⟩

theorem go {a d} (len : Book.Length b.c (d - a)) :
    ∃ w, Speaks b.p b.r w a d ∧
      b.Path 0 b.Initial (b.Off 1 (b.Trace 0)) w ∧
      ∀ x, b.Slot x → w.Guide b.p (b.source x) x := by
  have time {u v : ℝ} (eq : v - u = (d - a) / 4) : b.Time (v - u) := by
    rw [eq]; constructor <;> pay [len.1, len.2]
  let m := (d - a) / 4
  obtain ⟨_, p₁, a₁⟩ := launch_twin h.out h.ret
    (time (u := a) (v := a + m) (by unfold m; ring))
  obtain ⟨_, p₂, a₂⟩ := h.tick.toLocal.launch
    (time (u := a + m) (v := a + 2 * m) (by unfold m; ring))
  obtain ⟨_, p₃, a₃⟩ := launch_twin h.ret h.out
    (time (u := a + 2 * m) (v := a + 3 * m) (by unfold m; ring))
  obtain ⟨_, p₄, a₄⟩ := h.tick.toLocal.symm.launch
    (time (u := a + 3 * m) (v := d) (by unfold m; ring))
  refine ⟨_, chain (chain (chain p₁ p₂) p₃) p₄, h.path a₁ a₂ a₃ a₄, fun x hx => ?_⟩
  obtain ⟨g, j, t⟩ := h.slot hx
  exact ⟨_, ⟨_, ⟨_, a₁.ferry g, a₂.ferry j⟩, a₃.ferry t⟩, a₄.ferry j.rev⟩

end Pair

end

/-!
## Marking the contaminants for erasure

Use an address phase with a little detuning to read one low-order
bit (lower bits already zero), across a transverse lane.

The Mark concerns possible contaminants, not the actual wires:
the latter live where we do not mark at any level.
-/

namespace Mark

def side (i : Fin 3) : Fin 3 := if i = 1 then 2 else 1

abbrev throw (b : DonationParameters) (i : Fin 3) : R3 := b.band • unitVec (side i)

def tuning (b : DonationParameters) (n : ℕ) := b.mesh / (1 + (2 ^ (n + 1))⁻¹)

def phase (b : DonationParameters) (n i) (x : R3) := 1 / 2 + x i / tuning b n

abbrev Marked (b : DonationParameters) (n i Y) :=
  b.Catch (phase b n i) (1 / 4) b.band (side i) Y

variable {b : DonationParameters} [b.Funds] {n : ℕ} {i : Fin 3}

theorem tune : b.mesh / 2 ≤ tuning b n ∧ tuning b n ≤ b.mesh := by
  unfold tuning
  have h : 1 ≤ (2 : ℝ) ^ (n + 1) := one_le_pow₀ (by norm_num)
  have hh : 0 ≤ ((2 : ℝ) ^ (n + 1))⁻¹ := by positivity
  have h2 := inv_le_one_of_one_le₀ h
  constructor
  · exact div_le_div_of_nonneg_left (by pay) (by positivity) (by linarith)
  · exact div_le_self (by pay) (le_add_of_nonneg_right hh)

theorem size : ‖throw b i‖ = b.band := by
  rw [throw, norm_smul, Real.norm_of_nonneg (by pay), norm_unitVec, mul_one]

theorem select (n i) : ∃ Y, Marked b n i Y := by
  have t := tune (b := b) (n := n)
  exact latch ⟨by pay [t], by pay [t]⟩ ⟨by pay, by pay⟩
    (by fin_cases i <;> decide) ⟨by pay, le_rfl⟩ _

variable {v : R3}

theorem stable {e} (he : ‖e‖ ≤ buffer b.p) :
    |phase b n i (v + e) - phase b n i v| ≤ 1 / 8 := by
  have h : |e i| ≤ ‖e‖ := PiLp.norm_apply_le e i
  rw [phase, phase, add_sub_add_left_eq_sub, PiLp.add_apply, add_div, add_sub_cancel_left,
    abs_div]
  obtain ⟨lo, -⟩ := tune (b := b) (n := n)
  rw [abs_of_pos (by pay [lo] : 0 < tuning b n)]
  pay [h, he, lo]

theorem stride_pos : 0 < b.stride n := mul_pos (by pay) (by positivity)

omit [b.Funds] in
theorem detune : phase b n i v =
    1 / 2 + v i / b.mesh + v i / b.stride (n + 1) := by
  rw [phase, tuning, stride]
  field_simp
  ring

theorem miss {Y} (h : Marked b n i Y)
    (low : Grid (b.stride (n + 1)) (v i)) (small : ‖v‖ ≤ b.W) :
    b.Line Y v v := by
  have near : ‖v‖ ≤ 2 * b.T := by pay [small]
  refine ⟨near, near, fun e he => h.low _ ?_⟩
  obtain ⟨r, hr⟩ := mesh_of low
  obtain ⟨s, hs⟩ := low
  have eq : phase b n i v = ((r + s : ℤ) : ℝ) + 1 / 2 := by
    rw [detune, (div_eq_iff (by pay)).mpr (hr.trans (mul_comm ..)),
      (div_eq_iff stride_pos.ne').mpr (hs.trans (mul_comm ..))]
    push_cast; ring
  exact trough le_rfl (by norm_num) (by rw [← eq]; exact (stable he).trans (by norm_num))

theorem hit {Y} (h : Marked b n i Y)
    (low : Grid (b.stride n) (v i))
    (odd : ¬ Grid (b.stride (n + 1)) (v i)) (small : ‖v‖ ≤ b.W) :
    b.Line Y v (v + throw b i) := by
  refine ⟨by pay [small], (norm_add_le ..).trans (by pay [small, size (b := b) (i := i)]),
    fun e he => ?_⟩
  obtain ⟨r, hr⟩ := mesh_of low
  obtain ⟨z, hz⟩ := low
  have stride : b.stride (n + 1) = b.stride n * 2 := by unfold DonationParameters.stride; ring
  rcases Int.even_or_odd z with ⟨s, rfl⟩ | ⟨s, rfl⟩
  · exact (odd ⟨s, by rw [stride, hz]; push_cast; ring⟩).elim
  have hs : v i / b.stride (n + 1) = (s : ℝ) + 1 / 2 := by
    rw [div_eq_iff stride_pos.ne', hz, stride]
    push_cast; ring
  have eq : phase b n i v = ((r + s + 1 : ℤ) : ℝ) := by
    rw [detune, hs, (div_eq_iff (by pay)).mpr (hr.trans (mul_comm ..))]
    push_cast; ring
  rw [h.high (r + s + 1) (by rw [← eq]; exact (stable he).trans (by norm_num))
    ((norm_add_le ..).trans (by pay [he, small]))]
  abel

variable {t t' : Levels} {Y : R3 ≃ R3}

theorem trace (lift : b.Lift t t' i) (h : Marked b (t i) i Y)
    {x y} (s : b.Step Y x y) (start : b.Core t x) : b.Trace t' y := by
  obtain ⟨v, sink, keep, small, d⟩ := start
  have span : Wake.Span b.T y := by
    have r : ‖y‖ ≤ 3 / 100 * b.T := (chain_norm (trail (flip (h.toLocal.near s)) d)).trans
      (by pay [small])
    exact fun _ => (le_abs_self _).trans ((PiLp.norm_apply_le ..).trans r)
  obtain ⟨p, hx, hy⟩ := s
  have close {w} (line : b.Line Y v w) : ‖y - w‖ ≤ b.mesh / 8 := by
    have hp := trail (flip hx) d
    rw [line.all (by rw [mem_closedBall, dist_eq_norm]; exact hp.trans (by pay))] at hy
    refine (norm_sub_le_norm_sub_add_norm_sub _ (w + (p - v)) _).trans ?_
    rw [add_sub_cancel_left]
    exact (add_le_add hy hp).trans (by pay)
  refine ⟨span, ?_⟩
  intro z lat cube
  have eq {w} (line : b.Line Y v w) (g : LatticePoint b.mesh w) : z = w := by
    ext j
    exact capture lat cube (g.grid j) (axis (close line) j)
  have lane j ne := (sink.transverse j ne).half
  by_cases low : Grid (b.stride (t i + 1)) (v i)
  · rw [eq (miss h low small) sink.toLatticePoint]
    refine ⟨lane, fun _ j => ?_⟩
    rcases eq_or_ne j i with rfl | ne
    · rw [lift.here]; exact low
    rw [lift.other _ ne]; exact keep j
  · have shifted j : Grid b.band (throw b i j) := by
      rcases eq_or_ne j (side i) with rfl | ne
      · simpa [throw] using Grid.one b.band
      · simpa [throw, ne] using Grid.zero b.band
    rw [eq (hit h (keep _) low small) ⟨fun j => (sink.grid j).add (shifted j).of_double⟩]
    refine ⟨fun j ne => (lane j ne).add (shifted j), fun sink' => ?_⟩
    -- Between active transverse lanes; not a sink!
    have ne : side i ≠ 0 := by fin_cases i <;> decide
    have g := (sink'.transverse _ ne).sub (sink.transverse _ ne)
    simp [throw] at g
    exact False.elim (by pay [g.gap_zero (by pay)])

theorem go (lift : b.Lift t t' i)
    {a d} (len : Book.Length b.c (d - a)) :
    ∃ w, Speaks b.p b.r w a d ∧
      b.Path n (b.Off n (b.Core t)) (b.Off (n + 1) (b.Trace t')) w ∧
      ∀ x, b.Slot x → w.Guide b.p x x := by
  obtain ⟨Y, h⟩ := select (b := b) (t i) i
  obtain ⟨w, speak, hop⟩ := h.toLocal.launch (a := a) (d := d) ⟨by pay [len.1], len.2⟩
  have l : w.len ≤ 32 := hop.len.trans (by decide)
  refine ⟨w, speak, ⟨l, ?_, fun x hx =>
    clean l hx (hop.ferry (h.toLocal.still.line hx))⟩, fun x s =>
      hop.ferry (miss h (s.low lift.pending i) (by pay [s.small]))⟩
  intro y good
  refine hop.passes good.near (fun x s => ⟨fun j => ?_,
    fun bad => good.2 (trace lift h s bad)⟩)
  have g := good.1 j
  rw [radius_succ] at g
  have f := axis (h.toLocal.near s) j
  rw [abs_le] at f g ⊢
  constructor <;> linarith only [f, g]

end Mark

/-! ## Choreography -/

variable (b : DonationParameters) [b.Funds]

def tick (n : ℕ) : ℝ := 0.023 + n * ((0.027 - 0.023) / b.legs)

omit [b.Funds] in
theorem last_tick : b.tick b.legs = 0.027 := by
  have ne : (b.legs : ℝ) ≠ 0 := by unfold legs; positivity
  rw [tick, mul_div_cancel₀ _ ne]
  norm_num

theorem duration (n : ℕ) : Book.Length b.c (b.tick (n + 1) - b.tick n) := by
  have lo : 2 ≤ (b.legs : ℝ) := by
    exact_mod_cast show 2 ≤ b.legs by unfold legs; omega
  rw [tick, tick, add_sub_add_left_eq_sub, ← sub_mul, Nat.cast_add, Nat.cast_one,
    add_sub_cancel_left, one_mul, show (0.027 : ℝ) - 0.023 = 0.004 by norm_num]
  constructor <;> pay [lo, b.few]

variable {b} [KernelTheory] [Chamber.ViscousTheory]

theorem run : b.DonationRun := by
  intro ι _ x hx
  let Done (n : ℕ) (t : Levels) :=
    Leg b.c b.stage 0.023 (b.tick n)
      (b.tight (b.source ∘ x) 0) (b.tight x n) n
      (b.Advance 0 b.Initial n (b.Off n (b.Core t)))
  have start : Done 2 0 := by
    have dur := b.duration 0
    rw [show b.tick 0 = 0.023 by simp [tick]] at dur
    obtain ⟨_, _, _, p⟩ := pair (b := b)
    obtain ⟨w, speak, path, guide⟩ := p.go dur
    have hn : 1 + 1 ≤ b.legs := by unfold legs; omega
    exact (move hx.src hx.dst (n := 0) (by omega) dur speak path.len
      (fun i => guide _ (hx.slot i))).seq
        (wash hx hn (b.duration 1)) (fun hm hw σ hσ s =>
          b.wash_advance 0 (by omega) hw σ hσ (path.advance (by omega) hm σ hσ s))
  have step {n t} (done : Done n t) (hn : n + 2 ≤ b.legs)
      {t'} (i) (lift : b.Lift t t' i) : Done (n + 2) t' := by
    obtain ⟨w, speak, path, guide⟩ := Mark.go (n := n) lift (b.duration n)
    have mark := move hx.dst hx.dst (n := n) (by omega) (b.duration n)
      speak path.len (fun j => guide _ (hx.slot j))
    have after := Leg.seq done mark
      (R'' := b.Advance 0 b.Initial (n + 1) (b.Off (n + 1) (b.Trace t')))
      (fun hd hm σ hσ s => path.advance (by omega) hm σ hσ (hd σ hσ s))
    exact after.seq (wash hx (n := n + 1) hn (b.duration (n + 1))) (fun hm hw σ hσ s =>
      b.wash_advance t' (by omega) hw σ hσ (hm σ hσ s))
  have rounds m (hm : m ≤ b.d) : Done (2 * (1 + 3 * m)) (fun _ => m) := by
    induction m with
    | zero => exact start
    | succ m ih =>
      let t₁ : Levels := ![m + 1, m, m]
      let t₂ : Levels := ![m + 1, m + 1, m]
      have x0 : b.Lift (fun _ => m) t₁ 0 :=
        ⟨rfl, by intro i; fin_cases i <;> simp [t₁], hm⟩
      have x1 : b.Lift t₁ t₂ 1 :=
        ⟨rfl, by intro i; fin_cases i <;> simp [t₁, t₂], hm⟩
      have x2 : b.Lift t₂ (fun _ => m + 1) 2 :=
        ⟨rfl, by intro i; fin_cases i <;> simp [t₂], hm⟩
      have a := step (ih (by omega)) (by unfold legs; omega) 0 x0
      have p := step a (by unfold legs; omega) 1 x1
      rw [show 2 * (1 + 3 * (m + 1)) = 2 * (1 + 3 * m) + 2 + 2 + 2 by omega]
      exact step p (by unfold legs; omega) 2 x2
  rw [← b.last_tick]
  exact Leg.weaken (rounds b.d le_rfl) (fun h => b.last h)

end DonationParameters

theorem api
    [Wake.WakeAPI]
    [Passive.Theory] [Dark.Theory] [PocketCutAPI]
    [KernelTheory] [Wash.API]
    [BackendTheory]
    [Chamber.ViscousTheory] :
    API := staffed (fun h f => solution h f (DonationParameters.run))

end VorticityPreparation.LocalizedVorticity.Donation

end

end OAI.MathematicalPhysics.NavierStokes
