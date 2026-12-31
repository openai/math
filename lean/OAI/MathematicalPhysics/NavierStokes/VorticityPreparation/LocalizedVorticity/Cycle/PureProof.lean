module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Cycle.Schedule
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Pure cycle theorem

Conclusion of the design and proof. Specifications in `Cycle.Definition`;
final theorem `make`.

1. Assemble into a pulse train; stability on arbitrary intervals.
2. Localized comparison to target over the full cycle
   (barrier exponential of a cutoff in terminal coordinates).
3. Apply to the calibration and to physical executions.
   Also high-accuracy comparison of the two on plateaux.
-/

open OAI.Analysis.AsymptoticField OAI.Analysis.Calculus.JetBounds OAI.Analysis.NormEstimates
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

/-!
## Stability along physical runs

Bootstrap on the sup norm. To bound through a contiguous subword,
one can spend a fixed polynomial gain on short prefixes/suffixes,
and use the refined interior and exterior estimates between aligned knots.
-/

@[expose] public noncomputable section
open _root_.MeasureTheory Set
open scoped ContDiff

namespace VorticityPreparation.LocalizedVorticity.Cycle
namespace CycleData
open scoped FastNormed FastVector

section

variable (p : CycleData)

/-- All pairs, starting with the initial pair. -/
def pair : ℕ → Duo p
  | 0 => p.initial
  | n + 1 => p.drift n

/-- Index of the n-th drift knot. -/
def tick (n : ℕ) := 9 * (n + 1)

def train : Train where
  length := tick p.count + 1
  pulse i :=
    if i < tick p.count then (p.pair (i / 9)).pulse (i % 9)
    else .heat 1
  budget := p.q
  taper := p.taper

theorem pulse_good (i) : Op.Good p.train.budget (p.train.pulse i) := by
  simp only [train]
  split
  · exact Duo.good _ _
  · exact ⟨by pay, le_rfl⟩

theorem length_small : (p.train.length : ℝ) ≤ p.q := by
  simp only [train, tick]
  push_cast
  pay

theorem pulse_eq {k i : ℕ} (hk : k ≤ p.count) (hi : i < 9) :
    p.train.pulse (9 * k + i) = (p.pair k).pulse i := by
  simp only [train, tick]
  erw [ite_eq_left (by omega), show (9 * k + i) / 9 = k by omega, show (9 * k + i) % 9 = i by omega]

theorem pulse_final : p.train.pulse (tick p.count) = .heat 1 := by simp [train]

def knots (W : ℕ → VF) (n) := W (tick n)

namespace Stage

variable {p}

/-- Bootstrap assumption for a run. -/
structure Attempt (s : Stage p) (l u : ℕ) (W : ℕ → VF) (M : ℝ) : Prop extends
    Run p.N s.E s.D s.R s.S p.train l u W where
  input : SupLe (W l) M
  glob : ∀ i ∈ Ico l u, SupLe (W i) (p.q ^ 500 * M)

namespace Attempt

variable {s : Stage p} {l u : ℕ} {W : ℕ → VF} {M : ℝ}
variable (h : s.Attempt l u W M)

include h

/-! ### Interior knot error -/

structure CloseStep (s : Stage p) (M : ℝ) (z : R3) (r : ℝ) (V V' Z : VF) : Prop where
  slack : p.Slack z (fee p.N ^ 4 * M) r V V' Z
  tiny : ∀ y, ‖y - z‖ ≤ p.L → ‖V' y - Z y‖ ≤ s.E ^ᵣ -2.979 * M

variable {z : R3}

private theorem closeStep_of {i V' Z r} (hi : i ∈ Ico l u) (hr : 0 ≤ r)
    (vs : ∀ y, ‖y - z‖ ≤ p.L → ∀ {A}, 0 ≤ A → (∀ x, ‖x - y‖ ≤ r → ‖W i x‖ ≤ A) →
      ‖V' y - Z y‖ ≤ s.E ^ᵣ -2.98 * A + fee p.N ^ 50 * (p.q ^ 500 * M)) :
    CloseStep s M z r (W i) V' Z where
  slack y hy A hb := by
    have ha := (norm_nonneg _).trans (hb y (by pay))
    refine (vs y hy ha hb).trans ?_
    rw [mul_add]
    exact add_le_add (by pay [ha]) (by pay [h.input.nonneg])
  tiny y hy :=
    (vs y hy (by pay [h.input.nonneg]) (fun x _ => h.glob i hi x)).trans (by pay [h.input.nonneg])

theorem close_pair (hz : ‖z‖ ≤ s.S)
    (k : ℕ) (hl : l ≤ 9 * k) (hu : tick k ≤ u) :
    CloseStep s M z p.win (W (9 * k)) (W (tick k))
      ((p.pair k).run (s.knob z) (W (9 * k))) := by
  have hk : k ≤ p.count := by
    have hh := hu.trans h.bound
    simp only [train, tick] at hh; omega
  unfold tick at hu
  apply h.closeStep_of ⟨hl, by omega⟩ (by pay [])
  intro y hy A _ hb
  have hw i (hi : i < 9) : 9 * k + i ∈ Ico l u := ⟨by omega, by omega⟩
  rw [tick, Nat.mul_succ]
  exact s.discrepancy (p.pair k) (fun i => W (9 * k + i))
    (fun i hi => by
      rw [← p.pulse_eq hk hi]
      exact h.step _ (hw i hi))
    (fun i hi => (h.good _ (Ico_subset_Icc_self (hw i hi))).toSol)
    (fun i hi => h.glob _ (hw i hi))
    ⟨hz, by pay [hy]⟩ hb

theorem close_drift (hz : ‖z‖ ≤ s.S)
    (n) (hl : l ≤ tick n) (hu : tick (n + 1) ≤ u) :
    CloseStep s M z p.win (knots W n) (knots W (n + 1))
      ((p.drift n).run (s.knob z) (knots W n)) :=
  h.close_pair hz (n + 1) hl hu

theorem trail (hz : ‖z‖ ≤ s.S)
    {a b} (hab : a ≤ b) (ha : l ≤ tick a) (hb : tick b ≤ u) :
    p.Trail (s.knob z) z (fee p.N ^ 4 * M) a b (knots W) := by
  have hk := hb.trans h.bound
  simp only [train, tick] at ha hb hk
  exact {
    nonneg := by pay [h.input.nonneg]
    le := hab
    bound := by omega
    sol := by
      rintro n ⟨hn, hn'⟩
      exact (h.good (tick n) (by unfold tick; exact ⟨by omega, by omega⟩)).toSol
    step := by
      rintro n ⟨hn, hn'⟩
      exact (h.close_drift hz n (by unfold tick; omega) (by unfold tick; omega)).slack
  }

theorem close_final (hz : ‖z‖ ≤ s.S) (hf : tick p.count ∈ Ico l u) :
    CloseStep s M z (radius p.N) (knots W p.count) (W p.train.length)
      (filterK p.N 1 (knots W p.count)) := by
  apply h.closeStep_of hf (by pay)
  intro y hy A ha hb
  have near : s.Near z y := ⟨hz, by pay⟩
  exact ((h.step _ hf).heat p.pulse_final (h.glob _ hf) y
    (s.room near (x := y) (by pay [])).1
    (fun x hx => hb x (by simpa using hx))).trans
    (add_le_add (by pay [ha]) (by pay [h.input.nonneg]))

/-! ### Exterior -/

theorem exterior (y) (hy : s.S ≤ ‖y‖) (hy' : ‖y‖ ≤ 0.9 * s.D)
    {n} (hn : n ∈ Icc l u) :
    ‖W n y‖ ≤ (1 + p.N ^ᵣ -10) * M := by
  let d := s.E ^ᵣ -0.0005
  let r := s.E⁻¹ * s.S
  have cost (i : ℕ) (hi : i ≤ u) :
      (i : ℝ) * d ≤ p.N ^ᵣ -10 ∧ (i : ℝ) * r ≤ s.S / 16 := by
    have hh : (i : ℝ) ≤ p.q := le_trans (by exact_mod_cast hi.trans h.bound) p.length_small
    constructor <;> pay [hh]
  suffices est : ∀ i, l ≤ i → i ≤ u → ∀ x, ‖x - y‖ + i * r ≤ s.S / 16 →
      ‖W i x‖ ≤ (1 + i * d) * M by
    exact (est n hn.1 hn.2 y (by simpa using (cost n hn.2).2)).trans
      (mul_le_mul_of_nonneg_right (add_le_add le_rfl (cost n hn.2).1) h.input.nonneg)
  intro i hi
  induction i, hi using Nat.le_induction with
  | base =>
    exact fun _ x _ => (h.input x).trans (le_mul_of_one_le_left h.input.nonneg
      (le_add_of_nonneg_right (by pay [])))
  | succ i hi ih =>
    intro hu x hx
    rw [Nat.cast_succ] at hx ⊢
    have hx' : ‖x - y‖ ≤ s.S / 16 :=
      (le_add_of_nonneg_right (by pay [])).trans hx
    have hr : ‖x‖ ∈ Icc (0.9 * s.S) (0.95 * s.D) := by
      constructor <;> linarith only [hy, hy', hx', abs_le.mp (abs_norm_sub_norm_le x y),
        s.roomy.margin, norm_nonneg x, show 0 ≤ s.S by pay []]
    refine ((h.step i ⟨hi, hu⟩).outside (h.glob i ⟨hi, hu⟩) x hr
      (fun z (hz : ‖z - x‖ ≤ r) => ih (le_of_lt hu) z (by
        linarith only [hz, hx, norm_sub_le_norm_sub_add_norm_sub z x y]))).trans ?_
    have hinc : s.E ^ᵣ -0.001 * ((1 + i * d) * M) +
        negligible p.N * (p.q ^ 500 * M) ≤ d * M := by
      pay [h.input.nonneg, (cost i (le_of_lt hu)).1]
    linear_combination hinc

/-! ### Bootstrapping -/

private theorem short {i j} (hi : l ≤ i) (hij : i ≤ j) (hj : j ≤ u)
    (hlen : j ≤ i + 9) {A} (hb : SupLe (W i) A) :
    SupLe (W j) (p.q ^ 90 * A) := by
  suffices est : ∀ n, i ≤ n → n ≤ u → SupLe (W n) ((p.q ^ 10) ^ (n - i) * A) by
    have : (p.q ^ 10) ^ (j - i) ≤ (p.q ^ 10) ^ 9 :=
      pow_le_pow_right₀ (by pay []) (by omega)
    exact (est j hij hj).mono (by pay [hb.nonneg, this])
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => simpa using fun (_ : i ≤ u) => hb
  | succ n hn ih =>
    intro hu
    rw [show n + 1 - i = n - i + 1 by omega, pow_succ', mul_assoc]
    exact (h.step n ⟨hi.trans hn, hu⟩).cost (ih (le_of_lt hu))

private theorem close : SupLe (W u) (p.q ^ 500 * M) := by
  have hm := h.input.nonneg
  by_cases hlen : u ≤ l + 9
  · exact (h.short le_rfl h.le le_rfl hlen h.input).mono (by pay [hm])
  obtain ⟨a, b, hab, ha, hb, ha', hb'⟩ :
      ∃ a b, a ≤ b ∧ l ≤ tick a ∧ tick b ≤ u ∧ tick a ≤ l + 9 ∧ u ≤ tick b + 9 := by
    unfold tick
    exact ⟨l / 9, u / 9 - 1, by omega, by omega, by omega, by omega, by omega⟩
  have tab : tick a ≤ tick b := by unfold tick; omega
  have core : SupLe (W (tick b)) (p.q ^ 100 * M) := by
    intro x
    have knot : tick b ∈ Icc l u := ⟨ha.trans tab, hb⟩
    obtain ⟨z, hz, he⟩ := (h.good _ knot).sample x
    rw [← he]
    rcases le_total s.S ‖z‖ with ho | hin
    · exact (h.exterior z ho hz knot).trans (by pay [hm])
    · exact ((h.trail hin hab ha hb).stable (fun y _ =>
        h.short le_rfl ha (tab.trans hb) ha' h.input y) (x := z) (by pay [])).trans
        (by pay [hm])
  exact (h.short (ha.trans tab) hb le_rfl hb' core).mono (by pay [hm])

end Attempt

variable (s : Stage p) {l u : ℕ} {W : ℕ → VF} {M : ℝ}

abbrev Running := Run p.N s.E s.D s.R s.S p.train

theorem attempt (h : s.Running l u W) (hb : SupLe (W l) M) :
    s.Attempt l u W M := by
  suffices aux : ∀ n, l ≤ n → n ≤ u → s.Attempt l n W M from aux u h.le le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hl hu
    exact {
      le := hl
      bound := hu.trans h.bound
      good := fun i hi => h.good i ⟨hi.1, hi.2.trans hu⟩
      step := fun i hi => h.step i ⟨hi.1, lt_of_lt_of_le hi.2 hu⟩
      input := hb
      glob := fun i hi => (ih i hi.2 hi.1 (hi.2.le.trans hu)).close
    }

theorem stable (h : s.Running l u W) (hb : SupLe (W l) M) :
    SupLe (W u) (price p.N * M) :=
  (s.attempt h hb).close.mono (by pay [hb.nonneg])

end Stage
end

/-!
## Local estimate to target

For a point where we compare, use a transported barrier centered on
its preimage. The weight has a long exponential ratio but manageable
logarithmic derivatives. See the moving-weights arguments of I §26.
-/

section

variable (p : CycleData) (r : Times) (y : R3)

private def profile (x : R3) : ℝ :=
  (2 * p.N ^ᵣ 0.03) *
    (1 - cutBall y (p.N ^ᵣ 0.05 / 2) (p.N ^ᵣ 0.05) (p.path r x))

private def weight (x : R3) : ℝ :=
  Real.exp (p.profile r y x)

private theorem profile_sm : Sm (p.profile r y) :=
  contDiff_const.mul (contDiff_const.sub (contDiff_cutBall.comp (p.path_sm r)))

@[local trop_rule] private theorem weight_lb (x) : Tropical.Trop.Trigger (p.weight r y x)
    (1 ≤ p.weight r y x) :=
  Real.one_le_exp (mul_nonneg (by pay) (sub_nonneg.mpr cutBall_le_one))

private theorem weight_high (x) (h : p.N ^ᵣ 0.05 ≤ ‖y - p.path r x‖) :
    p.weight r y x = (fee p.N)⁻¹ ^ 2 := by
  rw [weight, profile, cutBall_zero (by pay) (by pay) (by rwa [dist_comm, dist_eq_norm]),
    sub_zero, mul_one, fee, Real.exp_neg, inv_inv, two_mul, Real.exp_add, sq]

private theorem weight_low (x) (h : ‖p.path r x - y‖ ≤ radius p.N) :
    p.weight r y x = 1 := by
  rw [weight, profile, cutBall_one (by pay) (by rw [dist_eq_norm]; pay)]
  simp

private theorem profile_jet (x) : CJ 3 (p.profile r y) x (p.H ^ 200) := by
  have hcut : CJ 3 (cutBall y (p.N ^ᵣ 0.05 / 2) (p.N ^ᵣ 0.05)) (p.path r x) 36 :=
    (jetAt_cutBall (by pay) (by pay)).shrink (by rw [sub_half]; pay)
  exact (((JetBoundAt.const (1 : ℝ)).sub (jet_after_disp (p.path_disp r x) hcut)).const_smul
    (2 * p.N ^ᵣ 0.03)).weaken (by pay)

private theorem weight_cmp {x z} (h : ‖x - z‖ ≤ p.F ^ᵣ -3) :
    p.weight r y x ≤ 4 * p.weight r y z := by
  have hl := jet_lip (fun w => (p.profile_jet r y w).order (by decide)) x z
  have he : p.profile r y x - p.profile r y z ≤ 1 :=
    (le_abs_self _).trans (hl.trans (by pay))
  unfold weight
  rw [← div_le_iff₀ (Real.exp_pos _), ← Real.exp_sub]
  exact (Real.exp_le_exp.mpr he).trans (Real.exp_one_lt_three.le.trans (by pay))

private theorem weight_jet (x) :
    CJ 3 (p.weight r y) x (p.F * p.weight r y x) := by
  let a := p.H ^ᵣ -200 * 1
  have hj := p.profile_jet r y x
  have hl : jetSeminorm 3 2 a (p.profile r y) x ≤ 1 :=
    (jetSeminorm_shrink (by pay) (by pay)).trans (by pay [hj.hle])
  refine (jet_unit (jetAt_exp (σ := 2) (r := a) hj.smooth) (by pay) (by pay)).weaken ?_
  rw [weight, Real.exp_add]
  pay [(Real.exp_le_exp.mpr hl).trans Real.exp_one_lt_three.le,
    Real.exp_pos (p.profile r y x)]

variable {W : VF}

private theorem choose_barrier (s : Time) (hw : Sm W)
    {D} (hd : 0 ≤ D) (hb : ∀ x, ‖W x‖ ≤ D * p.weight r y x) :
    ∃ b : Barrier p, b.goal = p.kick s (filterK p.N p.kickHeat W) ∧
      b.base = (fun x => (p.G⁻¹ * D) * p.weight r y x) := by
  refine ⟨{
    goal := _
    base := fun x => (p.G⁻¹ * D) * p.weight r y x
    nonneg := fun x => by pay [hd]
    goal_sm := p.kick_sm s (p.ker.filt_smooth hw _)
    base_sm := contDiff_const.mul (p.profile_sm r y).exp
    goal_jet := ?_
    base_jet := fun x => ((p.weight_jet r y x).const_smul (p.G⁻¹ * D)).weaken
      (by pay [hd])
    comparable := fun {_ _} h => by pay [p.weight_cmp r y h, hd]
  }, rfl, rfl⟩
  intro x
  have loc z (hz : ‖z - x‖ ≤ 4 * radius p.N * p.kickHeat) :
      ‖W z‖ ≤ D * (4 * p.weight r y x) := by
    pay [hd, hb z, p.weight_cmp r y (hz.trans (by pay []))]
  exact (p.kick_jet s (jet_unit (p.ker.jet_filt hw (by pay) loc _) (by pay)
    (by pay))).weaken (by pay [hd])

variable {p y} {o z : R3} {a D : ℝ} {U : ℕ → VF}

private theorem terminal
    (trail : p.Trail o z a 0 p.count U)
    (start : p.Slack z a p.win W (U 0) (p.initial.run o W))
    (hw : Sol W)
    (hd : p.G * a ≤ D)
    (hb : ∀ x, ‖W x‖ ≤ D * p.weight (fun _ => p.shift o) y x)
    (hy : ‖y - z‖ ≤ p.N ^ 10) {x} (hx : ‖x - y‖ ≤ radius p.N) :
    ‖U p.count x‖ ≤ p.G ^ 5 * D ∧
    ‖U p.count x - p.moved (fun _ => p.shift o)
      (p.kick (p.gain o) (filterK p.N p.kickHeat W)) x‖ ≤ p.G ^ᵣ -0.8 * D := by
  have ha := trail.nonneg
  let r : Times := fun _ => p.shift o
  obtain ⟨b, goal, base⟩ := p.choose_barrier r y (p.gain o) hw.smooth (by pay [ha, hd]) hb
  have floor u : a ≤ b.base u := by rw [base]; pay [hd, ha]
  have hstart u (hu : ‖u - z‖ ≤ p.L) :
      ‖U 0 u - b.goal u‖ ≤ p.G ^ᵣ -0.1 * b.base u := by
    have loc v (hv : ‖v - u‖ ≤ p.win) : ‖W v‖ ≤ 4 * D * p.weight r y u := by
      pay [hd, ha, hb v, p.weight_cmp r y (hv.trans (by pay []))]
    rw [goal, base, ← p.initial_predict o W]
    exact err_chain (start u hu loc) (p.initial.effective o hw loc) (by pay [hd, ha])
  have h := b.follow trail floor (fun u hu => by simpa [times_zero] using hstart u hu)
    (err_chain hx hy (by pay []))
  rw [times_end] at h
  have low : b.base (p.pre r x) = p.G⁻¹ * D := by
    simp only [base]
    rw [weight_low, mul_one]
    rwa [path_pre]
  rw [← goal]
  exact ⟨norm_via (p.moved r b.goal x) (by pay [ha, hd, h, low, b.goal_bound r x]),
    by pay [ha, hd, h, low]⟩

/-- Target estimate at the end of a trail. Also bound on the
last drift output, for calibration regularity. -/
theorem Trail.approximate {W' : VF}
    (trail : p.Trail o z a 0 p.count U)
    (start : p.Slack z a p.win W (U 0) (p.initial.run o W))
    (finish : p.Slack z a (radius p.N) (U p.count) W' (filterK p.N 1 (U p.count)))
    (hw : Sol W) (hy : ‖y - z‖ ≤ p.N ^ 10)
    {L M : ℝ} (hL : 0 ≤ L) (glob : SupLe W M)
    (tail : a ≤ fee p.N ^ 4 * M)
    (loc : ∀ x, ‖y - p.d.path (p.shift o) x‖ ≤ p.N ^ᵣ 0.05 → ‖W x‖ ≤ L) :
    ‖W' y - target p.N p.d (p.shift o) (p.gain o) W y‖ ≤
      p.N ^ᵣ -1000000 * L + fee p.N * M ∧
    ‖U p.count y‖ ≤ p.G ^ 5 * (L + fee p.N ^ 2 * M) := by
  let r : Times := fun _ => p.shift o
  let D := L + fee p.N ^ 2 * M
  have hM := glob.nonneg
  have large : L ≤ D ∧ fee p.N ^ 2 * M ≤ D :=
    ⟨le_add_of_nonneg_right (by pay [hM]), le_add_of_nonneg_left hL⟩
  have hb x : ‖W x‖ ≤ D * p.weight r y x := by
    rcases le_total ‖y - p.path r x‖ (p.N ^ᵣ 0.05) with h | h
    · pay [large, loc x h]
    · rw [weight_high _ _ _ _ h]
      pay [large, glob x]
  have hd : p.G * a ≤ D := by pay [large, tail, hM, trail.nonneg]
  have ht x hx := terminal trail start hw hd hb hy (x := x) hx
  refine ⟨?_, (ht y (by pay [])).1⟩
  have hmid :
      ‖filterK p.N 1 (U p.count) y -
        target p.N p.d (p.shift o) (p.gain o) (filterK p.N p.kickHeat W) y‖ ≤
        p.G ^ᵣ -0.8 * D := by
    have filtered : Sm (filterK p.N p.kickHeat W) := p.ker.filt_smooth hw.smooth p.kickHeat
    have hkick := p.kick_sm (p.gain o) filtered
    rw [← target_eq _ _ _ _ filtered,
      ← congrFun (p.ker.filt_sub (trail.sol _ ⟨trail.le, le_rfl⟩).cont
        (p.moved_sm r hkick).continuous 1)]
    exact p.ker.filt_le zero_le_one fun x hx => (ht x (by simpa using hx)).2
  refine err_chain (finish y (by pay [hy]) (fun x hx => (ht x hx).1))
    (err_link hmid (p.target_preheat (p.shift o) (p.gain o) y hw.smooth hL loc)) ?_
  pay [trail.nonneg, tail, hL, hM]

/-! ### Calibration -/

variable (p)

/-- Drift knot in calibration. -/
def knot : ℕ → VF → VF
  | 0 => p.initial.run 0
  | n + 1 => fun W => (p.drift n).run 0 (knot n W)

/-- Calibrated cycle. -/
def cal (W : VF) := filterK p.N 1 (p.knot p.count W)

theorem nice_knot (n) : Nice p.d (p.knot n) := by
  induction n with
  | zero => exact p.initial.nice 0
  | succ n ih => exact ((p.drift n).nice 0).comp ih

theorem nice_cal : Nice p.d p.cal :=
  (p.ker.nice_filt p.d 1).comp (p.nice_knot _)

private theorem no_slack (z) {R} (h : 0 ≤ R) (W Z) :
    p.Slack z 0 R W Z Z := by
  intro y _ A hb
  pay [hb y (by pay)]

private theorem cal_estimate (hw : Sol W) (y)
    {L M : ℝ} (hL : 0 ≤ L) (glob : SupLe W M)
    (loc : ∀ x, ‖y - p.d.path 1 x‖ ≤ p.N ^ᵣ 0.05 → ‖W x‖ ≤ L) :
    ‖p.cal W y - target p.N p.d 1 1 W y‖ ≤
      p.N ^ᵣ -1000000 * L + fee p.N * M ∧
    ‖p.knot p.count W y‖ ≤ p.G ^ 5 * (L + fee p.N ^ 2 * M) := by
  have t : p.Trail 0 y 0 0 p.count (fun n => p.knot n W) := {
    nonneg := le_rfl
    le := Nat.zero_le _
    bound := le_rfl
    sol := fun n _ => (p.nice_knot n).sol hw
    step := fun _ _ => p.no_slack y (by pay) _ _
  }
  have hh := t.approximate (p.no_slack y (by pay) W _) (p.no_slack y (by pay) _ _)
    hw (y := y) (by pay) hL glob (by pay [glob y])
  obtain ⟨hs, hg⟩ := p.plateau p.gear_ok.center
  rw [hs, hg] at hh
  exact hh loc

theorem cal_good : CalGood p.N p.d p.cal where
  toNice := p.nice_cal
  approx hw y := fun hL glob loc => (p.cal_estimate hw y hL glob loc).1
  sharp {W} hw {M} glob k x := by
    have hm := glob.nonneg
    exact (p.ker.jet_filt ((p.nice_knot _).sol hw).smooth zero_lt_one
      (fun z _ => (p.cal_estimate hw z hm glob (fun y _ => glob y)).2) k).weaken (by pay)

end

/-!
## Completion of the pure cycle

For the high-accuracy comparison on the plateau, we subtract
calibration, leaving a solenoidal difference chain with tiny step errors.
Thus we use the very same trail estimate rather than a separate
stability mechanism.
-/

namespace Stage.Attempt

variable {p : CycleData} {s : Stage p} {W : ℕ → VF} {M : ℝ}
variable (h : s.Attempt 0 p.train.length W M) {z : R3}
include h

private theorem start (hz : ‖z‖ ≤ s.S) :
    CloseStep s M z p.win (W 0) (knots W 0) (p.initial.run (s.knob z) (W 0)) :=
  h.close_pair hz 0 le_rfl (by simp only [train, tick]; omega)

private theorem full (hz : ‖z‖ ≤ s.S) :
    p.Trail (s.knob z) z (fee p.N ^ 4 * M) 0 p.count (knots W) :=
  h.trail hz (Nat.zero_le _) (Nat.zero_le _) (Nat.le_succ _)

private theorem finish (hz : ‖z‖ ≤ s.S) :
    CloseStep s M z (radius p.N) (knots W p.count) (W p.train.length)
      (filterK p.N 1 (knots W p.count)) :=
  h.close_final hz ⟨Nat.zero_le _, Nat.lt_succ_self _⟩

private theorem input_sol : Sol (W 0) := (h.good 0 ⟨le_rfl, h.le⟩).toSol

private theorem compare (hi : ‖z‖ ≤ s.S) (ho : 2 ≤ p.gear (s.knob z)) :
    ‖W p.train.length z - p.cal (W 0) z‖ ≤ s.E ^ᵣ -2.97 * M := by
  let U n := knots W n - p.knot n (W 0)
  let a := s.E ^ᵣ -2.975 * M
  have solPhys := (h.full hi).sol
  have solCal n := (p.nice_knot n).sol h.input_sol
  have t : p.Trail 0 z a 0 p.count U := {
    nonneg := by pay [h.input.nonneg]
    le := Nat.zero_le _
    bound := le_rfl
    sol := fun n hn => (solPhys n hn).sub (solCal n)
    step := by
      intro n hn y hy A hb
      unfold U
      rw [((p.drift n).nice 0).sub (solPhys n (Set.Ico_subset_Icc_self hn)) (solCal n),
        Pi.sub_apply, Pi.sub_apply, knot, sub_sub_sub_cancel_right, ← (p.drift n).plateau ho]
      have hu : tick (n + 1) ≤ p.train.length := by
        have := hn.2
        simp only [train, tick]; omega
      refine ((h.close_drift hi n (Nat.zero_le _) hu).tiny y hy).trans ?_
      pay [h.input.nonneg, hb y (by pay [])]
  }
  have start x (hx : ‖x - z‖ ≤ p.L) : ‖U 0 x‖ ≤ a := by
    unfold U
    rw [Pi.sub_apply, knot, ← p.initial.plateau ho]
    exact ((h.start hi).tiny x hx).trans (by pay [h.input.nonneg])
  have hm : ‖filterK p.N 1 (knots W p.count) z - p.cal (W 0) z‖ ≤ p.G * (a + a) := by
    rw [cal, ← Pi.sub_apply, ← congrFun ((p.ker.nice_filt p.d 1).sub
      (solPhys _ ⟨t.le, le_rfl⟩) (solCal p.count))]
    exact p.ker.filt_le zero_le_one fun _ hx => t.stable start (hx.trans (by pay []))
  exact err_chain ((h.finish hi).tiny z (by pay [])) hm (by pay [h.input.nonneg])

end Stage.Attempt

theorem Stage.works {p : CycleData} (s : Stage p) {W}
    (r : s.Running 0 p.train.length W) :
    Works p.N s.E s.D s.S p.d p.cal (p.taper s.R) (W 0) (W p.train.length) where
  inside z hz y hy := by
    intro L M hL glob loc
    have h := s.attempt r glob
    exact ((h.full hz).approximate (h.start hz).slack (h.finish hz).slack h.input_sol
      hy hL glob le_rfl loc).1
  outside hb y hy hy' := (s.attempt r hb).exterior y hy hy' ⟨r.le, le_rfl⟩
  compare hb _ hz := (s.attempt r hb).compare hz

theorem train_good (p : CycleData) :
    TrainGood p.N p.d p.gear p.cal p.train where
  length_pos := Nat.succ_pos _
  length_le := p.length_small.trans (by pay)
  budget_lb := by change p.N ≤ p.q; pay
  budget_le := by change p.q ≤ price p.N; pay
  pulse i _ := p.pulse_good i
  taper := p.valid
  stable hs hrun _ hb := Stage.stable (p := p) ⟨_, _, _, _, hs⟩ hrun hb
  works hs := Stage.works (p := p) ⟨_, _, _, _, hs⟩

end CycleData

/-- **Effective transport cycle**.

Given a design and aperture control, with costs controlled by N,
there exist a calibrated operation C and an elementary pulse train
satisfying the specifications.

See `Cycle.Definition`: this includes the quantitative description of C,
bounds on train length and budget, stability of executions over
any subinterval of pulses, and the effect of a full execution.
It is dimensionless (cell coordinates); dynamics are abstracted
as `Primitive` step guarantees.
-/
theorem make {N} (m : KernelOK N) {d} (hd : DesignOK N d) {g} (hg : GearOK N g) :
    ∃ C p, CalGood N d C ∧ TrainGood N d g C p :=
  let p : CycleData := ⟨N, m, d, hd, g, hg⟩
  ⟨_, _, p.cal_good, p.train_good⟩

end VorticityPreparation.LocalizedVorticity.Cycle

end

end OAI.MathematicalPhysics.NavierStokes
