module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Film
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Line
import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Lens


open OAI.Analysis.AsymptoticField SeparatedParameters
open OAI.Analysis.Calculus.RightDerivative OAI.Analysis.VectorCalculus
open scoped Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

namespace StableCascade.PortObservation

open Analysis.AsymptoticField Mesh Calendar PhysicalCascade
open scoped FastVector

@[expose] public noncomputable section

/-! ## Snapshots -/

variable [Scale] [p : Params]
variable [Calendar] [SlotSession] [PoseLine]
variable {i : ℕ}

open PoseLine

def instant (s : Session i) (a j : ℕ) : Frame :=
  FrameRegistration.Raw.arm i (bundle s) (time i a j)

def duration (s : Session i) (a j : ℕ) : ℝ :=
  delta i a j * FrameRegistration.Raw.α (bundle s) (time i a j)

open Classical in
def secant (s : Session i) (a j : ℕ) : Frame :=
  if 0 < a ∨ j = K i then
    { instant s a j with
      u := (duration s a j)⁻¹ • ((instant s a (j + 1)).c - (instant s a j).c) }
  else (nominal i 1).still

variable [Camera]

open Classical in
/-- Node display data (with secant arm). -/
def snap (s : Session i) (a j : ℕ) : Spot where
  q := source s a j
  duration := duration s a j
  arm := secant s a j
  K := if Positive i j then FrameRegistration.Raw.regular (bundle s) (time i a j) else 0
  J := if Positive i j then FrameRegistration.Raw.portJ (bundle s) (time i a j) else 0
  flash := if 0 < a ∧ Positive i j then (instant s a j).u else (secant s a j).u

theorem snap_regular (s : Session i) (a : ℕ) {j} (h : Positive i j) :
    (snap s a j).K = FrameRegistration.Raw.regular (bundle s) (time i a j) :=
  ite_eq_left h

theorem snap_portJ (s : Session i) (a : ℕ) {j} (h : Positive i j) :
    (snap s a j).J = FrameRegistration.Raw.portJ (bundle s) (time i a j) :=
  ite_eq_left h

open Classical in
theorem snap_flash (s : SlotSession.Session i) (a j) :
    (snap s a j).flash =
      if 0 < a ∧ Positive i j then (instant s a j).u else (snap s a j).arm.u := rfl

theorem snap_arm (s : Session i) {a j : ℕ} (h : 0 < a ∨ j = K i) :
    (snap s a j).arm =
      { instant s a j with
        u := (duration s a j)⁻¹ • ((instant s a (j + 1)).c - (instant s a j).c) } :=
  ite_eq_left h

theorem snap_dummy (s : Session i) {a j : ℕ} (h : ¬ (0 < a ∨ j = K i)) :
    (snap s a j).arm = (nominal i 1).still :=
  ite_eq_right h

theorem snap_still (s : Session i) {a j} (h : 0 < a ∨ j = K i) :
    (snap s a j).arm.still = (instant s a j).still := by
  rw [snap_arm s h]
  rfl

/-! ## Absolute messages

Both directions indexed in child age. We don't differentiate a through-slice
implementation of these messages: they are knot samples.
-/

section messages
variable [Width] [Intake] [FrameRegistration.Score]

def inwardSample (s : Session i) (a j : ℕ) : PhysicalCascade.Aperture :=
  let d := snap s a j
  inward i ((instant s a j).vel (d.reg i + d.body))

def outwardSample (s : Session i) (a j : ℕ) : PhysicalCascade.Aperture :=
  let d := snap s a j
  outward i (d.body + d.sing i a)

def sendK (s : Session i) (a j : ℕ) : PhysicalCascade.Aperture :=
  let t := time i a j
  inwardSample s (a + 1) j - FrameRegistration.Score.rawH i t -
    Intake.w s t • FrameRegistration.Score.rawH' i t

def sendJ (s : Session i) (a j : ℕ) : PhysicalCascade.Aperture :=
  outwardSample s a j - FrameRegistration.Score.rawJ i (time i a j)

def sendD (s : Session i) (a j : ℕ) : ℝ :=
  FrameRegistration.Raw.α (bundle s) (time i a j) - 1

def sendW (s : Session i) (a j : ℕ) : ℝ :=
  FrameRegistration.Raw.warp (bundle s) (time i a j)

@[implicit_reducible] def station : Telegraph where
  k := sendK
  j := sendJ
  d := sendD
  w := sendW

/-- We use the station formulas for Telegraph. -/
class Rolled [t : Telegraph] : Prop where
  eq : t = station

end messages

/-! ## Through-aperture comparison

With actual chamber reports and same-knot poses; needed against
those reports **evaluated anywhere in the same slice**.
-/

variable [Swept] [Width]
variable [Arrival] [Departure] [Midpoint] [Lighthouse] [Post]

def sideFax (s : Session i) : RawFax i :=
  Departure.proxy s + Arrival.proxy s + Midpoint.proxy s + Post.proxy s

def proxyMain (s : Session i) (t τ : ℝ) : R3 → R3 :=
  let b := bundle s
  let m := (FrameRegistration.Raw.note b).2.1.1 t
  (FrameRegistration.Raw.F b t).symm.pull fun y =>
    m • Lighthouse.proxy s τ (m⁻¹ • (y - FrameRegistration.Raw.z b t))

structure PeekAt (s : Session i) (a j : ℕ) : Prop where
  cont : Continuous (snap s a j).body
  outer {τ x} :
    τ ∈ slice i a j → acr 1170 i ≤ ‖x‖ → ‖x‖ ≤ 2 * acr 1170 i →
    ‖(snap s a j).body x - (proxyMain s (time i a j) τ x + sideFax s τ x)‖ ≤ chilly 0.004 i
  inner {τ y} :
    τ ∈ slice i a j → 0 < a → ‖y‖ ≤ acr 1170 i →
    let x := (instant s a j).space y
    ‖(snap s a j).body x - proxyMain s (time i a j) τ x‖ ≤ chilly 0.004 i

class Peek : Prop where
  good : Ev i, ∀ {s : Session i} {a j}, Trial s → a ≤ maxAge → Positive i j → PeekAt s a j

end

namespace Lens

open FrameRegistration.Raw

private lemma snap_ext [Params] {x y : Spot} (hd : x.duration = y.duration)
    (hf : x.arm = y.arm) (hq : x.q = y.q) (hk : x.K = y.K) (hj : x.J = y.J)
    (hw : x.flash = y.flash) : x = y := by
  change Spot.mk ⟨x.duration, x.arm⟩ x.q x.K x.J x.flash = y
  rw [hd, hf, hq, hk, hj, hw]

section
variable [Scale] [p : Params] [Calendar] [SlotSession]

open PoseLine (bundle)

section Basic
variable [PoseLine] {i : ℕ}

theorem duration_zero (s : Session i) (a : ℕ) {j} (hj : ¬ Positive i j) :
    duration s a j = 0 := by
  rw [duration, delta_zero hj, zero_mul]

variable [Camera]

public theorem seam (s : Session i) (a : ℕ) :
    (snap s a (K i)).arm.still = (snap s (a + 1) 0).arm.still := by
  rw [snap_still s (.inr rfl), snap_still s (.inl (Nat.succ_pos _)), instant, instant, time_seam]

end Basic

/-! ## Knot causality

In particular the downward read at positive steps, without
using the singular message at the current knot.
-/

section Causal
variable [Width] [Intake] [Helm.Pinpoint] [FrameRegistration.Score] [PoseLine]
variable {i : ℕ} (g : PoseLine.Given i)
include g
variable {s s' : Session i} {a j : ℕ}

private lemma instant_eq (hj : Positive i j) (h : HasReg s s' a j) :
    instant s a j = instant s' a j :=
  (g.hasReg h).arm (time_step.mpr hj)

private lemma duration_eq (h : HasRate s s' a j) :
    duration s a j = duration s' a j := by
  by_cases hj : Positive i j
  · exact congrArg _ ((g.hasRate h).rate (time_step.mpr hj))
  · rw [duration_zero s a hj, duration_zero s' a hj]

variable [Camera]

private lemma arm_same (h : HasReg s s' a j) :
    (snap s a j).arm = (snap s' a j).arm := by
  by_cases hy : 0 < a ∨ j = K i
  · have hc : (instant s a j).still = (instant s' a j).still :=
      (g.hasReg h).still (time_mono i a (Nat.le_succ _))
    have hc' : (instant s a (j + 1)).still = (instant s' a (j + 1)).still :=
      (g.hasReg h).still le_rfl
    rw [snap_arm s hy, snap_arm s' hy, duration_eq g h.toHasRate]
    exact (congrArg₂ (fun (x y : Frame) =>
      { x with u := (duration s' a j)⁻¹ • (y.c - x.c) }) hc hc' :)
  · rw [snap_dummy s hy, snap_dummy s' hy]

private lemma k_same (h : HasReg s s' a j) :
    (snap s a j).K = (snap s' a j).K := by
  by_cases hj : Positive i j
  · rw [snap_regular s a hj, snap_regular s' a hj]
    exact (g.hasReg h).regular (time_step.mpr hj)
  simp only [snap, ite_eq_right hj]

variable [Swept] [Photographed i]

/-- The secant data are causal too (arm center at the next knot already determined). -/
public lemma causal (hs : Trial s) (hs' : Trial s') (h : Now s s' a j) :
    snap s a j = snap s' a j := by
  refine snap_ext (duration_eq g h.toHasRate) (arm_same g h.toHasReg)
    (Photographed.same hs hs' h.toPast) (k_same g h.toHasReg) ?_ ?_
  · by_cases hj : Positive i j
    · rw [snap_portJ s a hj, snap_portJ s' a hj]
      exact (g.now h).port (time_step.mpr hj)
    simp only [snap, ite_eq_right hj]
  · rw [snap_flash, snap_flash]
    split
    · rename_i hh
      rw [instant_eq g hh.2 h.toHasReg]
    · rw [arm_same g h.toHasReg]

lemma inward_same (hj : Positive i j) (hs : Trial s) (hs' : Trial s')
    (h : HasReg s s' a j) : inwardSample s a j = inwardSample s' a j := by
  have hq : (snap s a j).q = (snap s' a j).q := Photographed.same hs hs' h.toPast
  simp only [inwardSample, instant_eq g hj h, Spot.reg, Spot.body, hq, k_same g h]

variable [Intake.Charged]

lemma given (hj : Positive i j) (hs : Trial s) (hs' : Trial s') :
    letI := station
    Telegraph.Given a j s s' := by
  let := station
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact ⟨congrArg (· - 1) ((g.hasRate h).rate (time_step.mpr hj)),
      (g.hasRate h).warp (time_step.mpr hj)⟩
  · change sendK s a j = sendK s' a j
    have ht : Age.R.dn i (time i a j) < time i (a + 1) (j + 1) := by
      rw [← time_succ]
      exact time_step.mpr hj
    simp only [sendK, inward_same g hj hs hs' h,
      (Intake.Charged.rate h.toHasRate _ ht).2]
  · change sendJ s a j = sendJ s' a j
    simp only [sendJ, outwardSample, causal g hs hs' h]

end Causal

end

/-! ## Secant and motion

Duration proportional to nominal step via left rate.
Thus we can use Δcenter / duration as a secant boost; no
numerical assumption about minimal *positive* knot spacing.
-/

open Set

private lemma secant_error {x v : ℝ → R3} {a b r ε : ℝ} {u : R3}
    (hx : HasDerivR x v (Icc a b)) (hab : a < b) (hr : 0 < r)
    (hv : ∀ t ∈ Ico a b, ‖v t - r • u‖ ≤ ε * r) :
    ‖((b - a) * r)⁻¹ • (x b - x a) - u‖ ≤ ε := by
  have e := hx.increment hab.le hv
  rw [← mul_smul, mul_assoc, mul_comm r] at e
  have hd := mul_pos (sub_pos.mpr hab) hr
  rwa [← mul_le_mul_iff_left₀ hd, mul_comm, ← norm_smul_of_nonneg hd.le,
    smul_sub, smul_inv_smul₀ hd.ne']

lemma delta_link [Scale] [Params] [Calendar] (i a j : ℕ) :
    delta i (a + 1) j = delta i a j / ratio i ^ 2 := by
  rw [delta, time_succ, time_succ]
  change 1 + time i a (j + 1) / ratio i ^ 2 - (1 + time i a j / ratio i ^ 2) = _
  rw [add_sub_add_left_eq_sub, ← sub_div, delta]

public lemma time_cavity [Scale] [Params] [Calendar] {i a j : ℕ} (h : 0 < a ∨ j = K i) :
    time i a j ∈ cavity i := by
  refine ⟨?_, time_lt_last ..⟩
  rcases a.eq_zero_or_pos with rfl | ha
  · rw [h.resolve_left (lt_irrefl _), time_issue]
  · exact one_le_time ha i j

lemma time_main [Scale] [Params] [Calendar] {i a j : ℕ} (h : 0 < a ∨ j = K i) :
    time i a j ∈ main i :=
  Ico_subset_Ico_left (by norm_num) (time_cavity h)

variable [Scale] [p : Params] [Separated p]
variable {i : ℕ} [bn : Tropical.Funded i]

omit bn in
public lemma thin : thinness i ≤ (vpow 0.1 i)⁻¹ :=
  inv_anti₀ (scalePower_pos ..) (scalePower_mono (by separate) i)

lemma speed_diff {x y : R3} {r d : ℝ}
    (hr : 1/2 ≤ r) (hd : 1/2 ≤ d ∧ d ≤ 2) (hy : ‖y‖ ≤ vpow 0.001 i)
    (hdr : |d - r| ≤ faded i) (h : ‖x - y‖ ≤ faded i) :
    ‖d • x - r • y‖ ≤ chilly 0.05 i * r := by
  rw [← sub_add_sub_cancel (d • x) (d • y), ← smul_sub, ← sub_smul]
  apply (norm_add_le _ _).trans
  rw [norm_smul_of_nonneg (by bank [hd] : 0 ≤ d), norm_smul (d - r), Real.norm_eq_abs]
  bank [hr, hd, hy, hdr, h]

variable [Calendar] [SlotSession] [Width] [Intake] [Helm.Pinpoint] [FrameRegistration.Score] [PoseLine]
variable (g : PoseLine.Given i) (s : Session i)
include g
open PoseLine (bundle)
variable {a j : ℕ}

lemma rate_bounds (t) : Safe (α (bundle s) t) :=
  near_one (((g.snug s).rate t).trans (by bank []))

lemma duration_positive : 0 < duration s a j ↔ Positive i j :=
  (mul_pos_iff_of_pos_right (rate_bounds g s _).pos).trans delta_pos_iff

omit bn in
lemma instant_bearing (ht : time i a j ∈ cavity i) :
    Bearing i (time i a j) (instant s a j) :=
  have h := (g.snug s).track ht
  ⟨h.toAligned.mono thin, h.boost.trans thin⟩

omit bn in
public lemma instant_position (ht : time i a j ∈ cavity i) :
    Position i (time i a j) (instant s a j) :=
  (instant_bearing g s ht).toAligned

variable [Camera]

lemma secant_boost (ha : a ≤ maxAge) (hj : Positive i j) (hy : 0 < a) :
    ‖(snap s a j).arm.u - (instant s a j).u‖ ≤ chilly 0.05 i := by
  rw [snap_arm s (.inl hy)]
  have hc : time i a j ∈ cavity i := time_cavity (.inl hy)
  have hs : Icc (time i a j) (time i a (j + 1)) ⊆ cavity i :=
    fun _ ht => ⟨hc.1.trans ht.1, ht.2.trans_lt (time_lt_last ..)⟩
  apply secant_error ((g.geared s).armMoves.mono hs)
    (time_step.mpr hj) (rate_bounds g s (time i a j)).pos
  intro t ht
  have h := g.osc s ha ht (slice_left hj)
  refine speed_diff (rate_bounds g s _).1 (rate_bounds g s _) ?_
    (h.rate.trans (min_le_left ..)) (h.track.boost.trans (min_le_left ..))
  exact (Eyelet.u (instant_bearing g s hc)).trans (by bank [])

omit bn in
lemma position (h : 0 < a ∨ j = K i) : Position i (time i a j) (snap s a j).arm :=
  (instant_position g s (time_cavity h)).same (snap_still s h) rfl

lemma bearing (ha : a ≤ maxAge) (hy : 0 < a) (hj : Positive i j) :
    Bearing i (time i a j) (snap s a j).arm := by
  refine ⟨position g s (.inl hy), ?_⟩
  have ht : Tracking (instant s a j) (nominal i (time i a j)) (thinness i) :=
    (g.snug s).track (time_cavity (.inl hy))
  exact (norm_sub_le_norm_sub_add_norm_sub _ (instant s a j).u _).trans
    ((add_le_add (secant_boost g s ha hj hy) ht.boost).trans (by bank []))

lemma speed (ha : a ≤ maxAge) :
    ‖(snap s a j).arm.u‖ ≤ big 261 i := by
  by_cases h : 0 < a ∨ j = K i
  · by_cases hj : Positive i j
    · exact Eyelet.u (bearing g s ha (h.resolve_right hj.lt.ne) hj)
    rw [snap_arm s h, duration_zero s a hj]
    simpa using (scalePower_pos (p.B 261) i).le
  rw [snap_dummy s h]
  change ‖(0 : R3)‖ ≤ _
  exact norm_zero.trans_le (scalePower_pos ..).le

omit bn in
lemma positioned : ∃ t ∈ pockets i, Position i t (snap s a j).arm := by
  by_cases h : 0 < a ∨ j = K i
  · have ht := time_cavity h
    exact ⟨_, ⟨ht.1, ht.2.le⟩, position g s h⟩
  · rw [snap_dummy s h]
    have ht := time_cavity (i := i) (a := 0) (.inr rfl)
    rw [time_issue] at ht
    exact ⟨1, ⟨ht.1, ht.2.le⟩, (Eyelet.nominal_position ..).same rfl rfl⟩

/-- Physical warranties on pose, jets, clocks at each session snapshot. -/
public lemma armed [Almanac] [Stamped i] (ha : a ≤ maxAge) : Armed i a j (snap s a j) where
  prices := by
    obtain ⟨_, ht, hp⟩ := positioned g s (a := a) (j := j)
    refine ⟨mul_nonneg (delta_nonneg ..) (rate_bounds g s _).pos.le,
      ?_, (Eyelet.center_small ht hp).trans (by bank []), speed g s ha⟩
    obtain ⟨lo, hi⟩ := Eyelet.length hp
    rw [← div_div, div_eq_inv_mul _ (ratio i), div_eq_inv_mul 2 (ratio i)]
    have hN := (inv_pos.mpr (scalePower_pos HarmonicTransfer.Ex.N i)).le
    exact ⟨(mul_le_mul_of_nonneg_left (by norm_num) hN).trans lo,
      hi.trans (mul_le_mul_of_nonneg_left (by norm_num) hN)⟩
  duration_pos := duration_positive g s
  duration_price := by
    change |delta i a j * _ - _| ≤ _
    rw [← mul_sub_one, abs_mul, abs_of_nonneg (delta_nonneg ..), div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (((g.snug s).rate _).trans thin) (delta_nonneg ..)
  place := position g s
  bearing := bearing g s ha
  regular hj := by rw [snap_regular s a hj]; exact (g.snug s).usual _
  singular hj _ := by rw [snap_portJ s a hj]; exact (g.snug s).foreign _
  flash := by
    rw [snap_flash]
    split
    · rename_i h
      rw [norm_sub_rev]
      exact secant_boost g s ha h.2 h.1
    · rw [sub_self, norm_zero]
      bank []

/-- In positive ages, successive arm spatial data are related by ballistic motion. -/
public lemma march (ha : 0 < a) :
    (snap s a j).toKnot.March (snap s a (j + 1)).toKnot := by
  change (snap s a j).arm.March _ (duration s a j)
  rw [snap_arm s (.inl ha), snap_arm s (.inl ha)]
  have f (j : ℕ) := (g.geared s).fixed (time_main (.inl ha) (j := j))
  refine ⟨?_, ?_, ?_⟩
  · exact congrArg (· * (ratio i)⁻¹) ((f _).1.trans (f _).1.symm)
  · exact (f _).2.trans (f _).2.symm
  · change (instant s a (j + 1)).c = (instant s a j).c +
      duration s a j • (duration s a j)⁻¹ • _
    by_cases hj : Positive i j
    · rw [smul_inv_smul₀ ((duration_positive g s).mpr hj).ne', add_sub_cancel]
    · rw [duration_zero s a hj, zero_smul, add_zero, instant, time_next hj, instant]

/-! ## Ties

The signed discrepancy in the inward receipt reduces to
the two absolute k and warp message discrepancies *at this knot*,
with a score slope factor. No valuation-level argument is
needed for this.
-/

variable (s' : Session i)

section
omit [Separated p] bn

lemma inward_eq (hj : Positive i j)
    (hk : Intake.k s' (time i a j) = sendK s a j)
    (hw : Intake.w s (time i a j) = sendW s' a j) :
    (snap s' a j).K = inwardSample s (a + 1) j := by
  rw [snap_regular s' a hj, (g.geared s').regular_eq (time_life ..)]
  simp only [PoseLine.input, hk, sendK, hw, sendW]
  abel

lemma outward_eq (hj : Positive i j)
    (h : Intake.j s (time i a j) = sendJ s' a j) :
    (snap s (a + 1) j).J = outwardSample s' a j := by
  rw [snap_portJ s (a + 1) hj, (g.geared s).portJ_eq (time_life ..),
    ite_eq_right (not_lt_of_ge (one_le_time (Nat.succ_pos a) i j)), time_up_succ]
  simp only [PoseLine.input, h, sendJ, add_sub_cancel]

lemma sync (h : Positive i j → Intake.d s (time i a j) = sendD s' a j) :
    (snap s (a + 1) j).Sync (snap s' a j).toKnot := by
  change duration s (a + 1) j = _ * duration s' a j
  by_cases hj : Positive i j
  · rw [snap_arm s (.inl (Nat.succ_pos a)), duration, duration, delta_link]
    change _ = ((F (bundle s) (time i (a + 1) j)).l * (ratio i)⁻¹) ^ 2 * _
    rw [(g.geared s).speed (time_main (.inl (Nat.succ_pos a))),
        (g.geared s).rate (time_life ..),
        ite_eq_right (not_lt_of_ge (one_le_time (Nat.succ_pos a) i j)), time_up_succ]
    simp only [PoseLine.input, h hj, sendD, add_sub_cancel]
    ring
  · rw [duration_zero s _ hj, duration_zero s' _ hj, mul_zero]

/-- Exact message ties give exact duration sync and field readings. -/
public lemma edge [Telegraph] [Rolled] (h : Linked s s' a j) :
    Joined i a j (snap s (a + 1) j) (snap s' a j) := by
  cases Rolled.eq
  refine ⟨sync g s s' (fun hj => (h hj).2.2.1), ?_, fun hj => outward_eq g s s' hj (h hj).2.1⟩
  intro hj
  rw [snap_flash, ite_eq_left ⟨Nat.succ_pos _, hj⟩]
  rw [snap_arm s (.inl (Nat.succ_pos a))]
  exact inward_eq g s s' hj (h hj).1 (h hj).2.2.2

end

end Lens

public theorem roll :
    WStep (Intake.Charged PoseLine.Charged Visible)
      (Telegraph Rolled : Telegraph.Charged) := by
  filter_upwards
  intros
  let := station
  refine ⟨station, ⟨rfl⟩, ⟨?_⟩⟩
  filter_upwards [Visible.good, PoseLine.Charged.good] with i hi g
  intro a ha j hj s s' hs hs'
  exact Lens.given g hj hs hs'

end StableCascade.PortObservation

end OAI.MathematicalPhysics.NavierStokes
