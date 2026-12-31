module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Lens.Play
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexWinding.Basic
public import OAI.Analysis.VectorCalculus.ScopedInstances
public import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic
public import OAI.Analysis.IncompressibleFlow.AmbientExtension.Ambient.Extend
public import OAI.Analysis.IncompressibleFlow.VolumePreserving.Bounds
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexWinding.CoordinatesForWinding
import OAI.Analysis.IncompressibleFlow.VolumePreserving.Rotate
import OAI.Analysis.IncompressibleFlow.VolumePreserving.CompositionDistortion

/-! # A winding excursion

A **haul** goes from Cartesian coordinates to a deeply wound tube. First
enter a circular chart; then wind it successively. The rig does each
step separately (always delivering the prescribed endpoint map).

An **excursion** is a haul, a motion at its tip and a return. The motions
have a common schedule. The depth clock and the motion at each step of
the winding portion are independent of entry parameters.
-/

open OAI.Analysis.Calculus.Gevrey OAI.Analysis.IncompressibleFlow.AmbientExtension
open OAI.Analysis.IncompressibleFlow.VolumePreserving OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set Metric
open scoped FastVector

namespace VorticityPreparation.LocalizedVorticity.Lens

/-! ## Circular entry -/

open VortexWinding

def port (δ : ℝ) (O : Axes) (σ : ℝ) (x : R3) : R3 :=
  δ⁻¹ • O.symm x + σ • unitVec 2

lemma port_mem {δ : ℝ} (hp : 0 < δ) (O : Axes) (σ : ℝ) {x : R3} (hx : ‖x‖ ≤ δ) :
    port δ O σ x ∈ ctube 1 1 := by
  have h : ‖δ⁻¹ • O.symm x‖ ≤ 1 := by
    rwa [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
      O.symm.norm_map, inv_mul_le_one₀ hp]
  have a i := ((δ⁻¹ • O.symm x).norm_apply_le i).trans h
  constructor <;>
    simp only [port, PiLp.add_apply, PiLp.smul_apply, unitVec_apply, Fin.reduceEq,
      ↓reduceIte, smul_zero, add_zero] <;>
    exact a _

section entry
open Ambient Filter
open scoped Real Topology

/-- Compact volume motions to enter the winding chart. We need uniform costs,
but need not choose the motions continuously. -/
def Doorway (C : ℝ) : Prop :=
  ∀ {δ}, 1 ≤ δ → ∀ {O}, Proper O → ∀ σ,
    ∃ F : Motion, F.IsMove ∧ F.SupportedIn (ball 0 (C * δ)) ∧ F.Bound (C * δ) ∧
      ∀ x : R3, ‖x‖ ≤ δ / 4 → F 1 x = δ • volumeCoordinates (port δ O σ x)

/-- Entry at a prescribed raw-coordinate offset. -/
def Hatch (C : ℝ) : Prop :=
  ∀ {δ}, 1 ≤ δ → ∀ {O}, Proper O → ∀ {u : R3}, ‖u‖ ≤ 10 → -1.1 ≤ u 1 →
    ∃ F : Motion, F.IsMove ∧ F.SupportedIn (ball 0 (C * δ)) ∧ F.Bound (C * δ) ∧
      ∀ x : R3, ‖x‖ ≤ δ / 4 → F 1 x = δ • volumeCoordinates (δ⁻¹ • O.symm x + u)

lemma hatch : ∃ C ≥ 1, Hatch C := by
  -- Unit-scale: extend the chart uniformly over the offset, and rotate into it.
  let A := closedBall (0 : R3) 10 ∩ {x | -1.1 ≤ x 1}
  have hA : IsCompact A :=
    ((isCompact_closedBall ..).inter_right (isClosed_le continuous_const (by fun_prop)))
  let K := closedBall (0 : R3) (1 / 4)
  have hπ {p} (hp : p ∈ A) {x} (hx : x ∈ ball (0 : R3) (1 / 2)) : -π < (x + p) 1 := by
    change -π < x 1 + p 1
    linarith only [(abs_le.mp (x.norm_apply_le 1)).1, mem_ball_zero_iff.mp hx,
      show -1.1 ≤ p 1 from hp.2, Real.two_le_pi]
  have hs : K ⊆ ball (0 : R3) (1 / 2) := closedBall_subset_ball (by norm_num)
  refine (extend_family_convex (F := fun p x => volumeCoordinates (x + p))
    hA (isCompact_closedBall ..) (convex_closedBall ..) isOpen_univ
    isPreconnected_univ (subset_univ K) ?_ ?_ (fun _ _ _ _ => mem_univ _) ?_).elim ?done
  · exact fun z hz => GevreyAt.post (gevreyAt_snd.add gevreyAt_fst)
      (gAt_volumeCoordinates (hπ hz.1 (hs hz.2)))
  · intro p hp x hx y hy he
    obtain ⟨h0, h1, h2⟩ := rel_iff.mp
      ((volumeCoordinates_eq_volumeCoordinates (hπ hp (hs hx)) (hπ hp (hs hy))).mp he)
    refine add_right_cancel (Clasp.vec_ext h0 h1 (Clasp.Same.eq_of_lt_one h2 ?_))
    suffices |x 2 - y 2| < 1 by simpa using this
    exact (abs_sub ..).trans_lt ((add_le_add
      ((x.norm_apply_le 2).trans (mem_closedBall_zero_iff.mp hx))
      ((y.norm_apply_le 2).trans (mem_closedBall_zero_iff.mp hy))).trans_lt (by norm_num))
  · filter_upwards [isOpen_ball.mem_nhdsSet.mpr hs] with x hx p hp
    rw [fderiv_comp_add_right]
    exact det_volumeCoordinates (hπ hp hx)
  case done =>
    rintro S ⟨hS, -, B, hB, h⟩
    obtain ⟨r, hr⟩ := hS.isBounded.subset_ball 0
    obtain ⟨b, hb, rot⟩ := Motion.rotate_small (show (1 : ℝ) / 4 < 1 by norm_num)
    let C := max r (2 * (max B b) ^ 3)
    have hC : 1 ≤ C := by unfold C; pay [hB, hb]
    refine ⟨C, hC, ?_⟩
    intro δ hδ O hO u hu hμ
    have hp := one_pos.trans_le hδ
    have hd : Proper O.symm :=
      O.toLinearEquiv.det_coe_symm.trans ((congrArg Inv.inv hO).trans inv_one)
    obtain ⟨F, m, s, f, e⟩ := rot O.symm hd
    obtain ⟨G, n, -, t, g, l⟩ := h u ⟨mem_closedBall_zero_iff.mpr hu, hμ⟩
    refine ⟨(F.trans G).dilate δ, (m.trans n).dilate _, ?_, ?_, ?_⟩
    · rw [mul_comm]
      exact ((s.mono (ball_subset_ball hC)).trans
        (t.mono (hr.trans (ball_subset_ball (le_max_left ..))))).dilate_ball hp
    · have w := (f.mono (le_max_right ..)).trans (g.mono (le_max_left ..))
      exact (w.mono (le_max_right ..)).dilate hδ hp.ne' (abs_of_pos hp).le (by pay [hδ])
    · intro x hx
      have hx' : δ⁻¹ • x ∈ K := by
        unfold K
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hp)]
        trop [hδ, hx, show (0 : ℝ) < 4 by norm_num]
      rw [(F.trans G).dilate_apply hp.ne', Motion.trans_apply, e hx',
        l.self_of_nhdsSet (by simpa [K, -map_smul] using hx'), map_smul]

lemma doorway : ∃ C ≥ 1, Doorway C := by
  obtain ⟨C, c, g⟩ := hatch
  refine ⟨_, c, ?_⟩
  intro δ d O p σ
  have h : ‖(Int.fract σ • unitVec 2 : R3)‖ ≤ 10 := by
    rw [norm_smul, norm_unitVec, mul_one, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one σ).le.trans (by norm_num)
  obtain ⟨F, m, s, b, e⟩ := g d p h (by simp; norm_num)
  refine ⟨_, m, s, b, fun x hx => ?_⟩
  have u : (⌊σ⌋ : ℝ) • (unitVec 2 : R3) = period ⌊σ⌋ := by
    ext i; fin_cases i <;> simp
  rw [e x hx, Int.fract, sub_smul, ← add_sub_assoc, port, u, sub_eq_add_neg,
    ← period_neg, volumeCoordinates_add_period]

end entry

/-! ## A haul -/

open Motion

/-- The model supplies a sequence of actual steps (before synthesis),
plus their scale schedule: `growth w ^ j` is the room enlargement at
depth `j`. -/
class Drum (W : Type) where
  turn : W → ℕ → Motion
  growth : W → ℝ

instance : Drum Single := ⟨Single.step, Single.L⟩

/-- A winding apparatus and its budget. -/
structure Spool (W : Type) [Drum W] where
  w : W
  J : ℕ
  P : ℝ
  Q : ℝ
  δ : ℝ

instance {W : Type} [Drum W] [Inhabited W] : Inhabited (Spool W) := ⟨⟨default, 0, 1, 1, 1⟩⟩

/-- A sealed step, with tame cost too. -/
structure Win (r : Rig) (Q : ℝ) (F : Motion) : Prop where
  sealed : r.Seal Q F
  bound : F.Bound Q

lemma Rig.Does.take {r : Rig} {K Q} (h : r.Does K Q) {F : Motion} (m : F.IsMove)
    (s : F.SupportedIn (closedBall 0 r.seat)) (b : F.Bound K) :
    Win r Q (r.cmd F) ∧ r.cmd F 1 = F 1 :=
  let ⟨g, b', e⟩ := h.act m s b
  ⟨⟨g, b'⟩, e⟩

lemma Rig.Does.take_dilate {r : Rig} {K Q} (h : r.Does K Q)
    {F : Motion} {R S P} (m : F.IsMove)
    (s : F.SupportedIn (closedBall 0 S)) (b : F.Bound P)
    (p : 0 < R) (seat : R * S ≤ r.seat) (fee : P * max R R⁻¹ ≤ K) :
    Win r Q (r.cmd (F.dilate R)) ∧ r.cmd (F.dilate R) 1 = F.dilate R 1 := by
  refine h.take (m.dilate _) ((s.dilate_closedBall p.le).mono (closedBall_subset_closedBall seat))
    ((b.dilate ?_ p.ne' ?_ ?_).mono fee)
  all_goals pay [p]

namespace Spool

variable {W : Type} [Drum W] (d : Spool W) (r : Rig)

structure Bare : Prop where
  one_le : 1 ≤ d.P
  J_le : (d.J : ℝ) ≤ d.P
  large : 100 ≤ d.Q
  overhead : d.P ≤ d.Q
  dil : 0 < d.δ
  lo : d.δ⁻¹ ≤ d.Q
  hi : d.δ ≤ d.Q

structure Ready (d : Spool Single) : Prop extends Single.Law d.w d.J d.P, d.Bare

def step (j : ℕ) : Motion := (Drum.turn d.w j).dilate d.δ

structure Armed : Prop extends d.Bare where
  win : ∀ j < d.J, Win r d.Q (r.cmd (d.step j)) ∧ r.cmd (d.step j) 1 = d.step j 1

def wheel := endpoints (Drum.turn d.w)
def roll (j : ℕ) : Motion := (d.wheel j).dilate d.δ

/-- As a motion for warp estimates. -/
def woundMotion (E : Motion) (j : ℕ) : Motion :=
  (E.freeze 1).trans (d.roll j)

/-- Global map after entrance and `j` steps. -/
def wound (E : Motion) (j : ℕ) : R3 → R3 :=
  d.roll j 0 ∘ E 1

/-- An instantaneous map in a haul of `j` completed windings,
allowing in-progress motions. -/
def Snapshot (E : Motion) (j : ℕ) (f : R3 → R3) : Prop :=
  ∃ (post : Motion) (u : ℝ), post.Bound (d.Q ^ 4) ∧ f = post u ∘ d.wound E j

def time : ℕ → ℝ
  | 0 => 0
  | j + 1 => 5 / 8 + j / (8 * d.Q)

def cmd (E : Motion) : ℕ → Motion
  | 0 => E
  | j + 1 => r.cmd (d.step j)

def haul (E : Motion) := chain d.time (d.cmd r E) (d.J + 1)

def clock (t : ℝ) := min d.J ⌊(t - 5 / 8) * (8 * d.Q)⌋₊

lemma clock_le (t) : d.clock t ≤ d.J := min_le_left ..

lemma time_one : d.time 1 = 5 / 8 := by simp [time]

variable {d r} {t : ℝ}

namespace Bare
variable (h : d.Bare)
include h

lemma q1 : 1 ≤ d.Q := (by norm_num : (1 : ℝ) ≤ 100).trans h.large

lemma q0 : 0 < d.Q := one_pos.trans_le h.q1

lemma time_fast : d.time (d.J + 1) ≤ 3 / 4 := by
  unfold time
  rw [← le_sub_iff_add_le']
  norm_num
  pay [h.J_le, h.overhead, h.large]

lemma time_end : d.time (d.J + 1) ≤ 1 :=
  h.time_fast.trans (by norm_num)

lemma spacing (i) : (8 * d.Q)⁻¹ ≤ d.time (i + 1) - d.time i := by
  cases i with
  | zero => rw [time_one, time, sub_zero]; pay [h.large]
  | succ i =>
    unfold time
    rw [add_sub_add_left_eq_sub, Nat.cast_succ, add_div, add_sub_cancel_left, one_div]

lemma clock_zero (ht : t ≤ 5 / 8) : d.clock t = 0 := by
  rw [clock, Nat.floor_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht)
    (by pay [h.large])), Nat.min_zero]

lemma le_clock {i : ℕ} (hi : i ≤ d.J) (ht : 5 / 8 ≤ t) :
    i ≤ d.clock t ↔ d.time (i + 1) ≤ t := by
  have hp : 0 < 8 * d.Q := by pay [h.large]
  rw [time, ← le_sub_iff_add_le', div_le_iff₀ hp, clock, le_min_iff, and_iff_right hi,
    Nat.le_floor_iff (mul_nonneg (sub_nonneg.mpr ht) hp.le)]

lemma clock_end (ht : 1 ≤ t) : d.clock t = d.J :=
  (d.clock_le t).antisymm ((h.le_clock le_rfl ((by norm_num : (5 : ℝ) / 8 ≤ 1).trans ht)).mpr
    (h.time_end.trans ht))

lemma wound_zero (E) : d.wound E 0 = E 1 := by
  funext x
  rw [wound, Function.comp_apply, roll, wheel, endpoints, refl.dilate_apply h.dil.ne',
    refl_apply, smul_inv_smul₀ h.dil.ne']

lemma wound_succ (E j) : d.wound E (j + 1) = d.step j 1 ∘ d.wound E j := by
  funext x
  simp only [wound, Function.comp_apply, step, roll, dilate_apply _ h.dil.ne',
    wheel, endpoints, trans_apply, freeze_apply, inv_smul_smul₀ h.dil.ne']

/-- Endpoint snapshots. -/
lemma wound_snap (E j) : d.Snapshot E j (d.woundMotion E j 0) :=
  ⟨refl, 0, refl_bound.mono (by pay [h.large]), rfl⟩

/-- Tame motion as snapshot at depth zero.
Charge a final move to undo the entrance. -/
lemma light {E H : Motion} (e : E.Bound d.Q) (b : H.Bound d.Q) (t) :
    d.Snapshot E 0 (H t) := by
  refine ⟨_, t, ((e.symm.freeze 1).trans b).mono (by pay [h.large]), ?_⟩
  rw [h.wound_zero]
  funext x
  rw [Function.comp_apply, trans_apply, freeze_apply, symm_apply_apply]

end Bare

namespace Ready
variable {d : Spool Single} (h : d.Ready)
include h

/-- Formula at a point placed in the winding chart by the entrance. -/
lemma wound_chart {E : Motion} {x y : R3} (hy : y ∈ ctube 1 1)
    (he : E 1 x = d.δ • volumeCoordinates y) (j) : d.wound E j x = d.δ • d.w.chart j y := by
  rw [wound, Function.comp_apply, he, roll, dilate_apply _ h.dil.ne',
    inv_smul_smul₀ h.dil.ne', show d.wheel = d.w.roll from rfl,
      h.toBase.roll_volumeCoordinates _ _ hy]

end Ready

namespace Armed
variable (h : d.Armed r) {E : Motion}
include h

lemma steps (e : Win r d.Q E) (i) (hi : i < d.J + 1) : Win r d.Q (d.cmd r E i) := by
  cases i with
  | zero => exact e
  | succ i => exact (h.win i (Nat.lt_of_succ_lt_succ hi)).1

lemma schedule (e : Win r d.Q E) : IsChain d.time (d.cmd r E) (d.J + 1) where
  lt i _ := sub_pos.mp ((by pay [h.large] : 0 < (8 * d.Q)⁻¹).trans_le (h.spacing i))
  move i hi := (h.steps e i hi).sealed.move

lemma sealed {p} (hr : r.Good p) (e : Win r d.Q E) :
    r.Seal (d.Q ^ 3) (d.haul r E) :=
  Rig.Seal.mono hr (Rig.Seal.chain hr h.q1 (by pay [h.large] : 1 ≤ 8 * d.Q) le_rfl
    h.time_end (fun i _ => h.spacing i) (fun i hi => (h.steps e i hi).sealed))
    (by pay [h.large])

lemma endpoint (t) (j) (hj : j ≤ d.J) :
    endpoints (d.cmd r E) (j + 1) t = d.wound E j := by
  induction j with
  | zero => rw [h.wound_zero]; rfl
  | succ j ih =>
    funext x
    rw [endpoints, trans_apply, freeze_apply, ih (Nat.le_of_succ_le hj), cmd, (h.win j hj).2,
      h.wound_succ, Function.comp_apply]

lemma full (e : Win r d.Q E) : d.haul r E 1 = d.wound E d.J :=
  ((h.schedule e).after h.time_end).trans (h.endpoint _ _ le_rfl)

lemma common (ht : 5 / 8 ≤ t) :
    ∃ (post : Motion) (u : ℝ), post.Bound d.Q ∧
      ∀ E, Win r d.Q E → d.haul r E t = post u ∘ d.wound E (d.clock t) := by
  set j := d.clock t
  have hj : j ≤ d.J := d.clock_le _
  have h0 := (h.le_clock hj ht).mp le_rfl
  rcases lt_or_eq_of_le hj with lt | eq
  · have h1 : t ≤ d.time (j + 1 + 1) :=
      le_of_not_ge (fun g => Nat.not_succ_le_self j ((h.le_clock lt ht).mpr g))
    refine ⟨r.cmd (d.step j), (t - d.time (j + 1)) / (d.time (j + 1 + 1) - d.time (j + 1)),
      (h.win j lt).1.bound, fun E e => ?_⟩
    funext x
    rw [haul, (h.schedule e).on (Nat.succ_lt_succ lt) ⟨h0, h1⟩, trans_apply,
      h.endpoint t j hj]
    rfl
  · rw [eq] at h0 ⊢
    exact ⟨refl, 0, refl_bound.mono h.q1, fun E e =>
      ((h.schedule e).after h0).trans (h.endpoint t d.J le_rfl)⟩

lemma snapshot (e : Win r d.Q E) (t) : d.Snapshot E (d.clock t) (d.haul r E t) := by
  rcases le_total t (5 / 8) with le | ge
  · have pre : d.haul r E t = E ((t - d.time 0) / (d.time 1 - d.time 0)) :=
      (h.schedule e).prefix_eq (Nat.succ_le_succ (Nat.zero_le _))
        (d.time_one.symm ▸ le)
    rw [h.clock_zero le, pre]
    exact h.light e.bound e.bound _
  · obtain ⟨post, u, b, g⟩ := h.common ge
    exact ⟨_, _, b.mono (by pay [h.large]), g E e⟩

end Armed

end Spool

/-! ## Round trip -/

def trip (a b : ℝ) (F H : Motion) : Motion :=
  ((F.slot 0 a).trans (H.slot a b)).trans (F.reverse.slot b 1)

structure Fare (a b : ℝ) : Prop where
  pos : 0 < a
  tip : a / 2 ≤ b - a
  home : a / 2 ≤ 1 - b

def returnTime (a b t : ℝ) := min 1 (min (t / a) ((1 - t) / (1 - b)))

def fare : ℝ := 2 / 5
lemma fare_good : Fare fare (3 / 5) := by constructor <;> norm_num [fare]

namespace Fare
variable {a b : ℝ} (h : Fare a b)
include h

lemma gap : a < b := by linarith [h.tip, h.pos]
lemma last : b < 1 := by linarith [h.home, h.pos]
lemma room : 0 < 1 - b := sub_pos.mpr h.last

variable {t : ℝ}

lemma high {x : ℝ} (hx : x ≤ 1) :
    x ≤ returnTime a b t ↔ t ∈ Icc (x * a) (1 - x * (1 - b)) := by
  rw [returnTime, le_min_iff, and_iff_right hx, le_min_iff, le_div_iff₀ h.pos,
    le_div_iff₀ h.room, le_sub_comm]
  rfl

lemma top (ht : t ∈ Icc a b) : returnTime a b t = 1 :=
  le_antisymm (min_le_left ..) ((h.high le_rfl).mpr (by simpa using ht))

variable {F H : Motion} (hf : F.IsMove) (hg : H.IsMove)
include hf hg

lemma endpt : trip a b F H 1 = F.symm 1 ∘ H 1 ∘ F 1 := by
  funext x
  rw [trip, trans_apply, trans_apply, hf.after h.pos (h.gap.trans h.last).le,
    hg.after h.gap h.last.le, hf.reverse.after h.last le_rfl, hf.reverse_one]
  rfl

lemma go (ht : t ≤ a) : trip a b F H t = F (returnTime a b t) := by
  funext x
  rw [trip, trans_apply, trans_apply, hf.reverse.before h.last (ht.trans h.gap.le),
    hg.before h.gap ht, returnTime,
    min_eq_left (((div_le_one h.pos).mpr ht).trans
      ((one_le_div h.room).mpr (by linarith [h.gap]))),
    min_eq_right ((div_le_one h.pos).mpr ht), slot_apply, sub_zero, sub_zero]
  rfl

omit hg in
lemma stay (ht : t ∈ Icc a b) :
    trip a b F H t = H ((t - a) / (b - a)) ∘ F 1 := by
  funext x
  rw [trip, trans_apply, trans_apply, hf.reverse.before h.last ht.2, hf.after h.pos ht.1]
  rfl

lemma switch : (trip a b F H).velocity b = 0 := by
  have hb := right_mem_Icc.mpr h.gap.le
  calc
    _ = ((F.freeze 1).trans (H.slot a b)).velocity b :=
      velocity_congr hb (uniqueDiffOn_Icc h.gap b hb) fun _ => h.stay hf
    _ = 0 := by
      funext x
      rw [velocity_freeze_trans, velocity_slot, div_self (sub_pos.mpr h.gap).ne',
        hg.velocity_stop _ le_rfl, Pi.zero_apply, smul_zero]

lemma back (ht : b ≤ t) : trip a b F H t = F (returnTime a b t) ∘ trip a b F H 1 := by
  have e : 1 - (t - b) / (1 - b) = returnTime a b t := by
    have hle := (div_le_one h.room).mpr (sub_le_sub_left ht 1)
    rw [returnTime, min_eq_right (hle.trans ((one_le_div h.pos).mpr (h.gap.le.trans ht))),
      min_eq_right hle, one_sub_div h.room.ne']
    ring
  funext x
  rw [h.endpt hf hg, trip, trans_apply, trans_apply, hf.after h.pos (h.gap.le.trans ht),
    hg.after h.gap ht, slot_apply, reverse_apply, e]
  rfl

omit hg in
lemma closed : trip a b F refl 1 = id := by
  rw [h.endpt hf refl_isMove]
  funext x; exact F.symm_apply_apply 1 x

omit hg in
lemma dwell (t) : trip a b F refl t = F (returnTime a b t) := by
  rcases le_total t a with ht | ht
  · exact h.go hf refl_isMove ht
  rcases le_total t b with ht' | ht'
  · rw [h.stay hf ⟨ht, ht'⟩, h.top ⟨ht, ht'⟩]; rfl
  · rw [h.back hf refl_isMove ht', h.closed hf, Function.comp_id]

omit hf hg
/-- Score the whole round trip. -/
lemma sealed {p r Q} (hr : Rig.Good r p)
    (hf : r.Seal Q F) (hg : r.Seal Q H) :
    r.Seal (Q * (a / 2)⁻¹) (trip a b F H) := by
  let T : ℕ → ℝ | 0 => 0 | 1 => a | 2 => b | _ => 1
  let f : ℕ → Motion | 0 => F | 1 => H | _ => F.reverse
  have hcost : 1 ≤ (a / 2)⁻¹ := by pay [h.pos, (h.gap.trans h.last).le]
  rw [show trip a b F H = chain T f 3 from Motion.ext fun _ _ => rfl]
  refine Rig.Seal.chain hr hf.one_le hcost le_rfl le_rfl ?_ ?_
  · intro j hj
    rw [inv_inv]
    interval_cases j
    · change _ ≤ a - 0; rw [sub_zero]; pay [h.pos]
    · exact h.tip
    · exact h.home
  · intro j hj
    interval_cases j
    · exact hf
    · exact hg
    · exact Rig.Seal.reverse hr hf

end Fare

/-! ## Transverse slices -/

/-- The turns keep meridians and act affinely across them. -/
lemma turns_slice (w : Single) (j : ℕ) (y : R3) (a b : ℝ) :
    w.turns j (y + (a • unitVec 0 + b • unitVec 1)) =
      w.turns j y + ((w.X j * a) • unitVec 0 + (w.Y j * b) • unitVec 1) := by
  apply Clasp.vec_ext <;>
    simp only [PiLp.add_apply, PiLp.smul_apply, Single.turns_fst, Single.turns_snd, Single.turns_thd,
      unitVec_apply, Fin.reduceEq, ↓reduceIte, smul_eq_mul,
        mul_zero, mul_one, zero_add, add_zero, mul_add] <;>
    rw [add_right_comm]

lemma turns_shift (w : Single) (j : ℕ) (y : R3) (a : ℝ) :
    w.turns j (y + a • unitVec 0) = w.turns j y + (w.X j * a) • unitVec 0 := by
  simpa only [zero_smul, add_zero, mul_zero] using turns_slice w j y a 0

/-! ## Arming a spool -/

namespace Spool

variable (d : Spool Single) (r : Rig)

/-- Placement from Cartesian coordinates at scale `δ`. -/
structure Placed (O : Axes) (σ : ℝ) (E : Motion) : Prop where
  proper : Proper O
  bound : E.Bound d.Q
  hit (x : R3) : ‖x‖ ≤ d.δ / 4 →
    E 1 x = d.δ • volumeCoordinates (port d.δ O σ x)

structure Setup : Prop extends d.Ready, d.Armed r where
  place : ∀ O, Proper O → ∀ σ, ∃ E, Win r d.Q E ∧ d.Placed O σ E

variable {d r}

lemma Placed.chart {O σ E} (e : d.Placed O σ E) (h : d.Ready)
    {x : R3} (hx : ‖x‖ ≤ d.δ / 4) (j : ℕ) :
    d.wound E j x = d.δ • d.w.chart j (port d.δ O σ x) :=
  h.wound_chart (port_mem h.dil _ _ (hx.trans (div_le_self h.dil.le (by norm_num))))
    (e.hit x hx) j

lemma Bare.arm_drum {W : Type} [Drum W] {d : Spool W} (h : d.Bare) {K} (hr : r.Does K d.Q)
    (hs : d.δ * (4 * d.P) ≤ r.seat) (hk : d.P * max d.δ d.δ⁻¹ ≤ K)
    (hf : ∀ j < d.J, (Drum.turn d.w j).IsMove ∧ (Drum.turn d.w j).Bound d.P ∧
      (Drum.turn d.w j).SupportedIn (ball 0 (4 * d.P))) :
    d.Armed r := by
  refine ⟨h, fun j hj => ?_⟩
  obtain ⟨m, b, s⟩ := hf j hj
  exact hr.take_dilate m (s.mono ball_subset_closedBall) b h.dil hs hk

namespace Ready

lemma arm (h : d.Ready) {K} (hr : r.Does K d.Q)
    (hs : d.δ * (4 * d.P) ≤ r.seat) (hk : d.P * max d.δ d.δ⁻¹ ≤ K) :
    d.Armed r := by
  refine h.arm_drum hr hs hk fun j hj => ⟨h.move _, h.bound j hj.le,
    (h.supp j hj.le).mono (ball_subset_ball ?_)⟩
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (pow_le_pow_right₀ h.L_one hj).trans h.pow_L_le

lemma setup (h : d.Ready) {K C} (hc : Doorway C) (hr : r.Does K d.Q)
    (hs : d.δ * (4 * d.P) ≤ r.seat) (hk : d.P * d.δ ≤ K)
    (hp : 1 ≤ d.δ) (hs' : C * d.δ ≤ r.seat) (hk' : C * d.δ ≤ K) :
    d.Setup r := by
  have a := h.arm hr hs (by rwa [max_eq_left (by trop [hp])])
  refine ⟨h, a.win, fun O hO σ => ?_⟩
  obtain ⟨F, m, s, b, e⟩ := hc hp hO σ
  obtain ⟨w, e'⟩ := hr.take m (s.mono ((ball_subset_ball hs').trans ball_subset_closedBall))
    (b.mono hk')
  exact ⟨_, w, hO, w.bound, e'.symm ▸ e⟩

end Ready
end Spool

/-! ## Readiness for a two-frame excursion -/

namespace Spool
variable {W : Type} [Drum W]

def roof (d : Spool W) := d.δ * Drum.growth d.w ^ d.J

/-- The normalized tip coordinates of any label at depth.
In these coordinates the tip motion is undilated. -/
def crown (d : Spool W) (E : Motion) (x : R3) := d.roof⁻¹ • d.wound E d.J x

def tip (d : Spool W) (r : Rig) (a b : ℝ) (E F : Motion) :=
  trip a b (d.haul r E) (r.cmd (F.dilate d.roof))

/-- A trip with a tip action. Each half has normal snapshot form in
its own labels; there is a change of labels at `b`. -/
structure Voyage (d : Spool W) (r : Rig) (a b : ℝ) (E H F : Motion) : Prop where
  sealed : r.Seal (d.Q ^ 3 * (a / 2)⁻¹) F
  switch : F.velocity b = 0
  pos : 0 < d.roof
  yaw : Function.Semiconj (d.wound E d.J) (F 1) (H.dilate d.roof 1)
  outward {t} : t ≤ b → ∃ j ≤ d.J, d.Snapshot E j (F t)
  returning {t} : b ≤ t → ∃ j ≤ d.J, d.Snapshot E j (F t ∘ F.symm 1)

variable {d : Spool W} {p : Cell} {r : Rig} {E : Motion}

namespace Voyage
variable {a b : ℝ} {H F : Motion} (v : d.Voyage r a b E H F)
include v

lemma inj : Function.Injective (d.crown E) :=
  fun _ _ eq => ((d.woundMotion E d.J).bijective 0).1
    (smul_right_injective _ (inv_ne_zero v.pos.ne') eq)

/-- In the crown coordinates, the total change is exactly the requested tip action. -/
lemma mirror : Function.Semiconj (d.crown E) (F 1) (H 1) := by
  intro x
  rw [crown, v.yaw, dilate_apply _ v.pos.ne', inv_smul_smul₀ v.pos.ne']
  rfl

end Voyage

lemma Armed.voyage (h : d.Armed r) (hr : r.Good p) (e : Win r d.Q E)
    {a b} (k : Fare a b)
    {K S P} {G : Motion} (u : r.Does K d.Q)
    (mg : G.IsMove) (sg : G.SupportedIn (closedBall 0 S)) (bg : G.Bound P)
    (room : 0 < d.roof) (seat : d.roof * S ≤ r.seat)
    (fee : P * max d.roof d.roof⁻¹ ≤ K) :
    d.Voyage r a b E G (d.tip r a b E G) := by
  obtain ⟨g, act⟩ := u.take_dilate mg sg bg room seat fee
  unfold tip
  generalize r.cmd _ = H at g act ⊢
  have w := h.sealed hr e
  have f := w.move
  have m := g.sealed.move
  refine ⟨k.sealed hr w (Rig.Seal.mono hr g.sealed (by pay [h.large])),
    k.switch f m, room, ?_, ?_, ?_⟩
  · rw [← h.full e, k.endpt f m, act]
    intro x; simp only [Function.comp_apply, apply_symm_apply]
  · intro t ht
    rcases le_total t a with lo | lo
    · rw [k.go f m lo]; exact ⟨_, d.clock_le _, h.snapshot e _⟩
    · rw [k.stay f ⟨lo, ht⟩, h.full e]
      exact ⟨_, le_rfl, _, _, g.bound.mono (by pay [h.large]), rfl⟩
  · intro t ht
    have g' : trip a b (d.haul r E) H t ∘ (trip a b (d.haul r E) H).symm 1 =
        d.haul r E (returnTime a b t) := by
      rw [k.back f m ht]
      funext x; simp only [Function.comp_apply, apply_symm_apply]
    rw [g']
    exact ⟨_, d.clock_le _, h.snapshot e _⟩

end Spool
/-! ## Amplification of translations by a Single lens -/

abbrev core := ctube (1 / 2) (1 / 2)

def jog (u v : ℝ → ℝ) (x : R3) :=
  x + (u (x 2) • unitVec 0 + v (x 2) • unitVec 1)

namespace Spool

variable (d : Spool Single)

def raw (O : Axes) (x : R3) := d.w.turns d.J (port d.δ O 0 x)
def scale := d.w.X d.J * d.δ⁻¹

variable {d} {E : Motion} {O : Axes} {x : R3}

lemma Placed.crown (e : d.Placed O 0 E) (h : d.Ready) (p : 0 < d.roof) (j : 0 < d.J)
    (hx : ‖x‖ ≤ d.δ / 4) :
    d.crown E x = volumeCoordinates (d.raw O x) ∧ d.raw O x ∈ core := by
  constructor
  · rw [Spool.crown, e.chart h hx, Single.chart, smul_smul d.δ]
    exact inv_smul_smul₀ p.ne' _
  · have in_port := port_mem h.dil O 0 (hx.trans (div_le_self h.dil.le (by norm_num)))
    exact tube_subset_ctube (h.turns_half j in_port)

/-- Match any transverse tip translation to the corresponding amplified shear
in the entrance aperture. -/
lemma Voyage.shear {r a b} {H F : Motion} (v : d.Voyage r a b E H F)
    (e : d.Placed O 0 E) (h : d.Ready) (j : 0 < d.J) (round : d.w.d = d.w.e)
    {ρ} (pitch : d.δ = ρ * d.w.m ^ d.J)
    (f g : ℝ → ℝ)
    (move : let J := jog (d.scale • f) (d.scale • g)
            ∀ z ∈ core, J z ∈ core → H 1 (volumeCoordinates z) = volumeCoordinates (J z))
    {y} (hx : ‖x‖ ≤ d.δ / 4) (hy : ‖y‖ ≤ d.δ / 4)
    (eq : let t := O.symm x 2 / ρ
          y = x + O (f t • unitVec 0 + g t • unitVec 1)) :
    F 1 x = y := by
  obtain ⟨l, m⟩ := e.crown h v.pos j hx
  obtain ⟨k, n⟩ := e.crown h v.pos j hy
  apply v.inj
  rw [v.mirror, l, k]
  have lon : d.raw O x 2 = O.symm x 2 / ρ := by
    rw [raw, Single.turns_thd, port, zero_smul, add_zero]
    change _ * (d.δ⁻¹ * O.symm x 2) = _
    rw [pitch]
    have := h.m_pos
    field_simp
  have shift : d.raw O y = jog (d.scale • f) (d.scale • g) (d.raw O x) := by
    rw [eq, jog, lon]
    have iso : d.w.Y d.J = d.w.X d.J := by rw [Single.X, Single.Y, round]
    simp only [raw, port, zero_smul, add_zero]
    rw [map_add, O.symm_apply_apply]
    simp only [smul_add, smul_smul, turns_slice, Pi.smul_apply, smul_eq_mul, scale, mul_assoc, iso]
  rw [shift] at n ⊢
  exact move _ m n

end Spool

end VorticityPreparation.LocalizedVorticity.Lens

end

end OAI.MathematicalPhysics.NavierStokes
