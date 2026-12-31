module

public import OAI.MathematicalPhysics.NewtonianGravity.OutgoingSpec
public import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Geometry
public import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.MissSpec
import OAI.MathematicalPhysics.NewtonianGravity.NBodyBasic
import OAI.MathematicalPhysics.NewtonianGravity.Geometry
import OAI.MathematicalPhysics.NewtonianGravity.Mass.Dynamics
import OAI.MathematicalPhysics.NewtonianGravity.FlowBasic
import OAI.MathematicalPhysics.NewtonianGravity.One.Train
import OAI.MathematicalPhysics.NewtonianGravity.Mass.Center
import OAI.MathematicalPhysics.NewtonianGravity.Mass.Symmetry
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The flight in physical units

From K on a half flight: the flow to the middle and safety
features along the way.

* Any snapshot during such a portion satisfies the diameter and
  shrinking-pair conclusions; for the central departure this supplies
  the launch bounds (given energy). For two such departures, positive
  times between their cuts within the portion are comparable in
  encounter units.
* In the through case the positional beam persists throughout the
  portion (including on either side of a common middle).
* In the missed case there is scattering. We obtain clearance in
  encounter units by the geometry estimates on the inertial rays.
  Apply the outgoing test, and observe site velocities in the
  cone remain large in projection. This supplies the signal by a
  one-dimensional mean-value argument.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Problem
open Set Filter
open Ultrafilter renaming eventually_imp → ul_imp
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.FastBox
    OAI.MathematicalPhysics.NewtonianGravity.FastVolume OAI.MathematicalPhysics.NewtonianGravity.FastCoord
set_option maxSynthPendingDepth 3

variable {P : Problem}

/-! ## Physical safety and launch bounds -/

namespace Query
variable (q : P.Query)

/-- Duration of a half flight in physical units;
with sign convention to be nonnegative whether going forward or backward. -/
@[expose] public def extent (s : Side) (τ : ℝ) := s.time τ * q.tick

lemma units_extent (s : Side) (τ : ℝ) :
    q.extent s τ * q.V ^ 3 = q.L * s.time τ := by
  rw [extent, tick, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ q.V_pos.ne'), mul_comm]

lemma units_directed (s : Side) (τ : ℝ) :
    s.time (q.extent s τ) * q.V ^ 3 = q.L * τ := by
  cases s
  · exact q.units_extent _ _
  · rw [Side.time_past, neg_mul, units_extent, Side.time_past, mul_neg, neg_neg]

lemma flow_units (t : ℝ) (x : P.D.State) :
    (P.m.vf P.D.d).flow (t * q.V ^ 3) (similarity q.V x) =
      similarity q.V ((P.m.vf P.D.d).flow t x) := by
  rw [P.m.flow_similarity q.V_pos, mul_div_cancel_right₀ _ (pow_ne_zero _ q.V_pos.ne')]

variable {q} {s : Side} {τ : ℝ} {y : Tile P.D} {z : P.D.State}
variable (half : q.ToMiddle s y τ z)
include half

public lemma ToMiddle.mem_end :
    s.time (q.extent s τ) ∈ (P.m.vf P.D.d).times (q.cut s y) := by
  rw [← mul_div_cancel_right₀ (s.time _) (pow_ne_zero 3 q.V_pos.ne'),
    ← P.m.times_similarity q.V_pos, units_directed]
  exact half.time

public lemma ToMiddle.flow_end :
    (P.m.vf P.D.d).flow (s.time (q.extent s τ)) (q.cut s y) = z := by
  have f := q.flow_units (s.time (q.extent s τ)) (q.cut s y)
  rw [units_directed, half.flow] at f
  have h := congrArg (similarity q.V⁻¹) f.symm
  rwa [similarity_similarity, similarity_similarity, inv_mul_cancel₀ q.V_pos.ne',
    similarity_one, similarity_one] at h

public lemma ToMiddle.on_path {b : ℝ} (hb : b ∈ Icc 0 (q.extent s τ)) :
    s.time b ∈ (P.m.vf P.D.d).times (q.cut s y) := by
  rw [← VF.mem_times_orient]
  exact VF.uIcc_subset_times _ ((VF.mem_times_orient ..).mpr half.mem_end)
    (Icc_subset_uIcc hb)

omit half in
lemma elapsed {b : ℝ} (hb : b ∈ Icc 0 (q.extent s τ)) :
    b * q.V ^ 3 ∈ Icc 0 (q.L * s.time τ) := by
  have h := pow_nonneg q.V_pos.le 3
  rw [← units_extent]; exact ⟨mul_nonneg hb.1 h, mul_le_mul_of_nonneg_right hb.2 h⟩

omit half in
lemma directed (s : Side) (a b : ℝ) : s.time (a * b) = s.time a * b := by
  cases s <;> simp

lemma ToMiddle.safety {b : ℝ} (hb : b ∈ Icc 0 (q.extent s τ)) :
    K.Safety P.t P.m q.site q.L (q.cap s y) (b * q.V ^ 3)
      (similarity q.V ((P.m.vf P.D.d).flow (s.time b) (q.cut s y))) := by
  rw [← q.flow_units, ← directed]
  exact half.safe _ (elapsed hb)

lemma ToMiddle.extrapolate {b : ℝ} (hb : b ∈ Icc 0 (q.extent s τ)) (j) :
    let x := (P.m.vf P.D.d).flow (s.time b) (q.cut s y)
    q.V ^ 2 * ‖x.1 j - P.rayPos z (s.time (b - q.extent s τ)) (P.t.site j)‖ ≤ √q.L := by
  intro x
  let dt := s.time (b - q.extent s τ)
  have c : s.time b * q.V ^ 3 - q.L * τ = dt * q.V ^ 3 := by
    unfold dt; rw [Side.time_sub, sub_mul, units_directed]
  have e : P.t.sites P.m (similarity q.V z).1 +
      (dt * q.V ^ 3) • P.t.sites P.m (similarity q.V z).2 =
      q.V ^ 2 • P.rayPos z dt := by
    rw [similarity_fst, similarity_snd, map_smul, map_smul, smul_smul,
      mul_assoc, pow_succ q.V 2, mul_inv_cancel_right₀ q.V_pos.ne', mul_comm dt,
      rayPos, smul_add, smul_smul, rayVel]
  have h := half.straight _ (elapsed hb)
  rw [directed, q.flow_units, c, e, map_smul, similarity_fst, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (sq_nonneg _)] at h
  exact le_trans (mul_le_mul_of_nonneg_left
    (norm_le_pi_norm (x.1 - P.t.spread (P.rayPos z dt)) j) (sq_nonneg _)) h

end Query

variable {α : Type}

/-- Conditions along the flight in encounter units, at a bounded outer cost. -/
public structure Snapshot (u : Ultrafilter α) (o : α → P.Outer) (q : α → P.Query)
    (x : α → P.D.State) : Prop where
  era : Era u o q
  center : ∀ᶠ i in u, P.m.com (x i) = 0
  ok : ∀ᶠ i in u, x i ∈ ordinary
  safe : ∃ C t : α → ℝ, Size u o C (fun _ => 1) ∧
    ∀ᶠ i in u, K.Safety P.t P.m (q i).site (q i).L (C i) (t i)
      (similarity (q i).V (x i))

variable {u : Ultrafilter α} {o : α → P.Outer} {q : α → P.Query} {x : α → P.D.State}

namespace Snapshot

variable (h : Snapshot u o q x)
include h

public lemma diameter_size : Size u o (fun i => diameter (x i).1) (fun i => (q i).span) := by
  obtain ⟨C, _, hc, hs⟩ := h.safe
  have d := hs.mono fun _ hi => hi.dia
  simp only [mem_Icc, similarity_fst, diameter_smul] at d
  growth [hc, d, h.era.L, h.era.speed, h.era.lengths]

lemma pos : OuterLe u o (fun i => (x i).1) (fun i => (q i).span) := by
  growth [h.center.mono fun _ hi => (P.m_pos.com_eq_zero.mp hi).1,
    h.diameter_size, fun i => P.m_pos.norm_le_cm_add_diameter (x i).1]

lemma vel : OuterLe u o (fun i => (x i).2) (fun i => (q i).V) := by
  obtain ⟨C, _, hc, hs⟩ := h.safe
  have v := hs.mono fun _ hi => hi.speed
  simp only [similarity_snd] at v
  growth [v, hc, h.era.speed]

lemma pair :
    Size u o (fun i => ‖(x i).1 (P.t.bin 1) - (x i).1 (P.t.bin 0)‖)
      (fun i => ((q i).V ^ 2)⁻¹) := by
  obtain ⟨C, _, hc, hs⟩ := h.safe
  have g := hs.mono fun _ hi => hi.binary
  simp only [mem_Icc, Train.binary_apply, Train.relBin_apply,
    similarity_fst, Pi.smul_apply, ← smul_sub] at g
  growth [g, hc, h.era.speed, P.t.sqrt_pos P.m_pos]

omit h in
lemma spin (P : Problem) (z : P.D.State) :
    (P.t.binary P.m z).G = P.t.μ P.m • pairSpin (P.t.bin 0) (P.t.bin 1) z := by
  simp only [Bin.G, Train.binary_apply, Train.relBin_apply]
  rw [map_smul, map_smul, smul_apply, smul_smul, Real.mul_self_sqrt (P.t.μ_pos P.m_pos).le]
  rfl

omit h in
lemma binding (P : Problem) (z : P.D.State) :
    (P.t.binary P.m z).H (P.t.k P.m) =
      P.t.μ P.m * P.m.pairEnergy (P.t.bin 0) (P.t.bin 1) z := by
  have pot (r : ℝ) : P.t.k P.m / (√(P.t.μ P.m) * r) = P.t.μ P.m * (P.t.M P.m / r) := by
    rw [Train.k, ← div_div, mul_div_cancel_right₀ _ (P.t.sqrt_pos P.m_pos).ne',
      ← mul_div_assoc, Train.μ, div_mul_cancel₀ _ (P.t.M_pos P.m_pos).ne']
  simp only [Bin.H, Train.binary_apply, Train.relBin_apply, norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), pot]
  rw [mul_pow, Real.sq_sqrt (P.t.μ_pos P.m_pos).le, mul_div_assoc, ← mul_sub]
  rfl

/-- Scaled snapshot pair-energy and spin bounds for outgoing test. -/
lemma sturdy :
    ∃ c : P.Outer → ℝ, (∀ k, 0 < c k) ∧
      ∀ᶠ i in u,
        P.m.pairEnergy (P.t.bin 0) (P.t.bin 1) (similarity (q i).V (x i)) ≤ -c (o i) ∧
        c (o i) ≤ ‖pairSpin (P.t.bin 0) (P.t.bin 1) (similarity (q i).V (x i))‖ := by
  obtain ⟨C, _, hc, hs⟩ := h.safe
  obtain ⟨B, hB⟩ : OuterBound u o C := by growth [hc]
  have pos := P.t.μ_pos P.m_pos
  refine ⟨fun k => (max (B k) 1)⁻¹ / P.t.μ P.m, fun k =>
    div_pos (inv_pos.mpr (lt_max_of_lt_right zero_lt_one)) pos, ?_⟩
  filter_upwards [hc.2.1, hB, hs] with i hp hi h
  rw [Real.norm_of_nonneg hp.le] at hi
  have lower := one_div_le_one_div_of_le hp (hi.trans (le_max_left (B (o i)) 1))
  rw [one_div, one_div] at lower
  have b := h.bound
  rw [binding] at b
  have a := h.angular
  rw [spin, norm_smul, Real.norm_of_nonneg pos.le] at a
  rw [← neg_div, le_div_iff₀' pos, div_le_iff₀' pos]
  exact ⟨b.trans (neg_le_neg lower), lower.trans a⟩

omit h in
lemma spin_sim (P : Problem) (i j : P.D.Body) (z : P.D.State) {v : ℝ} (hv : v ≠ 0) :
    pairSpin i j (similarity v z) = v • pairSpin i j z := by
  simp only [pairSpin, similarity_fst, similarity_snd, Pi.smul_apply, ← smul_sub]
  rw [map_smul, map_smul, smul_apply, smul_smul, sq]
  rw [inv_mul_cancel_left₀ hv]

open Miss

public lemma launch_mem (hq : ∀ᶠ i in u, (q i).i = 0)
    (hH : OuterLt u o (fun i => P.m.H (x i)) (fun i => (q i).V ^ 2)) :
    ∀ᶠ i in u, x i ∈ launch P.m P.D.d (q i).x.c := by
  obtain ⟨C, _, hc, hs⟩ := h.safe
  have L := h.era.L
  have cost := h.era.budget hq
  have V := h.era.speed
  have big : Above u o (fun i => (q i).V) := by growth [h.era.a, V]
  have size : ∀ᶠ i in u, ‖x i‖ ≤ Miss.budget (q i).x.c := by
    simp only [Prod.norm_def]
    growth [h.pos, h.vel, L, V, big, cost, h.era.lengths]
  have sep : ∀ᶠ i in u, (Miss.budget (q i).x.c)⁻¹ ≤ minSep (x i).1 := by
    have g := hs.mono fun _ hi => hi.sep
    simp only [similarity_fst, minSep_smul] at g
    growth [g, hc, L, V, cost]
  have regular : ∀ᶠ i in u, (Miss.budget (q i).x.c)⁻¹ ≤ P.m.U (x i).1 + 2 * P.m.H (x i) := by
    growth [L, big, cost, h.pair, hH, P.m_pos (P.t.bin 1), P.m_pos (P.t.bin 0),
      fun i => P.m_pos.le_U (x i).1 (P.t.bin 1) (P.t.bin 0)]
  have spin : ∀ᶠ i in u, (Miss.budget (q i).x.c)⁻¹ ≤ ‖pairSpin (P.t.bin 0) (P.t.bin 1) (x i)‖ := by
    have g := hs.mono fun _ hi => hi.angular
    simp only [spin, spin_sim P _ _ _ (Query.V_pos _).ne'] at g
    growth [g, hc, L, V, cost]
  filter_upwards [h.center, size, sep, regular, spin] with i hc hs hp hr hspin
  exact ⟨hc, hs, fun _ _ ne => hp.trans (minSep_le _ ne), hr, P.t.bin 1, P.t.bin 0, hspin⟩

end Snapshot

namespace Piece

variable {s : Side} {y : α → Tile P.D} {r τ : α → ℝ} {z : α → P.D.State}
variable (p : Piece u q s y r τ z) (e : Era u o q) (ht : P.Terminals)
include p e ht

lemma cap_size : Size u o (fun i => (q i).cap s (y i)) (fun _ => 1) := by
  rw [e.proj]
  change Size u (fun i => (q i).o) _ _
  growth [p.toLanded.cap ht, p.mark.mono fun _ hi => hi.one_le_cap]

public lemma extent_size :
    Size u o (fun i => (q i).extent s (τ i)) (fun i => (q i).tick) := by
  have d := p.portion.mono fun _ hi => hi.duration
  simp only [mem_Icc] at d
  unfold Query.extent
  growth [d, p.cap_size e ht, fun i => (q i).tick_pos]

public lemma snap {b : α → ℝ}
    (hb : ∀ᶠ i in u, b i ∈ Icc 0 ((q i).extent s (τ i)))
    (hx : ∀ᶠ i in u, x i = (P.m.vf P.D.d).flow (s.time (b i)) ((q i).cut s (y i))) :
    Snapshot u o q x := by
  refine ⟨e, ?_, ?_, _, fun i => b i * (q i).V ^ 3, p.cap_size e ht, ?_⟩
  · filter_upwards [hx, p.portion] with i h hp
    rw [h]
    exact P.m.com_flow_zero (((q i).center_sim _).mp hp.good_start.center) _
  · filter_upwards [hx, hb, p.portion] with i h hb hp
    rw [h]; exact VF.flow_mem _ (hp.on_path hb)
  · filter_upwards [hx, hb, p.portion] with i h hb hp
    rw [h]; exact hp.safety hb

lemma snapshot : Snapshot u o q z :=
  p.snap e ht ((p.extent_size e ht).2.1.mono fun _ hi => right_mem_Icc.mpr hi.le)
    (p.portion.mono fun _ hi => hi.flow_end.symm)

lemma extrapolate {b : α → ℝ}
    (hb : ∀ᶠ i in u, b i ∈ Icc 0 ((q i).extent s (τ i)))
    (hx : ∀ᶠ i in u, x i = (P.m.vf P.D.d).flow (s.time (b i)) ((q i).cut s (y i))) :
    ∃ t : α → ℝ, OuterLe u o t (fun i => (q i).tick) ∧ ∀ j,
      OuterLe u o (fun i => (x i).1 j - P.rayPos (z i) (t i) (P.t.site j))
        (fun i => (q i).span / √(q i).L) := by
  let t i := s.time (b i - (q i).extent s (τ i))
  refine ⟨t, ?_, fun j => ?_⟩
  · have len (i) : |t i| = |b i - (q i).extent s (τ i)| := by cases s <;> simp [t, abs_sub_comm]
    simp only [mem_Icc] at hb
    growth [len, hb, p.extent_size e ht]
  · have near : ∀ᶠ i in u,
        (q i).V ^ 2 * ‖(x i).1 j - P.rayPos (z i) (t i) (P.t.site j)‖ ≤ √(q i).L := by
      filter_upwards [hx, hb, p.portion] with i h hb hp
      rw [h]; exact hp.extrapolate hb j
    growth [near, e.lengths, e.L, e.speed]

/-- At the cut itself: binary–visited gap bounded and other stations
far away at order L (in encounter units, up to outer constants).
Convert back to physical units; both smallness and largeness
dominate our target error margin. -/
public lemma visit : ∀ᶠ i in u,
    CallsAt (P.t.bin 0) (P.t.bin 1) (P.t.sta (q i).site)
      (Volume.err (q i).h) (Volume.err (q i).h)⁻¹ ((q i).cut s (y i)).1 := by
  unfold CallsAt
  have cap := p.cap_size e ht
  refine eventually_and.mpr ⟨?_, ?_⟩
  · have g := (p.portion.and (p.extent_size e ht).2.1).mono fun i hi =>
      (hi.1.safety (left_mem_Icc.mpr hi.2.le)).gap.2
    simp only [Side.time_zero, VF.flow_zero, similarity_fst, Pi.smul_apply, ← smul_sub,
      zero_mul, add_zero, mul_one] at g
    growth [g, cap, e.err, e.relief, e.speed, e.a]
  · classical
    simp only [eventually_all]
    intro k l ne
    obtain ⟨v, hv⟩ := P.station_name k
    obtain ⟨w, hw⟩ := P.station_name l
    have hvw : v ≠ w := fun h => ne (Subtype.ext (by rw [hv, hw, h]))
    rw [hv, hw]
    have g := p.portion.mono fun _ hi => hi.stations v w hvw
    simp only [similarity_fst, Pi.smul_apply, ← smul_sub] at g
    have sp := e.span_pow zero_lt_one
    simp only [Real.rpow_one] at sp
    growth [g, cap, e.err, e.relief, sp, e.a, e.lengths, e.L, e.span]

end Piece

lemma Query.ToMiddle.return_time {q : P.Query} {y y' : Tile P.D}
    {τ τ'} {z z' : P.D.State} (h : q.ToMiddle .future y τ z)
    (h' : q.ToMiddle .future y' τ' z')
    (hc : 1 ≤ q.cap .future y)
    (hn : 0 ≤ q.extent .future τ')
    {b} (hb : b ∈ Ioc 0 (q.extent .future τ))
    (hit : (P.m.vf P.D.d).flow b (q.cut .future y) = q.cut .future y') :
    (q.cap .future y)⁻¹ ≤ b * q.V ^ 3 ∧
    b * q.V ^ 3 ≤ q.cap .future y * q.cap .future y' := by
  constructor
  · refine le_of_not_gt fun lt => h.spacing _ ⟨mul_pos hb.1 (pow_pos q.V_pos _), lt.le⟩ ?_
    rw [Side.time_future, q.flow_units, hit]
    exact h'.good_start.rad
  · have a := (h.safety (Ioc_subset_Icc_self hb)).gap.1
    have d := (h'.safety (left_mem_Icc.mpr hn)).gap.2
    rw [Side.time_future, hit] at a
    rw [Side.time_future, VF.flow_zero, zero_mul, add_zero, mul_one] at d
    exact (le_add_of_nonneg_left zero_le_one).trans
      ((div_le_iff₀' (zero_lt_one.trans_le hc)).mp (a.trans d))

public lemma Piece.return_size {y y' : α → Tile P.D} {z z'} {r r' τ τ'}
    (p : Piece u q .future y r τ z) (p' : Piece u q .future y' r' τ' z')
    (e : Era u o q) (ht : P.Terminals) {b : α → ℝ}
    (hb : ∀ᶠ i in u, b i ∈ Ioc 0 ((q i).extent .future (τ i)))
    (hit : ∀ᶠ i in u,
      (P.m.vf P.D.d).flow (b i) ((q i).point (y i)) = (q i).point (y' i)) :
    Size u o (fun i => b i * (q i).V ^ 3) (fun _ => 1) := by
  have h : ∀ᶠ i in u,
      ((q i).cap .future (y i))⁻¹ ≤ b i * (q i).V ^ 3 ∧
      b i * (q i).V ^ 3 ≤ (q i).cap .future (y i) * (q i).cap .future (y' i) := by
    filter_upwards [p.portion, p'.portion, p.mark, (p'.extent_size e ht).2.1, hb, hit]
      with i hp hp' mark hn hb hit
    exact hp.return_time hp' mark.one_le_cap hn.le hb hit
  growth [h, p.cap_size e ht, p'.cap_size e ht]

/-! ## Along the through segment -/

/-- The positional assertions in size form, so they persist across
the short engagements at the processor. `q` gives the reference scales
(the query of departure, even for portions measured at arrival). -/
public structure Vista (u : Ultrafilter α) (o : α → P.Outer) (q : α → P.Query)
    (a : α → V P.D.d) (x : α → P.D.State) : Prop where
  center : ∀ᶠ i in u, P.m.com (x i) = 0
  dia : Size u o (fun i => diameter (x i).1) (fun i => (q i).span)
  pair : OuterLt u o (fun i => (x i).1 (P.t.bin 1) - (x i).1 (P.t.bin 0))
    (fun i => (q i).relief)
  beam (j) : Beam u o q a (fun i => (x i).1 j)

variable {a : α → V P.D.d}

public lemma Vista.near (v : Vista u o q a x) (e : Era u o q)
    {w : α → P.D.State} (hc : ∀ᶠ i in u, P.m.com (w i) = 0)
    (h : OuterLt u o (fun i => (w i).1 - (x i).1) (fun i => (q i).relief)) :
    Vista u o q a w := by
  have pos (j) : OuterLt u o (fun i => (w i).1 j - (x i).1 j)
      (fun i => (q i).relief) := by
    have b (i) : ‖(w i).1 j - (x i).1 j‖ ≤ ‖(w i).1 - (x i).1‖ :=
      norm_le_pi_norm ((w i).1 - (x i).1) j
    growth [h, b]
  refine ⟨hc, ?_, ?_, fun j => (v.beam j).near e (by growth [pos j, e.span])⟩
  · have lip (i) := (lipschitzWith_diameter (ι := P.D.Body) (d := P.D.d)).dist_le_mul
      (w i).1 (x i).1
    simp only [dist_eq_norm] at lip
    growth [h, lip, v.dia, e.span, e.relief.2.1]
  · growth [v.pair, pos (P.t.bin 1), pos (P.t.bin 0),
      fun i => sub_sub_sub_comm ((w i).1 (P.t.bin 1)) ((w i).1 (P.t.bin 0))
        ((x i).1 (P.t.bin 1)) ((x i).1 (P.t.bin 0))]

/-- Positional assertions for this state along a segment. -/
@[expose] public def Query.onCourse (q : P.Query) (ε C : ℝ) (a :
    OAI.MathematicalPhysics.NewtonianGravity.V P.D.d) (x : P.D.State) :=
  diameter x.1 ∈ Icc (q.span / C) (C * q.span) ∧
    Volume.OnLine P.m ε (P.t.bin 0) (P.t.bin 1) (Volume.err q.h) a x

public lemma Vista.course (v : Vista u o q a x) (e : Era u o q)
    {ε : ℝ} (hε : 0 < ε) {C : α → ℝ} (hc : Above u o C) :
    ∀ᶠ i in u, (q i).onCourse ε (C i) (a i) (x i) := by
  have dia : ∀ᶠ i in u, diameter (x i).1 ∈ Icc ((q i).span / C i) (C i * (q i).span) := by
    simp only [mem_Icc]; growth [v.dia, hc]
  have far : ∀ᶠ i in u, ∀ j, diameter (x i).1 ^ (1 - ε) ≤ ‖(x i).1 j‖ :=
    eventually_all.mpr fun j => e.recession hε v.dia (v.beam j).far
  have off : ∀ᶠ i in u, ∀ j,
      ‖offLine (a i) ((x i).1 j)‖ ≤ Volume.err (q i).h * diameter (x i).1 :=
    eventually_all.mpr fun j => by growth [(v.beam j).off, v.dia, e.err.2]
  have pair : ∀ᶠ i in u,
      ‖(x i).1 (P.t.bin 1) - (x i).1 (P.t.bin 0)‖ ≤ Volume.err (q i).h := by
    growth [v.pair, e.err]
  filter_upwards [dia, far, off, pair, v.center] with i hd hf ho hp hz
  have cm := (P.m_pos.com_eq_zero.mp hz).1
  exact ⟨hd, ⟨by simpa only [cm, sub_zero] using hf, by rwa [norm_sub_rev]⟩,
    by simpa only [cm, sub_zero] using ho⟩

public lemma Piece.vista {q' : α → P.Query} {s : Side} {y r τ z}
    (p : Piece u q' s y r τ z)
    (e : Era u o q) (step : q' = q ∨ q' = fun i => (q i).next)
    (ht : P.Terminals) (clear : ClearRays u o q z a)
    {b : α → ℝ} (hb : ∀ᶠ i in u, b i ∈ Icc 0 ((q' i).extent s (τ i)))
    (hx : ∀ᶠ i in u, x i = (P.m.vf P.D.d).flow (s.time (b i)) ((q' i).cut s (y i))) :
    Vista u o q a x := by
  obtain ⟨d, hs, ht', hv, hL⟩ : Era u o q' ∧
      Size u o (fun i => (q' i).span) (fun i => (q i).span) ∧
      Size u o (fun i => (q' i).tick) (fun i => (q i).tick) ∧
      Size u o (fun i => (q' i).V) (fun i => (q i).V) ∧
      Size u o (fun i => (q' i).L) (fun i => (q i).L) := by
    rcases step with rfl | rfl
    · exact ⟨e, by growth [e.next_span], by growth [e.next_tick],
        by growth [e.next_V], by growth [e.next_L]⟩
    · exact ⟨e.next, e.next_span, e.next_tick, e.next_V, e.next_L⟩
  obtain ⟨t, len, near⟩ := p.extrapolate d ht hb hx
  have snap := p.snap d ht hb hx
  refine ⟨snap.center, by growth [snap.diameter_size, hs], ?_, fun j => ?_⟩
  · growth [snap.pair, hv, e.speed, e.relief, e.a]
  · refine (clear.beam (b := t) (by growth [len, ht']) (P.t.site j)).near e ?_
    growth [near j, hs, hL, e.speed, e.relief, e.a]

/-! ## Scattering after the miss -/

namespace Plume

open scoped RealInnerProductSpace

/-- The site labels are binary-plus-singleton clusters. -/
def group (P : Problem) : SplitIx P.D.p → Finset P.D.Body :=
  Y.labelCases {P.t.bin 0, P.t.bin 1} (fun j => {P.t.sta j})

lemma bin_ne (P : Problem) : P.t.bin 0 ≠ P.t.bin 1 :=
  P.t.bin_injective.ne (by decide)

lemma group_eq (P : Problem) (a) :
    BinarySite (P.t.bin 0) (P.t.bin 1) a ↔ ∃ j, a = group P j := by
  constructor
  · rintro (rfl | ⟨i, hi, hi', rfl⟩)
    · exact ⟨Y.traveler, rfl⟩
    · induction i using P.t.cases_lab with
      | hb b =>
        rcases show b = 0 ∨ b = 1 by omega with rfl | rfl
        · exact (hi rfl).elim
        · exact (hi' rfl).elim
      | hs i => exact ⟨Y.station i, by rw [group, Y.labelCases_station]⟩
  · rintro ⟨j, rfl⟩
    induction j using Y.cases_split with
    | ht => exact .inl rfl
    | hs j =>
      rw [group, Y.labelCases_station]
      exact .inr ⟨_, (P.t.bin_ne_sta _ _).symm, (P.t.bin_ne_sta _ _).symm, rfl⟩

lemma center (P : Problem) (j) (x : Config P.D.Body P.D.d) :
    P.m.center (group P j) x = P.t.sites P.m x j := by
  induction j using Y.cases_split with
  | ht =>
    rw [group, Y.labelCases_traveler, Mass.center_pair _ (bin_ne P),
      Train.sites_traveler, Train.center_apply]; rfl
  | hs j =>
    rw [group, Y.labelCases_station, P.m_pos.center_singleton, Train.sites_station]

/-- Put a state into encounter units with time oriented outwards. -/
def outward (q : P.Query) (s : Side) (z : P.D.State) :=
  match s with
  | .future => similarity q.V z
  | .past => reversePhase (similarity q.V z)

section

variable (q : P.Query) (s : Side)

lemma normal (z : P.D.State) :
    P.m.Normal .future (outward q s z) ↔ P.m.Normal s z := by
  cases s <;> simp only [outward, Mass.normal_reversePhase,
    Mass.normal_similarity q.V_pos, Side.flip]

lemma flow (z : P.D.State) (t : ℝ) :
    (P.m.vf P.D.d).flow (t * q.V ^ 3) (outward q s z) =
      outward q s ((P.m.vf P.D.d).flow (s.time t) z) := by
  cases s
  · exact q.flow_units _ _
  · simp only [outward, P.m.flow_reversePhase, ← neg_mul, q.flow_units, Side.time_past]

lemma pos (z : P.D.State) :
    (outward q s z).1 = q.V ^ 2 • z.1 := by cases s <;> rfl

lemma vel (z : P.D.State) :
    (outward q s z).2 = s.time q.V⁻¹ • z.2 := by
  cases s <;> simp [outward]

lemma free (z : P.D.State) (t : ℝ) (j) :
    P.m.free (group P j) (outward q s z) t =
      q.V ^ 2 • P.rayPos z (s.time (t / q.V ^ 3)) j := by
  have e : q.V ^ 2 * s.time (t / q.V ^ 3) = t * s.time q.V⁻¹ := by
    cases s <;> simp only [Side.time_future, Side.time_past, mul_neg] <;>
      field_simp [q.V_pos.ne']
  rw [Mass.free, pos, vel, map_smul, map_smul, center, center, rayPos,
    Pi.add_apply, Pi.smul_apply, smul_add, smul_smul, smul_smul, e]; rfl

lemma ordinary_out {z : P.D.State} (hz : z ∈ ordinary) :
    outward q s z ∈ ordinary := by
  cases s <;> simpa only [outward, reversePhase_mem, similarity_mem q.V_pos]

lemma sturdy_out {i j : P.D.Body} (z : P.D.State) :
    P.m.pairEnergy i j (outward q s z) = P.m.pairEnergy i j (similarity q.V z) ∧
    ‖pairSpin i j (outward q s z)‖ = ‖pairSpin i j (similarity q.V z)‖ := by
  cases s
  · exact ⟨rfl, rfl⟩
  · simp only [outward, Mass.pairEnergy, pairSpin, reversePhase_fst,
      reversePhase_snd, Pi.neg_apply]
    rw [← neg_sub', Kepler.energy, Kepler.energy, map_neg, norm_neg, norm_neg]
    exact ⟨rfl, rfl⟩

end

variable {y : α → Tile P.D} {s : Side} {τ : α → ℝ} {z : α → P.D.State}

section
variable (p : Piece u q s y (fun i => (q i).deflection) τ z)
    (e : Era u o q) (layouts : P.Layouts)
include p e layouts

lemma clear_gap (t : α → ℝ) (ht : ∀ᶠ i in u, 0 ≤ t i) {j k} (ne : j ≠ k) :
    ∀ᶠ i in u, (q i).w * ((q i).L + t i) ≤
      ‖P.m.free (group P j) (outward (q i) s (z i)) (t i) -
        P.m.free (group P k) (outward (q i) s (z i)) (t i)‖ := by
  have hp : ∀ᶠ i in u, 0 ≤ t i / (q i).V ^ 3 := by growth [ht, e.speed]
  simp only [free, ← smul_sub]
  growth [p.miss_gap e layouts hp ne, ht, e.delta, e.deflection, e.speed, e.lengths, e.span]

lemma outgoing (ht : P.Terminals) :
    ∃ c : P.Outer → ℝ, (∀ k, 0 < c k) ∧ ∀ᶠ i in u,
      P.m.Outgoing (P.t.bin 0) (P.t.bin 1) (c (o i)) (q i).w (q i).L
        (outward (q i) s (z i)) := by
  have snap := p.snapshot e ht
  obtain ⟨c, hc, sturdy⟩ := snap.sturdy
  have sep : ∀ᶠ i in u, ∀ t, 0 ≤ t → ∀ j k, j ≠ k → (q i).w * ((q i).L + t) ≤
      ‖P.m.free (group P j) (outward (q i) s (z i)) t -
        P.m.free (group P k) (outward (q i) s (z i)) t‖ := by
    refine ul_all.mpr fun t => ul_imp.mpr fun h => eventually_all.mpr fun j =>
      eventually_all.mpr fun k => ul_imp.mpr fun ne => ?_
    exact clear_gap p e layouts t h ne.exists.choose_spec
  refine ⟨c, hc, ?_⟩
  filter_upwards [snap.ok, sturdy, sep] with i hok hb hs
  constructor
  · exact ordinary_out _ _ hok
  · rw [(sturdy_out ..).1]; exact hb.1
  · rw [(sturdy_out ..).2]; exact hb.2
  · intro t ht a b ha hb ne
    obtain ⟨j, rfl⟩ := (group_eq P a).mp ha
    obtain ⟨k, rfl⟩ := (group_eq P b).mp hb
    exact hs t ht j k (fun h => ne (congrArg _ h))

end

/-- The scattering law from a middle after a miss. In particular,
positions and velocities obey the outgoing estimates for all later
times (in the outward direction). -/
structure Law (u : Ultrafilter α) (o : α → P.Outer) (q : α → P.Query)
    (s : Side) (z : α → P.D.State) : Prop extends Snapshot u o q z where
  scatters : ∀ᶠ i in u, P.m.Normal s (z i)
  cone {n : α → V P.D.d} :
    (∀ᶠ i in u, ‖n i‖ = 1 ∧ 3 / 5 ≤ ⟪n i, axis P.D.d 0⟫) →
    ∀ j, OuterLe u o (fun i => (q i).V) (fun i => ⟪n i, P.rayVel (z i) j⟫)
  estimates : ∃ C : α → ℝ, OuterBound u o C ∧
    ∀ᶠ i in u, ∀ t, 0 ≤ t →
      P.m.OutgoingBounds (P.t.bin 0) (P.t.bin 1) (q i).w (q i).L (C i)
        (outward (q i) s (z i)) (t * (q i).V ^ 3)
        (outward (q i) s ((P.m.vf P.D.d).flow (s.time t) (z i)))

lemma law (criterion : OutgoingCriterion)
    (p : Piece u q s y (fun i => (q i).deflection) τ z)
    (e : Era u o q) (layouts : P.Layouts) (ht : P.Terminals) :
    Law u o q s z := by
  obtain ⟨c, hc, g⟩ := outgoing p e layouts ht
  choose C _hC bound using fun k => criterion P.D.d P.m_pos (bin_ne P) (hc k)
  have cost : OuterBound u o (fun i => C (o i)) :=
    ⟨fun k => ‖C k‖, Eventually.of_forall fun _ => le_refl _⟩
  have big : ∀ᶠ i in u, C (o i) ≤ (q i).L * (q i).w ^ 3 := by
    growth [e.L, cost, e.lengths, e.delta]
  have act := (g.and big).mono fun i hi =>
    bound (o i) (q i).w_pos (q i).w_le_one hi.2 hi.1
  refine ⟨p.snapshot e ht, act.mono (fun _ hi => (normal ..).mp hi.1),
    fun hn => p.miss_cone e layouts hn, _, cost, ?_⟩
  refine act.mono fun i hi t ht => ?_
  rw [← flow]
  exact hi.2 _ (mul_nonneg ht (pow_nonneg (q i).V_pos.le _))

variable {t : α → ℝ}

lemma Law.control (h : Law u o q s z)
    (ht : ∀ᶠ i in u, 0 ≤ t i)
    (hx : ∀ᶠ i in u, x i = (P.m.vf P.D.d).flow (s.time (t i)) (z i)) :
    OuterLe u o (fun i => (x i).1 (P.t.bin 1) - (x i).1 (P.t.bin 0))
      (fun i => ((q i).V ^ 2)⁻¹) ∧
    OuterLe u o (fun i => (x i).2 (P.t.bin 1) - (x i).2 (P.t.bin 0))
      (fun i => (q i).V) ∧
    ∀ j, OuterLt u o (fun i => P.rayVel (x i) j - P.rayVel (z i) j)
      (fun i => (q i).V) := by
  obtain ⟨C, cost, act⟩ := h.estimates
  have g : ∀ᶠ i in u, P.m.OutgoingBounds (P.t.bin 0) (P.t.bin 1) (q i).w (q i).L (C i)
      (outward (q i) s (z i)) (t i * (q i).V ^ 3) (outward (q i) s (x i)) := by
    filter_upwards [act, ht, hx] with i hi ht hx
    rw [hx]; exact hi _ ht
  have time (i) : |s.time (q i).V⁻¹| = |(q i).V⁻¹| := by cases s <;> simp
  refine ⟨?_, ?_, fun j => ?_⟩
  · have a := g.mono fun _ hi => hi.pairPos
    simp only [pos, Pi.smul_apply, ← smul_sub] at a
    growth [a, cost, h.era.speed]
  · have a := g.mono fun _ hi => hi.pairVel
    simp only [vel, Pi.smul_apply, ← smul_sub] at a
    growth [a, cost, h.era.speed, time]
  · have a := g.mono fun _ hi => hi.vel _ ((group_eq P _).mpr ⟨j, rfl⟩)
    simp only [vel, map_smul, center, ← smul_sub] at a
    unfold rayVel
    growth [a, cost, h.era.speed, time, h.era.L, h.era.lengths]

lemma offset (P : Problem) (x : Config P.D.Body P.D.d) (j) :
    x j - P.t.sites P.m x (P.t.site j) =
      P.t.offset P.m j • √(P.t.μ P.m) • (x (P.t.bin 1) - x (P.t.bin 0)) := by
  rw [sub_eq_iff_eq_add, ← Train.relBin_apply, ← Train.lay_apply,
    P.t.lay_sites P.m_pos]

variable {C v : α → ℝ}

lemma Law.velocity (h : Law u o q s z)
    (hc : Above u o C) (hv : Size u o v (fun i => (q i).V))
    (ht : ∀ᶠ i in u, 0 ≤ t i)
    (hx : ∀ᶠ i in u, x i = (P.m.vf P.D.d).flow (s.time (t i)) (z i)) :
    ∀ᶠ i in u, ‖(x i).2‖ ≤ C i * v i := by
  simp only [pi_norm_le_iff_of_nonempty]
  refine eventually_all.mpr fun j => ?_
  have start : OuterLe u o (fun i => P.t.sites P.m (z i).2 (P.t.site j))
      (fun i => (q i).V) := by
    rw [show _ = _ from funext (fun i => (center P (P.t.site j) (z i).2).symm)]
    growth [h.toSnapshot.vel]
  obtain ⟨_, pair, sites⟩ := h.control ht hx
  unfold rayVel at sites
  growth [hc, hv, start, pair, sites (P.t.site j), fun i => offset P (x i).2 j]

lemma exists_speed {a b : ℝ} {z : P.D.State} (hz : P.m.Normal s z)
    (ha : 0 ≤ a) (hab : a ≤ b) (j) (n : V P.D.d) :
    let f := fun t => (P.m.vf P.D.d).flow (s.time t) z
    ∃ t, 0 ≤ t ∧
      s.time 1 * ⟪n, P.t.sites P.m (f t).2 j⟫ * (b - a) =
        ⟪n, P.t.sites P.m (f b).1 j - P.t.sites P.m (f a).1 j⟫ := by
  intro f
  rcases hab.eq_or_lt with rfl | lt
  · exact ⟨a, ha, by simp⟩
  let loc : P.D.State →L[ℝ] Config (SplitIx P.D.p) P.D.d :=
    (P.t.sites P.m).comp (ContinuousLinearMap.fst ℝ _ _)
  let pj : Config (SplitIx P.D.p) P.D.d →L[ℝ] V P.D.d := ContinuousLinearMap.proj j
  let project := (innerSL ℝ n).comp (pj.comp loc)
  have d (t) (ht : a ≤ t) : HasDerivAt (project ∘ f)
      (s.time 1 * ⟪n, P.t.sites P.m (f t).2 j⟫) t := by
    have hm : s.time t ∈ (P.m.vf P.D.d).times z := by
      rw [VF.time_mem_times _ _ (ha.trans ht), hz.2.1]; exact ENNReal.ofReal_lt_top
    have time : HasDerivAt s.time (s.time 1) t := by
      cases s
      · exact hasDerivAt_id _
      · exact HasDerivAt.neg (hasDerivAt_id t)
    exact (project.hasFDerivAt.comp_hasDerivAt _
      ((P.m.vf P.D.d).hasDerivAt_flow hm)).scomp t time
  obtain ⟨t, ht, hr⟩ := exists_hasDerivAt_eq_slope _ _ lt
    (fun t ht => (d _ ht.1).continuousAt.continuousWithinAt)
    (fun t ht => d _ ht.1.le)
  rw [eq_div_iff (sub_pos.mpr lt).ne'] at hr
  exact ⟨t, ha.trans ht.1.le, by rw [inner_sub_right]; exact hr⟩

lemma Law.displacement (h : Law u o q s z)
    (hc : Above u o C) (hv : Size u o v (fun i => (q i).V))
    {a b : α → ℝ} (ha : ∀ᶠ i in u, 0 ≤ a i) (hab : ∀ᶠ i in u, a i ≤ b i)
    (j) {n : α → V P.D.d}
    (hn : ∀ᶠ i in u, ‖n i‖ = 1 ∧ 3 / 5 ≤ ⟪n i, axis P.D.d 0⟫) :
    let f i (t : α → ℝ) := (P.m.vf P.D.d).flow (s.time (t i)) (z i)
    ∀ᶠ i in u, v i * (b i - a i) ≤ C i *
      (|⟪n i, (f i b).1 j - (f i a).1 j⟫| + (v i ^ 2)⁻¹) := by
  intro f
  let k := P.t.site j
  let Y i t := P.t.sites P.m (f i t).1 k
  obtain ⟨t, ht⟩ := ul_ex.mp ((h.scatters.and (ha.and hab)).mono fun i hi =>
    exists_speed hi.1 hi.2.1 hi.2.2 k (n i))
  have mean : ∀ᶠ i in u,
      s.time 1 * ⟪n i, P.rayVel (f i t) k⟫ * (b i - a i) = ⟪n i, Y i b - Y i a⟫ :=
    ht.mono fun _ hi => hi.2
  have ctl (t : α → ℝ) (ht : ∀ᶠ i in u, 0 ≤ t i) :=
    h.control (x := fun i => f i t) ht (Eventually.of_forall fun _ => rfl)
  have speed : OuterLe u o (fun i => (q i).V) (fun i => ⟪n i, P.rayVel (f i t) k⟫) := by
    growth [hn, h.cone hn k, (ctl t (ht.mono fun _ hi => hi.1)).2.2 k,
      fun i => inner_sub_right (𝕜 := ℝ) (n i) (P.rayVel (f i t) k) (P.rayVel (z i) k)]
  have gain : OuterLe u o (fun i => v i * (b i - a i)) (fun i => ⟪n i, Y i b - Y i a⟫) := by
    growth [mean, hv, speed, show |s.time 1| = 1 by cases s <;> simp]
  have delta (t) (ht : ∀ᶠ i in u, 0 ≤ t i) :
      OuterLe u o (fun i => (f i t).1 j - Y i t) (fun i => (v i ^ 2)⁻¹) := by
    unfold Y k
    growth [(ctl t ht).1, hv, fun i => offset P (f i t).1 j]
  have eq (i) : ⟪n i, (f i b).1 j - (f i a).1 j⟫ - ⟪n i, Y i b - Y i a⟫ =
      ⟪n i, ((f i b).1 j - Y i b) - ((f i a).1 j - Y i a)⟫ := by
    rw [← inner_sub_right, sub_sub_sub_comm]
  growth [eq, hn, gain, delta a ha, delta b (by growth [ha, hab]), hc, hv]

lemma Law.tail (h : Law u o q s z)
    (hc : Above u o C) (hv : Size u o v (fun i => (q i).V)) :
    let X i t := (P.m.vf P.D.d).flow (s.time t) (z i)
    ∀ᶠ i in u, ∀ a, 0 ≤ a →
      ‖(X i a).2‖ ≤ C i * v i ∧
      ∀ b, a ≤ b → ∀ j, ∀ n : V P.D.d, ‖n‖ = 1 → 3 / 5 ≤ ⟪n, axis P.D.d 0⟫ →
        v i * (b - a) ≤ C i * (|⟪n, (X i b).1 j - (X i a).1 j⟫| + (v i ^ 2)⁻¹) := by
  intro X
  refine ul_all.mpr fun a => ul_imp.mpr fun ha => eventually_and.mpr ⟨?_, ?_⟩
  · exact h.velocity hc hv ha (Eventually.of_forall fun _ => rfl)
  · exact ul_all.mpr fun b => ul_imp.mpr fun hab => eventually_all.mpr fun j =>
      ul_all.mpr fun n => ul_imp.mpr fun hn => ul_imp.mpr fun he =>
        h.displacement hc hv ha hab j (hn.and he)

end Plume

/-- A missed piece yields the tail signal in physical units, starting
even from a point that travels to the middle within the allotted time.
Time and velocity scales can be taken at an adjacent query (or any
others of the same size). -/
public theorem Piece.signal {s y τ z} (p : Piece u q s y (fun i => (q i).deflection) τ z)
    (criterion : OutgoingCriterion) (e : Era u o q) (layouts : P.Layouts) (ht : P.Terminals)
    {C v T b : α → ℝ}
    (hc : Above u o C) (hv : Size u o v (fun i => (q i).V))
    (hT : Size u o T (fun i => (q i).tick)) (hb : OuterLe u o b T)
    (arrive : ∀ᶠ i in u, 0 ≤ b i ∧ s.time (b i) ∈ (P.m.vf P.D.d).times (x i) ∧
      (P.m.vf P.D.d).flow (s.time (b i)) (x i) = z i) :
    ∀ᶠ i in u, Miss.Signal P.m s (C i) (T i) (v i) (x i) := by
  have law := Plume.law criterion p e layouts ht
  have at_middle : ∀ᶠ i in u,
      b i ≤ C i * T i ∧ ‖(z i).1‖ ≤ C i * (T i * v i) := by
    growth [hc, hv, hT, hb, law.toSnapshot.pos, e.lengths]
  filter_upwards [law.scatters, law.tail hc hv, arrive, at_middle]
    with i norm tail arr mid
  refine ⟨(Mass.normal_flow arr.2.1).mp (arr.2.2.symm ▸ norm),
    b i, ⟨arr.1, mid.1⟩, by rw [arr.2.2]; exact mid.2, ?_⟩
  let X := P.m.vf P.D.d
  have f {a} (ha : b i ≤ a) :
      X.flow (s.time a) (x i) = X.flow (s.time (a - b i)) (z i) := by
    have hm : s.time (a - b i) ∈ X.times (X.flow (s.time (b i)) (x i)) := by
      change _ ∈ (P.m.vf P.D.d).times ((P.m.vf P.D.d).flow _ _)
      rw [arr.2.2, VF.time_mem_times _ _ (sub_nonneg.mpr ha), norm.2.1]
      exact ENNReal.ofReal_lt_top
    rw [← arr.2.2]
    exact (by simpa only [← Side.time_add, sub_add_cancel] using
      (X.flow_add_pair arr.2.1 hm).2)
  intro a ha
  rw [f ha]
  obtain ⟨h₁, h₂⟩ := tail _ (sub_nonneg.mpr ha)
  refine ⟨h₁, fun t ht => ?_⟩
  rw [f (ha.trans ht)]
  simpa only [sub_sub_sub_cancel_right] using h₂ (t - b i) (by gcongr)

end OAI.MathematicalPhysics.NewtonianGravity.One.Problem
