module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.RN.Ledger
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.AlgebraOfSoftBall


open OAI.Analysis.AsymptoticField OAI.Analysis.Calculus.RightDerivative
open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ChamberPackets.RN
open VX Set Hall Zone Finish
open scoped FastNormed FastVector FastPacket

/-! ## Operators and equations -/

/-- Leray projector with input a label covector. -/
def press (X m : Wind) := vortexX X (rot m)

variable [Hall]

/-- Impulse of a displacement. -/
def pulse (z : Wind) := z ⋏₃ η₀

/-- Euler return term for the displacement. -/
def kick (z : Wind) := taper • (invT F ⊡ press Y (pulse z))

/-- Regularity indices and state units. Euler side uses order k
and either finish; on heat side we work two orders higher in
state than sources, relying on Schauder. -/
structure Reactor where
  finish : Finish
  k : ℕ
  j : ℕ
  α : ℝ
  β : ℝ
  hk : k ∈ Icc 2 320
  hj : j ≤ 320
  hα : 0 ≤ α
  hβ : 0 ≤ β

namespace Reactor

variable (R : Reactor)

abbrev sourceZ := R.α / p.a 911
abbrev sourceQ := R.β / p.a 897.5

/-- State budgets, scaled by τ. -/
structure State (s : Pass) (z q : Wind) (τ : ℝ) : Prop where
  z : Paid R.finish R.k s here z (τ * R.α)
  q : Paid plain (R.j+2) s rim q (τ * R.β)

/-- Source budgets. -/
structure Source (s : Pass) (z q : Wind) (τ : ℝ) : Prop where
  z : Paid R.finish R.k s here z (τ * R.sourceZ)
  q : Paid plain R.j s rim q (τ * R.sourceQ)

/-- Cost at most 1, from state to source units, on unit states.
Each application loses a `Gap`. -/
def Lipschitz (s₀ : Pass) (J K : Wind → Wind → Wind) : Prop :=
  ∀ {s s' : Pass}, s₀ ≤ s → Gap s s' →
    ∀ {τ z q z' q'}, 0 ≤ τ →
      R.State s z q 1 → R.State s z' q' 1 → R.State s (z - z') (q - q') τ →
      R.Source s' (J z q - J z' q') (K z q - K z' q') τ

/-- Equations (with free term g; errors ez and eq) within budgets. -/
structure Solved (s : Pass) (d : ℝ) (g : Wind) (J K : Wind → Wind → Wind)
    (z q ez eq : Wind) (t τ : ℝ) : Prop where
  euler : z = g + prim d sched.b (kick z + J z q + ez)
  heat : q = prim d sched.b (f.chill p q + K z q + eq)
  goodJ : Good (J z q)
  goodK : Good (K z q)
  state : R.State s z q t
  error : R.Source s ez eq τ

end Reactor

variable {u v : Wind}

/-! ## The Euler return operator -/

section
omit [Hall]

lemma press_eq {X m} (hX : Moves X) (hm : Good m) :
    press X m = fun t => project (X t) (placed (X t) (m t)) :=
  funext fun t => (hX.project_placed t (hm.diff t)).symm

lemma Light.rot (hu : Light u) : Light (rot u) := by
  obtain ⟨_, hK, hs⟩ := hu.support
  exact ⟨hu.good.rot, _, hK, fun t =>
    subset_closure.trans
      (curl_op.tsupport_subset.trans (closure_minimal (hs t) hK.isClosed))⟩

end

lemma good_press {X m} (hX : Moves X) (hm : Light m) : Good (press X m) :=
  (hm.rot.drift hX).good

lemma press_add {X} (hX : Moves X) (hu : Light u) (hv : Light v) :
    press X (u + v) = press X u + press X v := by
  unfold press
  rw [hu.good.rot_add hv.good, vortexX_add hX hu.rot hv.rot]

lemma press_sub {X} (hX : Moves X) (hu : Light u) (hv : Light v) :
    press X (u - v) = press X u - press X v := by
  unfold press
  rw [hu.good.rot_sub hv.good, vortexX_sub hX hu.rot hv.rot]

lemma pulse_kept (u) : c.wall.In 0 (pulse u) :=
  model.launch_kept.cross_left _

lemma pulse_light (hu : Good u) : Light (pulse u) :=
  .kept (hu.wedge model.launch) (pulse_kept u)

lemma pulse_support (u t) :
    Function.support (pulse u t) ⊆ c.e '' Cargo.cabins c 0 := by
  intro x hx
  apply model.woven.support
  intro hz
  exact hx (by change cross _ (f.launch x) = 0; simp [hz])

lemma pulse_add (u v) : pulse (u + v) = pulse u + pulse v := add_wedge

lemma pulse_sub (u v) : pulse (u - v) = pulse u - pulse v := sub_wedge

lemma near_launch {x} (hx : f.launch x ≠ 0) :
    ‖x‖ < 1.70 * c.wall.D :=
  lt_of_le_of_lt (le_of_not_gt (fun h => hx (model.launch_kept 0 _ h)))
    (mul_lt_mul_of_pos_right (by norm_num [Wall.rim]) wall_pos)

lemma pulse_taper (u) : pulse (taper • u) = pulse u := by
  funext t x
  change cross (c.wall.taper t x • u t x) (f.launch x) = cross (u t x) (f.launch x)
  by_cases hx : f.launch x = 0
  · simp [hx]
  rw [Wall.taper_one wall_pos t (near_launch hx).le, one_smul]

lemma pulse_dt {I} {z z'} (hd : HasDtR z z' I) : HasDtR (pulse z) (pulse z') I :=
  fun x => (hd x).map ((crossCLM ℝ).flip (f.launch x))

lemma pulse_prim {z} (hz : Good z) (d e) : pulse (prim d e z) = prim d e (pulse z) :=
  funext fun t => funext fun x => (hz.prim_map ((crossCLM ℝ).flip (f.launch x)) d e t x).symm

lemma taper_good : Good taper := (Paid.taper 0).good

lemma good_kick (hu : Good u) : Good (kick u) :=
  taper_good.smul (model.moves.good_matrix.act (good_press model.moves (pulse_light hu)))

lemma kick_eq (hu : Good u) : kick u = f.thrust c u := by
  rw [kick, press_eq model.moves (pulse_light hu).good]
  rfl

lemma kick_add (hu : Good u) (hv : Good v) :
    kick (u + v) = kick u + kick v := by
  unfold kick
  rw [pulse_add, press_add model.moves (pulse_light hu) (pulse_light hv), act_add, smul_add]

lemma kick_sub (hu : Good u) (hv : Good v) : kick (u - v) = kick u - kick v := by
  rw [eq_sub_iff_add_eq, ← kick_add (hu.sub hv) hv, sub_add_cancel]

lemma kick_zero : kick 0 = 0 := by simpa using (kick_add .zero .zero)

/-! ## Reading currents -/

namespace Reactor.Solved

variable {R : Reactor} {s : Pass} {a : ℝ} {J K : Wind → Wind → Wind}
  {g z q ez eq : Wind} {t τ : ℝ} (h : R.Solved s a g J K z q ez eq t τ)
include h

lemma left_z : z a = g a := by rw [h.euler, Pi.add_apply, prim_left, add_zero]

lemma left_q : q a = 0 := by rw [h.heat, prim_left]

lemma good_z : Good (kick z + J z q + ez) :=
  ((good_kick h.state.z.good).add h.goodJ).add h.error.z.good

lemma good_q : Good (f.chill p q + K z q + eq) :=
  ((stage.chill_good h.state.q.good).add h.goodK).add h.error.q.good

lemma dt_z (hg : HasDtR g 0 (Icc a sched.b)) :
    HasDtR z (kick z + J z q + ez) (Icc a sched.b) := by
  have hd := hg.add (h.good_z.hasDtR_prim a sched.b)
  rw [zero_add, ← h.euler] at hd
  exact hd

lemma dt_q : HasDtR q (f.chill p q + K z q + eq) (Icc a sched.b) := by
  have hd := h.good_q.hasDtR_prim a sched.b
  rw [← h.heat] at hd
  exact hd

end Reactor.Solved

/-! ## Return parametrices -/

namespace Reactor

variable {R : Reactor} {s s' : Pass} {d : ℝ}

private lemma eulerReturn
    (gap : Gap s s') (hd : d ∈ sched.I)
    {l k} (hk : k ∈ Icc 2 320) {g : Wind} {A} (hg : Paid l k s here g A) :
    ∃ z e, Paid l k s' here z (p.a 910 * A) ∧ Paid l k s' here e (A / p.V ^ 5) ∧
      z = g + prim d sched.b (kick z + e) := by
  have posits := ReturnLaw.posits stage.propels coerces stage.texture
  have step := gap.return_room
  cases l
  · obtain ⟨z, e, hz, he, sz, se, h⟩ :=
      posits.solve ⟨hk.1, hk.2.trans (by decide)⟩ (period hd)
        s.ok s'.ok gap.le step hg.ball hg.wall
    rw [model.b, ← kick_eq (hz.good chart)] at h
    exact ⟨z, e, .ofBall hz (.ofHere sz) hg.cap, .ofBall he (.ofHere se) hg.cap, h⟩
  · obtain ⟨z, e, hz, he, sz, se, h⟩ :=
      posits.plus ⟨hk.1, hk.2.trans (by decide)⟩ (period hd)
        s.ok s'.ok gap.le step hg.plus hg.wall
    rw [model.b, ← kick_eq (hz.good chart)] at h
    exact ⟨z, e, .ofPlus hz (.ofHere sz) hg.cap, .ofPlus he (.ofHere se) hg.cap, h⟩

omit [Hall] in
@[trop_rule pay]
lemma α_nonneg : Tropical.Trop.Trigger R.α (0 ≤ R.α) := R.hα

omit [Hall] in
@[trop_rule pay]
lemma β_nonneg : Tropical.Trop.Trigger R.β (0 ≤ R.β) := R.hβ

/-- Parametrix step for *constant* J and K. An input in source units
produces a state in state units and errors in source units, but
actually both smaller by a factor of 16. -/
private lemma correct (gap : Gap s s') (hd : d ∈ sched.I)
    {τ : ℝ} (hτ : 0 ≤ τ) {g j k}
    (hg : Paid R.finish R.k s here g (τ * R.sourceZ)) (h : R.Source s j k τ) :
    ∃ z q ez eq, R.Solved s' d g (fun _ _ => j) (fun _ _ => k) z q ez eq
      (τ / 16) (τ / 16) := by
  obtain ⟨z, ez, hz, hez, ze⟩ := eulerReturn gap hd R.hk (hg.add (h.z.prim hd))
  obtain ⟨q, eq, bq, beq, sq, seq, qe⟩ :=
    ThermalLaw.solve stage.toPrimed (R.hj.trans (by decide)) s.ok s'.ok gap.le
      gap.thermal_room (period hd) h.q.inside h.q.ball
  rw [model.b] at qe
  have hq := Paid.ofBall bq (.ofRim sq) ((Nat.add_le_add_right R.hj 2).trans (by decide))
  have heq := Paid.ofBall beq (.ofRim seq) h.q.cap
  refine ⟨z, q, ez, eq, ?_, qe, h.z.good, h.q.good,
    ⟨hz.weaken ?_, hq.weaken ?_⟩, ⟨hez.weaken ?_, heq.weaken ?_⟩⟩
  · rw [add_comm (kick z), add_assoc, h.z.good.prim_add ((good_kick hz.good).add hez.good),
      ← add_assoc]
    exact ze
  all_goals spend [hτ]

/-! ## One step of correction -/

variable {z q z' q' : Wind} {τ τ' : ℝ}

namespace State

lemma z_one (h : R.State s z q 1) : Paid R.finish R.k s here z R.α :=
  h.z.weaken (one_mul _).le

lemma q_one (h : R.State s z q 1) : Paid plain (R.j+2) s rim q R.β :=
  h.q.weaken (one_mul _).le

lemma add (h : R.State s z q τ) (h' : R.State s z' q' τ') :
    R.State s (z + z') (q + q') (τ + τ') :=
  ⟨(h.z.add h'.z).weaken (add_mul ..).ge, (h.q.add h'.q).weaken (add_mul ..).ge⟩

lemma slot (h : R.State s z q τ) (hs : s ≤ s') : R.State s' z q τ :=
  ⟨h.z.slot hs, h.q.slot hs⟩

lemma weaken (h : R.State s z q τ) (hl : τ ≤ τ') : R.State s z q τ' :=
  ⟨h.z.weaken (mul_le_mul_of_nonneg_right hl R.hα), h.q.weaken (mul_le_mul_of_nonneg_right hl R.hβ)⟩

end State

namespace Source

lemma neg (h : R.Source s z q τ) : R.Source s (-z) (-q) τ :=
  ⟨h.z.neg, h.q.neg⟩

lemma sub (h : R.Source s z q τ) (h' : R.Source s z' q' τ') :
    R.Source s (z - z') (q - q') (τ + τ') :=
  ⟨(h.z.sub h'.z).weaken (add_mul ..).ge, (h.q.sub h'.q).weaken (add_mul ..).ge⟩

lemma slot (h : R.Source s z q τ) (hs : s ≤ s') : R.Source s' z q τ :=
  ⟨h.z.slot hs, h.q.slot hs⟩

lemma weaken (h : R.Source s z q τ) (hl : τ ≤ τ') : R.Source s z q τ' :=
  ⟨h.z.weaken (mul_le_mul_of_nonneg_right hl (by spend [])),
    h.q.weaken (mul_le_mul_of_nonneg_right hl (by spend []))⟩

end Source

/-- Updating the equation, when adding an increment solving the
negative-error equation. -/
private lemma update {b b' j k e e' : Wind}
    (h : Good (b + j + e)) (h' : Good (b' + -e + e')) (d) :
    prim d sched.b (b + b' + k + (e' - (k - j))) =
      prim d sched.b (b + j + e) + prim d sched.b (b' + -e + e') := by
  rw [← h.prim_add h']
  congr 1
  abel

omit [Hall] in
private lemma good_new {j k : Wind} (hj : Good j) (h : Good (k - j)) : Good k :=
  sub_add_cancel k j ▸ h.add hj

variable {s₀ : Pass} {g : Wind} {J K : Wind → Wind → Wind}

/-- Step for general J and K. Given state at fraction 1-τ, errors
at fraction τ, correct to replace τ by τ/4. This also handles
an owed free term (to incorporate g on first step). The new
errors are the errors from `correct` minus changes in J and K. -/
private lemma advance (hJ : R.Lipschitz s₀ J K)
    (hd : d ∈ sched.I) (hs : s₀ ≤ s) {sm : Pass} (go : Gap s sm) (go' : Gap sm s') (ht : 0 ≤ τ)
    {ez eq o} (h : R.Solved s d (g - o) J K z q ez eq (1 - τ) τ)
    (owed : Paid R.finish R.k s here o (τ * R.sourceZ)) :
    ∃ z' q' ez' eq', R.Solved s' d g J K z' q' ez' eq' (1 - τ / 4) (τ / 4) := by
  obtain ⟨u, v, eu, ev, y⟩ := correct go hd ht owed h.error.neg
  have cur := h.state.slot go.le
  have new := cur.add y.state
  have diff : R.State sm (z + u - z) (q + v - q) (τ / 16) := by
    rw [add_sub_cancel_left, add_sub_cancel_left]
    exact y.state
  have delta := hJ (hs.trans go.le) go' (by positivity)
    (new.weaken (by linarith only [ht])) (cur.weaken (sub_le_self _ ht)) diff
  refine ⟨z + u, q + v, _, _, ?_, ?_, good_new h.goodJ delta.z.good, good_new h.goodK delta.q.good,
    (new.slot go'.le).weaken (by linarith only [ht]),
    ((y.error.slot go'.le).sub delta).weaken (by linarith only [ht])⟩
  · rw [kick_add h.state.z.good y.state.z.good, update h.good_z y.good_z]
    refine (congrArg₂ (· + ·) h.euler y.euler).trans ?_
    rw [add_add_add_comm, sub_add_cancel]
  · rw [stage.chill_add h.state.q.good y.state.q.good, update h.good_q y.good_q]
    exact congrArg₂ (· + ·) h.heat y.heat

/-! ## Running -/

omit [Hall] in
lemma k_ok (R : Reactor) : R.k ≤ R.finish.limit :=
  R.hk.2.trans ((by decide : 320 ≤ 379).trans R.finish.floor)

lemma State.zero : R.State s 0 0 0 :=
  ⟨(Paid.zero R.k_ok).weaken (zero_mul _).ge, (Paid.zero
    ((Nat.add_le_add_right R.hj 2).trans (by decide))).weaken (zero_mul _).ge⟩

private lemma initial (h : R.Source s (J 0 0) (K 0 0) 1) (d g) :
    R.Solved s d (g - g) J K 0 0 (-(J 0 0)) (-(K 0 0)) (1 - 1) 1 := by
  rw [sub_self, sub_self]
  refine ⟨?_, ?_, h.z.good, h.q.good, .zero, h.neg⟩
  · rw [kick_zero, zero_add, zero_add, add_neg_cancel, prim_zero]
  · rw [stage.chill_zero, zero_add, add_neg_cancel, prim_zero]

private def fraction (i : ℕ) : ℝ := (4 ^ i)⁻¹

omit [Hall] in
private lemma fraction_nonneg (i) : 0 ≤ fraction i := by unfold fraction; positivity

private lemma fraction_final : fraction p.I ≤ (p.x 1.122)⁻¹ :=
  inv_anti₀ (by spend []) (p.x_le_pow (by spend []) (by norm_num))

/-- Solve to exponential accuracy. Apply the two parametrices in each step of correction. -/
theorem run (R : Reactor) (hd : d ∈ sched.I) (room : Space s s')
    (hg : Paid R.finish R.k s here g R.sourceZ)
    (start : R.Source s (J 0 0) (K 0 0) 1) (lip : R.Lipschitz s J K) :
    ∃ z q ez eq, R.Solved s' d g J K z q ez eq 1 (p.x 1.122)⁻¹ := by
  obtain ⟨σ, init, le, go⟩ := room.route
  have iter (i : ℕ) (hi : i ≤ p.I) : ∃ z q ez eq o,
      R.Solved (σ (2 * i)) d (g - o) J K z q ez eq (1 - fraction i) (fraction i) ∧
      Paid R.finish R.k (σ (2 * i)) here o (fraction i * R.sourceZ) ∧ (0 < i → o = 0) := by
    induction i with
    | zero =>
      rw [Nat.mul_zero, init, show fraction 0 = 1 by simp [fraction]]
      exact ⟨_, _, _, _, _, initial start d g, hg.weaken (one_mul _).ge, by simp⟩
    | succ i ih =>
      obtain ⟨_, _, _, _, _, h, owed, _⟩ := ih (Nat.le_of_succ_le hi)
      obtain ⟨z, q, ez, eq, y⟩ := advance lip hd (le _).1
        (go (2 * i) (by omega)) (go (2 * i + 1) (by omega)) (fraction_nonneg i) h owed
      refine ⟨z, q, ez, eq, 0, ?_, (Paid.zero R.k_ok).weaken (by spend [fraction_nonneg (i+1)]),
        fun _ => rfl⟩
      rw [sub_zero, Nat.mul_succ, show fraction (i+1) = fraction i / 4 by
        rw [fraction, fraction, pow_succ, mul_inv, div_eq_mul_inv]]
      exact y
  obtain ⟨z, q, ez, eq, o, h, _, done⟩ := iter p.I le_rfl
  rw [done p.I_pos, sub_zero] at h
  exact ⟨z, q, ez, eq, h.euler, h.heat, h.goodJ, h.goodK,
    (h.state.slot (le _).2).weaken (sub_le_self _ (fraction_nonneg _)),
    (h.error.slot (le _).2).weaken fraction_final⟩

lemma Source.zero (hτ : 0 ≤ τ) : R.Source s 0 0 τ :=
  ⟨(Paid.zero R.k_ok).weaken (by spend [hτ]),
    (Paid.zero (R.hj.trans (by decide))).weaken (by spend [hτ])⟩

lemma zero_lip (R : Reactor) : R.Lipschitz s 0 0 := by
  intro _ _ _ _ _ _ _ _ _ hτ _ _ _
  simpa only [Pi.zero_apply, sub_self] using Source.zero hτ

end Reactor

end PressureFeedback.ChamberPackets.RN

end

end OAI.MathematicalPhysics.NavierStokes
