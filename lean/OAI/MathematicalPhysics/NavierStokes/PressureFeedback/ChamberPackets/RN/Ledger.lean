module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Regular
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.AlgebraOfSoftBall
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Staff.Primed.Frames

/-!
# Paying for operations in the soft ball

For the `SolverLaw` proof we use:

* an ambient `Hall`: a fixed stage, the coercivity assumption,
  real price and analytic tools, and
* for solving the coupled systems, also a `Kit`: loads, voucher
  rate and launch data.

This file includes some bookkeeping.

* `Pass`: valid slots, with some fixed ones `mark i`.
  Sources of slot loss: interpolation, nonlocal estimates with
  rough outer-source or collar contributions, errors, and return
  corrections. The tiny `Gap` loss suffices for each such step
  (except tier cost in interpolation). A larger `Space` gap
  covers a whole return iteration.
* `Zone`: support constraints and the aperture for extensions.

`Paid d k s z u A`: cost at most A for u at order k and slot s.

* Finish d: `plain` (usual) or `rich` (also through unscaled derivative).
* Zone z: `rim` or `here` (compact support), or `free`. For the latter
  we pay for *some extension* from the aperture.
* Also certifies qualitative regularity. The soft ball budget is a
  spatial estimate, but the representations are on whole spacetime
  and qualitative regularity also covers time.
* For convenience includes a bound on k, for the quantitative
  estimates.

Costs add; some overhead for products etc.
Underlying laws for Ball and PlusBall: see Packet.
-/

open OAI.Analysis.AsymptoticField OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.Calculus.RightDerivative OAI.Analysis.NormEstimates
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ChamberPackets.RN
open VX Set
open scoped FastNormed FastVector FastPacket

/-! ## Hall and kit -/

section
variable {p : CostBounds} {s : Schedule} {c : Camera p} {f : Staff} [p.Ready]

lemma Stage.propels (h : Stage s c f) : f.Propels c := h.toPrimed.propels

lemma Stage.texture (h : Stage s c f) : f.Textured c := h.toPrimed.textured

end

/-- Setting for the return analysis. Fixed reference, camera,
schedule, and the coercivity hypothesis. Bundles a few analytic
dependencies alongside. -/
class Hall where
  p : CostBounds
  c : Camera p
  f : Staff
  sched : Schedule
  ready : p.Ready
  stage : Stage sched c f
  coerces : Cargo.Coerces c f
  kernel : KernelLaw p
  thermal : ThermalLaw p
  returns : ReturnLaw p
  kernelBase : KernelTheory

namespace Hall

attribute [scoped instance] ready kernel thermal returns kernelBase

variable [Hall]

lemma model : Model sched c f := stage.toModel
lemma chart : c.Ok := model.ok
lemma jacobian : c.Jac := stage.propels.jac
lemma wall_pos : 0 < c.wall.D := model.rad

abbrev Y := f.Y₀
abbrev Ydot := f.Yt₀
abbrev η₀ := f.η₀
abbrev F := f.F₀
abbrev taper := c.wall.taper

lemma duration {d} (hd : d ∈ sched.I) : sched.b - d ≤ 2 :=
  sub_le_iff_le_add.mpr ((model.interval (right_mem_Icc.mpr model.ab)).2.trans
    (le_add_of_nonneg_right (model.interval hd).1))

lemma period {d} (hd : d ∈ sched.I) : d ∈ f.period := model.span.symm ▸ hd

end Hall

open Hall

/-- Data in a `SolverLaw` call. -/
class Kit [Hall] where
  W : ℝ
  loads : Loadout
  reg : Entry.Register
  eligible : Eligible sched c f W loads
  core : reg.Core c W f.launch
  first : Entry.Register.Stock c reg.first
  second : Entry.Register.Stock c reg.second

namespace Kit

variable [Hall] [Kit]

@[trop_rule pay]
lemma voucher :
    Tropical.Trop.Trigger W (p.a 997 ≤ W ∧ W ≤ p.V ^ (0.000001 : ℝ)) :=
  ⟨eligible.voucher.low, eligible.voucher.high⟩

end Kit

/-! ## Slots -/

/-- A valid slot. -/
structure Pass extends Slot where
  ok : toSlot.Ok

instance : Preorder Pass := .lift Pass.toSlot

instance : Coe Pass Slot := ⟨Pass.toSlot⟩

instance : Zero Pass := ⟨⟨0, by exact Slot.ok_zero⟩⟩

lemma Pass.zero_le (s : Pass) : 0 ≤ s := s.ok.zero_le

abbrev notch [Hall] : ℝ := p.S ^ (-1.127 : ℝ)

/-- Slot cost for a minor loss. -/
structure Gap [Hall] (s s' : Pass) : Prop where
  le : s ≤ s'
  notch : s.loss + notch ≤ s'.loss

/-- Slot cost covering many minor losses (see `Space.route`). -/
structure Space (s s' : Pass) : Prop where
  le : s ≤ s'
  room : s.loss + 0.01 ≤ s'.loss

lemma Space.gap [Hall] {s s' : Pass} (h : Space s s') : Gap s s' :=
  ⟨h.le, (add_le_add le_rfl (by spend [] : notch ≤ 0.01)).trans h.room⟩

/-- Some fixed slots, with loss in hundredths. Tier switches just
after mark 1 (for the first interpolation) and again just after 70
(for the restart interpolation). -/
def mark (i : ℕ) : Pass where
  tier := if i ≤ 1 then 0 else if i ≤ 70 then 1 else 2
  loss := (min i 100 : ℕ) / 100
  ok := by
    change ((min i 100 : ℕ) : ℝ) / 100 ∈ _
    exact ⟨by positivity, (div_le_one (by norm_num)).mpr (by exact_mod_cast min_le_right ..)⟩

lemma mark_mono : Monotone mark := by
  intro i j h
  refine ⟨?_, div_le_div_of_nonneg_right (Nat.cast_le.mpr (min_le_min h le_rfl)) (by norm_num)⟩
  simp only [mark]
  split_ifs <;> first | decide | omega

lemma mark_le (i j : ℕ) (h : i ≤ j := by decide) : mark i ≤ mark j := mark_mono h

lemma mark_space (i j : ℕ) (h : i < min j 100 := by decide) : Space (mark i) (mark j) := by
  refine ⟨mark_mono (h.le.trans (min_le_left ..)), ?_⟩
  simp only [mark]
  rw [show (0.01 : ℝ) = 1 / 100 by norm_num, ← add_div]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact_mod_cast (by omega : min i 100 + 1 ≤ min j 100)

lemma mark_gap [Hall] (i j : ℕ) (h : i < min j 100 := by decide) : Gap (mark i) (mark j) :=
  (mark_space i j h).gap

lemma gap_zero [Hall] : Gap 0 (mark 1) :=
  Space.gap ⟨Pass.zero_le _, by change 0 + 0.01 ≤ _; norm_num [mark]⟩

lemma mark_desk : (mark 70 : Slot) = desk := by
  unfold desk
  norm_num [mark]

namespace Gap
variable [Hall] {s s' : Pass}

lemma return_room (h : Gap s s') : s.loss + p.S ^ (-1.128 : ℝ) ≤ s'.loss :=
  le_trans (add_le_add le_rfl (by spend [])) h.notch

lemma thermal_room (h : Gap s s') : s.loss + (p.S ^ (1.128 : ℝ))⁻¹ ≤ s'.loss :=
  le_trans (add_le_add le_rfl (by spend [])) h.notch

lemma ball_room (h : Gap s s') : (p.S ^ (1.129 : ℝ))⁻¹ ≤ s'.loss - s.loss :=
  le_sub_iff_add_le'.mpr (le_trans (add_le_add le_rfl (by spend [])) h.notch)

lemma response (h : Gap s s') {k : ℕ} (hk : k ≤ 380) :
    ResponseBound c Y k s s' :=
  KernelLaw.response chart stage.propels.sustains (hk.trans (by decide)) s.ok s'.ok h.le
    (le_trans (add_le_add le_rfl (by spend [])) h.notch)

end Gap

/-- Allocation of two gaps per return correction. -/
lemma Space.route [Hall] {s s' : Pass} (h : Space s s') :
    ∃ σ : ℕ → Pass, σ 0 = s ∧ (∀ i, s ≤ σ i ∧ σ i ≤ s') ∧
      ∀ i < 2 * p.I, Gap (σ i) (σ (i+1)) := by
  let n := 2 * p.I
  let g (i : ℕ) := s.loss + (min i n : ℕ) * notch
  have hz : 0 ≤ notch := by spend []
  have hb : (n : ℝ) * notch ≤ 0.01 := by dsimp [n]; push_cast; spend []
  have h₁ i : s.loss ≤ g i :=
    le_add_of_nonneg_right (mul_nonneg (by positivity) hz)
  have h₂ i : g i ≤ s'.loss :=
    (add_le_add le_rfl ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      (min_le_right ..)) hz).trans hb)).trans h.room
  let σ (i : ℕ) : Pass :=
    ⟨⟨s.tier, g i⟩, s.ok.1.trans (h₁ i), (h₂ i).trans s'.ok.2⟩
  refine ⟨σ, ?_, fun i => ⟨⟨le_rfl, h₁ i⟩, h.le.1, h₂ i⟩, ?_⟩
  · simp [σ, g]
  intro i hi
  have he : g i + notch ≤ g (i+1) := by
    unfold g
    rw [min_eq_left hi.le, min_eq_left hi, Nat.cast_add,
      Nat.cast_one, add_mul, one_mul, add_assoc]
  exact ⟨⟨le_rfl, (le_add_of_nonneg_right hz).trans he⟩, he⟩

/-! ## Zones -/

/-- Constraint on support:
`rim` within inner wall of current slot,
`here` on fixed larger radius 1.72, or `free`. -/
inductive Zone
| rim
| here
| free
deriving DecidableEq

open Zone

/-- Combining support in a product. -/
def tighter : Zone → Zone → Zone
  | rim, _ => rim
  | free, z => z
  | here, rim => rim
  | here, _ => here

lemma tighter_cases (z z') : tighter z z' = z ∨ tighter z z' = z' := by
  cases z <;> cases z' <;> decide

def Zone.level (s : Pass) : Zone → ℝ
  | rim => Wall.rim s.loss
  | _ => 1.72

section

variable [Hall]

/-- Aperture in labels. We only require agreement with extensions
here. This is a little bigger than any support required by
a zone, and a little smaller than the lens. -/
def window : Set R3 := Metric.ball 0 (1.723 * c.wall.D)

lemma window_iff {x : R3} : x ∈ window ↔ ‖x‖ < 1.723 * c.wall.D := by
  rw [window, Metric.mem_ball, dist_zero_right]

lemma window_open : IsOpen window := Metric.isOpen_ball

lemma window_lens (t) {x} (hx : x ∈ window) : c.wall.lens t x = 1 :=
  Wall.lens_one wall_pos _ ((window_iff.mp hx).le.trans
    (mul_le_mul_of_nonneg_right (by norm_num) wall_pos.le))

lemma window_shade (t) {x} (hx : x ∈ window) : c.wall.shade t x = 1 :=
  Wall.shade_one wall_pos _ ((window_iff.mp hx).le.trans
    (mul_le_mul_of_nonneg_right (by norm_num) wall_pos.le))

variable {E : Type} {s s' : Pass} {u v : Film E}

/-- Satisfies the zone constraint. -/
def Keeps [Zero E] (s : Pass) (z : Zone) (u : Film E) : Prop :=
  z ≠ free → c.wall.Kept (z.level s) u

/-- Equal on aperture. -/
def Same (u v : Film E) : Prop :=
  ∀ t, EqOn (u t) (v t) window

namespace Keeps

variable [Zero E] {z : Zone}

lemma noClaim : Keeps s free u := fun h => (h rfl).elim

lemma ofHere (h : c.wall.Here u) : Keeps s here u := fun _ => h

lemma ofRim (h : c.wall.In s.loss u) : Keeps s rim u := fun _ => h

lemma widen (h : Keeps s z u) (hz : z ≠ free) : c.wall.Here u := by
  cases z
  · exact Wall.In.here (h hz) wall_pos s.ok.2
  · exact h hz
  · exact (hz rfl).elim

lemma slot (h : Keeps s z u) (hs : s ≤ s') : Keeps s' z u := by
  intro hz
  apply (h hz).weaken wall_pos
  cases z
  · exact Wall.rim_mono hs.2
  · exact le_refl _
  · exact le_refl _

end Keeps

lemma Same.global [Zero E] (e : Same u v) (hu : c.wall.Here u) (hv : c.wall.Here v) :
    u = v := by
  funext t x
  by_cases hx : x ∈ window
  · exact e t hx
  rw [window_iff, not_lt] at hx
  have h : 1.72 * c.wall.D < ‖x‖ :=
    (mul_lt_mul_of_pos_right (by norm_num) wall_pos).trans_le hx
  rw [hu _ _ h, hv _ _ h]

lemma Same.self : Same u u := fun _ _ _ => rfl

lemma Same.step [Zero E] (h : Same u v) (a) : Same (step a u) (step a v) := by
  intro t x hx
  by_cases ha : a ≤ t
  · simpa [ChamberPackets.step, gate, ha] using h a hx
  · simp [ChamberPackets.step, gate, ha]

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma Same.dx (h : Same u v) : Same (dx u) (dx v) :=
  fun t _ hx => Filter.EventuallyEq.fderiv_eq
    (Filter.eventually_of_mem (window_open.mem_nhds hx) fun _ hy => h t hy)

lemma Same.lens : Same u (c.wall.lens • u) :=
  fun t _ hx => by rw [Pi.smul_apply', Pi.smul_apply', window_lens _ hx, one_smul]

lemma Same.shade : Same u (c.wall.shade • u) :=
  fun t _ hx => by rw [Pi.smul_apply', Pi.smul_apply', window_shade _ hx, one_smul]

lemma Same.prim (h : Same u v) (a b) : Same (prim a b u) (prim a b v) :=
  fun _ _ hx => intervalIntegral.integral_congr fun t _ => h t hx

end

/-! ## The ledger -/

/-- Plain or richer soft ball cost for position displacement. -/
inductive Finish
| plain
| rich

open Finish

/-- Cap on order; rich finish also controls plain at next order. -/
def Finish.limit : Finish → ℕ
  | plain => 380
  | rich => 379

lemma Finish.floor (d) : 379 ≤ Finish.limit d := by cases d <;> decide

lemma Finish.ceiling (d) : Finish.limit d ≤ 380 := by cases d <;> decide

variable [Hall]
variable {E G H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The two kinds of soft ball cost. -/
def Soft (d : Finish) (k : ℕ) (s : Pass) (u : Film E) (A : ℝ) : Prop :=
  match d with
  | plain => Ball c k s u A
  | rich => PlusBall c k s u A

/-- Good field with soft budget: at most A at finish d (plain or rich),
order k and slot s. Zone `rim` or `here`: support bound.
Zone `free`: no support constraint and only pay on `window`. -/
structure Paid (d : Finish) (k : ℕ) (s : Pass) (z : Zone) (u : Film E) (A : ℝ) : Prop where
  cap : k ≤ d.limit
  good : Good u
  kept : Keeps s z u
  receipt : ∃ v, Same u v ∧ Keeps s z v ∧ Soft d k s v A

variable {d : Finish} {k : ℕ} {s s' : Pass} {z z' : Zone} {u v : Film E} {A B : ℝ}

namespace Soft

lemma ball (h : Soft d k s u A) : Ball c k s u A := by
  cases d
  · exact h
  · exact PlusBall.ball h

lemma slot (h : Soft d k s u A) (hs : s ≤ s') : Soft d k s' u A := by
  cases d
  · exact Ball.slot h chart hs
  · exact PlusBall.slot h chart hs

end Soft

namespace Paid

/-! ## Basic operations -/

lemma rank (h : Paid d k s z u A) : k ≤ 380 := h.cap.trans d.ceiling

lemma order (h : Paid d k s z u A) {j} (hj : j ≤ k) : Paid d j s z u A := by
  obtain ⟨_, e, hs, hb⟩ := h.receipt
  refine ⟨hj.trans h.cap, h.good, h.kept, _, e, hs, ?_⟩
  cases d
  · exact Ball.order hb hj
  · exact PlusBall.order hb hj

lemma down (h : Paid d (k+1) s z u A) : Paid d k s z u A :=
  h.order (Nat.le_succ _)

/-- Restrict to a lower order (concrete orders). -/
lemma level (h : Paid d k s z u A) (j) (hj : j ≤ k := by decide) : Paid d j s z u A := h.order hj

lemma slot (h : Paid d k s z u A) (hs : s ≤ s') : Paid d k s' z u A := by
  obtain ⟨_, e, ht, hb⟩ := h.receipt
  exact ⟨h.cap, h.good, h.kept.slot hs, _, e, ht.slot hs, hb.slot hs⟩

lemma widen (h : Paid d k s z u A) (hz : z ≠ free := by decide) :
    Paid d k s here u A := by
  obtain ⟨_, e, hs, hb⟩ := h.receipt
  exact ⟨h.cap, h.good, .ofHere (h.kept.widen hz), _, e, .ofHere (hs.widen hz), hb⟩

lemma localize (h : Paid d k s z u A) : Paid d k s free u A := by
  obtain ⟨_, e, _, hb⟩ := h.receipt
  exact ⟨h.cap, h.good, .noClaim, _, e, .noClaim, hb⟩

lemma nonneg (h : Paid d k s z u A) : 0 ≤ A := by
  obtain ⟨_, _, _, hb⟩ := h.receipt
  exact hb.ball.nonneg

lemma weaken (h : Paid d k s z u A) (hab : A ≤ B) : Paid d k s z u B := by
  obtain ⟨_, e, hs, hb⟩ := h.receipt
  refine ⟨h.cap, h.good, h.kept, _, e, hs, ?_⟩
  cases d
  · exact Ball.weaken hb hab
  · exact PlusBall.weaken hb hab

lemma base (h : Paid d k s z u A) : Paid plain k s z u A := by
  obtain ⟨_, e, hs, hb⟩ := h.receipt
  exact ⟨h.rank, h.good, h.kept, _, e, hs, hb.ball⟩

lemma scaled (h : Paid rich k s z u A) : Paid plain (k+1) s z u A := by
  obtain ⟨_, e, hs, hb⟩ := h.receipt
  exact ⟨Nat.succ_le_succ h.cap, h.good, h.kept, _, e, hs, PlusBall.scaled hb⟩

/-- With support constraint, the estimate paid for holds globally. -/
lemma soft (h : Paid d k s z u A) (hz : z ≠ free := by decide) : Soft d k s u A := by
  obtain ⟨_, e, hs, hb⟩ := h.receipt
  exact (e.global (h.kept.widen hz) (hs.widen hz)).symm ▸ hb

lemma ball (h : Paid d k s z u A) (hz : z ≠ free := by decide) : Ball c k s u A :=
  (h.soft hz).ball

lemma plus (h : Paid rich k s z u A) (hz : z ≠ free := by decide) : PlusBall c k s u A :=
  h.soft hz

lemma wall (h : Paid d k s z u A) (hz : z ≠ free := by decide) : c.wall.Here u :=
  h.kept.widen hz

lemma inside (h : Paid d k s rim u A) : c.wall.In s.loss u := h.kept (by decide)

lemma light {u : Wind} (h : Paid d k s z u A) (hz : z ≠ free := by decide) : Light u :=
  .kept h.good (h.wall hz)

lemma localCost (hk : k ≤ d.limit) (hu : Good u) (he : Same u v) (hb : Soft d k s v A) :
    Paid d k s free u A :=
  ⟨hk, hu, .noClaim, v, he, .noClaim, hb⟩

lemma zero (hk : k ≤ d.limit) : Paid d k s z (0 : Film E) 0 := by
  refine ⟨hk, .zero, fun _ => .zero, 0, Same.self, fun _ => .zero, ?_⟩
  cases d
  · exact Ball.zero
  · exact PlusBall.zero

lemma congr (h : Paid d k s z u A) (he : v = u) : Paid d k s z v A := he.symm ▸ h

variable [CompleteSpace E] [CompleteSpace G] [CompleteSpace H]

lemma globalCost (hk : k ≤ d.limit) (hu : Soft d k s u A) (hs : Keeps s z u) :
    Paid d k s z u A :=
  ⟨hk, hu.ball.good chart, hs, _, .self, hs, hu⟩

lemma ofBall (hu : Ball c k s u A) (hs : Keeps s z u) (hk : k ≤ 380 := by decide) :
    Paid plain k s z u A :=
  globalCost hk hu hs

lemma ofPlus (hu : PlusBall c k s u A) (hs : Keeps s z u) (hk : k ≤ 379 := by decide) :
    Paid rich k s z u A :=
  globalCost hk hu hs

/-! ## Linear operations -/

lemma add (hu : Paid d k s z u A) (hv : Paid d k s z v B) :
    Paid d k s z (u + v) (A + B) := by
  obtain ⟨u', eu, su, bu⟩ := hu.receipt
  obtain ⟨v', ev, sv, bv⟩ := hv.receipt
  refine ⟨hu.cap, hu.good.add hv.good, fun h => (hu.kept h).add (hv.kept h), u' + v',
    fun t _ hx => congrArg₂ _ (eu t hx) (ev t hx), fun h => (su h).add (sv h), ?_⟩
  cases d
  · exact Ball.add bu bv
  · exact PlusBall.add bu bv chart

lemma sum_three {u : Fin 3 → Film E} (hu : ∀ i, Paid d k s z (u i) A) :
    Paid d k s z (∑ i, u i) (3 * A) := by
  rw [Fin.sum_univ_three, show 3 * A = A + A + A by ring]
  exact ((hu 0).add (hu 1)).add (hu 2)

lemma map (hu : Paid d k s z u A) (L : E →L[ℝ] G) (hL : ‖L‖ ≤ B) :
    Paid d k s z (fun t x => L (u t x)) (B * A) := by
  obtain ⟨v, ev, sv, bv⟩ := hu.receipt
  refine ⟨hu.cap, hu.good.map L, fun h => (hu.kept h).clm _, fun t x => L (v t x),
    fun t _ hx => congrArg L (ev t hx), fun h => (sv h).clm _, ?_⟩
  cases d
  · exact Ball.map_le L bv hL
  · exact PlusBall.map_le L bv hL chart

lemma const_smul (hu : Paid d k s z u A) (r : ℝ) :
    Paid d k s z (r • u) (|r| * A) := by
  apply hu.map (r • ContinuousLinearMap.id ℝ E)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le

lemma neg (hu : Paid d k s z u A) : Paid d k s z (-u) A := by
  simpa only [neg_smul, one_smul, abs_neg, abs_one, one_mul] using hu.const_smul (-1)

lemma sub (hu : Paid d k s z u A) (hv : Paid d k s z v B) :
    Paid d k s z (u - v) (A + B) :=
  (hu.add hv.neg).congr (sub_eq_add_neg ..)

omit [CompleteSpace E] in
lemma step (hu : Paid d k s z u A) (a : ℝ) : Paid d k s z (step a u) A := by
  obtain ⟨_, e, hs, hb⟩ := hu.receipt
  refine ⟨hu.cap, hu.good.step a, fun h => (hu.kept h).step a, _, e.step a,
    fun h => (hs h).step a, ?_⟩
  cases d
  · exact Ball.step hb chart a
  · exact PlusBall.step hb chart a

lemma prim (hu : Paid d k s z u A) {a} (ha : a ∈ sched.I) :
    Paid d k s z (prim a sched.b u) (2 * A) := by
  refine weaken ?_ (mul_le_mul_of_nonneg_right (duration ha) hu.nonneg)
  obtain ⟨_, e, hs, hb⟩ := hu.receipt
  refine ⟨hu.cap, hu.good.prim _ _, fun h => (hu.kept h).prim _ _, _, e.prim _ _,
    fun h => (hs h).prim _ _, ?_⟩
  cases d
  · exact Ball.prim hb chart ha.2
  · exact PlusBall.prim hb chart ha.2

/-- Rich budget pays for derivative at plain finish. -/
lemma unscaled (hu : Paid rich k s z u A) : Paid plain k s z (dx u) A := by
  obtain ⟨_, e, hs, hb⟩ := hu.receipt
  exact ⟨hu.rank, hu.good.dx, fun h => (hu.kept h).dx, _, e.dx,
    fun h => (hs h).dx, PlusBall.grad hb⟩

/-- Promote to rich at ordinary derivative cost. -/
lemma raise (hu : Paid d (k+1) s z u A) : Paid rich k s z u (p.a 881 * p.V * A) := by
  obtain ⟨_, e, hs, hb⟩ := hu.receipt
  have hk : k ≤ 379 := Nat.le_of_succ_le_succ hu.rank
  exact ⟨hk, hu.good, hu.kept, _, e, hs, (hb.ball.plus chart jacobian s.ok
    (hk.trans (by decide))).weaken (by spend [hu.nonneg])⟩

lemma dx (hu : Paid d (k+1) s z u A) :
    Paid plain k s z (dx u) (p.a 881 * p.V * A) :=
  hu.raise.unscaled

/-! ## Products

Through continuous bilinear maps of small norm. -/

lemma bilin {v : Film G} (hu : Paid d k s z u A) (hv : Paid d k s z' v B)
    (L : E →L[ℝ] G →L[ℝ] H) (hL : ‖L‖ ≤ 1000) :
    Paid d k s (tighter z z') (fun t x => L (u t x) (v t x)) (p.a 881 * (A * B)) := by
  have keep {u v} (hu : Keeps s z u) (hv : Keeps s z' v) :
      Keeps s (tighter z z') (fun t x => L (u t x) (v t x)) := by
    rcases tighter_cases z z' with h | h
    · rw [h]
      exact fun g t x hx => by beta_reduce; rw [hu g t x hx, map_zero]; rfl
    · rw [h]
      exact fun g t x hx => by beta_reduce; rw [hv g t x hx, map_zero]
  obtain ⟨u', eu, su, bu⟩ := hu.receipt
  obtain ⟨v', ev, sv, bv⟩ := hv.receipt
  refine ⟨hu.cap, hu.good.bilin hv.good L, keep hu.kept hv.kept,
    fun t x => L (u' t x) (v' t x),
    fun t _ hx => by beta_reduce; rw [eu t hx, ev t hx], keep su sv, ?_⟩
  cases d
  · exact (Ball.bilin_le L bu bv chart s.ok
      (hu.rank.trans (by decide)) hL).weaken (by spend [hu.nonneg, hv.nonneg])
  · exact (PlusBall.bilin_le L bu bv chart s.ok
      ((Nat.succ_le_succ hu.rank).trans (by decide)) hL).weaken (by spend [hu.nonneg, hv.nonneg])

open ContinuousLinearMap in
lemma smul {a : Scalar} (ha : Paid d k s z a A) (hu : Paid d k s z' u B) :
    Paid d k s (tighter z z') (a • u) (p.a 881 * (A * B)) :=
  ha.bilin hu (lsmul ℝ ℝ) (opNorm_lsmul_le.trans (by norm_num))

lemma mul {a b : Scalar} (ha : Paid d k s z a A) (hb : Paid d k s z' b B) :
    Paid d k s (tighter z z') (a * b) (p.a 881 * (A * B)) :=
  ha.smul hb

open ContinuousLinearMap in
lemma clm {L : Film (E →L[ℝ] G)} (hl : Paid d k s z L A) (hu : Paid d k s z' u B) :
    Paid d k s (tighter z z') (fun t x => L t x (u t x)) (p.a 881 * (A * B)) :=
  hl.bilin hu (ContinuousLinearMap.id ℝ _) (norm_id_le.trans (by norm_num))

lemma act {T : Tensor} {u : Wind} (ht : Paid d k s z T A) (hu : Paid d k s z' u B) :
    Paid d k s (tighter z z') (T ⊡ u) (p.a 881 * (A * B)) :=
  ht.clm hu

lemma wedge {u v : Wind} (hu : Paid d k s z u A) (hv : Paid d k s z' v B) :
    Paid d k s (tighter z z') (u ⋏₃ v) (p.a 881 * (A * B)) :=
  hu.bilin hv (crossCLM ℝ) (norm_crossCLM_le.trans (by norm_num))

/-! ## Some vector calculus -/

lemma map_unit (hu : Paid d k s z u A) (L : E →L[ℝ] G) (hL : ‖L‖ ≤ 1) :
    Paid d k s z (fun t x => L (u t x)) A :=
  (hu.map L hL).weaken (one_mul _).le

lemma tr {T : Tensor} (ht : Paid d k s z T A) : Paid d k s z (tr T) A :=
  ht.map_unit _ norm_transpCLM_le

lemma column {u : Film (R3 →L[ℝ] E)} (hu : Paid d k s z u A) (i : Fin 3) :
    Paid d k s z (fun t x => u t x (unitVec i)) A :=
  hu.map_unit _ (norm_apply_unitVec_le _ _ i)

lemma op (hu : Paid d (k+1) s z u A) {D} {L : Fin 3 → E →L[ℝ] G} (h : IsDiffOp D L) :
    Paid plain k s z (fun t => D (u t)) (p.a 882 * p.V * A) := by
  refine weaken ((sum_three (fun i => (hu.dx.column i).map_unit (L i) (h.le i))).congr ?_)
    (by spend [hu.nonneg])
  funext t x
  rw [Finset.sum_apply, Finset.sum_apply, h.apply]
  rfl

lemma rot {u : Wind} (hu : Paid d (k+1) s z u A) :
    Paid plain k s z (rot u) (p.a 882 * p.V * A) :=
  hu.op curl_op

/-! ## Common orders and constants -/

omit [CompleteSpace E] in
/-- Use a rich top-order estimate at any order. -/
lemma lower (hu : Paid rich 379 s z u A) (hk : k ≤ d.limit) : Paid d k s z u A := by
  cases d
  · exact hu.scaled.order hk
  · exact hu.order hk

lemma param (s : Pass) {g : ℝ → E} (hg : ContinuousOnR g univ) (ha : ∀ t, ‖g t‖ ≤ A) :
    Paid rich 379 s free (fun t _ => g t) (p.a 881 * A) :=
  (ofPlus (PlusBall.param chart s.ok (by decide) hg ha) .noClaim).weaken (by spend [ha 0])

lemma one (s : Pass) : Paid rich 379 s free (1 : Scalar) (p.a 881) :=
  (ofPlus (PlusBall.const chart s.ok (by decide) (1 : ℝ)) .noClaim).weaken
    (by rw [norm_one]; spend [])

lemma taper (s : Pass) : Paid rich 379 s here taper (p.a 881) :=
  (ofPlus (PlusBall.taper chart s.ok (by decide))
    (.ofHere ((Wall.taper_kept wall_pos).weaken wall_pos (by norm_num)))).weaken (by spend [])

/-! ## Through values and jets -/

lemma strong (hu : Paid d k s z u A) (hz : z ≠ free := by decide) :
    Strong p k u (p.a 881 * A) :=
  ((hu.ball hz).strong chart s.ok (hu.rank.trans (by decide))).weaken (by spend [hu.nonneg])

lemma val (hu : Paid d k s z u A) (t x) (hz : z ≠ free := by decide) :
    ‖u t x‖ ≤ p.a 881 * A :=
  ((hu.strong hz).sharp t).norm_le (mem_univ x)

lemma cheap (hu : Paid d k s z u A) (hb : p.V ^ 130 * A ≤ B) (hk : 120 ≤ k := by decide)
    (hz : z ≠ free := by decide) : Cheap u B := by
  intro t
  have h := (((hu.strong hz).sharp t).jetOn.order hk).scale (a := p.V) (by spend [])
  rw [mul_inv_cancel₀ p.V_pos.ne'] at h
  exact h.weaken (by spend [hu.nonneg, hb])

lemma jet_one (hu : Paid rich k s z u A) (t) (hz : z ≠ free := by decide) :
    JetBoundOn 1 1 1 (u t) univ (p.a 882 * A) := by
  intro x _
  refine ⟨((hu.good.smooth t).of_le (by decide)).contDiffAt, ?_⟩
  rw [jetNorm_one, max_eq_right zero_le_one, one_mul]
  exact (add_le_add (hu.val t x hz) (hu.unscaled.val t x hz)).trans (by spend [hu.nonneg])

lemma role {u : Wind} (hu : Paid d k s rim u A)
    (hb : p.V ^ 130 * A ≤ p.big 928.6) (hk : 120 ≤ k := by decide) : Role c u :=
  ⟨hu.good, hu.inside.relax wall_pos s.ok.2, hu.cheap hb hk⟩

end Paid

/-! ## Importing wall prices from entry -/

omit [Hall] in
lemma from_entry : Entry.slot ≤ (mark 2 : Slot) :=
  ⟨by decide, by norm_num [Entry.slot, mark]⟩

lemma Keeps.basic {u : Wind} (hu : c.wall.In 0 u) :
    Keeps s rim u :=
  .ofRim (hu.relax wall_pos s.ok.1)

lemma register_cost {u : Wind} (hb : Ball c 350 Entry.slot u A) (hu : c.wall.In 0 u) :
    Paid plain 350 (mark 2) rim u A :=
  .ofBall (hb.slot chart from_entry) (.basic hu)

end PressureFeedback.ChamberPackets.RN

end

end OAI.MathematicalPhysics.NavierStokes
