module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Purpose
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Formation
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.CoupledStages.Reserve.EReserve
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# Arrangements and tariff arithmetic

Specify the programs in EP and RP by slot intervals and islands.
In both cases: verify

* the dial domain, including EP's extra accuracy condition
  `Close`, which kicks in only at the last tray;
* price checks: leadership and discrepancy bounds for each
  slot (see `TrayTariff`, `via`).

Also: common admission terms for a P island (`playP`).
-/

open OAI.Analysis.AsymptoticField.GaugeSpace OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback

open PressureFeedback NonlinearStack Analysis.AsymptoticField
open scoped FastCol
open HarmonicTransfer (FarApart)

namespace CoupledStages
open Reserve

def wares : Stage → Finset (Slot 16)
  | .ghost => Reserve.slots
  | .proto => ∅
  | .duo => {12}

variable [Scale] [Calendar]

/-- Extra data not needed for Ghost; fill with placeholders then. -/
structure Parts where
  isleI : Isle world 16
  isleO : Isle world 16
  reference : Dial

variable [Circle]

def blanks : Parts := ⟨isle, isle, 0⟩

def castParts [Harp] [Voucher] : Parts :=
  ⟨focus.isle, halo.isle, Voucher.dial⟩

namespace Parts

variable (P : Parts)
variable [Params] [StageGeometry]

def Close (x : Dial) : Prop :=
  ∀ i ∈ slots, ∀ z ∈ banner.S,
    ‖x i z - P.reference i z‖ ≤ Reserve.speed * Stage.proto.radius

def arrangement : Formation world 16 Tray where
  m := cut
  n := 13
  reserve := isle
  focus := P.isleI
  halo := P.isleO
  cut := Stage.cut
  Fine t x := banner.Plays t.cut x ∧ (t = .duo → P.Close x)
  island
    | .ghost => isle
    | .proto | .duo => P.isleI
  slots := wares

def program := P.arrangement.program banner

end Parts

variable [Params] [StageGeometry]

class BranchPlan [Branch] : Prop where
  recipe : sprig = blanks.program

class TreePlan [Tree] [Harp] [Voucher] : Prop where
  recipe : tree = castParts.program

end CoupledStages

namespace RP

def wares : Tray → Finset (Slot 5)
  | .T => ∅
  | .B => {1}
  | .O => {5}

variable [Scale] [Calendar] [Harp]

abbrev isleI := focus.isle
abbrev isleO := halo.isle

def arrangement [BannerID] : Formation world 5 Tray where
  m := 0
  n := 2
  reserve := { isleI with shore := ∅, start := 0, base := A }
  focus := isleI
  halo := isleO
  cut := Tray.cut
  Fine t := banner.Plays t.cut
  island
    | .T | .B => isleI
    | .O => isleO
  slots := wares

end RP

/-! ## Dial margins -/

section
variable [Scale]

section
variable {I : Type} [Fintype I] [DecidableEq I] {J : ℕ}
    {b : Banner I J} {n : Node J} {x y : Rack I J}

namespace NonlinearStack.Banner.Plays

theorem zero : b.Plays n 0 := fun _ _ => Legal.zero

theorem step (hx : b.Plays n x)
    {v : Slot J → ℝ} {r : ℝ} (bound : (b.wallet v).B (y - x) r)
    (room : ∀ i : Slot J, i.succ ≤ n → v i * r < 1) :
    b.Plays n y := by
  intro i hi
  obtain ⟨ha, w, hw, hb⟩ := hx i hi
  rw [← sub_add_cancel (y i) (x i)]
  exact ⟨(bound i).1.add ha, _, max_lt (room i hi) hw,
    fun z hz => (IsUltrametricDist.norm_add_le_max ..).trans
      (max_le_max ((bound i).2 z hz) (hb z hz))⟩

end NonlinearStack.Banner.Plays
end

variable [p : Params] [FarApart]

namespace CoupledStages

open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Playbill (rg rc)

omit [FarApart] in
theorem speed_early (s : Stage) (i : Slot 16) (hi : i.succ ≤ Reserve.cut) :
    speed s i = Reserve.speed :=
  ite_eq_left ((by decide : ∀ i : Slot 16, i.succ ≤ Reserve.cut → i < 11) i hi)

theorem speed_nonneg (s : Stage) (i : Slot 16) : 0 ≤ speed s i := by
  unfold speed
  split
  · tfast
  split
  · rw [PolarPhase.P.norm_ell]
    tfast
  · exact le_rfl

/-- A mode at slot 12 is only enabled with the last-stage purse;
and for slot 12 to be within the cut,
we'll be spending at the smallest radius. -/
theorem speed_room (s t : Stage) (i : Slot 16) (hi : s = .duo → i.succ ≤ t.cut) :
    speed s i * t.radius < 1 := by
  have pos := speed_nonneg s i
  by_cases h : i < 11
  · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Playbill.radius_rg t) pos) ?_
    rw [speed, ite_eq_left h]
    tfast
  rw [speed, ite_eq_right h]
  split
  · next eq =>
    specialize hi eq.1
    rw [eq.2] at hi
    have : t = .duo := (by decide : ∀ t, (12 : Slot 16).succ ≤ Stage.cut t → t = .duo) _ hi
    rw [this, Stage.radius, PolarPhase.P.norm_ell]
    tfast
  · simp

theorem speed_mono (i : Slot 16) {s t : Stage} (h : s ≤ t) :
    speed s i ≤ speed t i := by
  rcases h.eq_or_lt with rfl | lt
  · exact le_rfl
  have ne : s ≠ .duo :=
    (by decide : ∀ s t : Stage, s < t → s ≠ .duo) _ _ lt
  rw [speed]
  split
  · next hi => exact le_of_eq (ite_eq_left hi).symm
  · rw [ite_eq_right (fun eq => ne eq.1)]
    exact speed_nonneg ..

variable [StageGeometry]

theorem wallet_mono {s t r x} (h : s ≤ t) (hr : 0 ≤ r)
    (bound : (wallet s).B x r) : (wallet t).B x r :=
  fun i => ⟨(bound i).1, fun z hz => ((bound i).2 z hz).trans
    (mul_le_mul_of_nonneg_right (speed_mono i h) hr)⟩

variable [Calendar] [Reserve.Circle]

namespace Parts
variable {P : Parts} {s t u : Stage} {x y : Dial}

omit [FarApart] in
theorem mono (le : u ≤ t) (hx : P.program.Fine t x) : P.program.Fine u x :=
  ⟨hx.1.mono (Playbill.cut_mono le), by
    rintro rfl
    exact hx.2 ((by decide : ∀ t : Stage, Stage.duo ≤ t → t = .duo) t le)⟩

theorem ball (hx : P.program.Fine t x) (bound : (wallet s).B (y - x) t.radius) :
    P.program.Fine t y := by
  refine ⟨hx.1.step bound (fun i hi => speed_room s t i (fun _ => hi)), ?_⟩
  rintro rfl i hi z hz
  have hc : i.succ ≤ Reserve.cut := (Finset.mem_filter.mp hi).2
  rw [← sub_add_sub_cancel (y i z) (x i z)]
  refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ (hx.2 rfl i hi z hz))
  rw [← speed_early s _ hc]
  exact ((bound i).2 z hz).trans
    (mul_le_mul_of_nonneg_left Playbill.rp_rc (speed_nonneg ..))

end Parts

variable [Voucher]

omit [Reserve.Circle] in
theorem plays_voucher (h : (wallet .ghost).B Voucher.dial Playbill.rg) :
    banner.Plays Stage.duo.cut Voucher.dial := by
  apply Banner.Plays.zero.step (by rw [sub_zero]; exact h)
  exact fun i _ => speed_room .ghost .ghost i (by simp)

variable [Harp]

theorem carryDuo {x} (h : (wallet .ghost).B Voucher.dial Playbill.rg)
    (b : (wallet .proto).B (x - Voucher.dial) Playbill.rc) :
    castParts.program.Fine .duo x := by
  refine ⟨(plays_voucher h).step b ?_, fun _ i hi => ?_⟩
  · exact fun i _ => speed_room .proto .proto i (by simp)
  · rw [← speed_early .proto i (Finset.mem_filter.mp hi).2]
    exact (b i).2

end CoupledStages

namespace RP

omit [FarApart] in
theorem speed_nonneg (i) : 0 ≤ speed i := by
  unfold speed
  split
  · exact div_nonneg (Real.exp_pos _).le (sq_nonneg _)
  · exact le_rfl

omit [Scale] [Params] [FarApart] in
theorem cut_mono : Monotone Tray.cut := by
  have : ∀ s t : Tray, s ≤ t → s.cut ≤ t.cut := by decide
  exact fun _ _ => this _ _

theorem speed_room (t : Tray) (i : Slot 5) (hi : i.succ ≤ t.cut) :
    speed i * t.radius < 1 := by
  rw [speed]
  split
  · next h =>
    rcases h with rfl | rfl <;> cases t
    all_goals first
      | exact False.elim ((by decide : ¬ _) hi)
      | simp only [Tray.radius, PolarPhase.P.norm_ell]; tfast
  · simp

end RP
end

/-!
## Tariff arithmetic

As required in `TrayTariff`: prices for sold slots
and the first unsold slot (if any).
-/

open Real (exp log)

section
variable [Scale] {J : ℕ} {r : Terms J} {lo hi : Node J}

private lemma via {slots : Finset (Slot J)} {radius a b : ℝ}
    (edge : Node J) (hr : 0 < radius)
    (range : lo ≤ edge ∧ edge ≤ hi ∧ ∀ i, i ∈ slots ↔ lo < i.succ ∧ i.succ ≤ edge)
    (sold : ∀ i ∈ slots,
      exp (-2 * r.w i.castSucc + r.total) ≤ radius * exp a ∧
      exp (-2 * r.w i.castSucc + (-(r.h i)) / 3) ≤ radius / exp b)
    (tail : edge < hi → exp (-2 * r.w edge + r.total) ≤ radius / exp b) :
    TrayTariff r slots lo hi (log radius + a) (log radius - b) := by
  refine ⟨edge, range, ?_, ?_⟩
  · intro i h
    rw [← Real.exp_le_exp, ← Real.exp_le_exp (y := _ - b),
      Real.exp_add (log _), Real.exp_sub, Real.exp_log hr]
    exact sold i h
  · intro e
    rw [← Real.exp_le_exp, Real.exp_sub, Real.exp_log hr]
    exact tail e

end

section

variable [Scale] [p : Params] [FarApart]

namespace CoupledStages

private def edge : Stage → Node 16
  | .ghost => 11
  | .proto => 11
  | .duo => 13

theorem tariff (t : Stage) :
    TrayTariff terms (wares t) t.prev t.cut
      (log t.radius + p.B 399.9) (log t.radius - p.B 363.5) := by
  refine via (edge t) (Playbill.radius_pos t)
    (by cases t <;> decide) ?_ ?_
  · cases t
    · intro i hi
      induction i using PolarPhase.cases with
      | e i =>
        unfold terms
        rw [Terms.total, PolarPhase.EP.q_eq, PolarPhase.EP.w_E,
          PolarPhase.EP.h_eq, PolarPhase.EP.a_E, Stage.radius]
        constructor <;> trop [PolarPhase.E.rungs i]
      | p i =>
        have : ∀ j, PolarPhase.embP j ∉ wares .ghost := by decide
        exact (this i hi).elim
    · simp [wares]
    · intro i hi
      obtain rfl := Finset.mem_singleton.mp hi
      rw [Stage.radius, PolarPhase.P.norm_ell]
      constructor <;> tfast
  · intro ne
    cases t
    · exact (lt_irrefl _ ne).elim
    · rw [Stage.radius, PolarPhase.P.norm_ell]
      tfast
    · rw [Stage.radius, PolarPhase.P.norm_ell]
      tfast

omit [FarApart] in
theorem Parts.separated [Calendar] [StageGeometry] [Reserve.Circle] (P : Parts) :
    P.arrangement.Separated := by
  unfold Formation.Separated
  simp only [Parts.arrangement]
  decide

end CoupledStages

namespace RP

private def edge : Tray → Node 5
  | .T => 0
  | .B => 2
  | .O => 6

theorem tariff (t : Tray) :
    TrayTariff terms (wares t) t.prev t.cut
      (log t.radius + p.B 462.5) (log t.radius - p.B 464.5) := by
  refine via (edge t) (Tray.radius_pos t)
    (by cases t <;> decide) ?_ ?_
  · cases t
    · simp [wares]
    all_goals
      intro i hi
      obtain rfl := Finset.mem_singleton.mp hi
      rw [Tray.radius, PolarPhase.P.norm_ell]
      constructor <;> tfast
  · intro ne
    cases t
    · rw [Tray.radius]
      tfast
    · rw [Tray.radius, PolarPhase.P.norm_ell]
      tfast
    · exact (lt_irrefl _ ne).elim

omit [Params] [FarApart] in
theorem separated [Calendar] [BannerID] [Harp] : arrangement.Separated := by
  unfold Formation.Separated
  simp only [arrangement]
  decide

end RP

end

/-!
## Booking a P island

Standard terms for both EP and RP. Dial-independent costs:
slot tickets and the starting credit (taken forward from
any earlier prefix). The dynamic input: offers through the cut.
-/

variable [Scale] [p : Params]
    {I : Type} [Fintype I] [DecidableEq I] {J : ℕ}
    {w : World I} {b : Banner I J} {l : Pantry w}
    {t : Terms J} {n : Node J} {c : Chamber w J}

theorem NonlinearStack.Chamber.playP [Chamber.Theory]
    (heading : b.Heading l) (q₀ : l.q0 = 0) (tame : ∀ f, l.tame f)
    (tax : 1000000 ^ (J + 1) * p.B 362.4 ≤ p.B 362.5)
    (tu : ∀ i, p.B 362.5 ≤ t.p i) (tv : p.B 362.5 ≤ t.q)
    {n' : Node J} (ticket : c.Ticket b (p.B 362.4) (p.B 362.5) n')
    (offers : c.Offers b l 0 (p.B 362.4) n) (e : n ≤ n')
    {F} (base : c.base = F) (follows : Chamber.Follows F 0)
    (price : l.stock.F.B F (p.B 362.4))
    {m} (pref : DifferentialLayer.DPred ((b.staff w).stack.pref m) F)
    (le : m ≤ c.start) :
    c.Show b l t 0 (p.B 362.5) n := by
  refine Theory.showpiece ⟨heading, q₀, fun _ _ _ _ => tame _, p.B_pos _, tax,
    fun i _ _ => tu i, tv⟩ ?_ ?_ offers
  · exact ⟨fun i g h => ticket.valid i g (h.trans e),
      fun i g h => ticket.price i g (h.trans e),
      fun i g h => ticket.shore i g (h.trans e),
      fun i g h => ticket.terminal i g (lt_of_lt_of_le h e)⟩
  · subst F
    exact ⟨follows, price, DifferentialLayer.DPred.mono pref (fun _ hf => Score.pref_mono hf le)⟩

end PressureFeedback

end

end OAI.MathematicalPhysics.NavierStokes
