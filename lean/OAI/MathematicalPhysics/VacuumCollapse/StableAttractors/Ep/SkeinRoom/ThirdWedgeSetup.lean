module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdStationBoundsDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeUncutLocalLaw
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.TrimAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Spool
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeForward
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.ThirdWedgeTimeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRootPrice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Epoch.EpochBundle
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailHistory
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailDeck
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondNear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.ChartAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Host
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailSmoothAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailRepairAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcTapeDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTapeJets

-- internal

/-!
# Setup for the slow estimates

Established in `Installation` from station properties and the rim
construction. `Rest` along with forward estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SkeinRoom

set_option autoImplicit false

noncomputable section

open Wedge Cyl ER Aug Gauge Set Topology Filter Function
open scoped Accelerate

@[expose] public section

variable [Epoch]

/-- Play on the installed wedge. -/
abbrev deck : ℋ (Play cfg) := station.deckPlay (drum 100)

/-- Ambient hypotheses. -/
structure Anchored [Cur] : Prop where
  station_ok : station.Good
  period : station.L = Δ
  rate : station.v = rates
  deck_ok : station.Deck (drum 100)
  host : deck.Host

/-- Margin of the read patch inside the nearby bay at any level. -/
def Access : Prop :=
  ∃ r : ℝ, 0 < r ∧ Ev (∀ a ∈ levels, ∀ x ∈ readPatch, ∀ z, Nearby z →
      Metric.closedBall x r ⊆ Source.chart z ''
        (((drum a).wedge ∩ (drum a).punct) \ (drum a).cove (20 * rimTail)))

/-- The typical setup for all slow estimates. -/
class Setup : Prop where
  ready : cfg.Ready
  stock : StationBounds
  fir : StationFIR
  ladder : Ladder
  good : Source.Good cfg rates
  rims : Rims
  access : Access
  flat : flatStation.Good
  cvg : Station.Cvg station flatStation
  anchored : Ev Anchored
  nominal : Tail.Nominal K.g flatStation (drum 100) deck
  clear : Tail.Clear K.g rates (drum 100) deck

/-- Extra trace facts on raw lines, obtained along with forward estimates. -/
def OnLine (S : Spool) (pc : ℋ (ℝ → X 1))
    (x : ℋ (X 1 → Draft)) : Prop :=
  Ev (∀ t, ∀ᶠ q in 𝓝 (0 : X 1), let d := (x q).trim
    HasDerivAt d.slots (Source.velocity deck.law.base d.lab rates t (d.slots t)) t) ∧
  ∀ v : ℋ (ℝ → Source.Voices cfg),
    (∀ t : ℋ ℝ, K.g.Sym ⊤ v t (fun _ ↦ S.R) (pc t 0)) →
    ∀ T : ℋ ℝ,
    Dial.Primed
      ⟨K.g, 0, T, S.R, pc, .simple⟩ rates
      (fun q ↦ (x q).conf) (fun _ ↦ deck.law.base)
      (fun q t ↦ (station.slots t).2 + q 0 • v t)

/-- Rest of forward estimates used for linearization. -/
def Rest : Prop :=
  ∀ {S : Spool} {pc : ℋ (ℝ → X 1)}
    {x : ℋ (X 1 → Draft)} {B : ℋ (X 1 → TenF)},
  S.Ok → S.Plot pc 0 x B → OnLine S pc x

end

/-! ## Helper: ambient boundedness from a bounded symbol budget -/

/-- Spend the spatial scale by simply paying the highest power in front. -/
public theorem spend {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {j : ℕ} {g : ℋ (X 4 → E)} {x : ℋ (X 4)} {s r : ℋ ℝ}
    (h : K.g.Sym j g x (fun _ ↦ r) s) (hr : Ev (1 ≤ r)) :
    K.g.Sym j g x 1 (r ^ j * s) := /-impl-/ by
  apply Sym.of_tape_dom (h.uc j le_rfl)
  have one : K.g.Dom (1 : ℋ ℝ) r :=
    .of_le (hr.mono fun h ↦ (norm_one.trans_le h).trans (le_abs_self _))
  simpa only [mul_comm] using (h.tape_iso (l := 0) (n := j) one (by simp)).val

/-- If the budget is globally bounded, so are the derivatives
(through this order; indexwise, on a large set). This lets us
check admissibility as an external force for augmentation when we
have such a bound to the required order. -/
public theorem budget_sup {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {j : ℕ} {g : ℋ (X 4 → E)} {b : ℋ (X 4 → ℝ)}
    (h : ∀ x : ℋ (X 4), K.g.Sym j g x 1 (b x)) :
    Ev ((∃ r, ∀ x, |b x| ≤ r) → ∃ c, CBd j g c) := /-impl-/ by
  have hc : Ev (∀ x, CAt j g x) := Ev.forall_iff.mpr fun x ↦ (h x).uc j le_rfl
  obtain ⟨M, _, hm⟩ := Dom.uniform (G := K.g) (x := tape j g) (a := b) (p := fun _ ↦ True)
    (fun x _ ↦ (h x).tape_dom)
  evt [hc, hm]
  rintro ⟨r, hr⟩
  refine ⟨M * r, contDiff_iff_contDiffAt.mpr (by simpa [CAt] using hc), ?_⟩
  intro a ha x
  exact (norm_le_pi_norm (tape j g x) ⟨a, ha⟩).trans
    ((hm.2 _ trivial).trans (mul_le_mul_of_nonneg_left (hr _) (zero_le_one.trans hm.1)))

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SkeinRoom
