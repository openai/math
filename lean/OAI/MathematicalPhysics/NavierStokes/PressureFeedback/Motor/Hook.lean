module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Motor.Canteen
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Show
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Record
import OAI.Analysis.AsymptoticField.MovingDomain.CompositionBounds

/-!
# Catching tracks off the stack

For unit-baseline stations using absolute deformation (E, P campaigns
of Paper III). After layer resolution and attachment to station root
kinematics, retrieve the displacements: both position and velocity,
priced on the workspace ledger in absolute units. Here no depth gain
is taken. Also read pulse analyticity on station families.
-/

open OAI.Analysis.AsymptoticField GaugeSpace
open SeparatedParameters
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.Motor

open Analysis.AsymptoticField MovingDomain RP Set PressureFeedback NonlinearStack
open NonlinearStack.Glue
open Real (exp)
open scoped FastCol

variable [Scale] [Params] {I : Type} [Fintype I] [DecidableEq I]
variable {J : ℕ} {w : World I} {d : StressInverse.ProbeBudget}
  {s : Score w J} {l : Pantry w} {t : Terms J}

/-- A ready absolute lay, at cut `k`. -/
structure Catch (s : Score w J) (l : Pantry w) (t : Terms J)
    (z : DifferentialLayer.Run w.Sym J) (Y : StressInverse.Vec) (k : Node J) : Prop where
  weave : Weave s.stack l.stock t z k
  root : s.Root z Y 0

namespace Matches

variable {z z' : DifferentialLayer.Run w.Sym J} {Y : StressInverse.Vec} {k k' : Node J} {r : ℝ}
variable (h : Matches d s l)
include h

private theorem formula (c : Catch s l t z Y k) {p : SymbolAlgebra.Pt I} (ht : p.1 ∈ w.U) :
    now (s.lay z Y k) p = aside (now Y) p +
      (w.padV (offset s.stack z k).1 p, w.padV (offset s.stack z k).2 p) := by
  rw [← s.physical_one h.d0]
  exact Prod.ext rfl (c.weave.dot_abs h.score h.inset c.root le_rfl ht)

/-- Evaluating `now` on a section equals sampling `now`. -/
theorem at_sample (c : Catch s l t z Y k) (ξ) {p : 𝓡 × AsymptoticVector3} (ht : p.1 ∈ w.U) :
    now (sample s.phase.theta ξ (s.lay z Y k)) p =
      sample s.phase.theta ξ (now (s.lay z Y k)) p := by
  simp only [sample, now]
  rw [c.weave.dot_sample_abs h.score h.inset c.root le_rfl ξ ht,
    c.weave.dot_abs h.score h.inset c.root le_rfl ht]
  rfl

/-- Plots. -/
theorem pulse {z Y}
    (c : ∀ a : 𝓡, ‖a‖ < 1 → Catch s l t (z a) (Y a) k)
    (hz : ((Mark.analytic _).runs J).ok z)
    (hy : Pulse d.eraLedger.dom Y)
    (hv : Pulse d.eraLedger.dom (MovingDomain.dot ∘ Y)) :
    Pulse w.S (fun a => now (s.lay (z a) (Y a) k)) := by
  intro p hp
  have setup := (c 0 (by simp)).weave.setup
  have mark := setup.offset_mark (fun a ha => (c a ha).weave)
    (fun i => (setup.cell i).analytic) hz le_rfl
  have hx : (p.1, p.2.1) ∈ d.eraLedger.dom := h.patch.theater.sub ⟨hp.1, hp.2.1⟩
  exact (((hy _ hx).prodMk (hv _ hx)).add
    ((Asymptotic.Disc.padV (Mark.ana.vec.mp mark.1) p).prodMk
      (Asymptotic.Disc.padV (Mark.ana.vec.mp mark.2) p))).congr
      (fun a ha => (h.formula (c a ha) hp.1).symm)

variable [PantryAPI]

private theorem fee {v} (hv : l.stock.shift.B v r) :
    MovingDomain.LineExtensionBound l.ledger (w.padV v) (exp r) := by
  have hl := h.patch.ok
  suffices ev : MovingDomain.LineExtensionBound l.ledger
    (fun p => SymbolAlgebra.A.vec (w.here p) v) (exp r) from
    ev.congr (fun _ hp => w.padV_apply v (hl.dom.subset hp).2.1)
  refine LineExtensionBound.pi (Real.exp_pos _).le (fun i => ?_)
  have cheap := hl.kit.stockOK.weaken (c := 0) (d := 0) (hv i) (by decide) (by decide)
  have ball := hl.kit.test.mp cheap
  refine LineExtensionBound.of_days hl.epoch.ok
    (Real.exp_pos _).le ball.filed.ni (fun τ hτ => ?_)
  rw [h.patch.ledger] at hτ
  exact (ball.day τ (h.patch.theater.dom.subset hτ)).mono (by simp [Pantry.price, Pantry.weight])

private theorem pair {v} (hv : l.stock.disp.B v r) :
    MovingDomain.LineExtensionBound l.ledger (fun p => (w.padV v.1 p, w.padV v.2 p)) (exp r) :=
  ((h.fee hv.1).prod (h.fee hv.2)).mono (max_le le_rfl le_rfl)

/-- Transfer a price difference; e.g., with `Glue.Weave.insert`. -/
theorem diff (c : Catch s l t z Y k) (c' : Catch s l t z' Y k')
    (price : l.stock.disp.B (offset s.stack z k - offset s.stack z' k') r) :
    MovingDomain.LineExtensionBound l.ledger (now (s.lay z Y k) - now (s.lay z' Y k')) (exp r) := by
  refine (h.pair price).congr (fun p hp => ?_)
  have ht := (h.patch.ok.dom.subset hp).1
  rw [Pi.sub_apply, h.formula c ht, h.formula c' ht, add_sub_add_left_eq_sub,
    Prod.fst_sub, Prod.snd_sub, w.padV_sub, w.padV_sub]
  rfl

/-- Absolute price against reference. -/
theorem absolute [CellTheory] {v : StressInverse.Vec} {b}
    (c : Catch s l t z (Motor.root d v) k) (m : Ride d v b)
    (hb : b * d.tier.resolution ^ 4 ≤ exp r)
    (hk : ∀ i : Slot J, i.succ ≤ k → tax (t.p i) - t.w i.castSucc ≤ r) :
    MovingDomain.LineExtensionBound l.ledger
      (now (s.lay z (Motor.root d v) k) - aside (now d.Y)) (exp r) := by
  have yr : MovingDomain.LineExtensionBound l.ledger.sheet
    (aside (now (Motor.root d v)) - aside (now d.Y)) (exp r) := by
    rw [h.patch.ledger]
    exact (Loan.aside (h := ((m.position.prod m.velocity).mono (max_le hb hb))) w.da).restrict
      ⟨h.patch.theater.turn_dom, fun _ => Subset.refl _⟩
  have price := c.weave.total le_rfl hk
  refine ((yr.add (h.pair price)).mono (max_le le_rfl le_rfl)).congr (fun p hp => ?_)
  rw [Pi.sub_apply, h.formula c (h.patch.ok.dom.subset hp).1, add_sub_right_comm]
  rfl

end Matches
end PressureFeedback.Motor

end

end OAI.MathematicalPhysics.NavierStokes
