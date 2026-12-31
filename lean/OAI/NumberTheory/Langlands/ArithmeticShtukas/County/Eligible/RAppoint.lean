module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Arrival
public import OAI.NumberTheory.Langlands.LatticeModifications.Fitting
public import OAI.NumberTheory.Langlands.UFrame.Branch.Far
import OAI.NumberTheory.Langlands.ArithmeticShtukas.County.RArrival
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Draw

/-!
# Selecting regular appointments
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology
variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I : Type} {U : UFrame I} {c : County g K I} {x : Ramp g.clock I}

lemma County.Eligible.appoint (hx : c.Eligible U x) :
    ∃ (d : Donor K) (p : c.Port),
      d.p ∉ g.S₀ ∧
      ∀ (l : g.setup.Scope d.p), l.theta = g.frob d.F →
      ∃ (J : Type) (V : UFrame J) (b : U.Branch V)
        (y : ℕ → g.setup.QuakeShape) (T : J → Terrain l y) (W : J → ℝ) (δ : g.d.Leg → ℝ),
        p.Arrives d b x T ∧ b.Far W ∧
        Current b x.shape (settlementSchedule c.r x) (fun j => (T j).sched) δ ∧
        Terrain.Fitting V x.shape T := by
  obtain ⟨p⟩ := hx.mild.stable.port_nonempty
  refine ⟨_,p,hx.mild.stable.good p, fun l theta => ?_⟩
  have a := hx.arrives p rfl (Draw.after U) theta
  obtain ⟨δ,hδ⟩ := p.limit hx.ok
  exact ⟨_,_,_,_,_,Draw.width (fun _ => ⟨1, one_pos⟩),_, a,
    Eventually.of_forall (Draw.tendsto _ _), a.current hδ, a.fitting theta⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas
