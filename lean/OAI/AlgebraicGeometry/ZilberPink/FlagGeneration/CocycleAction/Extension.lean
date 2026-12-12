module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.BettiLifting
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CocycleAction.VerticalMotion
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CocycleAction.KernelDensity
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CocycleAction.ActionCost

/-!
# Betti and arithmetic extensions by cocycles
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CocycleAction

open OAI.NumberTheory.Transcendence Set Filter _root_.Topology
open PeriodBounds MarkedSystems Matrix

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι : Type} [Finite ι] {P : Plain E ι}

private lemma reverse (s : P.Strip) : Nonempty (Hom P.H s.total.H) := by
  obtain ⟨u,h⟩ := s.total.exists_field
  refine ⟨s.total.liftHom P.H le_rfl (fun i => algebraMap E P.A (u i))
    ((s.total.defined_iff ..).mpr fun t => ?_)⟩
  have eq : t ∘ (fun i => algebraMap E P.A (u i)) = algebraMap E ℂ ∘ u :=
    funext fun _ => t.commutes _
  rwa [eq]

theorem cocycleExtension : CocycleExtension where
  wheels := wheels
  crisp h := by
    obtain ⟨D⟩ := crisp h
    exact ⟨D.loopExact, fun f hf =>
      SquareLift.galleries (A := Fin _) (f := f) (by rw [hf]; exact D)⟩
  carry {E} _ {ι} _ {P} {s} {d} h f hf n V good w t := by
    have nd : Nonempty (SquareLift f.pt (Fin (d+1))) := by rw [hf]; exact crisp h
    obtain ⟨x,S⟩ := sound f nd.some (reverse s).some
    rw [← hf] at good
    refine carry (k := fun m => .of (Fin d × n m)) S (fun m => ?_) V good w t
    change _ = _ + Fintype.card (Fin d × n m)
    simp [Fintype.card_prod, add_mul,add_comm]
