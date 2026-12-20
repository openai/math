module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.Biextensions.RestrictedSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Biextensions.PulseSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Biextensions.Construct
public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.DualSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.UVSpec

/-!
# Restricted power via pulse
-/

@[expose] public section
noncomputable section
open CategoryTheory _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights

open AGp OAI.AlgebraicGeometry.FunctionFieldBSD.Lift

instance [DualTheory] [RigidTheory] [UVExists] [PulseTheory] : RestrictedV where
  rpower_fro := by
    intro k _ _ _ Y X P dual R _ p _ hk h s t e v
    have h' := dual.swap
    obtain ⟨B,hB⟩ := exists_biext h'.left h'.right h'.bi
    obtain ⟨U⟩ := UVExists.nonempty h'.left
    obtain ⟨P⟩ := PulseTheory.exists_pulse B U (by rw [hB]; exact h') p hk
    rw [← HomOver.tan_tanMapPt _ _ rfl e, HomOver.versch_bc]
    exact P.rpower h rfl v

end OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights
