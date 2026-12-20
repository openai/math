module
public import OAI.NumberTheory.BSD.RADCOM.C06.Label.SheetDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkDefs
public import OAI.NumberTheory.BSD.RADCOM.WeakLimit.Defs

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map.UPLink

open Filter MeasureTheory Set
open scoped Topology ENNReal
open Sheet.UP

variable {ι : Type*} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length] [∀ i, (C i).Ranked]
variable {D : Sheet} [D.Length] [D.Ranked] {F : (UP U C).Map D}
variable {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
variable {X : ∀ i, (C i).Ob} {Y : D.Ob}

/-- Projector convergence on continuity sets for the limit label.
Use with a length-preserving link. -/
structure Lim (l : F.UPLink) (L : ∀ i, Label (X i).End α) (M : Label Y.End α) : Prop where
  src : ∀ᶠ i in U, l.src i = X i
  tgt : l.tgt = Y
  proj {s} : ContinuitySet M.law s → l.Arr l (fun i ↦ (L i).proj s) (M.proj s)

/-- Limiting label, if exists. -/
def label [Nonempty α] (l : F.UPLink) (L : ∀ i, Label (X i).End α) :
    Label l.tgt.End α :=
  .pick (l.Lim L) (fun _ ↦ inferInstance)

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map.UPLink
