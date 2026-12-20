module

public import OAI.NumberTheory.BSD.C06.Match.IntegralAct
public import OAI.NumberTheory.BSD.C06.Split.TransportDefs
public import OAI.NumberTheory.BSD.C03.Transport.Defs
import OAI.NumberTheory.BSD.C06.Split.TransportAction
import OAI.NumberTheory.BSD.C03.Transport.Link
import OAI.NumberTheory.BSD.Prob.Label.Ultra

/-! Transport of integral cells and labels. -/

public section

namespace OAI.NumberTheory.BSD.AC.Transport.Link
open Filter

variable {ι : Type*} {u : Ultrafilter ι} {A : ι → AC} {B : AC} [∀ i, (A i).Tensor] [B.Tensor]
variable {P : Transport u A B} {X : ∀ i, (A i).Bundle} {x : B.Bundle} (l : P.Link X x)

theorem cell_integral {p : ∀ i, Cell (X i).Cut} {p' : Cell x.Cut} (h : l.fiber.relCell p p')
    (hp : ∀ᶠ i in (u : Filter ι), (p i).Integral (X i)) :
    p'.Integral x := by
  rw [Cell.integral_iff_proj, ← h.proj.eq]
  exact l.map_integral_eventually l _ (hp.mono fun _ hi => hi.proj)

theorem label_integral {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α]
    [TopologicalSpace.PseudoMetrizableSpace α]
    {p : ∀ i, Label (X i).Cut α} {p' : Label x.Cut α} (h : l.fiber.relLabel p p')
    (hp : ∀ᶠ i in (u : Filter ι), (p i).Integral (X i)) :
    p'.Integral x :=
  Label.RelUltra.all h l.fiber.cutTransfer (Cell.closed_integral x) fun s _ =>
    l.cell_integral (l.fiber.rel_cell (fun i => (p i).cell s)) (hp.mono fun _ hi => hi.cell s)

end OAI.NumberTheory.BSD.AC.Transport.Link
