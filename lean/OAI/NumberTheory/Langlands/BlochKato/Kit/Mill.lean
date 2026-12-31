module

public import OAI.NumberTheory.Langlands.BlochKato.Iteration
public import OAI.NumberTheory.Langlands.BlochKato.Kit.MachineCore
public import OAI.NumberTheory.Langlands.BlochKato.Kit.Job.Valid.Poster
import OAI.NumberTheory.Langlands.BlochKato.Below

/-!
# Mill: the mechanical workshop theorem

From the casting and price theorems to complete mechanical laws on
the stage, with replication.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato

open EN Lab Section Mark _root_.MeasureTheory _root_.Filter _root_.Topology TimeGroup

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]
  {A : Lab finiteKit} {K : Kit F}

namespace Kit

theorem Invoice.cost (i : K.Invoice)
    {w : Place A} {J : K.Job A} (h : J.Valid w)
    {P : Plan K.remote A} {L : P.Log} (hl : L.Good) :
    Tendsto (fun n => ((J n).slate L).chi) atTop (𝓝 (K.engine.cost P)) := by
  unfold Slate.chi Engine.cost
  apply Lottery.tendsto_avg
  intro k
  exact i.bills (hl.valid.cell k) h (hl.cell k)

variable
  [Fam.BasicAPI] [Fam.OrdinaryAPI] [Fam.PaintAPI]
  [Scope.SunAPI] [SiteAPI] [Fam.SweepAPI] [StabilizeAPI]
  [Cart.WindowAPI] [Cart.FreeAPI] [Slate.API]
  [ViewsAPI] [Radar.BlendAPI] [Scope.RoomAPI]
  [ReplicaAPI] [ReplicaInteractionAPI] [ReplicaFamilyAPI] [ReplicaGradesAPI] [FlipAPI]
  [RepEyeAPI]
  [InvoiceAPI] [CastAPI]

theorem mill : MechanicalAPI where
  mechanical k :=
    have i := k.invoice
    have c := k.core i
    { toInvoice := i
      castable := k.castable
      swap := k.cart.swap
      core := c
      eyes := k.eyes
      isometry := k.cart.isometry_draw
      iterated d := (k.backed c i k.eyes d).iterated
      cost := i.cost
      recovers h _ _ hl := h.recovers k c hl _ }

end Kit
end OAI.NumberTheory.Langlands.BlochKato
