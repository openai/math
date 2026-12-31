module

public import OAI.NumberTheory.Langlands.BlochKato.Kit.Endorsement
public import OAI.NumberTheory.Langlands.BlochKato.Kit.CastAPI
public import OAI.NumberTheory.Langlands.BlochKato.ReplicaBasic
import OAI.NumberTheory.Langlands.BlochKato.Cast
import OAI.NumberTheory.Langlands.BlochKato.Kit.Basic.Staff
import OAI.NumberTheory.Langlands.Mark.Exists
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Clear

/-!
# Collecting workshop interpretations
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace Kit

open Section Fam Mark Lab EN _root_.Filter _root_.Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]

variable {K : Kit F} {A : Lab finiteKit} {S : K.Snap A} {C : Script.Chart B A}
  {z : K.remote.Refs A} {M M' : F.Model}

lemma Fits.unique (c : C.Good) (x : Fits S C z M) (y : Fits S C z M') : M = M' := by
  have n := x.near.symm.trans y.near
  have e : Here 0 M M' :=
    ⟨_, Separate.zero_left (add_nonneg c.total_nonneg K.deepSlot_nonneg), n⟩
  refine Here.eq ?_ n
  exact Here.add (Here.sum (fun j _ => (x.slot j).symm.trans (y.slot j)) e)
    (Here.sum (fun p _ => (x.far p.1 p.2).symm.trans (y.far p.1 p.2)) e)

theorem endorseProof [ReplicaAPI] [StabilizeAPI] [SiteAPI] [AxisAPI] [BasicAPI] [CastAPI]
    [InvoiceAPI] : Endorsement := by
  intros G _ _ _ _ _ _ _ _ B F _ _ K h
  have := h.sound
  refine {
    toInvoice := h.invoice
    twist := fun d M => (F.basic.turn_model ..).symm
    charts := fun hs => hs.exists_chart
    snaps := ?_
    fits := ?_
    intercept := ?_
    rig := fun z _ _ => repTo_realizer _
  }
  · intro A
    obtain ⟨w⟩ : Nonempty (Place A) := inferInstance
    obtain ⟨J, j, _⟩ := h.exists_job w
    exact ⟨w, J, j⟩
  · intro A S v C c z M
    have f : Fits S C z (S.cast C z) := ⟨v.near_cast c z, v.here_cast c z, v.here_cast_far c z⟩
    exact ⟨fun m => m.unique c f, fun e => e.symm ▸ f⟩
  · intro A S v C c z
    have m := (h.castable.cast v c z).finite
    exact ⟨fun w => (S.cast C z).small.finite ..,
      EReal.coe_toReal (F.ax.chi_ne_top _) m, m.tendsto⟩

end Kit
end OAI.NumberTheory.Langlands.BlochKato
