module

public import OAI.NumberTheory.Langlands.BlochKato.AtomLift
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Seams
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SeamsReindex
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MobilePP.NomEmb.CutNomEmb

/-!
# Triangle evaluation under ambient extension
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato

open ArithmeticIntersections.Packet Square

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {S T : Space} (e : S.NomEmb T)
  {ι κ : Type} [Infinite ι] {σ : ι → κ}
  {A : Slots G ι S} {B : Slots G κ T} {P Q : Chart G ι}

namespace Stitches

omit [Infinite ι] in
private lemma tri_e (l : Stitches G (S.pred Mat.one)ᵒᵈ) (i) :
    ((l.motif atom i).tri A P Q).map e.toHom =
      (l.motif (atomUp e) i).tri (A.map e.toHom) P Q := by
  simp [Motif.tri,Motif.eval,Motif.Lane.eval,motif,Stitch.lane,atom,atomUp,
    A.map_tri e.cut_isometry.continuous]
  rfl

lemma tri_map_lift (m : A.map e.toHom = B.reindex σ)
    (hg : B.Generated) (hσ : Function.Injective σ) (hne : P.wire ≠ Q.wire)
    (l : Stitches G (S.pred Mat.one)ᵒᵈ) (i) :
    ((l.motif atom i).tri A P Q).map e.toHom =
      (l.motif (atomUp e) i).tri B (P.reindex σ) (Q.reindex σ) := by
  rw [tri_e, m]
  simp only [Motif.tri, hg.tri_reindex hσ hne, Slots.box_reindex]

lemma tri_cost_lift (m : A.map e.toHom = B.reindex σ)
    (hg : B.Generated) (hσ : Function.Injective σ) (hne : P.wire ≠ Q.wire)
    (l : Stitches G (S.pred Mat.one)ᵒᵈ) (i) :
    (A.box P Q).size ((l.motif atom i).tri A P Q) =
      (B.box (P.reindex σ) (Q.reindex σ)).size
        ((l.motif (atomUp e) i).tri B (P.reindex σ) (Q.reindex σ)) := by
  rw [← e.size_map, tri_map_lift e m hg hσ hne, A.map_box, m, Slots.box_reindex]

end Stitches
end OAI.NumberTheory.Langlands.BlochKato
