module

public import OAI.NumberTheory.Langlands.BlochKato.Square.Geometry
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Stage.StageSlots
public import OAI.NumberTheory.Langlands.FreshChart

/-!
# Fresh relative cutters
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Analysis.Langlands

open Section ArithmeticIntersections.Packet

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {S : Space}

def Post.Fresh {ι : Type} [LinearOrder ι] (P : Post G ι) (j : ι) : Prop :=
  ∀ i, (P.get i).Fresh j

/-- At a stage with gauge saturation we can produce the relative cutter
(and twins) between fresh packets with constant graph in the active gauge.
As usual, these graphs can be chosen away from further wires using Sym. -/
structure FreshGeometry (T : Stage G ℝ S) (M : Age.Score G) : Prop where
  exists_twin {P Q : Post G ℝ} {j : ℝ} (hw : P.w = Q.w)
      (hP : P.Fresh j) (hQ : Q.Fresh j) :
    ∃ a, Twin T.slots P Q a ∧ (T.gauge j).Flat a
  exists_cutter {f} (hf : 0 ≤ f) (hn : M.Null f)
      {P Q : Post G ℝ} {j : ℝ} (hw : Q.w = P.w - Surface.moment f) (hq : Q.Pos)
      (hP : P.Fresh j) (hQ : Q.Fresh j) :
    ∃ a, Cutter T.slots f P Q a ∧ (T.gauge j).Flat a

class FreshTheory : Prop where
  fresh {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
    {S : Space}
    {T : Stage G ℝ S} {M : Age.Score G} (h : Payload T.slots M)
    (hs : GaugeSat S (Set.range T.gauge)) : FreshGeometry T M

namespace Payload
export FreshTheory (fresh)
end Payload

end OAI.NumberTheory.Langlands.BlochKato.Square
