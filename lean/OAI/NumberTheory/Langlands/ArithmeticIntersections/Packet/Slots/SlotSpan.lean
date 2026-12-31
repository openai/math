module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots
public import OAI.NumberTheory.Langlands.RankEmb
import OAI.NumberTheory.Langlands.PPTerm.TermGen

/-!
# Transporting slot data; indiscernibility as spans
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set
variable {G ι κ υ : Type} [TopologicalSpace G] [MeasurableSpace G]

namespace Slots

section
variable {S T U : PP Mat} (A : Slots G ι S)

@[simp] theorem map_id : A.map (.id S.toRawPP) = A := rfl

theorem map_map (e : S.Hom T) (d : T.Hom U) :
    (A.map e).map d = A.map (d.comp e) := rfl
end

section
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {S T : RankPP Mat} {A : Slots G ι S}

theorem MDS.map (ha : A.MDS) (e : S.Emb T) : (A.map e.toHom).MDS where
  sup := by intros; simp only [core_map, ha.sup, e.toHom.app_sup]
  len := by intros; rw [core_map, e.len_app, ha.len]

theorem mds_map_iff (e : S.Emb T) : (A.map e.toHom).MDS ↔ A.MDS := by
  refine ⟨fun ha => ?_, fun ha => ha.map e⟩
  constructor
  · intro p f g
    apply e.injective
    rw [e.toHom.app_sup]
    exact ha.sup p f g
  · intro p f
    rw [← e.len_app]
    exact ha.len p f
end

theorem exists_reindex_span [LinearOrder ι] [LinearOrder κ] [Finite κ]
    {S : RankPP Mat} {A : Slots G ι S} (ha : UnitIndisc S A.core)
    {i j : κ → ι} (hi : StrictMono i) (hj : StrictMono j) :
    ∃ (T : RankPP Mat) (B : Slots G κ T) (f g : T.Emb S),
      A.reindex i = B.map f.toHom ∧ A.reindex j = B.map g.toHom := by
  obtain ⟨T, f, g, z, hz⟩ :=
    PPTerm.exists_span (S := S) (T := S) _ _ (ha i j hi hj)
  refine ⟨T, ⟨fun p X => z (.slot p X)⟩, f, g, ?_, ?_⟩
  · ext p X
    exact (hz (.slot p X)).1.symm
  · ext p X
    exact (hz (.slot p X)).2.symm

end Slots

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
