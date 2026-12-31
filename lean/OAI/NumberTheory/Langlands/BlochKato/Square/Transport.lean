module

public import OAI.NumberTheory.Langlands.BlochKato.Square.Payload
public import OAI.NumberTheory.Langlands.BlochKato.Square.ArrowTest
import OAI.NumberTheory.Langlands.BlochKato.Square.Triangle
import OAI.NumberTheory.Langlands.CutCylinderMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SeamsReindex

/-!
# Arrow and cutter transfer
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Section ArithmeticIntersections.Packet

variable {G ι κ : Type} [TopologicalSpace G] [MeasurableSpace G]
variable {S T : Space}
variable {P Q : Post G ι} {a : Cut S}

section
variable (A : Slots G ι S) (e : S.Hom T)

namespace Post

variable (P)

theorem map_box : (P.box A).map e = P.box (A.map e) :=
  A.map_box ..

theorem map_cyl (i x) : (P.cyl A i x).map e = P.cyl (A.map e) i (x.map e) := by
  rw [cyl,Cut.map_cyl,A.map_obj,A.map_obj]; rfl

theorem map_slot (i X) : (P.slot A i X).map e = P.slot (A.map e) i X := by
  rw [slot,map_cyl,A.map_slot]; rfl

end Post

variable {A}

theorem Arrow.map (ha : Arrow A P Q a) : Arrow (A.map e) P Q (a.map e) where
  hom := by rw [← Post.map_box,← Post.map_box]; exact ha.hom.map e
  slot i X := by
    rw [← Post.map_slot,← Post.map_slot,← Cut.map_image]
    exact Cut.map_mono e (ha.slot ..)

theorem Epic.map (ha : Epic A P Q a) : Epic (A.map e) P Q (a.map e) where
  toArrow := ha.toArrow.map e
  ran := by rw [← Cut.map_ran,ha.ran,← Post.map_box]; rfl

theorem Twin.map (ha : Twin A P Q a) : Twin (A.map e) P Q (a.map e) where
  toArrow := ha.toArrow.map e
  rev_arrow := by rw [← Cut.map_rev]; exact ha.rev_arrow.map e

variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {e} (c : Continuous (Cut.map e))
include c

theorem Post.map_triAge (f) :
    (P.triAge A f).map e = P.triAge (A.map e) f := by
  refine tendsto_nhds_unique ?_ (P.tendsto_trunc _ f)
  exact (c.continuousAt.tendsto.comp (P.tendsto_trunc A f)).congr (fun _ => A.map_tri c ..)

theorem Cutter.map {f} (ha : Cutter A f P Q a) : Cutter (A.map e) f P Q (a.map e) where
  toEpic := ha.toEpic.map e
  ker := by rw [← Cut.map_ker,ha.ker,Post.map_triAge c]
  width := ha.width
  pos := ha.pos

end

variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {A : Slots G κ S}
variable {σ : ι → κ} (hs : Function.Injective σ)

namespace Post

variable (P)

theorem w_reindex : (P.reindex σ).w = P.w :=
  funext fun i => (P.get i).width_reindex σ

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
theorem box_reindex : P.box (A.reindex σ) = (P.reindex σ).box A := by
  rw [box,Slots.box,A.obj_reindex,A.obj_reindex]; rfl

theorem slot_reindex (i X) :
    P.slot (A.reindex σ) i X = (P.reindex σ).slot A i (X.mapDomain σ) := by
  rw [slot,cyl,A.obj_reindex,A.obj_reindex,A.slot_reindex]; rfl

end Post

variable (h : A.Seams) [Infinite ι]
include hs h

theorem Post.triAge_reindex (f) :
    P.triAge (A.reindex σ) f = (P.reindex σ).triAge A f := by
  unfold Post.triAge
  refine congrArg Cut.span (funext fun _ => ?_)
  exact h.toGenerated.tri_reindex hs P.ne.symm _

variable [A.DetectionLaws]

theorem Arrow.reindex (ha : Arrow (A.reindex σ) P Q a) :
    Arrow A (P.reindex σ) (Q.reindex σ) a := by
  refine arrow_test h (h.detects (Set.infinite_range_of_injective hs)) ?_ ?_
  · rw [← Post.box_reindex,← Post.box_reindex]
    exact ha.hom
  · rintro i X ⟨_,⟨j,rfl⟩,f,rfl⟩
    simpa [Post.slot_reindex,Finsupp.mapDomain_single] using ha.slot i (.single j f)

theorem Epic.reindex (ha : Epic (A.reindex σ) P Q a) :
    Epic A (P.reindex σ) (Q.reindex σ) a where
  toArrow := ha.toArrow.reindex hs h
  ran := by rw [ha.ran,Post.box_reindex]

theorem Twin.reindex (ha : Twin (A.reindex σ) P Q a) :
    Twin A (P.reindex σ) (Q.reindex σ) a :=
  ⟨ha.toArrow.reindex hs h,ha.rev_arrow.reindex hs h⟩

theorem Cutter.reindex {f} (ha : Cutter (A.reindex σ) f P Q a) :
    Cutter A f (P.reindex σ) (Q.reindex σ) a where
  toEpic := ha.toEpic.reindex hs h
  ker := by rw [ha.ker,Post.triAge_reindex hs h]
  width := by rw [Post.w_reindex,Post.w_reindex,ha.width]
  pos := by rw [Post.Pos,Post.w_reindex]; exact ha.pos

end OAI.NumberTheory.Langlands.BlochKato.Square
