module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.DepthMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Runs

/-!
# Reflection by weight system preserving functors
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Depth.WSys.Preserves

universe w

variable {C D : Type*} [Category* C] [Category* D]
  [∀ A B : C, TopologicalSpace (A ⟶ B)]
  [∀ A B : D, TopologicalSpace (A ⟶ B)]
  {R : Type} {S : WSys.{w} C R} {T : WSys.{w} D R} {P : C ⥤ D}

/-- The weight conditions lift. -/
structure Reflects (_hp : S.Preserves T P id) : Prop where
  good {I : Type w} {A B : I → C} {F : ∀ i, A i ⟶ B i} {u r w}
    (h : T.Good u r w (fun i => P.map (F i))) :
    S.Good u r w F

namespace Reflects

variable {hp : S.Preserves T P id} (H : hp.Reflects)
include H

theorem dWt {I : Type w} {X Y : I → DSeq C} {F : ∀ i, Mat (X i) (Y i)}
    {u l r w} (h : DWt T u l r w (fun i => (F i).map P)) :
    DWt S u l r w F :=
  ⟨h.source, h.target, h.regular, H.good h.entries⟩

theorem dBound {X Y : DSeq C} {F : Mat X Y}
    {l r} (h : DBound T l r (F.map P)) :
    DBound S l r F :=
  H.dWt h

theorem propagator {X Y : DSeq C} {F : Mat X Y}
    (h : IsPropagator T (F.map P)) :
    IsPropagator S F := by
  obtain ⟨l,r,h⟩ := h
  exact ⟨_,_,H.dBound h⟩

variable [AddCommMonoid R] [SemilatticeSup R]

theorem dRuns [RunTag R] {I : Type w} {X Y : I → DSeq C} {F : ∀ i, Mat (X i) (Y i)}
    {u v a b} (h : DRuns T u v a b (fun i => (F i).map P)) :
    DRuns S u v a b F := by
  obtain ⟨l,c,h⟩ := h
  exact ⟨l,c,H.dWt h⟩

variable [Preadditive C] [Preadditive D] [P.Additive]
  [IsTopCat C] [IsTopCat D] [S.Law] [T.Law]

theorem delayed {X Y : DCat S} {f : X ⟶ Y} {a : ℝ} (h : Delayed a (hp.lift.map f)) :
    Delayed a f := by
  obtain ⟨l,r,ha,h⟩ := h
  exact ⟨l,r,ha,H.dBound h⟩

end Reflects

end BSD.Depth.WSys.Preserves

end OAI.NumberTheory.BirchSwinnertonDyer
