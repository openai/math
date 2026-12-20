module
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Step
public import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.RepsDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.MapDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Extras

/-!
# Vertical chart limit

Given a net of planes, produce a candidate limit plane, with vector
relaxation on every word and moving phases. No EI, tensor, or total
degree conclusions **yet**.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C11
open Filter Topology Sheet

variable [UPTheory] {u : Ultrafilter ℕ} {β : Beta}
  {C D : Sheet} [C.Tensor] [C.Length] [C.Rectangle] [C.Ab] [C.ProductLength]
  [D.Tensor] [D.Linear KB] [D.Linear ℂ]
  {f : (UP u (fun _ => C)).Map D} [f.Sym] [f.PP]

structure Plane.Vertical (l : f.UPLink)
    {X : ℕ → C.Ob} (w : ∀ i, Plane β (X i)) (v : Plane β l.tgt) :
    Prop extends Link l w v where
  moving {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {q : ℕ → I → UQuat} {s} (h : Tendsto q u (𝓝 s)) :
    Chart.UltraLink (l.word I) (fun i => (w i).phase (q i)) (v.phase s)
  compatible : v.Compatible
  kb : v.words.Scalars KB
  cx : v.words.Scalars ℂ
  law {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (p : I → PProbe) : (v.words.chart p).Law
  columns {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (p : I → PProbe) : (v.words.chart p).Columns
  rename {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    (e : J ≃ I) (p : I → PProbe) (A : (l.tgt.word J).Col) (hi) :
    ((v.words.chart p).D (A.repart (l.tgt.wordRename_on e) hi)).Same
      ((v.words.chart (p ∘ e)).D A)

class VerticalTask : Prop where
  exists_vertical [UPTheory] {u : Ultrafilter ℕ} (hu : (u : Filter ℕ) ≤ atTop)
    {C D : Sheet}
    [C.Ab] [C.Tensor] [C.Rectangle] [C.Biexact] [C.PureRects]
    [C.Length] [C.ProductLength] [C.Complete] [C.Linear KB] [C.Compatible KB]
    [D.Ab] [D.Tensor] [D.Rectangle] [D.Biexact] [D.PureRects]
    [D.Length] [D.ProductLength] [D.Complete] [D.Linear KB] [D.Compatible KB]
    [D.Linear ℂ] [D.Compatible ℂ] [D.Tower KB ℂ]
    {f : (UP u (fun _ => C)).Map D} [f.Total] [f.PP] [f.Sym]
    [f.IsEquiv] [f.LengthPreserving] [f.Linear KB]
    {reps : ScalarReps u KB ℂ} (hr : reps.Compatible f)
    {β : Beta} {l : f.UPLink}
    {X : ℕ → C.Ob} {w : ∀ i, Plane β (X i)} {e E} (h : Plane.Net u w e E)
    (hs : l.src = X) :
    ∃ v, Plane.Vertical l w v

end OAI.NumberTheory.BSD.RADCOM.C11
