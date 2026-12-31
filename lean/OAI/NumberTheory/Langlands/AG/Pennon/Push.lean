module

public import OAI.NumberTheory.Langlands.AG.Pennon.Classify
public import OAI.NumberTheory.Langlands.AG.Glass
import OAI.NumberTheory.Langlands.AG.QC.Incidence
import OAI.NumberTheory.Langlands.AG.Space.AlgPoint
import OAI.NumberTheory.Langlands.AG.RedCore

/-!
# Split inclusion classifier
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG
open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {X Y : Space k} {A B : CommAlgCat.{0} k}

variable {Z W : Space k} (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

namespace Pennon
open QC
variable {M N : QC X}

def inside (j : M ⟶ N) (l : Pennon N A) :=
  ∀ v : l.2.sub, ∃ u, j.app l.1 u = v

def indoors (j : M ⟶ N) : Weather p (Pennon N) :=
  ⟨inside j⟩

variable {j : M ⟶ N} (h : SplitIncl j)
include h

lemma inside_push (l : Pennon M A) : inside j ((push h).app l) := by
  rintro ⟨_,v,rfl⟩
  exact ⟨v.val,rfl⟩

lemma lift_inside (u : Y ⟶ Pennon N) (hu : ∀ ⦃A⦄ (x : Y A), inside j (u.app x)) :
    ∃ v, v ≫ push h = u := by
  obtain ⟨g,hg⟩ := (h.pull (u ≫ π _)).lift ((QC.pull u).map (incl N)) (fun _ x => hu x)
  let v := classify ((flag N).pull u)
    (((show SplitIncl (incl N) from fun _ => split N).pull u).of_post _ hg)
  refine ⟨v,hom_ext fun _ y => ?_⟩
  let l := ((v ≫ push h).app y).2
  refine congrArg (Sigma.mk (u.app y).1) (l.unique ?_)
  rintro _ ⟨⟨_,a,rfl⟩,rfl⟩
  have e : j.app _ (g.app y a) = a.val := congrArg (fun f => f.app y a) hg
  change j.app _ (g.app y a) ∈ _
  exact e.symm ▸ a.2

lemma push_glass (hn : N.IsBundle) : Glass (indoors p j) (push h) where
  fair x := inside_push h x
  ext := (cancel_mono _).mp
  lift u hu := by
    obtain ⟨i⟩ := (h.pull (π N)).incidence (hn.pull (π N)) (flag N).isLine.isBundle (incl N)
    refine lift_inside h u (fun _ x => i.detect u (PerfectLocal.reduced p) ?_ x)
    intro t
    obtain ⟨_,_,_,_,_,_,y,rfl⟩ := pointAlgPerfect p t
    rw [ptMap_point]
    exact i.le _ (hu y) _

end OAI.NumberTheory.Langlands.AG.Pennon
