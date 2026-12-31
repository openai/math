module

public import OAI.NumberTheory.Langlands.AG.Pullback
public import OAI.NumberTheory.Langlands.AG.ChowModel
public import OAI.NumberTheory.Langlands.AG.Integrate
public import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback
import OAI.NumberTheory.Langlands.AG.ClosedReduced
import OAI.NumberTheory.Langlands.AG.RedCore
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-!
# Read op equations with a closed-immersion witness

When the witness exists pointwise this does not lose information:
the witness projection is then a perfect equivalence.
-/

public section

namespace OAI.NumberTheory.Langlands.AG.A

open Langlands
open _root_.CategoryTheory Space

variable {k : Type} [Field k] (p : ℕ) [Fact p.Prime] [ZeroCast k p]
  [PerfectRing k p]
variable {X Y Z : Space k} [BM (Space k)] [Biv (Space k)]
  [BMLaws (Space k)] [ChowModelAPI k]

include p in
lemma pull_memo {i : X ⟶ Y} (h : ClosedImm i) (f : Z ⟶ Y)
    (mem : ∀ z, ptMap f z ∈ Set.range (ptMap i)) :
    Function.Injective (pull (pb.snd i f)) := by
  let s := pb.snd i f
  have hs : ClosedImm s := h.base (pb.isPullback ..)
  have e : PerfectEquiv p s := by
    intro R _
    refine ⟨(Space.mono_iff_injective _).mp hs.mono _, ?_⟩
    intro x
    have red : Reduced (Spec R) := PerfectLocal.reduced p
    obtain ⟨t,eq⟩ := hs.exists_lift red (ofPoint x) (by
      rw [(pb.isPullback i f).flip.range_ptMap]
      exact fun z _ => mem z)
    exact ⟨t.app (𝟙 _), by erw [← comp_app,eq]; simp⟩
  have r := ChowModelAPI.perfect_equiv e hs.bproper.rep
  intro x y hxy
  have h1 a := r.op.integral_pull_mul r.proper a 1
  simp only [r.integral_one, mul_one] at h1
  exact (h1 x).symm.trans (by rw [hxy,h1])

end OAI.NumberTheory.Langlands.AG.A
