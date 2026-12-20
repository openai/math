module
public import OAI.NumberTheory.EllipticRank.Gate.Lesson.Wings

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof Flow
open LEX LEX.Env LEX.Env.Trace
open scoped Classical
variable {E : Env}

variable {c d : Ctx E.flow} (x : E.Roster c) (y : E.Roster d)

def pairRoster (h : Disjoint x.roots y.roots) : E.Roster (c.prod d) where
  seat
    | .inl i => x.seat i
    | .inr j => y.seat j
  inj := by
    have n i j : x.root i ≠ y.root j := Finset.disjoint_iff_ne.mp h _ (x.mem i) _ (y.mem j)
    rintro (i|j) (k|l) e
    · exact congrArg Sum.inl (x.inj e)
    · exact (n i l e).elim
    · exact (n k j e.symm).elim
    · exact congrArg Sum.inr (y.inj e)

lemma pairRoster_roots (h) : (pairRoster x y h).roots = x.roots ∪ y.roots := by
  ext
  rw [Finset.mem_union, Batch.mem_iff, Batch.mem_iff, Batch.mem_iff, Sum.exists]
  rfl

lemma pairRoster_vec (h) : (pairRoster x y h).vec = fun u => (x.vec u,y.vec u) := rfl

lemma from_roots (t) : tap x.vec t ≤ rootsTest x.roots t :=
  le_trans (Test.exact_le.mpr fun _ _ e => congrArg c.symbols.symm (e.eq le_rfl))
    (x.from_roots t)

lemma L₀_vec : L₀ x.roots x.vec := L₀_iff.mpr x.on_vec

variable {B : Type} {f : E.Ω → B} {τ : E.Trace} {A : Exact E.Ω}

lemma Hw_vec (g : τ.Good A) (d : Disjoint τ.roots x.roots)
    (l : Lw τ A x.roots f) :
    Hw τ A x.roots f = (τ.enlarge x.roots).H (A + tap x.vec) f :=
  H_congr (good_wings g d) (g.enlarge (x.good_vec _) d) l
    (.le (add_le_add le_rfl (x.feed_vec _))) (.le (add_le_add le_rfl (from_roots x _)))

lemma H₀_vec (l : L₀ x.roots f) :
    H₀ x.roots f = (start x.roots).H (tap x.vec) f :=
  H_congr (good_roots ..) (x.good_vec _) l
    (.le (x.feed_vec _)) (.le (from_roots x _))
