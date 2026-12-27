module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Chain
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Fresh

/-!
# Finding chains for detection

The criterion
will accept either a monic chain, or the hypotheses `Paths` and
`Monic` supplying such chains.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory CategoryTheory.Limits

namespace BSD.P3.Global

open SharedCat

attribute [local instance] Abelian.hasFiniteBiproducts

variable {I : Type} {R : Type*} [Ring R] {σ : Supports I R}
variable {C : Type*} [Category* C] [Abelian C]

lemma PathSpine.complete [Uncountable I] {n} (p : PathSpine I n) :
    ∃ P : PathShape I n, P.toPathSpine = p := by
  obtain ⟨a,h,d⟩ := fresh_family (fresh_avoid (Set.countable_iUnion
    (fun i => (p.v i).countable))).frequently (Fin n)
  exact ⟨⟨p,a,fun i j => (h j).mono_left (Set.subset_iUnion (fun k => (p.v k).s) i),d⟩,rfl⟩

namespace Series

/-- Path vanishing condition. -/
def Paths (S : Series σ) : Prop :=
  ∃ d : ℤ → ℕ, ∀ j : ℤ, 0 ≤ j → S.Bound j (d j)

variable {S : Series σ} {a b c : Block I}
variable (W : RObj R C)

abbrev onW (S : Series σ) (a : Block I) (W : RObj R C) :=
  (S.eval a).obj (σ.on _ W)

def Move.run (T : S.Move a b) : S.onW a W ⟶ S.onW b W :=
  (W.eval.mapHomologicalComplex _).map T.map

def Move.H (T : S.Move a b) (j : ℤ) : S.hw W a j ⟶ S.hw W b j :=
  HomologicalComplex.homologyMap (T.run W) j

lemma Move.trans_H (T : S.Move a b) (U : S.Move b c) (j : ℤ) :
    (T.trans U).H W j = T.H W j ≫ U.H W j :=
  (W.eval.mapHomologicalComplex _ ⋙ HomologicalComplex.homologyFunctor _ _ j).map_comp
    T.map U.map

variable (S) in
/-- Comparison monomorphisms on cohomology of the reference lattice. -/
def Monic : Prop := ∀ a b h j, Mono ((S.hop a b h).H W j)

variable (S) in
/-- For each positive degree there's at least one chain of the desired
shape inducing a monomorphism. -/
def Routes : Prop :=
  ∀ j : ℤ, 0 < j → ∃ d, S.Bounds d j ∧
    ∃ p : PathSpine I (chainLength d j), Mono ((S.comparison p).H W j)

variable {W}

lemma Monic.composite (m : S.Monic W) {n} (p : PathSpine I n) (j i) :
    Mono ((S.composite p i).H W j) := by
  induction i using Fin.induction with
  | zero =>
    have e : (S.composite p 0).H W j = 𝟙 _ :=
      (W.eval.mapHomologicalComplex _ ⋙ HomologicalComplex.homologyFunctor _ _ j).map_id
        (S.ambient (p.v 0))
    rw [e]
    infer_instance
  | succ i ih =>
    change Mono (((S.composite p i.castSucc).trans (S.hop _ _ (p.vv_succ i))).H W j)
    rw [Move.trans_H]
    have := m _ _ (p.vv_succ i) j
    infer_instance

lemma Paths.routes [Uncountable I] (h : S.Paths) (m : S.Monic W) : S.Routes W := by
  intro j hj
  obtain ⟨d,bound⟩ := h
  obtain ⟨v,_,dv⟩ := fresh_family (fresh_avoid (I := I) Set.countable_empty).frequently
    (Fin (chainLength d j + 1))
  exact ⟨d,⟨hj,fun k hk _ => bound k hk⟩,⟨v,dv⟩,m.composite _ _ _⟩

end Series

namespace System

lemma monic (S : System σ) (W : RObj R C) : S.series.Monic W := by
  intro a b h j
  exact inferInstanceAs (Mono (S.transferH a b h j (σ.on _ W)).hom)

lemma paths {S : System σ} (path : S.PathCondition) : S.series.Paths := path

end System
end BSD.P3.Global

end OAI.NumberTheory.BirchSwinnertonDyer
