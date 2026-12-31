module

public import OAI.NumberTheory.Langlands.AG.Bund
public import OAI.NumberTheory.Langlands.Subline
import OAI.NumberTheory.Langlands.AG.QC.Abelian

/-!
# Pointwise split inclusions
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG
open CategoryTheory Space

variable {k : Type} [CommRing k] {X Y : Space k} {A B : CommAlgCat.{0} k}

namespace QC

variable {M N P : QC X}

def SplitIncl (f : M ⟶ N) : Prop :=
  ∀ ⦃A⦄ (x : X A), LeftSplit (f.appL x)

namespace SplitIncl

variable {f : M ⟶ N}

lemma pull (h : SplitIncl f) (g : Y ⟶ X) : SplitIncl ((QC.pull g).map f) :=
  fun _ x => h (g.app x)

lemma of_post {g : M ⟶ P} (h : SplitIncl g) (t : N ⟶ P) (e : f ≫ t = g) :
    SplitIncl f := by
  subst g
  exact fun _ x => (h x).of_post (t.appL x) fun _ => rfl

lemma lift (h : SplitIncl f) (g : P ⟶ N)
    (hg : ∀ (A : CommAlgCat.{0} k) (x : X A) v, ∃ u, f.app x u = g.app x v) :
    ∃ i : P ⟶ M, i ≫ f = g := by
  choose i hi using hg
  refine ⟨⟨i _,?_,?_,?_⟩,hom_ext (fun _ x v => hi _ x v)⟩
  · intro A x v w
    exact (h x).injective (show f.app x _ = f.app x _ by simp only [Hom.app_add,hi])
  · intro A x v w
    exact (h x).injective (show f.app x _ = f.app x _ by simp only [Hom.app_smul,hi])
  · intro A B x y φ e u
    exact (h y).injective (show f.app y _ = f.app y _ by simp only [hi,Hom.naturality])

open Limits in
lemma quotient (h : SplitIncl f) (hn : N.IsBundle) :
    ∃ (Q : QC X) (q : N ⟶ Q), Q.IsBundle ∧
      ∀ ⦃A⦄ (x : X A), ShortSeq (f.app x) (q.app x) := by
  refine ⟨_, cokernel.π f, ?_, fun _ x => ⟨(h x).injective,
    exact_cokernel_app f x,surjective_cokernel_app f x⟩⟩
  intro A x
  let p := (cokernel.π f).appL x
  have he : Function.Exact (f.appL x) p := exact_cokernel_app f x
  obtain ⟨l,hl⟩ := h x
  obtain ⟨s,hs⟩ := ((he.split_tfae (h x).injective (surjective_cokernel_app f x)).out 2 1).mp
    (show ∃ l, LinearMap.comp l (f.appL x) = LinearMap.id from ⟨l,LinearMap.ext hl⟩)
  exact (hn x).retract s p hs

lemma quotient_rank {m n : ℕ} (h : SplitIncl f) (hm : M.HasRank m) (hn : N.HasRank n) :
    ∃ (Q : QC X) (q : N ⟶ Q), Q.HasRank (n-m) ∧
      ∀ ⦃A⦄ (x : X A), ShortSeq (f.app x) (q.app x) := by
  obtain ⟨Q,q,hq,t⟩ := h.quotient hn.isBundle
  exact ⟨_,q,fun _ x => (hn x).of_exact_right (i := f.appL x) (q := q.appL x)
    (hm x) (hq x) (t x).exact (t x).inj (t x).surj,t⟩

end OAI.NumberTheory.Langlands.AG.QC.SplitIncl
