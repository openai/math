module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.WindowArrow
import OAI.NumberTheory.Langlands.AbelRebase
import OAI.NumberTheory.Langlands.TensorIsomorphisms
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TensorPure

/-!
# Putting integral arrows at right angles to a window cylinder

If filtration by saturated bundle inclusions, horizontal cylinder pullback
is exact. For other direction only naturality here.
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open CategoryTheory.Langlands
open scoped Ac

section
-- The mono companion to AT.push_sub, in unrolled form.
variable {C D : Ac} [Abel C] [Abel D] {X : C} {Y Y' : D}
  {F G : AF C D}

private lemma cartesian (hf : F.Exact) (hg : G.Exact)
    (e : IsoA (F X) Y) (e' : IsoA (G X) Y') (u : Mor Y Y')
    (i : ∀ X, Mor (F X) (G X)) (S : Sb X)
    (sq : i X ≫ₐ e'.hom = e.hom ≫ₐ u)
    (nat : F.map S.proj ≫ₐ i _ = i _ ≫ₐ G.map S.proj)
    (mi : (i S.quot).Monic) :
    u.pull (G.rebase e' S) = F.rebase e S := by
  apply e.hom_epic.pull_injective
  rw [←Mor.seq_pull, ←sq, Mor.seq_pull]
  rw [AF.rebase, AF.rebase, e'.hom_monic.pull_push,e.hom_monic.pull_push,
    hf.sub_eq_ker_proj,hg.sub_eq_ker_proj, ← Mor.ker_seq, ←nat,mi.ker_seq]

end

variable {R : Arith} (v : Place R)
variable (a b c d : ℝ) (A B C D : R.Bundle)

lemma lftComb_natural (f : Mor B.obj D.obj) :
    (v.reduce a b A.obj) ◁ₐ f ≫ₐ (v.lftComb a b A D).hom =
      (v.lftComb a b A B).hom ≫ₐ (v.reduce a b).map (A.obj ◁ₐ f) := by
  have h := tSwapRight_nat (aid A.obj) (aid (v.window a b)) f
  rw [tMap_aid] at h
  exact h

lemma rgtComb_natural (f : Mor A.obj D.obj) :
    f ▷ₐ (v.reduce a b B.obj) ≫ₐ (v.rgtComb a b D B).hom =
      (v.rgtComb a b A B).hom ≫ₐ (v.reduce a b).map (f ▷ₐ B.obj) := by
  have h := tAssoc_inv_nat f (aid B.obj) (aid (v.window a b))
  rw [tMap_aid] at h
  exact h

lemma lftMap_natural (f : Mor B.obj D.obj)
    (g : Mor (v.reduce a b A.obj) (v.reduce c d C.obj)) :
    (v.reduce a b).map (A.obj ◁ₐ f) ≫ₐ v.lftMap A D C g =
      v.lftMap A B C g ≫ₐ (v.reduce c d).map (C.obj ◁ₐ f) := by
  apply (v.lftComb a b A B).hom_isIso.cancel_left.mp
  rw [←Mor.seq_assoc, ←v.lftComb_natural a b A B D,
    ←Mor.seq_assoc _ (v.lftMap A B C g), ←lftMap_square,
    Mor.seq_assoc, ←lftMap_square, Mor.seq_assoc,
    ←v.lftComb_natural c d C B D, ←Mor.seq_assoc, ←Mor.seq_assoc]
  erw [wl_seq_wr,wr_seq_wl]

lemma pull_lft_short {H : R.C} [IsBundle H]
    {f : Mor B.obj D.obj} {p : Mor D.obj H}
    (h : ShortExactA f p) (X) :
    ((v.reduce a b).map (A.obj ◁ₐ f)).pull (v.lft a b A D X) =
      v.lft a b A B X := by
  refine cartesian (R.exact_right _) (R.exact_right _)
    (v.lftComb a b A B) (v.lftComb a b A D) _ (fun Y => Y ◁ₐ f)
    X (v.lftComb_natural a b A B D f) ?_ (short_wl h _).monic
  erw [wr_seq_wl,wl_seq_wr]

lemma rgtMap_natural (f : Mor A.obj D.obj)
    (g : Mor (v.reduce a b B.obj) (v.reduce c d C.obj)) :
    (v.reduce a b).map (f ▷ₐ B.obj) ≫ₐ v.rgtMap D B C g =
      v.rgtMap A B C g ≫ₐ (v.reduce c d).map (f ▷ₐ C.obj) := by
  apply (v.rgtComb a b A B).hom_isIso.cancel_left.mp
  rw [←Mor.seq_assoc, ←v.rgtComb_natural a b A B D,
    ←Mor.seq_assoc _ (v.rgtMap A B C g), ←rgtMap_square,
    Mor.seq_assoc, ←rgtMap_square, Mor.seq_assoc,
    ←v.rgtComb_natural c d A C D, ←Mor.seq_assoc, ←Mor.seq_assoc]
  erw [wr_seq_wl,wl_seq_wr]

lemma pull_rgt_short {H : R.C} [IsBundle H]
    {f : Mor A.obj D.obj} {p : Mor D.obj H}
    (h : ShortExactA f p) (X) :
    ((v.reduce a b).map (f ▷ₐ B.obj)).pull (v.rgt a b D B X) =
      v.rgt a b A B X := by
  refine cartesian (R.exact_left _) (R.exact_left _)
    (v.rgtComb a b A B) (v.rgtComb a b D B) _ (fun Y => f ▷ₐ Y)
    X (v.rgtComb_natural a b A B D f) ?_ (short_wr h _).monic
  erw [wl_seq_wr,wr_seq_wl]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
