module

public import OAI.NumberTheory.BSD.C06.LexCut.FiniteJoin
public import OAI.NumberTheory.BSD.C06.Lex.Length
public import OAI.NumberTheory.BSD.C06.Lex.Site
public import OAI.NumberTheory.BSD.AG.Grade.API
public import OAI.NumberTheory.BSD.AG.Pos.Setup
public import OAI.NumberTheory.BSD.AG.Pos.Diag
import OAI.NumberTheory.BSD.C06.LexCut.Good
import OAI.NumberTheory.BSD.C06.LexCut.Length
import OAI.NumberTheory.BSD.C06.Lex.WidthPush
import OAI.NumberTheory.BSD.C06.Lex.WidthGrid
import OAI.NumberTheory.BSD.Cat.Arrow.Rank

/-!
# Finite joins via summation on products

For BSD. Present a finite join of compatible cuts as an image cut.
If constituents are Good and pointwise join lengths diagonally affine,
then the kernel is Good too. Thus the join is Good and evaluates
pointwise even at positive definite width shifts.
-/

noncomputable section

namespace OAI.NumberTheory.BSD

open RankCircuits.EC (Geo)
open ShaFiniteness Stage Obj HeckeWeil.AR
open scoped ComplexOrder

namespace LexJoinProof

variable {E : Geo} {J : Scope} {C : Stage}
variable {F : LexMod (widthChart E J) C}
variable {ι : Type} [Fintype ι] (X : ι → F.Cut)

abbrev pack : LexMod (widthChart E J) C :=
  LexMod.pi fun i => (X i).sub

def combine : (pack X).Hom F :=
  ∑ i, (X i).incl.comp (LexMod.piEval _ i)

lemma pack_vol (w : Width) :
    ((pack X).eval w).vol = ∑ i, len ((X i).eval w) := by
  rw [← Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => (X i).sub_eval_vol w)]
  exact vol_pi (fun i => (X i).sub.eval w)

lemma combine_app (A) :
    (combine X).app A = Hom.descPi (fun i => ((X i).obj A).incl) := by
  rw [combine, LexMod.Hom.sum_app, Hom.descPi_eq]
  rfl

variable [C.Full]

lemma desc_range {Y : C.Obj} (U : ι → Y.Cut) :
    (Hom.descPi (fun i => (U i).incl)).range = ⨆ i, U i := by
  classical
  apply le_antisymm
  · intro y hy
    obtain ⟨x, rfl⟩ := Hom.mem_range.mp hy
    rw [Hom.descPi_apply]
    exact sum_mem fun i _ => le_iSup U i ((U i).incl_mem _)
  · exact iSup_le fun i y hy => Hom.mem_range.mpr
      ⟨_, Hom.descPi_single (fun j => (U j).incl) i ⟨y, hy⟩⟩

lemma range (A) : ((combine X).app A).range = ⨆ i, (X i).obj A := by
  rw [combine_app]
  exact desc_range _

lemma eval_range (w) : ((combine X).eval w).range = ⨆ i, (X i).eval w :=
  range X _

lemma image : (combine X).image = ⨆ i, X i := by
  apply le_antisymm
  · rw [LexMod.Hom.image_le]
    intro A
    rw [range]
    exact iSup_le fun i => le_iSup X i A
  · refine iSup_le fun i A => le_trans ?_ ((combine X).le_image_obj A)
    rw [range]
    exact le_iSup (fun i => (X i).obj A) i

lemma len_iSup (w : Width) :
    len (⨆ i, (X i).eval w) = ((pack X).eval w).vol - len ((combine X).ker.eval w) := by
  rw [← eval_range, LexMod.Hom.ker_eval]
  exact Hom.rk_eq_sub _

open AG

lemma both_good [LexLength] [LexSiteAPI] [stage.GradeAPI] [stage.PDDAPI]
    {x y : Width} (hx : GoodWidthIn J x) (hg : ∀ i, (X i).Good x)
    (ha : DiagAffine J x (fun w => len (⨆ i, (X i).eval w)))
    (hy : GoodWidthIn J y) (hd : DiagonalWidthIn J (y - x) ∨ (y - x).PD J) :
    (pack X).Good y ∧ (combine X).ker.Good y := by
  have h₁ : (pack X).Good x := LexMod.Good.pi hx hg
  have h₂ : (combine X).ker.Good x := by
    refine (combine X).ker.good_of_diagAffine hx ((h₁.diagAffine.sub ha).congr ?_)
    intro d _
    rw [len_iSup, sub_sub_cancel]
  rcases hd with hd | hd
  · rw [← add_sub_cancel x y]
    exact ⟨h₁.add_diag hd, h₂.sub.add_diag hd⟩
  · exact ⟨h₁.of_pd hy hd, h₂.sub.of_pd hy hd⟩

end LexJoinProof

open LexJoinProof AG

public theorem lexJoin [LexLength] [LexSiteAPI] [stage.GradeAPI] [stage.PDDAPI]
    [stage.SetupAPI] : LexJoin where
  exists_iSup_kernel {E J C} _ {F ι} _ X := ⟨pack X, (combine X).ker,
    fun w => ⟨pack_vol X w, len_iSup X w⟩⟩
  iSup_diagAffine_lift {E J C} _ {F ι} _ X {x y} hx hg ha hy hd := by
    let := Fintype.ofFinite ι
    obtain ⟨hp, hk⟩ := both_good X hx hg ha hy hd
    rw [← image]
    exact ⟨(combine X).image_good hp hk,
      ((combine X).image_eval hk).trans (eval_range X y)⟩

end OAI.NumberTheory.BSD
