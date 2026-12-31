module

public import OAI.AlgebraicGeometry.Langlands.Betti.U.Roof
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Ink

/-! Curvature and first Chern class. -/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti.U
open EtaleTheory CategoryTheory NumberTheory.Langlands.AG Space

open QC DR DR.Canvas

variable {K : Type} [Field K] {X : Spc} {u : X ⟶ spec K}
  {A : Coeff X}

structure Pixel (f : ((forms full K).pull u).Hom A)
    (L : Line X) (x : A.Ob.X 2) where
  theta {Y : Spc} {v : Y ⟶ X} : Gm.Window L v → (A.val v).X 1
  natural {Y Z : Spc} {v : Y ⟶ X} (e : Gm.Window L v) (r : Z ⟶ Y) :
    (A.r v r).f 1 (theta e) = theta (e.res r rfl)
  ratio {Y : Spc} {v : Y ⟶ X} (e e' : Gm.Window L v) :
    theta e' - theta e = (f.app v).f 1 (dye _ (full_tail 1) (e.ratio e'))
  diff {Y : Spc} {v : Y ⟶ X} (e : Gm.Window L v) :
    (A.val v).d 1 (theta e) = -((A.ρ v).f 2 x)

namespace Pixel

variable {f : ((forms full K).pull u).Hom A} {L : Line X} {x : A.Ob.X 2}
  (p : Pixel f L x) {P : Family X} (e : Gm.Frames L P)

def dot : (A.term 1).LocalData P where
  val s := p.theta (e.slice s)
  natural s r := p.natural (e.slice s) r

def mark : (A.cech P).bix.X 0 1 := (p.dot e).cochain

lemma v_mark : ((A.cech P).bix.col 0).d 1 (p.mark e) = -((A.pre P 1).f 2 x) :=
  funext fun w => p.diff (e.slice (P.meetSlice w 0))

lemma h_mark : ((A.cech P).bix.d 0).f 1 (p.mark e) =
    ((f.cech P).bix.col 1).f 1 (pigment u (full_tail 1) e.cocycle) :=
  (p.dot e).alt_cochain.trans (funext fun w =>
    p.ratio (e.slice (P.meetSlice w 0)) (e.slice (P.meetSlice w 1)))

lemma coboundary :
    (f.cech P).total.f 2 (color u (full_tail 1) e.cocycle) - (A.aug P).f 2 x =
      (A.cech P).total.d 1 ((A.cech P).bix.single rfl (p.mark e)) := by
  symm
  refine ((A.cech P).bix.diff_single ..).trans ?_
  rw [h_mark,v_mark,sgn_zero,one_smul,map_neg,Coeff.aug_f]
  rw [← sub_eq_add_neg,sub_left_inj]
  exact ((f.cech P).bix.total_single ..).symm

include p in
lemma result [IsScheme X] (hx : A.Ob.d 2 x = 0) :
    f.HH zariski 2 ((ink K).chern (Over.mk u) L.cls) =
      A.enter zariski 2 (A.Ob.cls x hx) := by
  obtain ⟨P,h,⟨e⟩,_⟩ := Gm.framedZar X L L
  have : IsScheme (Over.mk u).left := ‹IsScheme X›
  refine (congrArg (f.HH zariski 2) (ink_chern (Over.mk u) (L:=L) (P:=P) h e)).trans ?_
  refine (f.fromCech h 2 ((((forms full K).pull u).cech P).total.cls _
    (d_color u (full_tail 1) e.cocycle))).trans ?_
  rw [← A.fromCech_aug h]
  apply congrArg
  erw [Cx.Hom.H_cls,Cx.Hom.H_cls,← sub_eq_zero,← Cx.cls_sub]
  exact (Cx.cls_congr _ (p.coboundary e)).trans (Cx.cls_d ..)

end Pixel

lemma roof_chern [IsScheme X] {A : Coeff (spec K)}
    (f : (omega full K).Hom (slice A)) (l : Landing A u) (L : Line X)
    (x : (A.val u).X 2) (hx : (A.val u).d 2 x = 0)
    (p : Pixel ((send f).pull u) L (((pack A).app u).f 2 x)) :
    roof f l 2 ((ink K).chern (Over.mk u) L.cls) = (A.val u).cls x hx := by
  apply (l 2).1
  erw [stair_roof]
  exact p.result (((pack A).app u).cocycle hx)

end OAI.AlgebraicGeometry.Langlands.Betti.U
