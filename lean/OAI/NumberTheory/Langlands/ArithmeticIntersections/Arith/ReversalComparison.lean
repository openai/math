module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReversalFormal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects.ReversalReflection
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.FormalTensor
public import OAI.NumberTheory.Langlands.Nightfall.Mirror
public import OAI.CategoryTheory.Langlands.ContraOp
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Comparison.LocalComparison
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReversalAPI
import OAI.NumberTheory.Langlands.WeakPullback

/-!
# Window tensor theorem for arithmetic places

Comparison maps, both products, compatibility across subdivisions etc
for local categories in an arithmetic context with reversal.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac
open Depths Nightfall

variable {R S : Arith}

@[instance_reducible] def Reversal.bundleT (r : Reversal R S) : TFun R.B.op S.B where
  toAF := r.b.fromOp
  mul X Y := r.bt.mul X.unop Y.unop
  unit := r.bt.unit
  mul_nat f g := r.bt.mul_nat f.unop g.unop
  assoc X Y Z := r.bt.assoc X.unop Y.unop Z.unop
  braid X Y := r.bt.braid X.unop Y.unop
  lunit X := r.bt.lunit X.unop
  runit X := r.bt.runit X.unop

section
variable (v : R.Place) [v.Central]

theorem cutTailT_iso (d : ℝ) (X : v.Tors) (h : Killed d X) : (v.cutTailT d X).IsIso := by
  apply Mor.isIso_iff.mpr
  refine ⟨Mor.monic_iff_ker.mpr ?_, v.cutTailT_epic d X⟩
  rw [← ExactA.iff_range.mp (v.cutTailT_exact d X), tau_range, h]

variable [SlopeTensor R]

theorem canopy_formal (d : ℝ) :
    Canopy (Killed d) (red v.formalT d).toAF where
  present {X} hx := by
    let P := TorPres.chosen (v.forget X)
    let e := (cutTailT_iso v d X hx).iso
    have q := v.reduce_rightExact (-d) 0 P.short.exact P.short.epic
    have hp : ((v.tailT d).map P.p).Epic := q.2
    exact ⟨P.A.inB,P.B.inB,P.i,_,(ExactA.seq_mono e.inv_monic).mpr q.1,hp.seq e.inv_epic⟩
  lift {A B X} _ p hp f := by
    let f' : Mor (R.obj A) (v.forget X) := v.cutTail d _ ≫ₐ v.forget.map f
    let p' : Mor (R.obj B) (v.forget X) := v.cutTail d _ ≫ₐ v.forget.map p
    have hp' : p'.Epic := (v.cutTail_epic _ _).seq hp
    obtain ⟨W,u,t,k,l⟩ := f'.exists_weakPull p'
    have hu : u.Epic := Mor.epic_iff_range.mpr (by rw [l,hp'.range,Mor.pull_top])
    obtain ⟨D,g,hD,hg⟩ := R.cover' W
    let : IsBundle D := ⟨hD⟩
    refine ⟨(Bundle.of D).inB, (g ≫ₐ u : Mor D _), (g ≫ₐ t : Mor D _),
      (v.reduce_rightExact _ _).map_epic (hg.seq hu), ?_⟩
    change (v.tail d).map (g ≫ₐ u) ≫ₐ v.forget.map f = (v.tail d).map (g ≫ₐ t) ≫ₐ v.forget.map p
    apply (v.cutTail_epic d D).cancel.mp
    rw [← raₐ% v.cutTail_nat,← raₐ% v.cutTail_nat,Mor.seq_assoc,Mor.seq_assoc,k]

end

namespace Reversal.Reflects
variable {r : Reversal R S} {v : R.Place} {w : S.Place} (h : r.Reflects v w)
variable [SlopeTensor R] [SlopeTensor S] [EvalSimplex] [v.Central] [w.Central]

@[instance_reducible] def mirror (p : h.Agrees) :
    Mirror v.formalT (r.bundleT.seq w.formalT) h.flipT where
  toReflection := h.reflection p
  iso d A := (w.torsSub.liftIso (h.windowFlip d A)).symm.op
  nat d {A B} f :=
    by have e := IsoA.inv_natural (h.windowFlip_nat d A B (R.obj.map f)); exact e
  lift k A := by have e := IsoA.inv_natural (h.windowFlip_drop k A); exact e
  canopy := canopy_formal v
  cover d Y hy := by
    obtain ⟨-,B,-,f,-,hf⟩ := (canopy_formal w d).present hy
    exact ⟨r.symm.b B,_, ((red w.formalT d).iso (r.symm.bBounce.app B)).inv_epic.seq hf⟩

end Reversal.Reflects

namespace Place

theorem Comparison.of_reversal [SlopeTensor R] [SlopeTensor S] [EvalSimplex]
    (r : Reversal R S) (v : R.Place) [v.Central] : v.Comparison := by
  have h := r.reflects v
  obtain ⟨c,p⟩ := h.exists_agrees
  let s := h.mirror p
  let := s.star
  exact ⟨⟨this,⟨s.windowTensor⟩⟩, fun X hx => s.horizon.embed _ X hx⟩

theorem Comparison.proved [∀ R : Arith, SlopeTensor R] [EvalSimplex] [ReversalAPI]
    (v : R.Place) [v.Central] : v.Comparison := by
  obtain ⟨S,⟨r⟩⟩ := exists_reversal R
  exact .of_reversal r v

end Place
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
