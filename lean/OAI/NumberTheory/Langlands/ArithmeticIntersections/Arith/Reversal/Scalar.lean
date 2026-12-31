module

public import OAI.NumberTheory.Langlands.ShadowBase
public import OAI.NumberTheory.Langlands.ReversalNeutral
import OAI.NumberTheory.Langlands.BaseBasic
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge.Reflex

/-!
# Scalars on reversed wires
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal

open ArithmeticShtukas.Hedge
open scoped Ac

variable {R S : Arith} [R.NeutralTensor] [S.NeutralTensor]

private def opUnit (C : Ac) [Tensor C] :
    Mor (tUnit C) (tUnit C) ≃+* Mor (tUnit C.op) (tUnit C.op) where
  toFun a := a.op
  invFun a := a.unop
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' a b := by rw [mul_comm a b]; rfl

private theorem op_scalar {C : Ac} [Tensor C] (a : Mor (tUnit C) (tUnit C)) (X : C) :
    (tScalar a X).op = tScalar (opUnit C a) X.op := by
  have h : tScalar a X = ((tLUnit X).inv ≫ₐ a ▷ₐ X) ≫ₐ (tLUnit X).hom :=
    (Mor.seq_assoc ..).symm
  rw [h]
  rfl

theorem reversal_scalar (r : Reversal R S) :
    ∃ e : R.k ≃+* S.k, ∀ X a, r.ngAnti.f.map (R.scalarNG a X) =
      S.scalarNG (e a) (r.ngAnti.f X) := by
  let f := anode r
  let i := R.scalarsN.trans (opUnit R.N)
  let u := S.scalarsN.symm.toRingHom.comp (f.mapUnitHom.comp i.toRingHom)
  have hs : Function.Surjective f.mapUnitHom := by
    intro b
    obtain ⟨a,ha⟩ := (anode_ff r _ _).2 (f.unit.inv ≫ₐ b ≫ₐ f.unit.hom)
    change f.map a = _ at ha
    exact ⟨a, by simp [TFun.mapUnit, ha]⟩
  have hu : Function.Surjective u := S.scalarsN.symm.surjective.comp (hs.comp i.surjective)
  refine ⟨.ofBijective u ⟨u.injective,hu⟩, ?_⟩
  intro X a
  let x : R.N := X
  let b := R.scalarsN a
  have ht : R.scalarNG a X = R.nWeakT.map (tScalar b x) :=
    (R.nWeakT.map_tScalar b x).symm
  have cm (g : Mor x x) :
      r.ngAnti.f.map (R.nWeakT.map g) = S.nWeakT.map (f.map g.op) :=
    (r.map_map (R.ofN x) (R.ofN x) g).symm
  erw [ht, cm, op_scalar, TFun.map_tScalar, TFun.map_tScalar]
  rfl


/-- Images as dual letters, tensorator even by a neutral iso. -/
theorem reversal_letters (r : Reversal R S) :
    (∀ X Y : R.NG, Function.Bijective (r.ngAnti.f.map : Mor X Y → _)) ∧
    (∀ X : R.NG, S.rkNG (aid (r.ngAnti.f X)) = R.rkNG (aid X)) ∧
    (∀ Y : S.N, ∃ X, Nonempty (IsoA (r.nAnti.f X) Y) ∧
      R.rkNG (aid (show R.NG from X)) = S.rkNG (aid (show S.NG from Y))) ∧
    (∀ X Y : R.N, S.nWeak.map (r.nt.mul X Y).hom = (r.ngt.mul X Y).hom) ∧
    S.nWeak.map r.nt.unit.hom = r.ngt.unit.hom := by
  have rank {U V : Arith} [U.NeutralTensor] [V.NeutralTensor] (s : Reversal U V)
      (X : U.NG) : V.rkNG (aid (s.ngAnti.f X)) = U.rkNG (aid X) := by
    rw [rkNG_aid, rkNG_aid]
    exact s.rank _
  exact ⟨fun X Y =>
    ⟨r.ngAnti.faithful (X := X) (Y := Y), r.ngAnti.full (X := X) (Y := Y)⟩, rank r,
    fun Y => ⟨_, ⟨(r.nAnti.gf.app Y).symm⟩, rank r.symm Y⟩,
    fun X Y => r.map_mulBundle_hom (R.ofN X) (R.ofN Y), r.map_unitBundle_hom⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal
