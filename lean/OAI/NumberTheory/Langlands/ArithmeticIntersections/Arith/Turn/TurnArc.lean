module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionReturn
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Turn.TurnVolley
public import OAI.NumberTheory.Langlands.ESquare

/-!
# Transport bundle comparison return
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac


namespace Turn

open scoped Swing
variable {R S R' S' : Arith}


open Stalks Filter

section

variable {m : Map R S} {κ} (F : ReturnFilter m κ)

abbrev laps (r : Return m) := (m.seq r.toMap).bundleT

def rb (r : Return m) (X : R.B) : Mor (laps r X) X :=
  r.backC (R.obj X)

theorem mulRB (X Y) : ∀ᶠ r in F.l,
    rb r (X ⊗ₒ Y) = ((laps r).mul X Y).inv ≫ₐ rb r X ⊗ₐ rb r Y := by
  filter_upwards [F.mulC (R.obj X) (R.obj Y)] with r h
  apply ((laps r).mul X Y).hom_isIso.cancel_left.mp
  rw [IsoA.hom_inv_seq]
  exact (Mor.seq_assoc ..).trans h

theorem unitRB : ∀ᶠ r in F.l,
    rb r (tUnit _) = (laps r).unit.inv := by
  filter_upwards [F.unitC] with r h
  apply (laps r).unit.hom_isIso.cancel_left.mp
  rw [IsoA.hom_inv]
  exact (Mor.seq_assoc ..).trans h

theorem initial :
    point (fun r => (laps r).op) ≋ₜ constant F.l R.B.op := by
  let a (X : R.B.op) : Mor (constant F.l R.B.op X) (point (fun r => (laps r).op) X) :=
    Stalks.mk fun r => (rb r X.unop).op
  have ia X : (a X).IsIso :=
    isIso_mk.mpr <| (F.isoC (R.obj X.unop)).mono fun r h =>
      (show IsoA (laps r X.unop) X.unop from isoObj h.iso).op.hom_isIso
  refine Swing.symm ⟨{ app X := (ia X).iso, natural := ?_, mul := ?_, unit := ?_ }⟩
  · intro X Y f
    exact G.eq.mpr ((F.naturalC (R.obj.map f.unop)).mono fun _ h => h.symm)
  · intro X Y
    apply G.eq.mpr
    filter_upwards [mulRB F X.unop Y.unop] with r h
    exact (Mor.seq_aid (rb r (X.unop ⊗ₒ Y.unop))).trans h
  · exact G.eq.mpr ((unitRB F).mono fun r h => (Mor.seq_aid (rb r _)).trans h)

end

variable {I : Type} {l : Filter I}

section

variable {A B C D : Ac.{0}} [Tensor A] [Tensor B] [Tensor C] [Tensor D]

theorem ferry (f : TFun A C) (g : TFun B D) (u : I → TFun A B) (v : I → TFun C D)
    (h : ∀ i, u i ⋙ₜ g ≋ₜ f ⋙ₜ v i) :
    point (l := l) u ⋙ₜ Stalks.map (fun _ => g) ≋ₜ f ⋙ₜ point v :=
  let e := fun i => (h i).some
  ⟨{
    app X := iso fun i => (e i).app X
    natural p := G.all fun i => (e i).natural p
    mul X Y := G.all fun i => (e i).mul X Y
    unit := G.all fun i => (e i).unit
  }⟩

theorem transfer (f : TFun A B) (u : I → TFun A A) (v : I → TFun B B)
    (h : ∀ i, u i ⋙ₜ f ≋ₜ f ⋙ₜ v i) (a : point u ≋ₜ constant l A) :
    f ⋙ₜ point v ≋ₜ f ⋙ₜ constant l B :=
  (ferry f f u v h).symm.trans ((a.post _).trans ⟨constTI l f⟩)

private theorem cancel {u : TFun A B} {p q : TFun B C} {w : TFun B A}
    (e : TI (TFun.id B) (w ⋙ₜ u)) (h : u ⋙ₜ p ≋ₜ u ⋙ₜ q) : p ≋ₜ q := by
  rw [← TFun.id_seq p, ← TFun.id_seq q]
  exact Swing.trans ⟨e.post p⟩ <| (Swing.assoc ..).trans <| (h.pre w).trans <|
    (Swing.assoc ..).symm.trans ⟨(e.post q).symm⟩

end

theorem reflectC (r : Reversal R R') {a : I → Map R R} (b : I → Map R' R')
    (c : ∀ i, Conjugation r r (a i).toTMap (b i).toTMap)
    (h : point (fun i => (a i).bundleT.op) ≋ₜ constant l R.B.op) :
    R'.objT ⋙ₜ point (fun i => (b i).cT) ≋ₜ R'.objT ⋙ₜ constant l R'.C := by
  have k := transfer (volley r) _ _ (fun i => matchVolley (c i)) h
  exact transfer _ _ _ (fun i => ⟨(b i).bundleObjTI⟩) (cancel (bounce r.symm) k)

end Turn

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
