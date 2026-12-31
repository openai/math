module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ConjugationOps
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleTI
public import OAI.NumberTheory.Langlands.Swing
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalBundle
public import OAI.NumberTheory.Langlands.TFun.TIso
import OAI.NumberTheory.Langlands.LiftFrames

/-!
# Bundle turn of conjugation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac


namespace Turn

open scoped Swing
variable {R S R' S' : Arith}

/-- Defeq `Reversal.bundleT` from heavier import ReversalComparison. -/
@[instance_reducible] def volley (r : Reversal R R') : TFun R.B.op R'.B where
  toAF := r.b.fromOp
  mul X Y := r.bt.mul X.unop Y.unop
  unit := r.bt.unit
  mul_nat f g := r.bt.mul_nat f.unop g.unop
  assoc X Y Z := r.bt.assoc X.unop Y.unop Z.unop
  braid X Y := r.bt.braid X.unop Y.unop
  lunit X := r.bt.lunit X.unop
  runit X := r.bt.runit X.unop

def bounce (r : Reversal R R') :
    TI (TFun.id R.B) ((volley r).op ⋙ₜ volley r.symm) where
  app := r.bBounce.app
  natural := r.bBounce.natural
  unit := (Mor.aid_seq _).trans r.b_respects.unit.symm
  mul X Y := (Mor.aid_seq _).trans (r.b_respects.mul X Y).symm

def genVolley (r : Reversal R R') :
    TI (volley r ⋙ₜ R'.genT) (R.genT.op ⋙ₜ r.genericT) where
  app _ := .refl _
  natural := by
    intro X Y f
    exact (Mor.seq_aid _).trans ((r.map_map Y.unop X.unop f.unop).trans (Mor.aid_seq _).symm)
  unit := by
    change (aid _ ≫ₐ R'.unit.map (r.bundle R.unit) _) ≫ₐ aid _ =
      r.unit.hom ≫ₐ r.g.map (aid _)
    erw [r.map_unitBundle_hom, Mor.aid_seq, r.g.map_aid]
    rfl
  mul X Y := by
    let A : R.Bundle := X.unop
    let B : R.Bundle := Y.unop
    change (aid _ ≫ₐ ((r.bundle A).tensor (r.bundle B)).map (r.bundle (A.tensor B)) _) ≫ₐ
      aid _ = aid _ ⊗ₐ aid _ ≫ₐ (r.mul A.gen B.gen).hom ≫ₐ r.g.map (aid _)
    erw [r.map_mulBundle_hom, Mor.aid_seq, r.g.map_aid, tMap_aid, Mor.aid_seq]
    rfl

def oppGen (m : TMap R S) :
    TI (m.bundleT.op ⋙ₜ S.genT.op) (R.genT.op ⋙ₜ m.gT.op) :=
  (Conjugation.oppositeTI m.bundleGenTI).symm

variable {r : Reversal R R'} {s : Reversal S S'}
  {m : TMap R S} {n : TMap R' S'}
  (c : Conjugation r s m n)

def left (s : Reversal S S') (m : TMap R S) :
    TI ((m.bundleT.op ⋙ₜ volley s) ⋙ₜ S'.genT)
      (R.genT.op ⋙ₜ (m.gT.op ⋙ₜ s.genericT)) :=
  Conjugation.pasteTI (oppGen m) (genVolley s)

def right (r : Reversal R R') (n : TMap R' S') :
    TI ((volley r ⋙ₜ n.bundleT) ⋙ₜ S'.genT)
      (R.genT.op ⋙ₜ (r.genericT ⋙ₜ n.gT)) :=
  Conjugation.pasteTI (genVolley r) n.bundleGenTI

def path (c : Conjugation r s m n) :
    TI ((m.bundleT.op ⋙ₜ volley s) ⋙ₜ S'.genT)
      ((volley r ⋙ₜ n.bundleT) ⋙ₜ S'.genT) :=
  (left s m).trans ((c.toTI.pre R.genT.op).trans (right r n).symm)

theorem path_app (X) :
    ((path c).app X).hom = (c.app (R.gen X.unop)).hom := by
  change (aid _ ≫ₐ s.g.map (aid _)) ≫ₐ (c.app (R.gen X.unop)).hom ≫ₐ
    n.g.map (aid _) ≫ₐ aid _ = _
  simp

include c in
theorem matchVolley :
    m.bundleT.op ⋙ₜ volley s ≋ₜ volley r ⋙ₜ n.bundleT := by
  obtain ⟨e,_⟩ := (path c).lift_faithful S'.faithful_gen fun X => by
    rw [path_app]
    exact ⟨isoObj (c.fits X.unop).lift,(c.fits X.unop).map_lift_hom⟩
  exact ⟨e⟩

end Turn

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
