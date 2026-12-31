module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Atlas
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.SimultaneousTransfer
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Mor
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Persistence in a relay of a derived active atlas
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith
open scoped Ac

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}
variable {p : Passage U R S}

private theorem tensor_left {A X : ∀ i, (R i).Bundle} {B Y : S.Bundle}
    (d : Bridge p A B) {e : Bridge p X Y}
    {x : ∀ i, (X i).Cut} {y : Y.Cut} (h : e.Cut x y) :
    (d.tensor e).Cut (fun i => (tLeft (A i).gen).sub (x i)) ((tLeft B.gen).sub y) := by
  simpa only [Sb.top_tensor] using d.Cut_top.tensor h

variable {J : ∀ i, Ribbon (R i).B} {L : Ribbon S.B}
variable (d : ∀ a, Bridge p (fun i => (J i).bun a) (L.bun a))
variable {x : ∀ i, Hub (R i)} {y : Hub S}

theorem Hub.Trace.atlas {b : Bridge p (fun i => (x i).X) y.X} {K}
    (h : Trace p x y K b) (c : ℝ) :
    Trace p (fun i => (x i).atlas (J i) c) (y.atlas L c) K ((d (-c)).tensor b) where
  L {_} he := tensor_left _ (h.L (smul_nonneg (Real.exp_pos _).le he))
  slot hF _ := tensor_left _ (h.slot hF _)

def RollMul : Prop :=
  ∀ a b, ((d a).tensor (d b)).mor (d (a+b))
    (fun i => ((J i).mul a b).hom) = (L.mul a b).hom

private def splitIso {R : Arith} (M : Ribbon R.B) (a b c : ℝ) (h : c = a+b) :
    IsoA (M.bun c).obj ((M.bun a).tensor (M.bun b)).obj :=
  R.obj.iso ((M.changeIso h).trans (M.mul a b).symm)

private theorem split_inv {R : Arith} (M : Ribbon R.B) (a b : ℝ) :
    (splitIso M a b _ rfl).inv = (M.mul a b).hom := by
  change (M.mul a b).hom ≫ₐ M.change _ _ = _
  simp

private theorem roll_split (m : RollMul d) (a b c : ℝ) (h : c = a+b) :
    (d c).mor ((d a).tensor (d b)) (fun i => (splitIso (J i) a b c h).hom) =
      (splitIso L a b c h).hom := by
  subst c
  let f := (d (a+b)).morIso ((d a).tensor (d b)) (fun i => splitIso (J i) a b _ rfl)
  suffices f.symm = (splitIso L a b _ rfl).symm from congrArg IsoA.inv this
  apply IsoA.ext
  change ((d a).tensor (d b)).mor _ (fun i => (splitIso (J i) a b _ rfl).inv) =
    (splitIso L a b _ rfl).inv
  simp only [split_inv]
  exact m a b

private theorem roll_cover
    {A B C X : ∀ i, (R i).Bundle} {A' B' C' X' : S.Bundle}
    (a : Bridge p A A') (b : Bridge p B B') (c : Bridge p C C') (e : Bridge p X X')
    {f : ∀ i, IsoA (C i).obj ((A i).tensor (B i)).obj}
    {f' : IsoA C'.obj (A'.tensor B').obj}
    (h : c.mor (a.tensor b) (fun i => (f i).hom) = f'.hom) :
    (c.tensor e).mor (a.tensor (b.tensor e)) (fun i => (openCoverIso _ _ _ _ (f i)).hom) =
      (openCoverIso _ _ _ _ f').hom := by
  change (c.tensor e).mor (a.tensor (b.tensor e))
    (fun i => (f i).hom ⊗ₐ aid _ ≫ₐ (tAssoc _ _ _).hom) = _
  rw [Bridge.mor_seq _ ((a.tensor b).tensor e), Bridge.mor_tMap, h, Bridge.mor_aid,
    Bridge.mor_tAssoc]
  rfl

theorem roll_atlasIso (m : RollMul d) (e : Bridge p (fun i => (x i).X) y.X)
    (a b : ℝ) :
    ((d (-(a+b))).tensor e).mor ((d (-a)).tensor ((d (-b)).tensor e))
      (fun i => ((x i).atlasIso (J i) a b).hom) = (y.atlasIso L a b).hom :=
  roll_cover _ _ _ e (roll_split d m _ _ _ (neg_add a b))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
