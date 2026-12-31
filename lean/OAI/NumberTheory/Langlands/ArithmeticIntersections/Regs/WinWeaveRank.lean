module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.WinWeave
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowSpTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowMixSpec
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowMonic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.WindowSize

/-!
# Ranks and independence in window ports

Independence for a window cut with a specialized rational generic cut
on fresh registers. Also sp commutes with ports.
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Regs

open GaloisReciprocity Arith
open scoped Ac

variable {R : Arith} (r : Regs finiteKit.groupoid R) (X : R.Bundle)
variable {A B C : Alphabet}

private theorem adj_generic (A B : Alphabet) :
    ((X.tensor (r.tile A)).tensor (r.tile B)).map
      (X.tensor (r.tile (A.prod B))) (r.adjoin X A B).hom =
      (tAssoc X.gen (r.tile A).gen (r.tile B).gen).hom ≫ₐ (X.gen ◁ₐ (r.mulIso A B).bdlGen.hom) := by
  rw [adjoin, IsoA.trans_hom]
  rw (transparency := .instances) [Bundle.map_seq _ (X.tensor ((r.tile A).tensor (r.tile B))),
    Bundle.map_tAssoc_hom]
  have h := X.map_tensor ((r.tile A).tensor (r.tile B)) X (r.tile (A.prod B))
    (aid _) (r.mulIso A B).bdlObj.hom
  rw [Bundle.map_aid] at h
  exact congrArg ((tAssoc ..).hom ≫ₐ ·) h

theorem weave_relay (f : A.Gate B) (x) :
    r.weave X f.port x =
      ((X.tensor (r.tile A)).map (X.tensor (r.tile B)) (r.relay X f).hom).push x := by
  erw [weave, Port.bind_gate, TensorPP.port_ofIso]
  rfl

theorem weave_adjoin (B : Alphabet) (x) :
    r.weave X (.left A B) x =
      (((X.tensor (r.tile A)).tensor (r.tile B)).map
        (X.tensor (r.tile (A.prod B))) (r.adjoin X A B).hom).push (.tensor x ⊤) := by
  rw [weave_left, adj_generic, Mor.seq_push]

theorem pass_adjoin (A : Alphabet) (y) :
    Sb.tensor ⊤ (r.pass (.right A B) y) =
      (((X.tensor (r.tile A)).tensor (r.tile B)).map
        (X.tensor (r.tile (A.prod B))) (r.adjoin X A B).hom).push (.tensor ⊤ y) := by
  rw [pass_right, adj_generic, Mor.seq_push]
  rw (transparency := .instances) [← Mor.aid_push (⊤ : Sb X.gen),
    ← Sb.push_tensor, ← Sb.assoc_push_tensor, Sb.top_tensor_top]
  rfl

variable (v : R.Place) (a b : ℝ)

private theorem rk_push {D E : R.C} (f : IsoA D E) (x) :
    rk (((v.reduce a b).map f.hom).push x) = rk x :=
  R.deg_push_of_monic ((v.reduce a b).iso f).hom_monic x

theorem rk_weaveWin (p : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port A B) (x) :
    rk (r.weaveWin X v a b p x) = rk x := by
  obtain ⟨D,f,rfl⟩ := p.exists_gate
  rw [weaveWin_trans, weaveWin_left, weaveWin_gate, rk_push, rk_push, v.rk_lft, rank_tile, one_mul]

variable {v} (s : Specialization v) [s.Good]

private theorem comm {D E : R.Bundle} (f : IsoA D.obj E.obj) (x) :
    s.sp a b E ((D.map E f.hom).push x) =
      ((v.reduce a b).map f.hom).push (s.sp a b D x) :=
  (s.push_sp_monic a b D E (f := f.hom) ((v.reduce a b).iso f).hom_monic x).symm

theorem sp_weave (p : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port A B) (x) :
    s.sp a b (X.tensor (r.tile B)) (r.weave X p x) =
      r.weaveWin X v a b p (s.sp a b (X.tensor (r.tile A)) x) := by
  obtain ⟨D,f,rfl⟩ := p.exists_gate
  rw [weave_trans, weave_adjoin, weave_relay, comm, comm, s.sp_lft,
    weaveWin_trans, weaveWin_left, weaveWin_gate]

/-- Independence from a fresh rational register cut. -/
theorem rk_weaveWin_indep {p : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port A C} {q : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port B C} (h : p.Apart q)
    (x) {y} (hy : (r.tile B).Rational y) :
    rk (r.weaveWin X v a b p x ⊓
      r.weaveWin X v a b q (s.sp a b (X.tensor (r.tile B)) (.tensor ⊤ y))) =
      rk x * rk y := by
  rw [← congrArg₂ (fun p q =>
    r.weaveWin X v a b p x ⊓ r.weaveWin X v a b q (s.sp a b (X.tensor (r.tile B)) (.tensor ⊤ y)))
      h.left_pair h.right_pair]
  rw [weaveWin_trans, weaveWin_trans, ← weaveWin_inf, rk_weaveWin, weaveWin_left, ← sp_weave]
  rw (transparency := .instances) [weave_tensor, r.pass_adjoin X]
  have hm : ((v.reduce a b).map (r.adjoin X A B).hom).Monic :=
    ((v.reduce a b).iso (r.adjoin X A B)).hom_monic
  rw [comm, s.sp_rgt, ← hm.push_inf, rk_push, s.rk_lft_inf_sp _ _ _ _ hy, mul_comm]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Regs
