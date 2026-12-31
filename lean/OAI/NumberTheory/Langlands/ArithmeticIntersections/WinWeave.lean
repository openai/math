module

public import OAI.NumberTheory.Langlands.Matinee
public import OAI.NumberTheory.Langlands.SpCylAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalSubrank

/-!
# Window port operations

In particular, they preserve gaps at *each* evaluation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open GaloisReciprocity Arith
open scoped Ac

variable {R : Arith}

theorem Arith.Place.Eval.gap_iso {v : R.Place} (e : v.Eval)
    {U V : R.C} (hu : v.IsLocal U) (hv : v.IsLocal V) (f : IsoA U V) (x y) :
    e.gap (f.hom.push x) (f.hom.push y) = e.gap x y :=
  (e.gap_push hu hv f.hom x y).antisymm (by
    simpa [← Mor.seq_push] using e.gap_push hv hu f.inv (f.hom.push x) (f.hom.push y))

namespace Regs

variable (r : Regs finiteKit.groupoid R) (X : R.Bundle)
variable (v : R.Place) (a b : ℝ)
variable {A B C : Alphabet}

/-- Change alphabet via gate, spectated. -/
def relay (f : A.Gate B) :
    IsoA (X.tensor (r.tile A)).obj (X.tensor (r.tile B)).obj :=
  (tLeft X.obj).iso (r.iso f).bdlObj

/-- Adjoin fresh wires, spectated. -/
def adjoin (A B : Alphabet) :
    IsoA ((X.tensor (r.tile A)).tensor (r.tile B)).obj
      (X.tensor (r.tile (A.prod B))).obj :=
  (tAssoc _ _ _).trans ((tLeft X.obj).iso (r.mulIso A B).bdlObj)

@[simp] theorem weaveWin_refl (x) : r.weaveWin X v a b (.refl A) x = x := by
  rw [weaveWin, Port.bind_refl]
  exact (winSpect X v a b).port_refl x

theorem weaveWin_trans (p : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port A B) (q : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port B C) (x) :
    r.weaveWin X v a b (p.trans q) x = r.weaveWin X v a b q (r.weaveWin X v a b p x) := by
  rw [weaveWin, Port.bind_trans]
  exact (winSpect X v a b).port_trans _ _ x

@[simp] theorem weaveWin_top (p : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port A B) : r.weaveWin X v a b p ⊤ = ⊤ :=
  (winSpect X v a b).port_top (p.bind r.bus)

@[simp] theorem weaveWin_bot (p : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port A B) : r.weaveWin X v a b p ⊥ = ⊥ :=
  (winSpect X v a b).port_bot (p.bind r.bus)

@[simp] theorem weaveWin_sup (p : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port A B) (x y) :
    r.weaveWin X v a b p (x ⊔ y) = r.weaveWin X v a b p x ⊔ r.weaveWin X v a b p y :=
  (winSpect X v a b).port_sup (p.bind r.bus) x y

@[simp] theorem weaveWin_inf (p : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port A B) (x y) :
    r.weaveWin X v a b p (x ⊓ y) = r.weaveWin X v a b p x ⊓ r.weaveWin X v a b p y :=
  (winSpect X v a b).port_inf (p.bind r.bus) x y

theorem weaveWin_gate (f : A.Gate B) (x) :
    r.weaveWin X v a b f.port x =
      ((v.reduce a b).map (r.relay X f).hom).push x := by
  erw [weaveWin, Port.bind_gate, TensorPP.port_ofIso]
  rfl

theorem weaveWin_left (B : Alphabet) (x) :
    r.weaveWin X v a b (.left A B) x =
      ((v.reduce a b).map (r.adjoin X A B).hom).push
        (v.lft a b (X.tensor (r.tile A)) (r.tile B) x) := by
  erw [weaveWin, Port.bind_left, TensorPP.port_mk,
    adjoin, IsoA.trans_hom, AF.map_seq, Mor.seq_push]
  rfl

theorem gap_weaveWin_gate (e : v.Eval) (f : A.Gate B) (x y) :
    e.gap (r.weaveWin X v a b f.port x) (r.weaveWin X v a b f.port y) = e.gap x y := by
  rw [weaveWin_gate, weaveWin_gate]
  exact e.gap_iso (v.isLocal_reduce ..) (v.isLocal_reduce ..)
    ((v.reduce a b).iso (r.relay X f)) x y

variable [SpCylAPI] {v} (s : Specialization v) [s.Good]
include s

theorem gap_weaveWin_left (e : v.Eval) (B : Alphabet) (x y) :
    e.gap (r.weaveWin X v a b (.left A B) x) (r.weaveWin X v a b (.left A B) y) = e.gap x y := by
  rw [weaveWin_left, weaveWin_left]
  refine (e.gap_iso (v.isLocal_reduce ..) (v.isLocal_reduce ..)
    ((v.reduce a b).iso (r.adjoin X A B)) _ _).trans ?_
  rw [(SpCylAPI.family s a b (r.tile B) (X.tensor (r.tile A))).right.gap_row, rank_tile, one_mul]

theorem gap_weaveWin (e : v.Eval) (p : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port A B) (x y) :
    e.gap (r.weaveWin X v a b p x) (r.weaveWin X v a b p y) = e.gap x y := by
  obtain ⟨D, f, rfl⟩ := p.exists_gate
  rw [weaveWin_trans, weaveWin_trans, gap_weaveWin_gate, r.gap_weaveWin_left X a b s]

end Regs
end OAI.NumberTheory.Langlands.ArithmeticIntersections
