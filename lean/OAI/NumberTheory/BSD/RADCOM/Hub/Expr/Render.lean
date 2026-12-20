module
public import OAI.NumberTheory.BSD.RADCOM.Hub.Expr.Studio
public import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.Realization
import OAI.NumberTheory.BSD.RADCOM.Hub.Expr.API
import OAI.NumberTheory.BSD.RADCOM.Cat.Plus
import OAI.NumberTheory.BSD.RADCOM.Cat.Arr

/-!
# Rendering by expressions

For a carpet on the expression studio, choose rendering links on all
letters. They induce links on all expressions, respecting operations
literally, by rendering coherence.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Carpet
open Sheet OAI.NumberTheory.BSD.RADCOM.Log

variable {I : Type 1} {P : Carpet (studio I)}
namespace Render
variable {G : Sheet} [G.Tensor] [G.Rectangle] [G.Length] (R : P.Render G)

private structure BoxLink where
  fst : Expr I
  snd : R.Link fst

private lemma box_eq {x y : Expr I} {l : R.Link x} {m : R.Link y} (h : x = y)
    (k : R.arr l m ((studio I).transport h) = (R.ob l).id) :
    (⟨x,l⟩ : R.BoxLink) = ⟨y,m⟩ := by
  subst y
  rw [R.ext_link k]

private instance : Zero R.BoxLink := ⟨⟨0,R.zero⟩⟩
private instance : HasPlus R.BoxLink :=
  ⟨fun l m => ⟨l.fst ⊞ m.fst, R.plus l.snd m.snd⟩⟩
private instance : One R.BoxLink := ⟨⟨1,R.one⟩⟩
private instance : Mul R.BoxLink :=
  ⟨fun l m => ⟨l.fst * m.fst, R.mul l.snd m.snd⟩⟩

private instance : Monoid R.BoxLink where
  mul_assoc l m n := R.box_eq (mul_assoc ..) (by erw [R.coherence_mul_assoc, R.ob_mul, R.ob_mul])
  one_mul l := R.box_eq (one_mul _) (by erw [R.coherence_one_mul, R.ob_mul, R.ob_one, one_mul])
  mul_one l := R.box_eq (mul_one _) (by erw [R.coherence_mul_one, R.ob_mul, R.ob_one, mul_one])

private def boxes (x : Expr I) : R.BoxLink :=
  x.eval fun i => ⟨.atom i,R.pick _⟩

private lemma has_mark (x : Expr I) : ∃ l : R.Link x, R.boxes x = ⟨x,l⟩ := by
  unfold boxes
  induction x with
  | atom _ => exact ⟨_,rfl⟩
  | zero | one => exact ⟨_,rfl⟩
  | plus x y hx hy | mul x y hx hy =>
    obtain ⟨_,hx⟩ := hx
    obtain ⟨_,hy⟩ := hy
    simp only [Expr.eval_plus, Expr.eval_mul, hx, hy]
    exact ⟨_,rfl⟩

/-- Specified expression link, respecting operations strictly. -/
public def mark (x : Expr I) : R.Link x :=
  (R.has_mark x).choose

private lemma boxes_eq (x : Expr I) : R.boxes x = ⟨x,R.mark x⟩ :=
  (R.has_mark x).choose_spec

private lemma mark_eq {x : Expr I} {l : R.Link x} (h : R.boxes x = ⟨x,l⟩) :
    R.mark x = l := by
  rw [R.boxes_eq] at h
  injection h

public lemma mark_atom (i : I) : R.mark (.atom i) = R.pick _ := R.mark_eq rfl
public lemma mark_zero : R.mark 0 = R.zero := R.mark_eq rfl
public lemma mark_one : R.mark 1 = R.one := R.mark_eq rfl

public lemma mark_plus (x y : Expr I) :
    R.mark (x ⊞ y) = R.plus (R.mark x) (R.mark y) := by
  apply R.mark_eq
  have h : R.boxes (x ⊞ y) = R.boxes x ⊞ R.boxes y := Expr.eval_plus ..
  rw [h, R.boxes_eq, R.boxes_eq]
  rfl

public lemma mark_mul (x y : Expr I) :
    R.mark (x * y) = R.mul (R.mark x) (R.mark y) := by
  apply R.mark_eq
  have h : R.boxes (x * y) = R.boxes x * R.boxes y := Expr.eval_mul ..
  rw [h, R.boxes_eq, R.boxes_eq]
  rfl

/-- Interpretation of the generators induced by the marking. -/
@[expose] public def hosts (i : I) : G.Ob := R.ob (R.mark (.atom i))

@[simp] public lemma ob_mark (x : Expr I) :
    R.ob (R.mark x) = x.eval R.hosts := by
  induction x with
  | atom _ => rfl
  | zero => rw [R.mark_zero, R.ob_zero, Expr.eval_zero]
  | one => rw [R.mark_one, R.ob_one, Expr.eval_one]
  | plus x y hx hy => rw [R.mark_plus, R.ob_plus, hx, hy, Expr.eval_plus]
  | mul x y hx hy => rw [R.mark_mul, R.ob_mul, hx, hy, Expr.eval_mul]

variable {x y : Expr I}

private lemma ray_zero (l : R.Link x) (m : R.Link y) :
    R.arr l m 0 = (R.ob l).zero (R.ob m) := by
  refine Arr.ext (R.arr_on ..).src (R.arr_on ..).tgt fun z => ?_
  have h := R.arr_add l m 0 0
  rw [zero_add] at h
  replace h := congrArg (fun f : G.Arr => f z) h
  rw [Arr.add_apply (by exact ⟨rfl,rfl⟩)] at h
  simpa using h.symm

private lemma ray_neg (l : R.Link x) (m : R.Link y) (f : (studio I).Hom x y) :
    R.arr l m (-f) = - R.arr l m f := by
  have hs := (R.arr_on l m (-f)).src.trans (R.arr_on l m f).src.symm
  have ht := (R.arr_on l m (-f)).tgt.trans (R.arr_on l m f).tgt.symm
  refine Arr.ext hs ht fun z => ?_
  have h := R.arr_add l m (-f) f
  rw [neg_add_cancel, R.ray_zero] at h
  rw [Arr.neg_apply, eq_neg_iff_add_eq_zero, ← Arr.add_apply (show (R.arr l m (-f)).Par _ from ⟨hs,ht⟩), ← h]
  rfl

private lemma ray_fst (l : R.Link x) (m : R.Link y) :
    R.arr (R.plus l m) l ((studio I).fst x y) = (R.ob l).fst (R.ob m) := by
  refine Arr.src_plus_ext ((R.arr_on ..).src.trans (R.ob_plus l m)) rfl ?_ ?_
  · rw [Ob.fst_inl, ← R.arr_inl, ← R.arr_comp, (studio I).fst_inl, R.arr_id]
  · rw [Ob.fst_inr, ← R.arr_inr, ← R.arr_comp, (studio I).fst_inr, R.ray_zero]

private lemma ray_snd (l : R.Link x) (m : R.Link y) :
    R.arr (R.plus l m) m ((studio I).snd x y) = (R.ob l).snd (R.ob m) := by
  refine Arr.src_plus_ext ((R.arr_on ..).src.trans (R.ob_plus l m)) rfl ?_ ?_
  · rw [Ob.snd_inl, ← R.arr_inl, ← R.arr_comp, (studio I).snd_inl, R.ray_zero]
  · rw [Ob.snd_inr, ← R.arr_inr, ← R.arr_comp, (studio I).snd_inr, R.arr_id]

@[simp] public lemma arr_mark (f : OAI.NumberTheory.BSD.RADCOM.Log.Hom x y) :
    R.arr (R.mark x) (R.mark y) f = f.eval R.hosts := by
  induction f with
  | id => rw [Hom.eval_id, R.arr_id, R.ob_mark]
  | zero => rw [Hom.eval_zero', R.ray_zero, R.ob_mark, R.ob_mark]
  | fst => rw [Hom.eval_fst, R.mark_plus, R.ray_fst, R.ob_mark, R.ob_mark]
  | snd => rw [Hom.eval_snd, R.mark_plus, R.ray_snd, R.ob_mark, R.ob_mark]
  | inl => rw [Hom.eval_inl, R.mark_plus, R.arr_inl, R.ob_mark, R.ob_mark]
  | inr => rw [Hom.eval_inr, R.mark_plus, R.arr_inr, R.ob_mark, R.ob_mark]
  | swap => rw [Hom.eval_swap, R.mark_mul, R.mark_mul, R.arr_braid, R.ob_mark, R.ob_mark]
  | add f g ih ig => rw [Hom.eval_add, R.arr_add, ih, ig]
  | neg f ih => rw [Hom.eval_neg, R.ray_neg, ih]
  | comp g f ig ih => rw [Hom.eval_comp, ← ig, ← ih, ← R.arr_comp]
  | mul f g ih ig => rw [Hom.eval_mul, R.mark_mul, R.mark_mul, R.arr_tensor, ih, ig]

end Render

namespace Realization
variable {W : Coh} (R : P.Realization W)

/-- Bundle interpretation of the generators induced by the marking. -/
@[expose] public def colors (i : I) : W.C.Ob := R.bun (R.mark (.atom i))

@[simp] public lemma bun_mark (x : Expr I) :
    R.bun (R.mark x) = x.eval R.colors := by
  induction x with
  | atom _ => rfl
  | zero => rw [R.mark_zero, R.bun_zero, Expr.eval_zero]
  | one => rw [R.mark_one, R.bun_one, Expr.eval_one]
  | plus x y hx hy => rw [R.mark_plus, R.bun_plus, hx, hy, Expr.eval_plus]
  | mul x y hx hy => rw [R.mark_mul, R.bun_mul, hx, hy, Expr.eval_mul]

@[simp] public lemma eta_eval_colors (x : Expr I) :
    W.η.ob (x.eval R.colors) = x.eval R.hosts := by
  rw [← R.bun_mark, R.eta, R.ob_mark]

@[simp] public lemma bundle_eval_colors (x : Expr I) :
    W.Bundle (x.eval R.colors) := by
  rw [← R.bun_mark]; exact R.bundle _

@[simp] public lemma eta_colors (i : I) :
    W.η.ob (R.colors i) = R.hosts i :=
  R.eta_eval_colors (.atom i)

@[simp] public lemma bundle_colors (i : I) : W.Bundle (R.colors i) := R.bundle _

end Realization
end OAI.NumberTheory.BSD.RADCOM.Carpet
