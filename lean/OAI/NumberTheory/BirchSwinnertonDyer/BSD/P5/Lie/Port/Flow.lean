module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops.Decay
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic

/-!
# Truncated evaluation on prefix columns: basic calculus
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Port

open Ops _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {p : Nat.Primes} {O : Ops p} [O.Laws] [O.Complete]
  {s : Log.Shape} {P Q R : Port O s}

section

variable {d : Type} [Finite d]
    {x y : ∀ j, Matrix (P.slot j) d O.R}
    {X Y : Matrix s d O.R}

theorem Shows.unique (h : P.Shows x X) (h' : P.Shows x Y) : X = Y :=
  sub_eq_zero.mp <| Decay.const_eq_zero <|
    (h.tail.sub h'.tail).congr fun _ => sub_sub_sub_cancel_right ..

end

section

variable {I : Type*} {u : I → ℝ} {d : I → Type} [∀ i, Finite (d i)]
    {x : ∀ i j, Matrix (P.slot j) (d i) O.R}

/-- Existence with uniform control, from consistency to exponentially good precision. -/
theorem Regular.family (h : P.Regular)
    (ht : O.Tame (paced u) (fun k => x k.1 k.2))
    (hpi : ∀ i j, P.pi j * x i (j + 1) = x i j) :
    ∃ X : ∀ i, Matrix s (d i) O.R,
      (∀ i, P.Shows (x i) (X i)) ∧
      O.Decay (paced u) Prod.snd (fun k => X k.1 - P.E k.2 * x k.1 k.2) ∧
      O.Tame u X := by
  let y := fun i j => P.E j * x i j
  have dff : O.Decay (paced u) Prod.snd (fun k => y k.1 (k.2+1) - y k.1 k.2) := by
    have hu : Poly (paced u) (fun k => pc k.2) := by unfold paced; growth_bound
    have hv : Poly (paced u) (fun k => paced u (k.1,k.2+1)) := by
      simp only [paced,pc,Nat.cast_add,Nat.cast_one]
      unfold paced pc
      growth_bound
    refine ((((h.diff.reindex Prod.snd).mono hu).mul_tame
      ((ht.reindex (fun k : I × ℕ => (k.1,k.2+1))).mono hv))).congr ?_
    intro k
    rw [Matrix.sub_mul, Matrix.mul_assoc, hpi]
  obtain ⟨X,hX⟩ := Decay.limit y dff
  refine ⟨X,fun i => ?_,hX,?_⟩
  · have hu : Poly pc (fun j => paced u (i,j)) :=
      (.add (.const _ (|u i|)) (.refl _))
    exact {
      tame := (ht.reindex (fun j => (i,j))).mono hu
      pi := hpi i
      tail := (hX.reindex (fun j => (i,j))).mono hu
    }
  · have hu : Poly u (fun i => paced u (i,0)) :=
      .add (.abs (.refl _)) (.const _ (pc 0))
    have hE := (h.tame.fit 0).tame u
    exact (((hX.reindex (fun i => (i,0))).tame.mono hu).add
      (hE.tmul ((ht.reindex (fun i => (i,0))).mono hu))).congr fun _ => sub_add_cancel ..

theorem Regular.bounds (h : P.Regular)
    (ht : O.Tame (paced u) (fun k => x k.1 k.2))
    {X : ∀ i, Matrix s (d i) O.R} (hX : ∀ i, P.Shows (x i) (X i)) :
    O.Decay (paced u) Prod.snd (fun k => X k.1 - P.E k.2 * x k.1 k.2) ∧ O.Tame u X := by
  obtain ⟨X',hX',h'⟩ := h.family (x := x) ht fun i => (hX i).pi
  exact (funext fun i => (hX' i).unique (hX i)) ▸ h'

end

section

variable {d : Type} [Finite d]
    {x y : ∀ j, Matrix (P.slot j) d O.R}
    {X Y : Matrix s d O.R}

theorem Regular.exists_shows (h : P.Regular) (hx : P.Column x) :
    ∃ X, P.Shows x X := by
  obtain ⟨X,hX,_⟩ := h.family (x := fun _ => x) (u := fun _ : Unit => 0)
    ((hx.tame.reindex Prod.snd).mono (by unfold paced; growth_bound)) fun _ => hx.pi
  exact ⟨_,hX ()⟩

namespace Shows

theorem fit (h : P.Shows x X) (hr : P.Regular) : O.Fit X :=
  (hr.bounds (x := fun _ => x) (u := fun _ : Unit => 0)
    ((h.tame.reindex Prod.snd).mono (by unfold paced; growth_bound)) (fun _ => h)).2

theorem zero : P.Shows (fun _ => 0) (0 : Matrix s d O.R) where
  tame := .zero
  pi _ := Matrix.mul_zero _
  tail := Decay.zero.congr fun _ => by rw [Matrix.mul_zero, sub_zero]

theorem add (h : P.Shows x X) (h' : P.Shows y Y) :
    P.Shows (fun j => x j + y j) (X + Y) where
  tame := h.tame.add h'.tame
  pi _ := by rw [Matrix.mul_add, h.pi, h'.pi]
  tail := (h.tail.add h'.tail).congr fun _ => by rw [Matrix.mul_add, add_sub_add_comm]

theorem neg (h : P.Shows x X) :
    P.Shows (fun j => -x j) (-X) where
  tame := h.tame.neg
  pi _ := by rw [Matrix.mul_neg, h.pi]
  tail := h.tail.neg.congr fun _ => by rw [Matrix.mul_neg]; abel

theorem sub (h : P.Shows x X) (h' : P.Shows y Y) :
    P.Shows (fun j => x j - y j) (X - Y) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem smul (h : P.Shows x X) (r : ℝ) :
    P.Shows (fun j => r • x j) (r • X) where
  tame := h.tame.smul_moderate (.const _ _)
  pi _ := by rw [Matrix.mul_smul, h.pi]
  tail := (h.tail.smul (.const _ r)).congr fun _ => by rw [Matrix.mul_smul, smul_sub]

theorem pre {c : Type} [Fintype c]
    {x : ∀ j, Matrix (P.slot j) c O.R} {X : Matrix s c O.R} {B : Matrix c d O.R}
    (h : P.Shows x X) (hb : O.Fit B) :
    P.Shows (fun j => x j * B) (X * B) where
  tame := h.tame.tmul (hb.tame _)
  pi _ := by rw [← Matrix.mul_assoc,h.pi]
  tail := (h.tail.mul_tame (hb.tame _)).congr fun _ => by rw [Matrix.sub_mul, Matrix.mul_assoc]

end Shows

end

namespace Rel

variable {f g : ∀ j, Matrix (Q.slot j) (P.slot j) O.R} {F G : Matrix s s O.R}

theorem of_decay (ht : O.Tame pc f)
    (hpi : ∀ j, Q.pi j * f (j + 1) = f j * P.pi j)
    (hF : O.Fit F)
    (he : O.Fades (fun j => F * P.E j - Q.E j * f j)) :
    P.Rel Q f F := by
  intro d _ x X h
  refine {
    tame := ht.tmul h.tame
    pi := fun j => by rw [← Matrix.mul_assoc,hpi,Matrix.mul_assoc,h.pi]
    tail := ?_
  }
  refine ((h.tail.tame_mul (hF.tame _)).add (he.mul_tame h.tame)).congr fun j => ?_
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, sub_add_sub_cancel]

omit [O.Laws] [O.Complete] in
theorem one : P.Rel P (fun _ => 1) 1 := by
  intro d _ x X h
  simpa only [Matrix.one_mul] using h

omit [O.Laws] [O.Complete] in
theorem mul {k : ∀ j, Matrix (P.slot j) (R.slot j) O.R}
    (h : P.Rel Q f F) (h' : R.Rel P k G) : R.Rel Q (fun j => f j * k j) (F * G) := by
  intro d _ x X hx
  simp only [Matrix.mul_assoc]
  exact h (h' hx)

theorem zero : P.Rel Q (fun _ => 0) 0 := by
  intro d _ _ _ _
  simp only [Matrix.zero_mul]
  exact .zero

theorem neg (h : P.Rel Q f F) : P.Rel Q (fun j => -f j) (-F) := by
  intro d _ x X hx
  simp only [Matrix.neg_mul]
  exact (h hx).neg

theorem add (h : P.Rel Q f F) (h' : P.Rel Q g G) :
    P.Rel Q (fun j => f j + g j) (F + G) := by
  intro d _ x X hx
  simp only [Matrix.add_mul]
  exact (h hx).add (h' hx)

theorem sub (h : P.Rel Q f F) (h' : P.Rel Q g G) :
    P.Rel Q (fun j => f j - g j) (F - G) := by
  intro d _ x X hx
  simp only [Matrix.sub_mul]
  exact (h hx).sub (h' hx)

theorem smul (h : P.Rel Q f F) (r : ℝ) :
    P.Rel Q (fun j => r • f j) (r • F) := by
  intro d _ x X hx
  simp only [Matrix.smul_mul]
  exact (h hx).smul r

theorem sum {I : Type*} (t : Finset I)
    {f : I → ∀ j, Matrix (Q.slot j) (P.slot j) O.R} {F : I → Matrix s s O.R}
    (h : ∀ i, P.Rel Q (f i) (F i)) :
    P.Rel Q (fun j => ∑ i ∈ t, f i j) (∑ i ∈ t, F i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert i _ hi ih => simp only [Finset.sum_insert hi]; exact add (h i) ih

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Port.Rel
