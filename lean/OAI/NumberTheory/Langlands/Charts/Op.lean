module

public import OAI.NumberTheory.Langlands.Charts.Witness
public import OAI.NumberTheory.Langlands.RowsOp

/-!
# Transposed seam

Pass to opposite rows and reverse the convention for shifts.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Charts
open scoped Ac

variable {C : Ac} [Tensor C] [Rows C]

noncomputable section

def op (H : Charts C) : Charts C.op where
  carrier A := H A.unop
  origin A := H.origin A.unop
  shift x t := H.shift x (-t)
  act e x := H.act e.unopFlip x
  sum h x y := H.sum h.unop x y
  mul x y := H.mul x y

variable {H : Charts C}

def Rel.op (R : H.Rel) : H.op.Rel where
  holds {A _} x f y := R.holds (B := A.unop) y f.unop x

def Price.op (P : H.Price) : H.op.Price where
  p {A _} x f y J := P.p (B := A.unop) y f.unop x J

omit [Tensor C] [Rows C] in
private theorem unop_map {X Y Z W : C.op} (f : Mor X Y) (g : Mor Z W) :
    (bip.map f g).unop = bip.map f.unop g.unop := by
  unfold bip.map bip.lift
  rw [Mor.seq_assoc bip.fst f.unop, Mor.seq_assoc bip.snd g.unop]
  rfl

namespace Rel
variable {R : H.Rel}

theorem Stable.op (r : R.Stable) : R.op.Stable where
  sum_left h k z w := by
    unfold Rel.op
    dsimp only
    rw [unop_map]
    exact r.sum_left k.unop h.unop z w
  sum_right h k z w := by
    unfold Rel.op
    dsimp only
    rw [unop_map]
    exact r.sum_right k.unop h.unop z w
  mul_left h z w := r.mul_left h.symm.unop z w
  mul_right h z w := r.mul_right h.symm.unop z w
  shift h t w := r.shift h.symm.unop (-t) w

theorem Structural.op (r : R.Structural) : R.op.Structural where
  origin h f := r.origin h.symm.unop f.unop
  act e x := And.symm (r.act e.unopFlip x)
  inl h x y := r.fst h.unop x y
  inr h x y := r.snd h.unop x y
  fst h x y := r.inl h.unop x y
  snd h x y := r.inr h.unop x y
  diag x := r.codiag x
  codiag x := r.diag x
  mul_one x := And.symm (r.mul_one x)
  one_mul x := And.symm (r.one_mul x)
  mul_comm x y := And.symm (r.mul_comm x y)
  mul_assoc x y z := And.symm (r.mul_assoc x y z)
  mul_origin A B := And.symm (r.mul_origin A.unop B.unop)
  mul_shift x y s t := by
    have h := r.mul_shift x y (-s) (-t)
    rw [← neg_add] at h
    exact And.symm h
  shift_zero x := by
    have h := r.shift_zero x
    rw [← neg_zero] at h
    exact And.symm h
  shift_shift x s t := by
    have h := r.shift_shift x (-s) (-t)
    rw [← neg_add] at h
    exact And.symm h
  shift_mono x := fun h => r.shift_mono x (neg_le_neg h)

theorem Structural.mono (r : R.Structural) {S : H.Rel}
    (h : ∀ {A B} {x : H A} {y : H B} {f}, R x f y → S x f y) :
    S.Structural where
  origin a f := h (r.origin a f)
  inl a x y := h (r.inl a x y)
  inr a x y := h (r.inr a x y)
  fst a x y := h (r.fst a x y)
  snd a x y := h (r.snd a x y)
  diag x := h (r.diag x)
  codiag x := h (r.codiag x)
  shift_mono x _ _ w := h (r.shift_mono x w)
  act e x := And.imp h h (r.act e x)
  mul_one x := And.imp h h (r.mul_one x)
  one_mul x := And.imp h h (r.one_mul x)
  mul_comm x y := And.imp h h (r.mul_comm x y)
  mul_assoc x y z := And.imp h h (r.mul_assoc x y z)
  mul_origin A B := And.imp h h (r.mul_origin A B)
  mul_shift x y s t := And.imp h h (r.mul_shift x y s t)
  shift_zero x := And.imp h h (r.shift_zero x)
  shift_shift x s t := And.imp h h (r.shift_shift x s t)

end Rel

namespace Price
variable {P : H.Price}

theorem LeftOK.op {R : H.Rel} (r : P.LeftOK R) : P.op.RightOK R.op where
  toStable := r.toStable.op
  mono h k _ _ _ w g z _ hJ := r.mono h.symm.unop k.symm.unop w g.unop z hJ

theorem RightOK.op {R : H.Rel} (r : P.RightOK R) : P.op.LeftOK R.op where
  toStable := r.toStable.op
  mono h k _ _ _ w g z _ hJ := r.mono h.symm.unop k.symm.unop w g.unop z hJ

theorem Good.op (p : P.Good) : P.op.Good where
  lower := p.upper.op.mono fun w => ⟨_, P.okRight.op, w⟩
  upper := p.lower.op.mono fun w => ⟨_, P.okLeft.op, w⟩
  nonneg h x f y := p.nonneg h.symm.unop y f.unop x
  zero h x y := p.zero h.symm.unop y x
  shift_left h x f y t _ hJ := by
    have H₀ := p.shift_right h.symm.unop y f.unop x (-t) hJ
    rw [neg_neg] at H₀
    exact H₀
  shift_right h x f y t := p.shift_left h.symm.unop y f.unop x (-t)
  partner x := p.partner x
  sum h k l x x' f g y y' _ hJ := by
    unfold Price.op
    dsimp only
    rw [unop_map]
    exact p.sum k.unop h.unop l.symm.unop y y' f.unop g.unop x x' hJ
  mul h k x x' f g y y' := p.mul h.symm.unop k.symm.unop y y' f.unop g.unop x x'
  sew h k x f g y _ _ hJ hK := by
    rw [add_comm, mul_comm]
    exact p.sew k.symm.unop h.symm.unop y g.unop f.unop x hK hJ
  convex h x f y := p.convex h.symm.unop y f.unop x
  face h k l x x' u y y' tri _ hJ := by
    dsimp only [Price.op, Mor.unop_seq]
    rw [Mor.seq_assoc, Mor.seq_assoc]
    refine p.face k.unop h.unop l.symm.unop y y' u.unop x x' ?_ hJ
    rcases tri with a | a
    · right; erw [← Mor.seq_assoc]; exact congrArg Mor.unop a
    · left; erw [← Mor.seq_assoc]; exact congrArg Mor.unop a

end Price
end
end OAI.NumberTheory.Langlands.Charts
