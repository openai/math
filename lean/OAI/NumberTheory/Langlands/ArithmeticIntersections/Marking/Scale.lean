module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking.Hull
public import OAI.NumberTheory.Langlands.Base.Transport
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Scales.ScaleLMS
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full

/-!
# Compatibility of markings under degree rescaling
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking

open BLine

section

variable [LMS.RevalueAPI.{0}]
local notation "K(" p ")" => Tilt p (Cp p)

def ResizesAt (B : Base) (c : {x : ℝ // 0 < x}) (a : Marking B) (b : Marking (B.scale c))
    (p : Nat.Primes) : Prop :=
  ∀ ⦃e : (B.prime p).Eval⦄ ⦃e' : ((B.scale c).prime p).Eval⦄
    (len : ∀ X, e'.len X = c * e.len X)
    ⦃S : Study K(p)⦄ ⦃U⦄, S.Domain U →
    ∀ ⦃D y⦄, y ∈ b p e' S U D →
    ∃ A, ∃ x ∈ hull a p e S U A, ∃ i : Row.Iso ((B.R.scaleRow c).row A) D,
      ∀ z, pt z ∈ U →
        e'.system.act i (((B.prime p).scales_scale c).resizeEval e e' len (x z)) = y z

def Resizes (B : Base) (c : {x : ℝ // 0 < x}) (a : Marking B) (b : Marking (B.scale c)) : Prop :=
  ∀ p, ResizesAt B c a b p

end

class ScaleAPI : Prop where
  resize [LMS.RevalueAPI.{0}] {B : Base} {c} [Arith.Full B.R]
    [Arith.Full (B.scale c).R] {a b p} :
    ResizesAt B c a b p → a.JointAt p → b.JointAt p

variable [LMS.RevalueAPI.{0}] {B : Base} {c : {x : ℝ // 0 < x}}
  {a a' : Marking B} {b b' : Marking (B.scale c)} {p : Nat.Primes}

theorem ResizesAt.mono (h : ResizesAt B c a b p) (ha : a ≤ a') (hb : b' ≤ b) :
    ResizesAt B c a' b' p := by
  intro e e' len S U hu D y hy
  obtain ⟨A,x,hx,k⟩ := h len hu (hb p _ _ _ _ hy)
  exact ⟨A,x,hull_mono ha _ _ _ _ _ hx,k⟩

theorem ResizesAt.sup (h : ResizesAt B c a b p) (k : ResizesAt B c a' b' p) :
    ResizesAt B c (a ⊔ a') (b ⊔ b') p := by
  intro e e' len S U hu D y hy
  cases hy with
  | inl hy => exact (h.mono (a' := a ⊔ a') le_sup_left le_rfl) len hu hy
  | inr hy => exact (k.mono (a' := a ⊔ a') le_sup_right le_rfl) len hu hy

theorem Resizes.mono (h : Resizes B c a b) (ha : a ≤ a') (hb : b' ≤ b) :
    Resizes B c a' b' :=
  fun p => (h p).mono ha hb

theorem Resizes.sup (h : Resizes B c a b) (k : Resizes B c a' b') :
    Resizes B c (a ⊔ a') (b ⊔ b') :=
  fun p => (h p).sup (k p)

variable [ScaleAPI] [Arith.Full B.R] [Arith.Full (B.scale c).R]

theorem ResizesAt.jointAt (h : ResizesAt B c a b p) : a.JointAt p → b.JointAt p :=
  ScaleAPI.resize h

theorem Resizes.joint (h : Resizes B c a b) (ha : a.Joint) : b.Joint :=
  fun p => (h p).jointAt (ha p)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking
