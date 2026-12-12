module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.ScalarEstimates
public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Growth

/-!
# Cost typeclasses (Nonstandard)
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

section
variable {V : Type} [Field V] [LinearOrder V]
variable {p p' q q' r : V → Prop}

lemma BoundLE.refl (p : V → Prop) : BoundLE p p := fun _ _ a => a
lemma BoundLE.trans (a : BoundLE p q) (b : BoundLE q r) : BoundLE p r :=
  fun _ h t => b h (a h t)

-- Explicit instance builders
lemma BoundLE.mul_left [MulTo p q r] (a : BoundLE p' p) : MulTo p' q r where
  mul h k t u := MulTo.mul (p := p) (q := q) h k (a h t) u

lemma BoundLE.mul_right [MulTo p q r] (a : BoundLE q' q) : MulTo p q' r where
  mul h k t u := MulTo.mul (p := p) (q := q) h k t (a k u)

end

open Nonstandard
variable [M : World] [Arith M] {u : ★ℝ} {a b : ℝ}

/-- Register an infinite scale for typeclass inference. -/
class Giant (u : ★ℝ) : Prop where
  huge : Huge u

instance : Alcove (Limited (M := M)) where
  zero := .zero
  one := .one
  mono h e x := x.of_le h e
  add _ _ := Limited.add
  mul _ _ := Limited.mul

instance : AddCut (Tiny (M := M)) where
  zero := .zero
  mono h e x := x.of_le h e
  add _ _ := Tiny.add

instance : MulTo (Tiny (M := M)) Tiny Tiny := ⟨fun _ _ => Tiny.mul⟩
instance : MulTo (Tiny (M := M)) Limited Tiny := ⟨fun _ _ => Tiny.mul_limited⟩
instance : MulTo (Limited (M := M)) Tiny Tiny := ⟨fun _ _ => Limited.mul_tiny⟩

lemma BoundLE.tiny : BoundLE (Tiny (M := M)) Limited := fun _ _ => Tiny.limited

lemma BoundLE.cost (h : a ≤ b) : BoundLE (Cost u a) (Cost u b) := fun _ _ t => t.mono h
lemma BoundLE.nonneg (h : 0 ≤ a) : BoundLE (Subpower u) (Cost u a) := BoundLE.cost h
lemma BoundLE.nonpos (h : a ≤ 0) : BoundLE (Cost u a) (Subpower u) := BoundLE.cost h
lemma BoundLE.poly : BoundLE (Subpower u) (Poly u) := fun _ _ => Subpower.poly
lemma BoundLE.costPoly : BoundLE (Cost u a) (Poly u) := fun _ _ => Cost.poly

variable [Giant u]

lemma BoundLE.subpower : BoundLE Limited (Subpower u) := fun _ _ x => x.subpower Giant.huge

instance : AddCut (Cost u a) where
  zero := .zero Giant.huge
  mono _ h x := x.of_le h
  add _ _ x y := x.add y Giant.huge

lemma oneCut (h : 0 ≤ a) : OneCut (Cost u a) :=
  ⟨(Cost.one Giant.huge).mono h⟩

instance (d : ℕ) : OneCut (Cost u d) := oneCut (by positivity)

instance : MulTo (Cost u a) (Cost u b) (Cost u (a+b)) where
  mul h _ x y := x.mul y h Giant.huge

instance : Alcove (Subpower u) where
  zero := .zero Giant.huge
  one := .one Giant.huge
  mono _ h x := x.of_le h
  add _ _ x y := x.add y Giant.huge
  mul h _ x y := x.mul y h Giant.huge

instance : Alcove (Poly u) where
  zero := .zero Giant.huge
  one := .one Giant.huge
  mono _ h x := x.of_le h
  add _ _ x y := x.add y Giant.huge
  mul h _ x y := x.mul y h Giant.huge

instance : MulTo (Cost u a) (Subpower u) (Cost u a) where
  mul h _ x y := by simpa using x.mul y.cost h Giant.huge

instance : MulTo (Subpower u) (Cost u a) (Cost u a) where
  mul h _ x y := by simpa using x.cost.mul y h Giant.huge

instance : MulTo (Poly u) (Cost u a) (Poly u) := BoundLE.costPoly (u := u) |>.mul_right
instance : MulTo (Cost u a) (Poly u) (Poly u) := BoundLE.costPoly (u := u) |>.mul_left

instance : MulTo (Poly u) (Subpower u) (Poly u) := BoundLE.poly (u := u) |>.mul_right
instance : MulTo (Subpower u) (Poly u) (Poly u) := BoundLE.poly (u := u) |>.mul_left

instance : MulTo (Cost u a) (Limited) (Cost u a) := BoundLE.subpower (u := u) |>.mul_right
instance : MulTo (Limited) (Cost u a) (Cost u a) := BoundLE.subpower (u := u) |>.mul_left

instance : MulTo (Subpower u) (Limited) (Subpower u) := BoundLE.subpower (u := u) |>.mul_right
instance : MulTo (Limited) (Subpower u) (Subpower u) := BoundLE.subpower (u := u) |>.mul_left

instance : MulTo (Poly u) (Limited) (Poly u) := BoundLE.subpower (u := u) |>.mul_right
instance : MulTo (Limited) (Poly u) (Poly u) := BoundLE.subpower (u := u) |>.mul_left

end OAI.AlgebraicGeometry.ZilberPink.Availability
