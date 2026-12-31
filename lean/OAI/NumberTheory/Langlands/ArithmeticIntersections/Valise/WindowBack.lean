module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BackCut
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReturnFilter.ReturnPlace
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpecVisible
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowMonic

/-!
# Return through a window
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Valise

open Arith Set Filter Topology Cardinal
open scoped Ac

variable {R S : Arith} {m : Map R S} {κ} (b : ReturnFilter m κ)
variable (v : R.Place) (w : S.Place) (x y : ℝ)

def β (r : Return m) (A : R.Bundle) :
    Mor (r.c (w.reduce x y (m.c A.obj))) (v.reduce x y A.obj) :=
  r.reduceHom w v x y _ ≫ₐ (v.reduce x y).map (r.backC _)

variable {v w}
variable (h : m.place v = w) (big : 𝔠 < κ)
include h big

theorem through (A : R.Bundle) : ∀ᶠ r in b.l,
    r.c.map (m.reduceIso h x y A.obj).hom ≫ₐ β v w x y r A =
      r.backC (v.reduce x y A.obj) :=
  b.back_reduce h big x y _

variable {x y} (A B : R.Bundle)
variable {f : Mor (v.reduce x y A.obj) (v.reduce x y B.obj)}
variable {g : Mor (w.reduce x y (m.c A.obj)) (w.reduce x y (m.c B.obj))}
variable (c : m.c.Carries (m.reduceIso h x y A.obj) (m.reduceIso h x y B.obj) f g)

include c in
theorem edge :
    ∀ᶠ r in b.l, r.c.map g ≫ₐ β v w x y r B = β v w x y r A ≫ₐ f := by
  filter_upwards [through b x y h big A, through b x y h big B, b.naturalC f] with r a e d
  apply (r.c.map_isIso (m.reduceIso h x y A.obj).hom_isIso).epic.cancel.mp
  unfold AF.Carries at c
  rw [← Mor.seq_assoc, ← AF.map_seq, ← c, AF.map_seq, Mor.seq_assoc, e, d, ← a, Mor.seq_assoc]

variable [S.IsDense]
variable (s : Specialization v) (t : Specialization w) [s.Good] [t.Good]

theorem twist (Y : (m.bundle A).Cut) : ∀ᶠ r in b.l,
    s.sp x y A (r.backCut A Y) =
      (β v w x y r A).push (r.c.sub (t.sp x y (m.bundle A) Y)) := by
  filter_upwards [b.place_eq h big, b.bundle_square A, b.isoC A.obj] with r p e i
  rw [Return.backCut, ← e]
  rw [← s.push_sp_monic x y _ A (((v.reduce x y).map_isIso i).monic),
    r.carriesSpec_of_dense p t s x y _ Y, β, Mor.seq_push]
  rfl

include c in
theorem windowBack (Y : (m.bundle A).Cut) (Z : (m.bundle B).Cut)
    (eq : g.push (t.sp x y (m.bundle A) Y) = t.sp x y (m.bundle B) Z) :
    ∀ᶠ r in b.l,
      f.push (s.sp x y A (r.backCut A Y)) = s.sp x y B (r.backCut B Z) := by
  filter_upwards [edge b h big A B c,
    twist (x := x) (y := y) b h big A s t Y, twist (x := x) (y := y) b h big B s t Z]
    with r d a e
  rw [a, e, ← eq, r.exactC.sub_push, ← Mor.seq_push, ← d, Mor.seq_push]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Valise
