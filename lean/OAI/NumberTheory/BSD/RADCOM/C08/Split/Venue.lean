module
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.Slot
public import OAI.NumberTheory.BSD.RADCOM.Cat.Weave.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length

/-!
# Venues

Calculus for simultaneous placement of slots in one ambient object.
Indexed by a type of positions; for each finite subset a tensor-factor slot,
coherently. A patch of X presents it as one such factor (specifying an
isomorphism and support).

Products of disjoint patches: write `x ⋈ y` if `x ♢ y`. The slot of `x`
is `x.incl`, and agrees with placement first in the product, then in ambient.
Inclusions through common placements of factors like `mid`, `amp` compose
back to simpler inclusions in the expected way.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Split

open Sheet Arr Ob
open scoped Classical

/-- Ambient venue for tensor calculations. -/
structure Venue (C : Sheet) [C.Tensor] [C.Rectangle] [C.Length] (ι : Type) where
  obj : C.Ob
  pos : 0 < obj.rk
  w : C.Weave ι
  good : w.Good
  atSet (s) : Slot (w.obj s) obj
  join {s t} (d : Disjoint s t) :
    (atSet (s ∪ t)).comp ((Slot.ofIso _ (good.mul_on s t) (good.mul_iso d)).comp
      (Slot.right _ _)) = atSet s

namespace Venue
variable {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length] {ι : Type}

structure Patch (V : Venue C ι) (X : C.Ob) where
  set : Finset ι
  a : C.Arr
  on : a :ₒ X ⟶ V.w.obj set
  iso : a.Iso

attribute [wt] Patch.iso

namespace Patch
variable {V : Venue C ι} {X Y Z W : C.Ob}

@[wt] theorem src_a (x : V.Patch X) : x.a.src = X := x.on.src
@[wt] theorem tgt_a (x : V.Patch X) : x.a.tgt = V.w.obj x.set := x.on.tgt

/-- Slot into the ambient object. -/
def incl (x : V.Patch X) : Slot X V.obj :=
  (V.atSet x.set).comp (Slot.ofIso x.a x.on x.iso)

def Apart (x : V.Patch X) (y : V.Patch Y) : Prop :=
  Disjoint x.set y.set

scoped[OAI.NumberTheory.BSD.RADCOM.Split] infix:50 " ♢ " => OAI.NumberTheory.BSD.RADCOM.Split.Venue.Patch.Apart

@[wt 1, symm] theorem Apart.symm {x : V.Patch X} {y : V.Patch Y} (d : x ♢ y) : y ♢ x :=
  Disjoint.symm d

theorem Apart.disjoint {x : V.Patch X} {y : V.Patch Y} (d : x ♢ y) : Disjoint x.set y.set := d

def join (x : V.Patch X) (y : V.Patch Y) (d : x ♢ y) : V.Patch (X * Y) where
  set := x.set ∪ y.set
  a := V.w.mul x.set y.set ⊚ x.a * y.a
  on := (V.good.mul_on _ _).comp (x.on.mul y.on)
  iso := (V.good.mul_iso d).comp (by wt) ((x.on.mul y.on).tgt.trans
    (V.good.mul_on _ _).src.symm)

scoped[OAI.NumberTheory.BSD.RADCOM.Split] notation:70 x:70 " ⋈ " y:71 => OAI.NumberTheory.BSD.RADCOM.Split.Venue.Patch.join x y (by wt)

@[wt] theorem apart_join_left {x : V.Patch X} {y : V.Patch Y} {z : V.Patch Z} (d : x ♢ y) :
    x ⋈ y ♢ z ↔ x ♢ z ∧ y ♢ z :=
  Finset.disjoint_union_left

@[wt] theorem apart_join_right {x : V.Patch X} {y : V.Patch Y} {z : V.Patch Z} (d : x ♢ y) :
    z ♢ x ⋈ y ↔ z ♢ x ∧ z ♢ y :=
  Finset.disjoint_union_right

/-- Adding a right patch. -/
theorem right {x : V.Patch X} {y : V.Patch Y} (d : x ♢ y) :
    (x ⋈ y).incl.comp (Slot.right X Y) = x.incl := by
  unfold incl
  let a := Slot.ofIso (x.a * y.a) (x.on.mul y.on) (by wt)
  let b := Slot.ofIso _ (V.good.mul_on x.set y.set) (V.good.mul_iso d)
  trans ((V.atSet (x.set ∪ y.set)).comp (b.comp a)).comp (Slot.right X Y)
  · unfold b a
    rw [Slot.comp_ofIso]
    rfl
  rw [Slot.comp_assoc, Slot.comp_assoc, Slot.right_iso x.on y.on x.iso y.iso,
    ← Slot.comp_assoc b, ← Slot.comp_assoc, V.join d]

/-- Compatible patches along an isomorphism. -/
structure Oriented (x : V.Patch X) (y : V.Patch Y) (f : C.Arr) : Prop where
  set : x.set = y.set
  on : f :ₒ X ⟶ Y
  iso : f.Iso
  comp : y.a ⊚ f = x.a

namespace Oriented
variable {x : V.Patch X} {y : V.Patch Y} {z : V.Patch Z} {w : V.Patch W} {f g : C.Arr}

theorem refl (x : V.Patch X) : x.Oriented x X.id :=
  ⟨rfl, by wt, by wt, comp_id (by wt)⟩

theorem trans (h : x.Oriented y f) (k : y.Oriented z g) : x.Oriented z (g ⊚ f) where
  set := h.set.trans k.set
  on := k.on.comp h.on
  iso := k.iso.comp h.iso (h.on.tgt.trans k.on.src.symm)
  comp := by rw [← comp_assoc, k.comp, h.comp]

theorem prod (h : x.Oriented z f) (k : y.Oriented w g)
    (d : x ♢ y) (e : z ♢ w) : (x ⋈ y).Oriented (z ⋈ w) (f * g) where
  set := show x.set ∪ y.set = z.set ∪ w.set by rw [h.set, k.set]
  on := h.on.mul k.on
  iso := h.iso.mul k.iso
  comp := by
    have := h.on
    have := k.on
    change (V.w.mul z.set w.set ⊚ z.a * w.a) ⊚ f * g = V.w.mul x.set y.set ⊚ x.a * y.a
    rwₒ [comp_assoc, ← comp_mul_comp, h.comp, k.comp, h.set, k.set]

theorem swap (d : x ♢ y) : (x ⋈ y).Oriented (y ⋈ x) (X.swap Y) where
  set := Finset.union_comm x.set y.set
  on := by wt
  iso := by wt
  comp := by
    change (V.w.mul y.set x.set ⊚ y.a * x.a) ⊚ _ = V.w.mul x.set y.set ⊚ x.a * y.a
    rw [comp_assoc, ← swap_nat_on x.on y.on, ← comp_assoc, V.good.comm d]

private theorem assoc_a (d : x ♢ y) (e : x ♢ z) (f : y ♢ z) :
    (x ⋈ y ⋈ z).a = (x ⋈ (y ⋈ z)).a := by
  have := V.good.mul_on x.set y.set
  have := V.good.mul_on y.set z.set
  change V.w.mul (x.set ∪ y.set) z.set ⊚ (V.w.mul x.set y.set ⊚ x.a * y.a) * z.a =
    V.w.mul x.set (y.set ∪ z.set) ⊚ x.a * (V.w.mul y.set z.set ⊚ y.a * z.a)
  rwₒ [← id_comp z.on.tgt, comp_mul_comp, ← comp_assoc, V.good.assoc d e f,
    comp_assoc, id_comp, mul_assoc, ← comp_mul_comp, id_comp]

theorem assoc (d : x ♢ y) (e : x ♢ z) (f : y ♢ z) :
    (x ⋈ y ⋈ z).Oriented (x ⋈ (y ⋈ z)) (X * Y * Z).id where
  set := Finset.union_assoc x.set y.set z.set
  on := by wt
  iso := by wt
  comp := by rwₒ [comp_id, assoc_a d e f]

theorem assoc' (d : x ♢ y) (e : x ♢ z) (f : y ♢ z) :
    (x ⋈ (y ⋈ z)).Oriented (x ⋈ y ⋈ z) (X * (Y * Z)).id where
  set := (Finset.union_assoc x.set y.set z.set).symm
  on := by wt
  iso := by wt
  comp := by rwₒ [comp_id, assoc_a d e f]

theorem incl (h : x.Oriented y f) :
    y.incl.comp (Slot.ofIso f h.on h.iso) = x.incl := by
  rw [Patch.incl, Patch.incl, Slot.comp_assoc, Slot.comp_ofIso]
  rcases x with ⟨xs, a, ha, ai⟩
  rcases y with ⟨ys, b, hb, bi⟩
  have : xs = ys := h.set
  subst ys
  have : b ⊚ f = a := h.comp
  subst a
  rfl

end Oriented

variable {x : V.Patch X} {y : V.Patch Y} {z : V.Patch Z}

theorem swap (d : x ♢ y) : (y ⋈ x).incl.comp (Slot.swap X Y) = (x ⋈ y).incl :=
  (Oriented.swap d).incl

theorem assoc (d : x ♢ y) (e : x ♢ z) (f : y ♢ z) :
    (x ⋈ (y ⋈ z)).incl.comp (Slot.ofEq (mul_assoc ..)) = (x ⋈ y ⋈ z).incl :=
  (Oriented.assoc d e f).incl

theorem assoc' (d : x ♢ y) (e : x ♢ z) (f : y ♢ z) :
    (x ⋈ y ⋈ z).incl.comp (Slot.ofEq (mul_assoc ..).symm) = (x ⋈ (y ⋈ z)).incl :=
  (Oriented.assoc' d e f).incl

theorem left (d : x ♢ y) :
    (x ⋈ y).incl.comp (Slot.left X Y) = y.incl := by
  rwₒ [Slot.left, ← Slot.comp_assoc, swap, right]

theorem back_swap (d : x ♢ y) (e : x ♢ z) (f : y ♢ z) :
    (x ⋈ y ⋈ z).incl.comp (Slot.ofIso (X.id * Z.swap Y) (by wt) (by wt)) =
      (x ⋈ z ⋈ y).incl := by
  have h := (Oriented.assoc e d f.symm).trans
    (((Oriented.refl x).prod (Oriented.swap f.symm) (by wt) (by wt)).trans
      (Oriented.assoc' d e f))
  rwₒ [id_comp, comp_id] at h
  exact h.incl

theorem mid (d : x ♢ y) (e : x ♢ z) (f : y ♢ z) :
    (x ⋈ y ⋈ z).incl.comp (Slot.mid X Y Z) = (x ⋈ z).incl := by
  rwₒ [Slot.mid, ← Slot.comp_assoc, back_swap, right]

theorem amp {x' : V.Patch X} {y' : V.Patch Y}
    (d : x ♢ y) (d' : x' ♢ y') (e : x ⋈ y ♢ x' ⋈ y') :
    (x ⋈ y ⋈ (x' ⋈ y')).incl.comp (Slot.amp X Y) = (x ⋈ x').incl := by
  rwₒ [Slot.amp, ← Slot.comp_assoc, assoc, ← Slot.comp_assoc, right, mid]

end Patch
end Venue
end OAI.NumberTheory.BSD.RADCOM.Split
