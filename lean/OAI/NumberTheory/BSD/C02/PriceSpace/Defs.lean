module

public import OAI.NumberTheory.BSD.C02.PriceSpace.RowModel
public import OAI.NumberTheory.BSD.C02.Weight
public import OAI.NumberTheory.BSD.C02.Rack
public import OAI.NumberTheory.HeckeWeil.AR.GeometryDefs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02

open HeckeWeil.AR

universe u
variable {I : Type u} {K S : Type} [Field K]

/-- Algebraic operations on registers. -/
structure WOps (a : Atmos I K) (C : Catalog S) [CharZero K] [a.Air] where
  Pt : Rack C → Row I → Type (max 1 u)
  [lat : ∀ R A, Lattice (Pt R A)]
  [zero : ∀ R A, Zero (Pt R A)]
  [sh : ∀ R A, Shift (Pt R A)]
  act {R A B} : Change a A B → Pt R A → Pt R B
  sum {R A B} : Row.Match a.U A B → Pt R A → Pt R B → Pt R (A+B)
  pr {R A B} : Row.Match a.U A B → Pt R (A+B) → Pt R A
  res {R A B} : Row.Match a.U A B → Pt R (A+B) → Pt R B
  via {R T A} : Rack.Iso R T → Pt R A → Pt T A
  ten {R T A B} : Pt R A → Pt T B → Pt (R*T) (A*B)

attribute [instance] WOps.lat WOps.zero WOps.sh

variable {a : Atmos I K} {C : Catalog S} [CharZero K] [a.Air]

instance : CoeFun (WOps a C) (fun _ => Rack C → Row I → Type (max 1 u)) := ⟨WOps.Pt⟩

namespace WOps

section
variable (W : WOps a C) {R T : Rack C} {A B : Row I}

abbrev o (R : Rack C) (A : Row I) : W R A := 0

abbrev perm (e : Row.Iso A B) : W R A → W R B := W.act (.perm a e)

/-- Swap of product registers. -/
def swap (x : W (R*T) (A*B)) : W (T*R) (B*A) :=
  W.via (.swap R T) (W.perm (Row.prodComm A B) x)

def pr₂ (h : Row.Match a.U A B) (x : W R (A+B)) : W R B :=
  W.pr h.symm (W.perm (Row.sumComm A B) x)

def res₁ (h : Row.Match a.U A B) (x : W R (A+B)) : W R A :=
  W.res h.symm (W.perm (Row.sumComm A B) x)

end

variable (W : WOps a C)

/-- Transfer principle. At fixed layout, points can be represented by additive
subgroups (many representatives allowed) in a model of the internal matrices.
Sums, intersections, row actions and grading compute literally on subgroups,
producing representatives of the corresponding point; inequalities of
representatives imply inequalities of points.

To prove an inequality between two expressions built from these operations,
choose representatives of all input variables, evaluate the expressions on
subgroups, prove the desired inclusion there, then use `sep`.
-/
structure Realizer (R : Rack C) where
  F : RowModel a
  Rel {A} : W R A → F.Sub A → Prop
  total {A} (x : W R A) : ∃ X, Rel x X
  sep {A} {x y : W R A} {X Y} : Rel x X → Rel y Y → X ≤ Y → x ≤ y
  orig (A) : F.Sub A
  orig_im {A B} (m : Mat a B A) : m.Integral → F.im m (orig A) ≤ orig B
  stable {A} {x : W R A} {X} : Rel x X → F.Stable X
  rel_zero (A) : Rel (0 : W R A) (orig A)
  rel_inf {A} {x y : W R A} {X Y} : Rel x X → Rel y Y → Rel (x ⊓ y) (X ⊓ Y)
  rel_sup {A} {x y : W R A} {X Y} : Rel x X → Rel y Y → Rel (x ⊔ y) (X ⊔ Y)
  rel_act {A B} (g : Change a A B) {x : W R A} {X} : Rel x X → Rel (W.act g x) (F.act g X)
  rel_sum {A B} (h : Row.Match a.U A B) {x : W R A} {y : W R B} {X Y} :
    Rel x X → Rel y Y → Rel (W.sum h x y) (F.sum X Y)
  rel_pr {A B} (h : Row.Match a.U A B) {x : W R (A+B)} {X} :
    Rel x X → Rel (W.pr h x) (F.pr X)
  rel_res {A B} (h : Row.Match a.U A B) {x : W R (A+B)} {X} :
    Rel x X → Rel (W.res h x) (F.res X)

end WOps

class WAlgebra (W : WOps a C) : Prop where
  valid (R) : Nonempty (W.Realizer R)
  rate_one (R A) : rate (W R A) = 1
  act_token {R A} (x : W R A) (s) : W.act (.token a A s) x = shift x s
  via_refl {R A} (x : W R A) : W.via (.refl R) x = x
  via_trans {R T U A} (p : Rack.Iso R T) (q : Rack.Iso T U) (x : W R A) :
    W.via (p.trans q) x = W.via q (W.via p x)
  via_zero {R T} (p : Rack.Iso R T) (A) : W.via p (0 : W R A) = 0
  via_inf {R T A} (p : Rack.Iso R T) (x y : W R A) :
    W.via p (x ⊓ y) = W.via p x ⊓ W.via p y
  via_sup {R T A} (p : Rack.Iso R T) (x y : W R A) :
    W.via p (x ⊔ y) = W.via p x ⊔ W.via p y
  via_act {R T A B} (p : Rack.Iso R T) (g : Change a A B) (x : W R A) :
    W.via p (W.act g x) = W.act g (W.via p x)
  via_sum {R T A B} (p : Rack.Iso R T) (h : Row.Match a.U A B) (x : W R A) (y : W R B) :
    W.via p (W.sum h x y) = W.sum h (W.via p x) (W.via p y)
  via_pr {R T A B} (p : Rack.Iso R T) (h : Row.Match a.U A B) (x : W R (A+B)) :
    W.via p (W.pr h x) = W.pr h (W.via p x)
  via_res {R T A B} (p : Rack.Iso R T) (h : Row.Match a.U A B) (x : W R (A+B)) :
    W.via p (W.res h x) = W.res h (W.via p x)
  via_ten {R R' T T' A B} (p : Rack.Iso R R') (q : Rack.Iso T T') (x : W R A) (y : W T B) :
    W.via (p.prod q) (W.ten x y) = W.ten (W.via p x) (W.via q y)
  act_ten {R T A A' B B'} (g : Change a A A') (g' : Change a B B') (x : W R A) (y : W T B) :
    W.act (g.prod g') (W.ten x y) = W.ten (W.act g x) (W.act g' y)
  ten_zero (R T A B) : W.ten (0 : W R A) (0 : W T B) = 0
  ten_unit {R A} (x : W R A) :
    W.via (.rightUnit R) (W.perm (Row.prodUnit A) (W.ten x (W.o 1 1))) = x
  unit_ten {R A} (x : W R A) :
    W.via (.leftUnit R) (W.perm (Row.unitProd A) (W.ten (W.o 1 1) x)) = x
  ten_assoc {R T U A B D} (x : W R A) (y : W T B) (z : W U D) :
    W.via (.assoc R T U) (W.perm (Row.prodAssoc A B D) (W.ten (W.ten x y) z)) =
      W.ten x (W.ten y z)
  ten_inf {R T A B} (x : W R A) (y z : W T B) :
    W.ten x (y ⊓ z) = W.ten x y ⊓ W.ten x z
  ten_sup {R T A B} (x : W R A) (y z : W T B) :
    W.ten x (y ⊔ z) = W.ten x y ⊔ W.ten x z
  ten_sum {R T A B D} (h : Row.Match a.U B D) (x : W R A) (y : W T B) (z : W T D) :
    W.perm (Row.prodSum A B D) (W.ten x (W.sum h y z)) =
      W.sum (h.mul_left A) (W.ten x y) (W.ten x z)
  ten_pr {R T A B D} (h : Row.Match a.U B D) (x : W R A) (y : W T (B+D)) :
    W.ten x (W.pr h y) = W.pr (h.mul_left A) (W.perm (Row.prodSum A B D) (W.ten x y))
  ten_res {R T A B D} (h : Row.Match a.U B D) (x : W R A) (y : W T (B+D)) :
    W.ten x (W.res h y) = W.res (h.mul_left A) (W.perm (Row.prodSum A B D) (W.ten x y))

/-- Kit for a BT extending the algebraic data; cf. `HeckeWeil.G.LatKit`. -/
structure WBTKit (X : Type*) (l : Lattice X) (z : Zero X) (s : Shift X) where
  b : BT X
  lattice : b.toLattice = l
  zero : b.toZero = z
  sh : b.toShift = s

abbrev WBTKit.bt {X : Type*} {l : Lattice X} {z : Zero X} {s : Shift X}
    (k : WBTKit X l z s) : BT X where
  toLattice := l
  toZero := z
  toShift := s
  toMetricSpace := k.b.toMetricSpace
  toLen := k.b.toLen
  comparison := k.b.comparison
  complete := k.b.complete
  len_mono := by obtain ⟨b, rfl, rfl, rfl⟩ := k; exact b.len_mono
  len_val := by obtain ⟨b, rfl, rfl, rfl⟩ := k; exact b.len_val
  rate_nonneg := by obtain ⟨b, rfl, rfl, rfl⟩ := k; exact b.rate_nonneg
  shift_zero := by obtain ⟨b, rfl, rfl, rfl⟩ := k; exact b.shift_zero
  shift_shift := by obtain ⟨b, rfl, rfl, rfl⟩ := k; exact b.shift_shift
  len_zero := by obtain ⟨b, rfl, rfl, rfl⟩ := k; exact b.len_zero
  len_shift := by obtain ⟨b, rfl, rfl, rfl⟩ := k; exact b.len_shift
  shift_mono := by obtain ⟨b, rfl, rfl, rfl⟩ := k; exact b.shift_mono
  monotone_shift := by obtain ⟨b, rfl, rfl, rfl⟩ := k; exact b.monotone_shift
  dist_sq_shift := by obtain ⟨b, rfl, rfl, rfl⟩ := k; exact b.dist_sq_shift
  dist_sq_sort := by obtain ⟨b, rfl, rfl, rfl⟩ := k; exact b.dist_sq_sort
  tight := by obtain ⟨b, rfl, rfl, rfl⟩ := k; exact b.tight

class WKit (W : WOps a C) where
  kit (R A) : WBTKit (W R A) inferInstance inferInstance inferInstance

instance {W : WOps a C} [WKit W] {R : Rack C} {A : Row I} : BT (W R A) := (WKit.kit R A).bt

/-- Full system. Some redundant metric laws are included for convenience. -/
class WCore (W : WOps a C) extends WAlgebra W, WKit W where
  swap_ten {R T A B} (x : W R A) (y : W T B) : W.swap (W.ten x y) = W.ten y x
  len_grade {R A B} (h : Row.Match a.U A B) (x : W R (A+B)) :
    len x = Row.prop a.U A B * len (W.pr h x) + Row.prop a.U B A * len (W.res h x)
  len_sum {R A B} (h : Row.Match a.U A B) (x : W R A) (y : W R B) :
    len (W.sum h x y) = Row.prop a.U A B * len x + Row.prop a.U B A * len y
  len_act {R A B} (g : Change a A B) (x : W R A) :
    len (W.act g x) = len x + len (W.act g (0 : W R A))
  len_via {R T A} (p : Rack.Iso R T) (x : W R A) : len (W.via p x) = len x
  len_ten {R T A B} (x : W R A) (y : W T B) : len (W.ten x y) = len x + len y
  dist_sq_grade {R A B} (h : Row.Match a.U A B) (x y : W R (A+B)) :
    Row.prop a.U A B * dist (W.pr h x) (W.pr h y) ^ 2 +
      Row.prop a.U B A * dist (W.res h x) (W.res h y) ^ 2 ≤ dist x y ^ 2
  dist_sq_sum {R A B} (h : Row.Match a.U A B) (x : W R A) (y : W R B) (x' : W R A) (y' : W R B) :
    dist (W.sum h x y) (W.sum h x' y') ^ 2 =
      Row.prop a.U A B * dist x x' ^ 2 + Row.prop a.U B A * dist y y' ^ 2
  dist_act {R A B} (g : Change a A B) (x y : W R A) :
    dist (W.act g x) (W.act g y) = dist x y
  dist_via {R T A} (p : Rack.Iso R T) (x y : W R A) :
    dist (W.via p x) (W.via p y) = dist x y
  dist_ten_left {R T A B} (x : W R A) (y y' : W T B) :
    dist (W.ten x y) (W.ten x y') = dist y y'
  dist_ten_right {R T A B} (x x' : W R A) (y : W T B) :
    dist (W.ten x y) (W.ten x' y) = dist x x'

end OAI.NumberTheory.BSD.C02
