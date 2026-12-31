module

public import Mathlib.Data.Finset.NoncommProd
public import OAI.NumberTheory.Langlands.BlochKato.Price.PriceSite
public import Mathlib.Analysis.Normed.Field.Ultra

/-!
# Coupon spaces
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price

section
variable (k : Type) [NormedField k] [IsUltrametricDist k] {I : Type}

/-- Ring of integers in k. -/
def o : Subring k where
  carrier := {a | ‖a‖ ≤ 1}
  zero_mem' := by simp
  one_mem' := by simp
  neg_mem' := by simp
  add_mem' {x y} hx hy :=
    (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
  mul_mem' {x y} hx hy :=
    (norm_mul_le x y).trans ((mul_le_of_le_one_left (norm_nonneg _) hx).trans hy)


end

variable (O K : Type) [CommRing O] [CommRing K] [Algebra O K] {I : Type}

structure Base (s : Set I) where
  S : s → Site O
  V : Type
  [add : AddCommGroup V]
  [mod : Module K V]
  act (i : s) : (S i).R →ₛₗ[algebraMap O K] Module.End K V
  law (i x y) : act i (x * y) = act i x * act i y
  commute {i j} (ij : i ≠ j) (x y) : Commute (act i x) (act j y)
  u : V
  t : V →ₗ[K] V →ₗ[K] V

attribute [instance] Base.add Base.mod

variable {O K} {s : Set I}

namespace Base
variable (C : Base O K s)

abbrev Maps := ∀ i, (C.S i).R

def op (p : Finset s) (a : C.Maps) : Module.End K C.V :=
  p.noncommProd (fun i => C.act i (a i)) (by
    intro i _ j _ h; exact C.commute h _ _)

/-- Outside p all unit identities fix the coupon. -/
def On (p : Set s) (x : C.V) : Prop :=
  ∀ i ∉ p, C.act i (C.S i).e x = x

structure Valid : Prop where
  localize (x : C.V) : ∃ p : Finset s, C.On p x
  support (i) (x : C.V) : ∃ y, (C.S i).Obj y ∧ C.act i y x = x
  eu (i) : C.act i (C.S i).e C.u = C.u
  nat (i a b x y) :
    C.act i ((C.S i).t a b) (C.t x y) =
    C.t (C.act i a x) (C.act i b y)
  left (p : Finset s) (a : C.Maps) {x} (h : C.On p x) :
    C.op p (fun i => (C.S i).L (a i)) (C.t C.u x) = C.op p a x
  right (p : Finset s) (a : C.Maps) {x} (h : C.On p x) :
    C.op p (fun i => (C.S i).Rho (a i)) (C.t x C.u) = C.op p a x
  braid (p : Finset s) (a b : C.Maps) {x y} (hx : C.On p x) (hy : C.On p y) :
    C.op p (fun i => (C.S i).B (a i) (b i)) (C.t x y) = C.t (C.op p b y) (C.op p a x)
  assoc (p : Finset s) (a b c : C.Maps) {x y z}
      (hx : C.On p x) (hy : C.On p y) (hz : C.On p z) :
    C.op p (fun i => (C.S i).A (a i) (b i) (c i)) (C.t (C.t x y) z) =
    C.t (C.op p a x) (C.t (C.op p b y) (C.op p c z))

end Base

structure Pre (O K : Type) [CommRing O] [CommRing K] [Algebra O K] (s : Set I)
    extends Base O K s where
  valid : toBase.Valid
  frame (i) : (S i).Frame

structure Pre.Hom {s' : Set I} (C : Pre O K s) (D : Pre O K s') where
  incl : s ⊆ s'
  site (i) : (C.S i).Hom (D.S (Set.inclusion incl i))
  map : C.V →ₗ[K] D.V
  act (i a x) : map (C.act i a x) = D.act _ (site i a) (map x)
  outside {i : s'} (hi : i.val ∉ s) (x) : D.act i (D.S i).e (map x) = map x
  u : map C.u = D.u
  t (x y) : map (C.t x y) = D.t (map x) (map y)

end OAI.NumberTheory.Langlands.BlochKato.Price
