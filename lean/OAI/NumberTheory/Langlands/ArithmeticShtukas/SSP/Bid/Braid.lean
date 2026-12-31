module

public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Algebra.Group.Units.Hom

/-!
# Lifting filtered tuples, ring version

A filtered tuple on a split wire always has *ring coordinates*:
orthogonal idempotents for the factors of the filtration, off-diagonal
entries, change of coordinates. Here we abstract those coordinates,
which lift particularly easily from quotients of unit-regular rings
(back into the original ring). Also, we can simply restrict along
some axes of the product.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Bid

variable {Λ R S : Type} [Ring R] [Ring S]

structure Cut (e p q : R) : Prop where
  pp : p * p = p
  qq : q * q = q
  pq : p * q = 0
  qp : q * p = 0
  sum : p + q = e

/-- Three blocks after splitting by two orthogonal idempotents. -/
def stitch (p q : R) (x z w : Λ → R) : Λ → R :=
  fun i => p * x i * p + q * z i * q + p * w i * q

inductive Braid : R → (Λ → R) → (Λ → R) → Prop
  | one (e x) : Braid e x x
  | peel {e p q x y} (h : Braid p x y) (c : Cut e p q) (z w : Λ → R) :
      Braid e (stitch p q x z w) (stitch p q y z 0)

def Similar (x y : Λ → R) : Prop :=
  ∃ u : Rˣ, ∀ i, y i = u.val * x i * u.inv

/-- Tuple and associated graded up to choice of coordinates on
the latter. -/
def Graded (x y : Λ → R) : Prop :=
  ∃ z, Braid 1 x z ∧ Similar z y

variable {e p q : R} {x y : Λ → R}

lemma Cut.map (h : Cut e p q) (f : R →+* S) : Cut (f e) (f p) (f q) :=
  ⟨by rw [← map_mul, h.pp], by rw [← map_mul, h.qq],
    by rw [← map_mul, h.pq, map_zero], by rw [← map_mul, h.qp, map_zero],
    by rw [← map_add, h.sum]⟩

lemma stitch_map (f : R →+* S) (p q) (x z w : Λ → R) :
    f ∘ stitch p q x z w = stitch (f p) (f q) (f ∘ x) (f ∘ z) (f ∘ w) := by
  funext; simp [stitch]

lemma Braid.map (h : Braid e x y) (f : R →+* S) :
    Braid (f e) (f ∘ x) (f ∘ y) := by
  induction h with
  | one => exact .one ..
  | peel h c z w ih =>
    rw [stitch_map, stitch_map, show f ∘ (0 : Λ → R) = 0 from funext fun _ => map_zero _]
    exact .peel ih (c.map f) _ _

lemma Similar.map (h : Similar x y) (f : R →+* S) :
    Similar (f ∘ x) (f ∘ y) := by
  obtain ⟨u, r⟩ := h
  refine ⟨Units.map f.toMonoidHom u, fun i => ?_⟩
  rw [Function.comp_apply, r, map_mul, map_mul]; rfl

lemma Cut.ep (h : Cut e p q) : e * p = p := by rw [← h.sum, add_mul, h.pp, h.qp, add_zero]
lemma Cut.eq' (h : Cut e p q) : e * q = q := by rw [← h.sum, add_mul, h.pq, h.qq, zero_add]
lemma Cut.pe (h : Cut e p q) : p * e = p := by rw [← h.sum, mul_add, h.pp, h.pq, add_zero]
lemma Cut.qe (h : Cut e p q) : q * e = q := by rw [← h.sum, mul_add, h.qp, h.qq, zero_add]

lemma Cut.sub (he : e * e = e) (hp : p * p = p) (h : e * p = p) (k : p * e = p) : Cut e p (e - p) :=
  ⟨hp, by rw [mul_sub, sub_mul, sub_mul, he, h, k, hp, sub_self, sub_zero],
    by rw [mul_sub, k, hp, sub_self], by rw [sub_mul, h, hp, sub_self], add_sub_cancel ..⟩

lemma Graded.map (h : Graded x y) (f : R →+* S) : Graded (f ∘ x) (f ∘ y) := by
  obtain ⟨z, hb, hs⟩ := h
  exact ⟨_, map_one f ▸ hb.map f, hs.map f⟩

def Soft (R : Type) [Ring R] : Prop :=
  ∀ a : R, ∃ u : Rˣ, a * u.val * a = a

lemma Soft.pi (h : Soft R) (I : Type) : Soft (I → R) := by
  intro a
  choose u hu using fun i => h (a i)
  exact ⟨⟨fun i => (u i).val, fun i => (u i).inv,
    funext fun i => (u i).val_inv, funext fun i => (u i).inv_val⟩, funext hu⟩

namespace Soft

variable (h : Soft R) (f : R →+* S) (hf : Function.Surjective f)
include h hf

lemma cut {x y : S} (he : e * e = e) (c : Cut (f e) x y) :
    ∃ p q, f p = x ∧ f q = y ∧ Cut e p q := by
  obtain ⟨a, ha, ea, ae⟩ : ∃ a, f a = x ∧ e * a = a ∧ a * e = a := by
    obtain ⟨t, ht⟩ := hf x
    exact ⟨e * t * e, by rw [map_mul, map_mul, ht, c.ep, c.pe],
      by rw [← mul_assoc, ← mul_assoc, he],
      by rw [mul_assoc, he]⟩
  obtain ⟨u, hu⟩ := h a
  let d := a * u.val * e
  have ed : e * d = d := by unfold d; rw [← mul_assoc, ← mul_assoc, ea]
  have de : d * e = d := by unfold d; rw [mul_assoc, he]
  have da : d * a = a := by unfold d; rw [mul_assoc, ea, hu]
  have dd : d * d = d := by
    change d * (a * u.val * e) = _
    rw [← mul_assoc, ← mul_assoc, da]
  let p := d + a * (e - d)
  have pd : p * d = d := by unfold p; rw [add_mul, dd, mul_assoc, sub_mul, ed, dd, sub_self, mul_zero, add_zero]
  have dp : d * p = p := by unfold p; rw [mul_add, dd, ← mul_assoc, da]
  have fp : f p = x := by
    have xd : x * f d = f d := by
      unfold d
      rw [map_mul, map_mul, ha, ← mul_assoc, ← mul_assoc, c.pp]
    unfold p
    rw [map_add, map_mul f a (e - d), ha, map_sub, mul_sub, c.pe, xd, add_sub_cancel]
  refine ⟨p, e - p, fp, by rw [map_sub, fp, ← c.sum, add_sub_cancel_left],
    Cut.sub he ?_ ?_ ?_⟩
  · calc p * p = p * (d * p) := by rw [dp]
         _ = _ := by rw [← mul_assoc, pd, dp]
  · calc e * p = e * (d * p) := by rw [dp]
         _ = _ := by rw [← mul_assoc, ed, dp]
  · unfold p; rw [add_mul, de, mul_assoc, sub_mul, he, de]

lemma lift_units (v : Sˣ) : ∃ u, Units.map f.toMonoidHom u = v := by
  obtain ⟨a, ha⟩ := hf v.val
  obtain ⟨u, hu⟩ := h a
  have s : v * Units.map f.toMonoidHom u * v = v := by
    apply Units.ext
    change v.val * f u.val * v.val = v.val
    rw [← ha, ← map_mul, ← map_mul, hu]
  exact ⟨u⁻¹, by rw [map_inv]; exact (eq_inv_of_mul_eq_one_left (mul_right_cancel
    (s.trans (one_mul v).symm))).symm⟩

lemma lift_similar {x : Λ → R} {y : Λ → S} (hs : Similar (f ∘ x) y) :
    ∃ z, f ∘ z = y ∧ Similar x z := by
  obtain ⟨v, hv⟩ := hs
  obtain ⟨u, rfl⟩ := h.lift_units f hf v
  exact ⟨_, funext fun i => by rw [hv, Function.comp_apply, map_mul, map_mul];rfl,
    u, fun i => rfl⟩

lemma lift_braid {x y : Λ → S} (he : e * e = e) (b : Braid (f e) x y) :
    ∃ x' y', f ∘ x' = x ∧ f ∘ y' = y ∧ Braid e x' y' := by
  have ex (z : Λ → S) : ∃ t, f ∘ t = z := by
    choose t ht using fun i => hf (z i)
    exact ⟨_, funext ht⟩
  generalize hfe : f e = d at b
  induction b generalizing e with
  | one _ x =>
    obtain ⟨u, hu⟩ := ex x
    exact ⟨_, _, hu, hu, .one ..⟩
  | peel _ c z w ih =>
    obtain ⟨p, q, hp, hq, c'⟩ := h.cut f hf he (hfe.symm ▸ c)
    obtain ⟨z', rfl⟩ := ex z
    obtain ⟨w', rfl⟩ := ex w
    obtain ⟨x', y', hx, hy, b⟩ := ih c'.pp hp
    exact ⟨_, _, by rw [stitch_map, hp, hq, hx],
      by rw [stitch_map, hp, hq, hy, show f ∘ (0 : Λ → R) = 0 from funext fun _ => map_zero _],
      b.peel c' z' w'⟩

lemma lift_graded {x y : Λ → S} (g : Graded x y) :
    ∃ x' y', f ∘ x' = x ∧ f ∘ y' = y ∧ Graded x' y' := by
  obtain ⟨z, b, s⟩ := g
  obtain ⟨x', z', hx, rfl, b'⟩ := h.lift_braid f hf (one_mul (1 : R)) ((map_one f).symm ▸ b)
  obtain ⟨y', hy, s'⟩ := h.lift_similar f hf s
  exact ⟨_, _, hx, hy, _, b', s'⟩

end Soft

lemma Similar.symm (h : Similar x y) : Similar y x := by
  obtain ⟨u, r⟩ := h
  refine ⟨u⁻¹, fun i => ?_⟩
  change _ = u.inv * y i * u.val
  rw [r, mul_assoc, mul_assoc, u.inv_val, mul_one, ← mul_assoc, u.inv_val, one_mul]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Bid
