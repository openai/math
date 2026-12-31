module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Kaleid.Hall
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Kaleid.Ray

/-!
# Split discrepancy

A difference between actual and formal upper pieces is invisible
at positive axial marks, and has both slope bounds at the split
(in standard parts). If a lens kills such discrepancies in
the last argument (tested just on relevant pure tuples), we can
render it on a split piece.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Kaleid

open Zoom Film Filter
open scoped Topology RealInnerProductSpace

set_option autoImplicit false

open Air

namespace Air

variable {D : Tube} {i : Chart} {v : Plane} {a : ℝ} {x : Air D}

lemma Bound.cut (h : Bound i v a x) (c) :
    Bound i v a (cut D i c x) :=
  fun _ k => (h _ k).cut _

lemma Bound.fin (h : Bound i v a x) (t σ) :
    Bound i v a (fin D i t σ x) := by
  rw [fin_eq,back_in D i]
  refine (h.cut _).add ?_
  cases σ <;> exact (h.cut _).cut _

lemma Pure.fin (h : Pure a x) (j t σ) : Pure a (fin D j t σ x) where
  up := ((h.up.shared _ (.inl rfl)).fin _ _).shared _ (.inl rfl)
  lo := ((h.lo.shared _ (.inr rfl)).fin _ _).shared _ (.inr rfl)

lemma Rises.fin (h : Rises D x) (j t σ) : Rises D (fin D j t σ x) := by
  rw [fin_eq]
  refine (h.cut _ _).add ?_
  cases σ <;> exact (h.cut _ _).cut _ _

lemma fins' (D i t x σ) : fin D i t σ x + fin D i t (!σ) x = x := by
  cases σ
  · exact (add_comm ..).trans (fins ..)
  · exact fins ..

end Air

variable {D : Tube} {i : Chart} {t : ℝ}

/-- The form of a disputed piece. -/
structure Border (i : Chart) (t : ℝ) (x : Air D) : Prop where
  rises : Rises D x
  rear : Bound .ab D.v 0 x
  side (σ) : Bound i (ray D t σ) 0 x

lemma Border.pick {x : Air D} (h : Border i t x) (w) : Border i t (pick D w x) where
  rises := h.rises.cut _ _
  rear := h.rear.cut _
  side σ := by rw [pick_eq D w i]; exact (h.side σ).cut _

lemma Cleave.border {x y} (h : Cleave D i t x y) (hx : Rises D x) (σ) :
    Border i t (fin D i t σ x - y σ) := by
  have k (a) : Bound i (ray D t a) 0 (fin D i t a x - y a) := by
    rw [sub_eq_add_neg]
    exact (fin_bound D _ _ _ _).add (h.palm a).2.bound.neg
  constructor
  · rw [sub_eq_add_neg]; exact (hx.fin ..).add (h.palm σ).1.neg
  · have rear : Bound .ab D.v 0 (flap D i t σ (back D x)) := by
      cases σ <;> exact (back_bound D _).axial_cut (.inl rfl) _ _
    rw [fin_eq,h.agree]
    convert rear.add (back_bound D (y σ)).neg using 1
    linear_combination back_front D (y σ)
  · intro a
    by_cases e : a=σ
    · subst a; exact k σ
    convert (k a).neg using 1
    cases a <;> cases σ <;> try contradiction
    all_goals linear_combination fins D i t x - h.total

variable {s : Finset ℕ} {g : Loom} {J : Jaw}

def Solid.endMap (hg : Solid s g) (c : Pixel) (x : ℕ → Air c.D) : Air c.D →+ Air c.D where
  toFun := c.eval g x
  map_zero' := ((hg _ _).z_reg _ _).van
  map_add' := ((hg _ _).z_reg _ _).map_add

lemma Solid.endZero (hg : Solid s g) (c : Pixel) (x) : c.eval g x 0 = 0 :=
  map_zero (hg.endMap c x)

lemma Solid.endSub (hg : Solid s g) (c : Pixel) (x z y) :
    c.eval g x (z-y) = c.eval g x z - c.eval g x y := map_sub (hg.endMap c x) ..

def last (i : Chart) (t : ℝ) (σ : Bool) (g : Loom) : Loom := fun D k w x z => g D k w x (fin D i t σ z)

lemma Solid.endLast (hg : Solid s g) (i t σ) : Solid s (last i t σ g) := by
  intro _ _
  constructor
  intro _ _ _ _ C x a z b hx hz
  exact (hg _ _).preserve C hx (C.fin hz i t σ)

lemma Solid.lasts (hg : Solid s g) (i t σ) :
    last i t σ g + last i t (!σ) g = g := by
  funext D k w x z
  simp only [Pi.add_apply,last, ← ((hg D k).z_reg w x).map_add,fins']

def Held (J : Jaw) (s : Finset ℕ) (t : ℝ) (g : Loom) :=
  ∀ {c : Pixel} {f x z}, Row c.v s f 0 x z → J.Slots s x →
    Border J.aisle t z → c.eval g x z = 0

lemma Held.invisible (h : Held J s t g) (hg : Solid s g) (c : Pixel)
    {x z} (bins : J.Slots s x) (hz : Border J.aisle t z) :
    pick c.D c.w (c.eval g x z) = 0 := by
  refine (hg _ _).see c.pos c.stamp_eq (fun i hi => (bins i hi).lower.1) hz.rises ?_
  intro y r f e pieces row
  rcases row.tail.eq_or_lt with eq|pos
  · subst e
    refine h row ?_ (hz.pick r)
    intro i hi
    obtain ⟨w,ew⟩ := pieces i hi
    rw [ew,pick_eq _ _ J.aisle]
    exact (bins i hi).cell _
  · rw [(hz.pick r).rear.eq_zero row.right.lo (by linarith [mul_pos pos c.pos])]
    exact hg.endZero c y

abbrev Jaw.Show (J : Jaw) (s : Finset ℕ) := Display J.μ s J.Rack any

lemma Held.show_last (h : Held J s t g) (hg : Solid s g) (far : J.μ/2 ≤ |t|)
    {d} (hs : J.Show s d g) (σ) :
    J.Show s (d+1) (last J.aisle t σ g) := by
  intro T d' r hall x z hx hz
  refine hall.ops.split hz.wire J.aisle t far ?_
  intro room hall' e y hy pieces
  refine hall'.ops.eqv (hs hall' (fun i hi => (hx i hi).grow e) (good_any (hy σ))) ?_
  apply Eventually.of_forall
  rintro k p hp w ⟨v,hv,we⟩
  have hr := e.sees p hp
  have := h.invisible hg ⟨d' p,k,w,v,hv,we⟩ (x := fun i => x i p)
    (fun i hi => (hx i hi).holds p hr)
    ((pieces p hp).border (hall.ops.rises hz.wire p hr) σ)
  rw [hg.endSub,map_sub,sub_eq_zero] at this
  exact this

end Kaleid

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
