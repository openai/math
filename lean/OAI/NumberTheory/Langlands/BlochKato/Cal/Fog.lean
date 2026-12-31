module

public import OAI.NumberTheory.Langlands.EN.Canvas
public import OAI.NumberTheory.Langlands.EN.GeoBasic

/-!
# Tensor pseudometrics in canvas presentations

For assembling kicks, we often want to calculate in coordinates comprising
several independent tensor factors. `Fog` expresses exactly the part of a
metric comparison needed in these calculations. `Fog.Near` lets us derive
estimates algebraically on `EN.Canvas` terms. E.g. to move between fixed
endpoints we may act in independent factors, change coordinates arbitrary
ways without paying for rebracketing the state syntax, and only check that
the coordinates of the final calculation are independent, when we derive
a genuine estimate in the pseudometric.

The motivating examples include ordinary distance and specialization distance
on a fixed window. No application-specific metrics in this file.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal
open EN Lab

variable {K : LabelKit}

/-- A possibly coarser pseudometric on each state space. -/
structure Fog (G : Geo K) where
  gap {A} : State G A → State G A → ℝ
  symm {A} (x y : State G A) : gap x y = gap y x
  triangle {A} (x y z : State G A) : gap x z ≤ gap x y + gap y z
  le {A} (x y : State G A) : gap x y ≤ dist x y
  iso {A B} (e : Gate A B) (x y) : gap (push e x) (push e y) = gap x y
  pad {A B} (x y : State G A) (z : State G B) : gap (x ⊗ₑ z) (y ⊗ₑ z) = gap x y

/-- True metric, finest. -/
def clearFog (G : Geo K) : Fog G where
  gap := dist
  symm := dist_comm
  triangle := dist_triangle
  le _ _ := le_rfl
  iso := dist_push
  pad := dist_tens_tens_right

variable {G : Geo K} {A B : Lab K} {I J : Type*} {s t : ℝ}

namespace Fog

variable (d : Fog G)

@[simp] lemma self (x : State G A) : d.gap x x = 0 := by
  have h := d.le x x
  rw [dist_self] at h
  linarith [d.triangle x x x]

lemma nonneg (x y : State G A) : 0 ≤ d.gap x y := by
  have h := d.triangle x y x
  rw [self, d.symm y] at h
  linarith

/-- A judgment on canvas syntax. Holds if the canvases admit presentations
using the same coordinates with states at most `t` apart. -/
def Near (t : ℝ) (a b : Canvas G I) : Prop :=
  ∃ (A : Lab K) (f : I → A) (x y : State G A),
    a = tile f x ∧ b = tile f y ∧ d.gap x y ≤ t

variable {d} {a b c : Canvas G I}

lemma near {x y : State G A} (h : d.gap x y ≤ t) (f : I → A) :
    d.Near t (tile f x) (tile f y) := ⟨_,_,_,_,rfl,rfl,h⟩

lemma Near.refl (a : Canvas G I) : d.Near 0 a a := by
  cases a; exact near (by simp) _

lemma Near.eq (h : a = b) : d.Near 0 a b := h ▸ .refl _

lemma Near.clear (h : (clearFog G).Near t a b) (d : Fog G) : d.Near t a b := by
  obtain ⟨_,_,_,_,rfl,rfl,h⟩ := h
  exact near ((d.le ..).trans h) _

lemma Near.mono (h : d.Near s a b) (le : s ≤ t) : d.Near t a b := by
  obtain ⟨_,_,_,_,rfl,rfl,h⟩ := h
  exact near (h.trans le) _

lemma Near.symm (h : d.Near t a b) : d.Near t b a := by
  obtain ⟨_,_,_,_,rfl,rfl,h⟩ := h
  exact near ((d.symm ..).trans_le h) _

lemma Near.of_tile {f : I → A} {x : State G A}
    (h : d.Near t (tile f x) b) :
    ∃ y, b = tile f y ∧ d.gap x y ≤ t := by
  obtain ⟨_,_,_,z,e,rfl,h⟩ := h
  obtain ⟨g,l,rfl⟩ := tile_eq_tile.mp e.symm
  exact ⟨push g z, tile_eq_tile.mpr ⟨g,l,rfl⟩, (d.iso ..).trans_le h⟩

lemma Near.trans (h : d.Near s a b) (g : d.Near t b c) : d.Near (s+t) a c := by
  obtain ⟨_,_,_,_,rfl,rfl,h⟩ := h
  obtain ⟨_,rfl,k⟩ := g.of_tile
  exact near ((d.triangle ..).trans (add_le_add h k)) _

lemma Near.right (h : d.Near t a b) (c : Canvas G I) :
    d.Near t (a*c) (b*c) := by
  obtain ⟨_,_,_,_,rfl,rfl,h⟩ := h
  cases c; rw [tile_mul, tile_mul]; exact near ((d.pad ..).trans_le h) _

lemma Near.left (h : d.Near t a b) (c : Canvas G I) :
    d.Near t (c*a) (c*b) := by rw [mul_comm c, mul_comm c]; exact h.right c

lemma Near.pre (h : d.Near t a b) (f : J → I) :
    d.Near t (Canvas.pre f a) (Canvas.pre f b) := by
  obtain ⟨_,_,_,_,rfl,rfl,h⟩ := h
  exact near h _

lemma Near.gap_le {f : I → A} {x y : State G A}
    (h : d.Near t (tile f x) (tile f y)) (hf : Function.Surjective f) :
    d.gap x y ≤ t := by
  obtain ⟨_,e,h⟩ := h.of_tile
  exact tile_injective hf e ▸ h

lemma push_tile {x : State G A} {y : State G B} (e : Gate A B)
    (h : d.gap (push e x) y ≤ t) (f : I → A) :
    d.Near t (tile f x) (tile (fun i => e (f i)) y) := by
  rw [tile_gen f e x]
  exact near h _

lemma Near.push_le {f : I → A} {x : State G A} {y : State G B} {e : Gate A B}
    (h : d.Near t (tile f x) (tile (fun i => e (f i)) y)) (hf : Function.Surjective f) :
    d.gap (push e x) y ≤ t := by
  rw [tile_gen f e x] at h
  exact h.gap_le (e.surjective.comp hf)

end Fog

end OAI.NumberTheory.Langlands.BlochKato.Cal
