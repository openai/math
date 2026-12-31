module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Pad
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Thin.API
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Foot
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Scale.Cold
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Market.MarketBasic
import Mathlib.Tactic.Module

/-!
# Templates depending on scales

`Shape`: linear-convex family of pads.
A Stack is indexed by the shared scales and an extra real control
(we use it for moving the intercepted sensor fees). Regularity in
the scale variables at control 0, convexity in control. `Sound`
additionally avoids bottom prices.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

namespace Desk

open Filter
open scoped Topology

set_option autoImplicit false



open Thin NumberField MeasureTheory

variable [VerticalSystem] {V : Venue} {L X : Type} [Finite L] [Finite X]

section

variable {G H : Type} [AddCommGroup G] [Module ℝ G] [AddCommGroup H] [Module ℝ H]

structure Shape (A : G → Pad V L) : Prop where
  dil (x) : V.M.Dil (fun t => (A (t • x)).pack)
  arc (t : ℝ) (x y) :
    Pad.Arc t (A ((1-t) • x + t • y)) (A x) (A y)

lemma shape_bot : Shape (fun _ : G => (⊥ : Pad V L)) :=
  ⟨fun _ => V.M.dil_one, fun _ _ _ => Pad.arc_const _ _⟩

namespace Shape
variable {A B : G → Pad V L}

lemma ok (h : Shape A) (x : G) : (A x).OK := by
  simpa [Pad.OK] using (h.dil x).regular (t := 1) zero_le_one

lemma sup (h : Shape A) (k : Shape B) : Shape (A ⊔ B) :=
  ⟨fun _ => (h.dil _).mul (k.dil _), fun _ _ _ => (h.arc _ _ _).sup (k.arc _ _ _)⟩

lemma pull (h : Shape A) (f : X → L) :
    Shape (fun x => (A x).pull f) :=
  ⟨fun _ => (h.dil _).pull _, fun _ _ _ => (h.arc _ _ _).pull _⟩

lemma pre (h : Shape A) (φ : H → G)
    (hadd : ∀ x y, φ (x + y) = φ x + φ y)
    (hmul : ∀ (t : ℝ) x, φ (t • x) = t • φ x) :
    Shape (fun x => A (φ x)) where
  dil x := by simp only [hmul]; exact h.dil _
  arc _ _ _ := by simp only [hadd,hmul]; exact h.arc _ _ _

lemma vert (h : Shape A) (f : G →ₗ[ℝ] ℝ) :
    Shape (fun x => (A x).vert (f x)) where
  dil x := by
    simp only [map_smul, smul_eq_mul]; exact (h.dil _).vert _
  arc _ _ _ := (h.arc _ _ _).vert (by simp)

variable (h : Shape A) (hn : ∀ x, (A x).Nice)
include h hn

lemma rate_scale (x) {t : ℝ} (ht : 0 ≤ t) :
    (A (t • x)).rate = t * (A x).rate := by
  have p {t : ℝ} (x : G) (ht : 0 < t) : (A (t • x)).rate = t * (A x).rate := by
    simpa [fun x => (hn x).price_eq, ← EReal.coe_mul] using (h.dil x).homogeneous ht
  rcases ht.eq_or_lt with rfl|hp
  · rw [zero_smul, zero_mul]
    have u := p 0 (show (0:ℝ)<2 by norm_num)
    rw [smul_zero] at u
    linarith
  exact p x hp

lemma rate_add (x y) :
    (A (x+y)).rate ≤ (A x).rate + (A y).rate := by
  have k := (h.arc (1/2) x y).rate_bound (by norm_num) (hn _) (hn _) (hn _)
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num, ← smul_add, h.rate_scale hn _ (by norm_num)] at k
  linarith

end Shape
end

/-- Cold stripping lemma: price increments at displacement t tend to
exactly t times the slope, independent of t ≥ 0. -/
lemma Shape.exists_slope {A : Scale × ℝ → Pad V L} (h : Shape A)
    (hn : ∀ x, (A x).Nice) (hs : Sparse (fun σ t => A (σ,t))) :
    ∃ e : ℝ, ∀ t, 0 ≤ t →
      Tendsto (fun σ => (A (σ,t)).rate - (A (σ,0)).rate) through (𝓝 (t*e)) := by
  have cold : Scale.Cold (fun σ t => (A (σ,t)).rate) := {
    mul_nonneg := fun σ {t} {_} _ hc => h.rate_scale hn (σ,t) hc
    add_le := fun σ δ {t} {u} _ _ => h.rate_add hn (σ,t) (δ,u)
    lower := fun {t} _ => ⟨-(A (0, -t)).rate, fun σ => by
      have k := h.rate_add hn (σ,t) (0,-t)
      rw [Prod.mk_add_mk,add_zero,add_neg_cancel] at k
      linarith⟩ }
  obtain ⟨n,u⟩ := (hs.map (fun x t => (x t).rate)).exists
  obtain ⟨e,he⟩ := cold.exists_slope u
  exact ⟨e, fun _ ht => he ht⟩

abbrev Stack (V : Venue) (L : Type) [Finite L] := Scale → ℝ → Pad V L

structure Stable (A : Stack V L) : Prop where
  sparse : Sparse A
  shape : Shape (fun σ => A σ 0)
  arc (σ t a b) : Pad.Arc t (A σ ((1-t)*a + t*b)) (A σ a) (A σ b)
  ok (σ t) (ht : t ≤ 0) : (A σ t).OK

structure Sound (A : Stack V L) : Prop extends Stable A where
  nice (σ t) (ht : t ≤ 0) : (A σ t).Nice

def stacksBoth (A : Stack V L) (B : Stack V X) : Stack V (L × X) :=
  fun σ t => (A σ t).both (B σ t)

def liftBy (d : Clock) (A : Stack V L) : Stack V L :=
  fun σ t => (A σ t).vert (d.read σ)

lemma Shape.stable {A : Scale → Pad V L} (h : Shape A) (hs : Sparse A) :
    Stable (fun σ _ => A σ) where
  sparse := hs.map (fun a _ => a)
  shape := h
  arc _ _ _ _ := Pad.arc_const _ _
  ok _ _ _ := h.ok _

lemma stable_bot : Stable (⊥ : Stack V L) :=
  shape_bot.stable (Sparse.const _)

lemma sound_unit : Sound (⊥ : Stack V Unit) :=
  ⟨stable_bot, fun _ _ _ => Pad.nice_unit⟩

namespace Stable
variable {A B : Stack V L}

lemma sup (ha : Stable A) (hb : Stable B) : Stable (A ⊔ B) where
  sparse := ha.sparse.map₂ hb.sparse (· ⊔ ·)
  shape := ha.shape.sup hb.shape
  arc _ _ _ _ := (ha.arc _ _ _ _).sup (hb.arc _ _ _ _)
  ok _ _ ht := (ha.ok _ _ ht).sup (hb.ok _ _ ht)

lemma pull (ha : Stable A) (f : X → L) :
    Stable (fun σ t => (A σ t).pull f) where
  sparse := ha.sparse.map (fun x t => (x t).pull f)
  shape := ha.shape.pull _
  arc _ _ _ _ := (ha.arc _ _ _ _).pull f
  ok _ _ ht := (ha.ok _ _ ht).pull _

lemma lift (ha : Stable A) (d : Clock) : Stable (liftBy d A) where
  sparse := ha.sparse.map₂ d.sparse (fun x v t => (x t).vert v)
  shape := ha.shape.vert d.val
  arc _ _ _ _ := (ha.arc _ _ _ _).vert (by ring)
  ok _ _ ht := (ha.ok _ _ ht).vert _

end Stable

namespace Sound

variable {A B : Stack V L}

lemma sup (ha : Sound A) (hb : Stable B) : Sound (A ⊔ B) :=
  ⟨ha.toStable.sup hb, fun _ _ ht => (ha.nice _ _ ht).sup (hb.ok _ _ ht)⟩

lemma both {C : Stack V X} (ha : Sound A) (hc : Sound C) :
    Sound (stacksBoth A C) :=
  ⟨(ha.pull Prod.fst).sup (hc.pull Prod.snd),
   fun _ _ ht => (ha.nice _ _ ht).both (hc.nice _ _ ht)⟩

lemma lift (ha : Sound A) (d : Clock) : Sound (liftBy d A) :=
  ⟨ha.toStable.lift d, fun _ _ ht => (ha.nice _ _ ht).vert _⟩

lemma base (ha : Sound A) (σ) : (A σ 0).Nice := ha.nice σ 0 le_rfl

end Sound

end Desk

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
