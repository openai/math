module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Fork
public import OAI.NumberTheory.Langlands.BlochKato.Shape
import OAI.NumberTheory.Langlands.BlochKato.Tone.ToneBasic

import Mathlib.Tactic.LinearCombination

/-!
# Thermal targets

A strike is the input profile (one instance of width and phase),
prepared in common product coordinates for ordinary beams, and alternate
coordinates allowing a relay. A hammer acting on it defines a target on
all positive ray lengths.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open scoped Classical
open Lab

structure Strike (A : Lab finiteKit) {I : Type} (L : I → Lab finiteKit) where
  first : Parts A L
  second : Parts A L
  origin : I → Tilt.Origin
  mul : Beam → ℝ → ℝ

variable {A : Lab finiteKit} {P I : Type} {L : I → Lab finiteKit}

namespace Strike

variable (S : Strike A L)

def base [Fintype I] (b : Beam) : Tone A :=
  Tone.ofParts S.first (fun i => (S.origin i).coeff b)

def factors (M : Mesh) : Tilt.Factors M := fun b j => S.mul b j.val

def depth (i : I) (x : ℝ) :=
  match (S.origin i).beam with
  | none => 0
  | some b => S.mul b x * (S.origin i).temp

end Strike

/-- Fixed placement of players. -/
structure Press (P I : Type) extends Hammer P where
  i : P → I
  inj : Function.Injective i

namespace Press

variable (r : Press P I) (S : Strike A L)

/-- The value on a player lane or a default. -/
def atLane {α : Type*} (g : P → α) (fallback : α) (j : I) :=
  if h : ∃ p, r.i p = j then g h.choose else fallback

@[simp] lemma atLane_i {α : Type*} (g : P → α) (d : α) (p : P) :
    r.atLane g d (r.i p) = g p := by
  unfold atLane
  have h : ∃ q, r.i q = r.i p := ⟨p, rfl⟩
  rw [dite_eq_left h, r.inj h.choose_spec]

lemma atLane_of_not {α : Type*} (g : P → α) (d : α) {j} (h : ¬ ∃ p, r.i p = j) :
    r.atLane g d j = d := dite_eq_right h

def bump (p : P) := r.f.bump (r.hit p) (S.depth (r.i p))

/-- Twice tilt cost (`N` is common player lane rate). -/
def twice [Fintype P] (N : ℝ) :=
  N * (∑ p, (r.bump S p)^2 / r.f.z (r.hit p)) +
    N * (r.f.δ ^ 2 * (1 / r.f.s - 1 / r.f.y))

def post (x : ℝ) (j : I) :=
  r.atLane (fun p => r.f.raised (r.hit p) (S.depth (r.i p)) x) (S.depth j x) j

def added (x : ℝ) (j : I) :=
  r.post S x j + if j = r.i r.a then r.f.lift x else 0

def tone [Fintype I] (x : ℝ) :=
  if r.f.Early x then Tone.ofParts S.second (r.added S x)
  else Tone.ofParts S.first (r.post S x)

lemma good [Fintype I] (x : ℝ) : (r.tone S x).Good := by
  unfold tone; split <;> exact Tone.good_ofParts ..

structure Valid : Prop where
  swap (x y : A) :
    ((S.first.get (r.i r.a) x = S.first.get (r.i r.a) y) ∧
      (S.first.get (r.i r.c) x = S.first.get (r.i r.c) y)) ↔
    ((S.second.get (r.i r.a) x = S.second.get (r.i r.a) y) ∧
      (S.second.get (r.i r.c) x = S.second.get (r.i r.c) y))
  same (j) : j ≠ r.i r.a → j ≠ r.i r.c → S.second.get j = S.first.get j
  shift (b) : Fork.ShiftOK (S.mul b)
  temp (j) : 0 ≤ (S.origin j).temp
  linear (b) : (S.origin (r.i r.a)).beam = some b ∨ (S.origin (r.i r.c)).beam = some b →
    r.f.Linear (S.mul b)

namespace Valid

variable {r S}

lemma linear_depth (v : r.Valid S) (p : P) (hp : p = r.a ∨ p = r.c) :
    r.f.Linear (S.depth (r.i p)) := by
  unfold Strike.depth
  cases h : (S.origin (r.i p)).beam with
  | none => exact ⟨0, fun _ _ _ => by simp [Fork.wrap]⟩
  | some b =>
    have l := v.linear b (by rcases hp with rfl|rfl <;> tauto)
    exact l.scale _

lemma depth (v : r.Valid S) (j) : Fork.ShiftOK (S.depth j) := by
  unfold Strike.depth
  cases (S.origin j).beam with
  | none => exact .zero
  | some b => exact (v.shift b).scale (v.temp j)

lemma linear_post (v : r.Valid S) (p : P) (hp : p = r.a ∨ p = r.c)
    {x : ℝ} (hx : 0 < x) (hy : x ≤ r.f.y) :
    r.f.wrap (fun z => r.post S z (r.i p)) x = x * r.f.N := by
  have h : r.hit p = true := by rcases hp with rfl|rfl; exact r.astop; exact r.cstop
  simpa only [post, atLane_i, h] using r.f.wrap_raised_linear (v.linear_depth _ hp) hx hy

lemma equal_post (v : r.Valid S) {x : ℝ} (hx : 0 < x) (he : r.f.Early x) :
    r.post S x (r.i r.a) = r.post S x (r.i r.c) := by
  have h := (v.linear_post _ (.inl rfl) (r.f.flip_pos hx) he).trans
    (v.linear_post _ (.inr rfl) (r.f.flip_pos hx) he).symm
  rw [Fork.wrap, Fork.wrap, Fork.flip_flip] at h
  exact mul_left_cancel₀ (r.f.mul_pos_of (r.f.flip_pos hx)).ne' h

lemma post_nonneg (v : r.Valid S) {x : ℝ} (hx : 0 < x) (j) :
    0 ≤ r.post S x j := by
  unfold post atLane
  split
  · exact r.f.raised_nonneg _ (v.depth _) hx
  · exact (v.depth j).1 x hx

lemma added_nonneg (v : r.Valid S) {x : ℝ} (hx : 0 < x) (he : r.f.Early x) (j) :
    0 ≤ r.added S x j := by
  unfold added
  split
  · subst j
    have h := r.f.relay_nonneg (r.f.flip_pos hx) he
    rw [← v.linear_post _ (.inl rfl) (r.f.flip_pos hx) he, Fork.wrap, Fork.wrap,
      ← mul_add, Fork.flip_flip] at h
    exact nonneg_of_mul_nonneg_right h (r.f.mul_pos_of (r.f.flip_pos hx))
  · rw [add_zero]
    exact v.post_nonneg hx _

variable [Fintype I]

lemma tone_nonneg (v : r.Valid S) {x : ℝ} (hx : 0 < x) (a b) :
    0 ≤ r.tone S x a b := by
  by_cases h : a = b
  · simp [h, (r.good S x).self]
  unfold tone
  split
  · rename_i he
    obtain ⟨_, _, e⟩ := Tone.ofParts_eq S.second (r.added S x) h
    rw [e]
    exact v.added_nonneg hx he _
  · obtain ⟨_, _, e⟩ := Tone.ofParts_eq S.first (r.post S x) h
    rw [e]
    exact v.post_nonneg hx _

end Valid

lemma tone_ray [Fintype I] (i : Bool) :
    r.tone S (r.f.ray i) = Tone.ofParts S.second (r.added S (r.f.ray i)) :=
  ite_eq_left (r.f.early_ray i)

lemma added_hit (p) :
    r.added S (r.f.ray (r.hit p)) (r.i p) = r.f.target (r.hit p) := by
  rw [added, post, atLane_i, Fork.raised_hit]
  split
  · rename_i h
    rw [r.inj h, r.astop, r.f.lift_zero (r.f.ray_pos _), add_zero]
    rw [Fork.ray, Fork.flip_flip]
    exact le_rfl
  · simp

namespace Valid
variable {r S}

lemma added_relay (v : r.Valid S) :
    r.added S (r.f.ray false) (r.i r.a) = r.f.target false := by
  have h := v.linear_post r.a (.inl rfl) r.f.spos r.f.ylarger.le
  have l := r.f.wrap_lift_s
  rw [Fork.wrap] at h l
  rw [added, ite_eq_left rfl, Fork.target, eq_div_iff (r.f.mul_pos_of (r.f.z_pos false)).ne']
  simp [Fork.z, Fork.ray, Fork.D]
  linear_combination h + l

/-- Equality restricted to any set either containing or missing the pair. -/
private lemma swap_group (v : r.Valid S) (q : I → Prop) (h : q (r.i r.a) ↔ q (r.i r.c)) (x y) :
    (∀ j, q j → S.first.get j x = S.first.get j y) ↔
    (∀ j, q j → S.second.get j x = S.second.get j y) := by
  constructor
  · intro H j hj
    by_cases ha : j = r.i r.a
    · subst j
      exact ((v.swap _ _).mp ⟨H _ hj, H _ (h.mp hj)⟩).1
    by_cases hc : j = r.i r.c
    · subst j
      exact ((v.swap _ _).mp ⟨H _ (h.mpr hj), H _ hj⟩).2
    rw [v.same j ha hc]
    exact H j hj
  · intro H j hj
    by_cases ha : j = r.i r.a
    · subst j
      exact ((v.swap _ _).mpr ⟨H _ hj, H _ (h.mp hj)⟩).1
    by_cases hc : j = r.i r.c
    · subst j
      exact ((v.swap _ _).mpr ⟨H _ (h.mpr hj), H _ hj⟩).2
    rw [← v.same j ha hc]
    exact H j hj

private def active (r : Press P I) (i : Bool) (j : I) : Prop :=
  ∃ p, r.i p = j ∧ r.hit p = i

private lemma pair (r : Press P I) (i) : active r i (r.i r.a) ↔ active r i (r.i r.c) := by
  simp [active, r.inj.eq_iff, r.astop, r.cstop]

variable [Fintype I]

lemma hot (v : r.Valid S) (p : P) {x y}
    (h : S.first.get (r.i p) x ≠ S.first.get (r.i p) y) :
    r.f.target (r.hit p) ≤ r.tone S (r.f.ray (r.hit p)) x y := by
  have k := mt (v.swap_group _ (pair r (r.hit p)) x y).mpr
    (fun h' => h (h' _ ⟨p,rfl,rfl⟩))
  push Not at k
  obtain ⟨_,⟨q,rfl,e⟩,ne⟩ := k
  rw [← e, tone_ray, ← r.added_hit S q]
  exact Tone.le_ofParts _ _ ne

lemma cold (v : r.Valid S) (p : P) {x y}
    (h : ∀ j, j ≠ r.i p → S.first.get j x = S.first.get j y) :
    r.tone S (r.f.ray (r.hit p)) x y ≤ r.f.target (r.hit p) := by
  rw [tone_ray]
  by_cases e : x = y
  · rw [e, Tone.ofParts_self]; exact (r.f.target_pos _).le
  rw [Tone.ofParts_le _ _ e]
  have k := (v.swap_group (fun j => ¬ active r (r.hit p) j)
    (not_congr (pair r _)) x y).mp (fun j hn => h j (by rintro rfl; exact hn ⟨p,rfl,rfl⟩))
  intro j hj
  obtain ⟨q,rfl,hq⟩ : active r (r.hit p) j := not_not.mp fun hn => hj (k j hn)
  rw [← hq, added_hit]

lemma hot_relay (v : r.Valid S) {x y}
    (h : S.second.get (r.i r.a) x ≠ S.second.get (r.i r.a) y) :
    r.f.target false ≤ r.tone S (r.f.ray false) x y := by
  rw [tone_ray, ← v.added_relay]
  exact Tone.le_ofParts _ _ h

lemma cold_relay (v : r.Valid S) {x y}
    (h : ∀ j, j ≠ r.i r.a → S.second.get j x = S.second.get j y) :
    r.tone S (r.f.ray false) x y ≤ r.f.target false := by
  rw [tone_ray]
  by_cases e : x = y
  · rw [e, Tone.ofParts_self]; exact (r.f.target_pos _).le
  rw [Tone.ofParts_le _ _ e]
  intro j hj
  rw [not_not.mp (mt (h j) hj), v.added_relay]

end Valid
end Press

end OAI.NumberTheory.Langlands.BlochKato.SW
