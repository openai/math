module

public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.Basic.Real.Basic

/-! # Nested real-indexed projectors

`Sweep` bundles a family of endomorphisms on a concrete module; `Sweeping` the
property of being nested prefix projections scanning an aperture.
 -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

/-- A family of endomorphisms. -/
structure Sweep (R V : Type) [Ring R] [AddCommGroup V] [Module R V] where
  /-- The constituent endomorphisms. -/
  atCut : ℝ → Module.End R V

variable {R V : Type} [Ring R] [AddCommGroup V] [Module R V]

instance : CoeFun (Sweep R V) (fun _ => ℝ → Module.End R V) :=
  ⟨Sweep.atCut⟩

/-- Prefix projections scanning the aperture [0,a]. -/
structure Sweeping (S : Sweep R V) (a : ℝ) : Prop where
  bot {t : ℝ} : t ≤ 0 → S t = 0
  top {t : ℝ} : a ≤ t → S t = 1
  nest (s t : ℝ) : S s * S t = S (min s t)

namespace Sweep

variable (S : Sweep R V)

/-- Support in the prefix. -/
def low (t : ℝ) : Submodule R V := LinearMap.eqLocus (S t) 1

/-- Vanishing on prefix. -/
def high (t : ℝ) : Submodule R V := LinearMap.ker (S t)

/-- Support in interval. -/
def band (s t : ℝ) : Submodule R V := S.high s ⊓ S.low t

/-- Complementary map. -/
def rest (t : ℝ) : Module.End R V := 1 - S t

/-- Projector for interval [s,t] (assume s ≤ t). -/
def clip (s t : ℝ) : Module.End R V := S t - S s

variable {S} {s t : ℝ} {x : V}

theorem mem_low : x ∈ S.low t ↔ S t x = x := Iff.rfl

theorem mem_high : x ∈ S.high t ↔ S t x = 0 := Iff.rfl

theorem mem_band : x ∈ S.band s t ↔ S s x = 0 ∧ S t x = x := Iff.rfl

variable (S)

theorem rest_apply (t : ℝ) (x : V) : S.rest t x = x - S t x := rfl

theorem clip_apply (s t : ℝ) (x : V) : S.clip s t x = S t x - S s x := rfl

theorem plus_rest (t : ℝ) (x : V) : S t x + S.rest t x = x :=
  add_sub_cancel _ _

theorem plus_clip (s t : ℝ) (x : V) : S s x + S.clip s t x = S t x := by
  rw [clip_apply, add_sub_cancel]

theorem kill {x : V} (hx : x ∈ S.low t) (hy : x ∈ S.high t) : x = 0 :=
  (mem_low.mp hx).symm.trans (mem_high.mp hy)

theorem rest_fix : S.rest t x = x ↔ x ∈ S.high t := by
  rw [mem_high, rest_apply, sub_eq_self]

theorem rest_zero : S.rest t x = 0 ↔ x ∈ S.low t := by
  rw [mem_low, rest_apply, sub_eq_zero, eq_comm]

/-- `f` respects a sweep, i.e., commutes with all its projectors. -/
def Respects (f : Module.End R V) : Prop := ∀ t, Commute f (S t)

/-- Two sweeps commute. -/
def Compatible (T : Sweep R V) : Prop := ∀ s t, Commute (S s) (T t)

variable {S} {T : Sweep R V} {f : Module.End R V}

theorem Respects.comm (h : S.Respects f) (t : ℝ) (x : V) : f (S t x) = S t (f x) :=
  LinearMap.congr_fun (h t) x

theorem Respects.rest (h : S.Respects f) (t : ℝ) : Commute f (S.rest t) :=
  (Commute.one_right f).sub_right (h t)

theorem Respects.clip (h : S.Respects f) (s t : ℝ) : Commute f (S.clip s t) :=
  (h t).sub_right (h s)

theorem Respects.low (h : S.Respects f) (hx : x ∈ S.low t) : f x ∈ S.low t := by
  rw [mem_low, ← h.comm, mem_low.mp hx]

theorem Respects.high (h : S.Respects f) (hx : x ∈ S.high t) : f x ∈ S.high t := by
  rw [mem_high, ← h.comm, mem_high.mp hx, map_zero]

theorem Respects.band (h : S.Respects f) (hx : x ∈ S.band s t) : f x ∈ S.band s t :=
  ⟨h.high hx.1, h.low hx.2⟩

theorem Compatible.symm (h : S.Compatible T) : T.Compatible S :=
  fun _ _ => (h _ _).symm

theorem Compatible.atCut (h : S.Compatible T) (s : ℝ) : T.Respects (S s) := h s

theorem Compatible.rest (h : S.Compatible T) (s : ℝ) : T.Respects (S.rest s) :=
  fun t => ((h.symm.atCut t).rest s).symm

theorem Compatible.clip (h : S.Compatible T) (s t : ℝ) : T.Respects (S.clip s t) :=
  fun u => ((h.symm.atCut u).clip s t).symm

end Sweep

namespace Sweeping
open Sweep

variable {S : Sweep R V} {a s t : ℝ} {x : V}
variable (h : Sweeping S a)
include h

theorem bot_apply (ht : t ≤ 0) (x : V) : S t x = 0 := by rw [h.bot ht]; rfl

theorem top_apply (ht : a ≤ t) (x : V) : S t x = x := by rw [h.top ht]; rfl

theorem nest_apply (s t : ℝ) (x : V) : S s (S t x) = S (min s t) x := by
  rw [← Module.End.mul_apply, h.nest]

theorem compatible : S.Compatible S := by
  intro s t
  show _ * _ = _
  rw [h.nest, h.nest, min_comm]

theorem idem (s : ℝ) (x : V) : S s (S s x) = S s x := by
  rw [h.nest_apply, min_self]

theorem nest_le (hst : s ≤ t) (x : V) : S s (S t x) = S s x := by
  rw [h.nest_apply, min_eq_left hst]

theorem nest_ge (hst : s ≤ t) (x : V) : S t (S s x) = S s x := by
  rw [h.nest_apply, min_eq_right hst]

theorem low_mono : Monotone S.low := by
  intro s t hst x hx
  rw [mem_low] at *
  exact (congrArg _ hx.symm).trans ((h.nest_ge hst x).trans hx)

theorem high_anti : Antitone S.high := by
  intro s t hst x hx
  rw [mem_high, ← h.nest_le hst, mem_high.mp hx, map_zero]

theorem low (t : ℝ) (x : V) : S t x ∈ S.low t := h.idem t x

theorem high (t : ℝ) (x : V) : S.rest t x ∈ S.high t := by
  rw [mem_high, rest_apply, map_sub, h.idem, sub_self]

theorem band (hst : s ≤ t) (x : V) : S.clip s t x ∈ S.band s t := by
  rw [mem_band, clip_apply, map_sub, map_sub, h.nest_ge hst, h.nest_le hst,
    h.idem, h.idem, sub_self]
  exact ⟨rfl, rfl⟩

theorem clip_fix (hst : s ≤ t) : S.clip s t x = x ↔ x ∈ S.band s t :=
  ⟨fun e => e ▸ h.band hst x, fun hx => by
    rw [mem_band] at hx
    rw [clip_apply, hx.1, hx.2, sub_zero]⟩

theorem vanish (hst : s ≤ t) (hx : x ∈ S.low s) (hy : x ∈ S.high t) : x = 0 :=
  S.kill (h.low_mono hst hx) hy

end Sweeping

end OAI.NumberTheory.Langlands.BlochKato.TP.Local
