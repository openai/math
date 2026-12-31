module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Sweep
import Mathlib.Data.Rat.Encodable
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Nat.Pairing

/-! # Unary polynomial markers

Basic algebra API for the marker-endomorphism family, on a single arithmetic axis.

For frequency interval [0,aperture x], read through t at center a is a projection
with image exactly the low-frequency subspace, independent of a. Read at 0 is
the ordinary frequency prefix operation. `put x l t` moves into [l,l+t] while
preserving read through t at 1, used as a transport in frequency.

Usable for global pulse sticks with pole shifts; also for local windows. A local
window along a finite pin has stronger properties, addressed separately.
 -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local


theorem apertures :
    ∃ f : ℕ → ℝ, (∀ x, 0 < f x) ∧ ∀ q : ℚ, 0 < q → ∀ n, ∃ x ≥ n, f x = q := by
  obtain ⟨f,hf⟩ := exists_surjective_nat ℚ
  refine ⟨fun i => if 0 < f i.unpair.1 then (f i.unpair.1 : ℝ) else 1, fun x => ?_, ?_⟩
  · dsimp
    split_ifs with h
    · exact Rat.cast_pos.mpr h
    · exact zero_lt_one
  · intro q h n
    obtain ⟨m,rfl⟩ := hf q
    exact ⟨_, Nat.right_le_pair m n, by simp [h]⟩

/-- Width of polynomial marker x. -/
def aperture : ℕ → ℝ := apertures.choose

theorem aperture_pos (x : ℕ) : 0 < aperture x := apertures.choose_spec.1 x

theorem exists_aperture {q : ℚ} (hq : 0 < q) (n : ℕ) : ∃ x ≥ n, aperture x = q :=
  apertures.choose_spec.2 q hq n

/-- Primitive commands on a single marker. -/
inductive Nib (A : Type)
| read (a : A) (t : ℝ)
| put (l t : ℝ)

/-- Marker endomorphisms. -/
structure Pens (A R V : Type) [Ring R] [AddCommGroup V] [Module R V] where
  run (x : ℕ) (n : Nib A) : Module.End R V

variable {A R V : Type} [Ring R] [AddCommGroup V] [Module R V]

namespace Pens

variable (p : Pens A R V)

def read (x : ℕ) (a : A) : Sweep R V := ⟨fun t => p.run x (.read a t)⟩

def cut [Zero A] (x : ℕ) : Sweep R V := p.read x 0

def put (x : ℕ) (l t : ℝ) : Module.End R V := p.run x (.put l t)

theorem run_read (x : ℕ) (a : A) (t : ℝ) : p.run x (.read a t) = p.read x a t := rfl

theorem run_put (x : ℕ) (l t : ℝ) : p.run x (.put l t) = p.put x l t := rfl

end Pens

/-- Room in marker x for interval [l,l+t]. -/
def FitsMark (x : ℕ) (l t : ℝ) : Prop := 0 ≤ l ∧ 0 ≤ t ∧ l + t ≤ aperture x

variable [Zero A] [One A]

/-- Basic equations of the markers. -/
structure PenLaws (p : Pens A R V) : Prop where
  sweep (x a) : Sweeping (p.read x a) (aperture x)
  read_cross (x a b t) : p.read x a t * p.read x b t = p.read x b t
  commute {x y} (h : x ≠ y) (m n) : Commute (p.run x m) (p.run y n)
  bad {x l t} (h : ¬ FitsMark x l t) : p.put x l t = 0
  clip_put {x l t} (h : FitsMark x l t) :
    (p.cut x).clip l (l+t) * p.put x l t = p.put x l t
  read_put {x l t} (h : FitsMark x l t) :
    p.read x 1 t * p.put x l t = p.read x 1 t
  put_read_clip {x l t} (h : FitsMark x l t) :
    p.put x l t * (p.read x 1 t * (p.cut x).clip l (l+t)) = (p.cut x).clip l (l+t)

namespace PenLaws
open Sweep

variable {p : Pens A R V} (hp : PenLaws p) {x y : ℕ} {l t : ℝ} {v : V}
include hp

theorem cut (x : ℕ) : Sweeping (p.cut x) (aperture x) := hp.sweep x 0

theorem read_low_eq (x : ℕ) (a : A) (t : ℝ) :
    (p.read x a).low t = (p.cut x).low t := by
  have h (a b : A) : (p.read x a).low t ≤ (p.read x b).low t := by
    intro v hv
    rw [mem_low, ← mem_low.mp hv, ← Module.End.mul_apply, hp.read_cross]
  exact le_antisymm (h a 0) (h 0 a)

theorem read_low (x : ℕ) (a : A) (t : ℝ) (v : V) :
    p.read x a t v ∈ (p.cut x).low t :=
  LinearMap.congr_fun (hp.read_cross x 0 a t) v

theorem read_fix (a : A) (hv : v ∈ (p.cut x).low t) : p.read x a t v = v := by
  rwa [← mem_low, hp.read_low_eq]

theorem compatible (hxy : x ≠ y) (a b : A) :
    (p.read x a).Compatible (p.read y b) :=
  fun s t => hp.commute hxy (.read a s) (.read b t)

theorem respects (hxy : x ≠ y) (n : Nib A) (b : A) :
    (p.read y b).Respects (p.run x n) :=
  fun t => hp.commute hxy n (.read b t)

theorem put_band (h : FitsMark x l t) (v : V) : p.put x l t v ∈ (p.cut x).band l (l+t) :=
  ((hp.cut x).clip_fix (le_add_of_nonneg_right h.2.1)).mp
    (LinearMap.congr_fun (hp.clip_put h) v)

theorem read_put_apply (h : FitsMark x l t) (v : V) :
    p.read x 1 t (p.put x l t v) = p.read x 1 t v :=
  LinearMap.congr_fun (hp.read_put h) v

theorem put_read_apply (h : FitsMark x l t) (hv : v ∈ (p.cut x).band l (l+t)) :
    p.put x l t (p.read x 1 t v) = v := by
  rw [← ((hp.cut x).clip_fix (le_add_of_nonneg_right h.2.1)).mpr hv]
  exact LinearMap.congr_fun (hp.put_read_clip h) v

theorem eq_put (h : FitsMark x l t) {w : V} (hv : v ∈ (p.cut x).band l (l+t))
    (he : p.read x 1 t v = p.read x 1 t w) : v = p.put x l t w := by
  rw [← hp.put_read_apply h hv, he, ← hp.read_put_apply h w]
  exact hp.put_read_apply h (hp.put_band h w)

theorem put_fix (h : FitsMark x l t) (hv : v ∈ (p.cut x).band l (l+t)) :
    p.put x l t v = v :=
  (hp.eq_put h hv rfl).symm

theorem put_eq_iff (h : FitsMark x l t) (v w : V) :
    p.put x l t v = p.put x l t w ↔ p.read x 1 t v = p.read x 1 t w :=
  ⟨fun he => by rw [← hp.read_put_apply h v, he, hp.read_put_apply h],
    fun he => hp.eq_put h (hp.put_band h v) ((hp.read_put_apply h v).trans he)⟩

end PenLaws

end OAI.NumberTheory.Langlands.BlochKato.TP.Local
