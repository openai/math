module

public import OAI.NumberTheory.Langlands.EN.EntropyGeo
public import OAI.NumberTheory.Langlands.Tits.TitsDefs
public import OAI.NumberTheory.Langlands.HasBound
public import Mathlib.Algebra.Module.Pi
import OAI.NumberTheory.Langlands.CAT0Basic
import Mathlib.Tactic.Ring

/-!
# Operating on joint Jensen inputs: entropy interface

See Paper 7, period-analytics, interpolation and grading lemmas.
This packages several rules for adjoining new families to joint tests,
directly in an entropy geometry. The rules are stated as closure
properties of a collection of "good" families, decoupled from the means
and system of rank spaces where tests hold.

Compared with the manuscript we require fewer hypotheses, instead
exploiting a transfer-map argument for interpolation and heating, and a
tensor-power argument for dropping a factor.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.EN

open Lab

variable {K : LabelKit} {Ω : Type*}

/-- A collection of good inputs, closed under various operations,
at prescribed space `H` of harmonic shifts. -/
structure JAction (G : Geo K) (H : Submodule ℝ (Ω → ℝ)) where
  good {A} : (Ω → State G A) → Prop
  bounded {A} {x : Ω → State G A} (hx : good x) : HasBound x
  const_mem (c : ℝ) : (fun _ ↦ c) ∈ H
  bounded_mem {t} (ht : t ∈ H) : HasBound t
  const {A} (x : State G A) : good (fun _ ↦ x)
  push {A B} (e : Gate A B) {x} (hx : good x) :
    good (fun s ↦ push e (x s))
  tens {A B} {x : Ω → State G A} {y : Ω → State G B} (hx : good x) (hy : good y) :
    good (fun s ↦ x s ⊗ₑ y s)
  left {A B} {x : Ω → State G A} {y : Ω → State G B}
      (hxy : good (fun s ↦ x s ⊗ₑ y s)) : good x
  approx {A} {x : Ω → State G A}
      (h : ∀ ε > 0, ∃ y, good y ∧ ∀ s, dist (x s) (y s) ≤ ε) :
    good x
  segment {A} {x y z : Ω → State G A} (hx : good x) (hy : good y)
      (h : ∀ s, dist (x s) (z s) + dist (z s) (y s) = dist (x s) (y s))
      (hxz : (fun s ↦ dist (x s) (z s)) ∈ H)
      (hzy : (fun s ↦ dist (z s) (y s)) ∈ H) :
    good z
  ray {A} (ξ : Tits (State G A))
      {x} (hx : good x)
      (hb : (fun s ↦ ξ.busemann 0 (x s)) ∈ H) (t : ℝ) (ht : 0 ≤ t) :
    good (fun s ↦ ξ.ray (x s) t)

namespace JAction
variable {G : Geo K} {H : Submodule ℝ (Ω → ℝ)} (j : JAction G H)
  {A : Lab K}

lemma congr {x y : Ω → State G A} (hx : j.good x) (h : ∀ s, x s = y s) :
    j.good y := funext h ▸ hx

lemma anchor (A : Lab K) (r : ℝ) : j.good (fun _ ↦ EN.anchor G A r) := j.const _

lemma zero (A : Lab K) : j.good (fun _ ↦ (0 : State G A)) := j.const _

lemma right {B} {x : Ω → State G A} {y : Ω → State G B}
    (hxy : j.good (fun s ↦ x s ⊗ₑ y s)) : j.good y :=
  j.left (y := x) (j.congr (j.push (.swap A B) hxy) (fun _ ↦ G.act_swap ..))

variable {x y z : Ω → State G A}

/-- A point cutting good endpoints at harmonic distances is good. -/
lemma point (hx : j.good x) (hy : j.good y)
    {d l : Ω → ℝ} (hd : d ∈ H) (hl : l ∈ H)
    (hdist : ∀ s, dist (x s) (y s) = d s)
    (hxz : ∀ s, dist (x s) (z s) = l s)
    (hzy : ∀ s, dist (z s) (y s) = d s - l s) :
    j.good z := by
  apply j.segment hx hy
  · intro s
    rw [hxz, hzy, hdist]
    ring
  · rw [funext hxz]
    exact hl
  rw [funext hzy]
  exact H.sub_mem hd hl

/-- Interpolation with harmonic parameter at constant distance. -/
lemma interp_var (hx : j.good x) (hy : j.good y)
    {d : ℝ} (hdist : ∀ s, dist (x s) (y s) = d)
    {t : Ω → ℝ} (ht : t ∈ H) (ht0 : ∀ s, 0 ≤ t s) (ht1 : ∀ s, t s ≤ 1) :
    j.good (fun s ↦ interp (x s) (y s) (t s)) := by
  refine j.point hx hy (j.const_mem d) (H.smul_mem d ht) hdist (fun s ↦ ?_) (fun s ↦ ?_)
  · rw [dist_comm, dist_interp_left _ _ (ht0 s) (ht1 s), hdist, mul_comm]; rfl
  rw [dist_interp_right _ _ (ht0 s) (ht1 s), hdist, Pi.smul_apply, smul_eq_mul]
  ring

/-- Interpolation at harmonic distance. -/
lemma interp (hx : j.good x) (hy : j.good y)
    (hd : (fun s ↦ dist (x s) (y s)) ∈ H) (t : ℝ) :
    j.good (fun s ↦ interp (x s) (y s) t) := by
  rcases le_total t 0 with h | h
  · exact j.congr hx (fun _ ↦ (interp_of_nonpos _ _ h).symm)
  rcases le_total 1 t with h' | h'
  · exact j.congr hy (fun _ ↦ (interp_of_one_le _ _ h').symm)
  refine j.point hx hy hd (H.smul_mem t hd) (fun _ ↦ rfl) (fun _ ↦ ?_) (fun _ ↦ ?_)
  · rw [dist_comm, dist_interp_left _ _ h h']; rfl
  rw [dist_interp_right _ _ h h', Pi.smul_apply, smul_eq_mul]
  ring

/-- Heating for harmonic duration along a good static ray. -/
lemma ray_var (ξ : Tits (State G A))
    (hx : j.good x)
    (hb : (fun s ↦ ξ.busemann 0 (x s)) ∈ H)
    {t : Ω → ℝ} (ht : t ∈ H) (ht0 : ∀ s, 0 ≤ t s) :
    j.good (fun s ↦ ξ.ray (x s) (t s)) := by
  obtain ⟨R, hR⟩ := (j.bounded_mem ht).upper
  let S := max 0 R
  have hS : 0 ≤ S := le_max_left _ _
  have d (a : State G A) (u : ℝ) (hu : 0 ≤ u) :
      dist a (ξ.ray a u) = dist ξ 0 * u := by
    rw [dist_comm, mul_comm]
    simpa only [Tits.ray_zero, sub_zero, abs_of_nonneg hu] using ξ.dist_ray a hu le_rfl
  refine j.point hx (j.ray ξ hx hb S hS) (j.const_mem (dist ξ 0 * S))
    (H.smul_mem (dist ξ 0) ht) (fun _ ↦ d _ _ hS) (fun s ↦ d _ _ (ht0 s)) (fun s ↦ ?_)
  have h : 0 ≤ S - t s := sub_nonneg.mpr ((hR s).trans (le_max_right _ _))
  rw [dist_comm, Tits.dist_ray _ _ hS (ht0 s), abs_of_nonneg h, Pi.smul_apply, smul_eq_mul]
  ring

end JAction

end OAI.NumberTheory.Langlands.EN
