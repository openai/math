/-
The original formalization records similarities to the sources cited below.
Their notices are reproduced here.

Mathlib.Analysis.BoxIntegral.Basic
Copyright (c) 2021 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
-/

module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.Arc.Series
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.TransportLaws

/-!
# Representability input data via the core, including transport
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open Function PowerSeries

variable {K R L : Type*} [Field K] [CommRing R] [Algebra K R] [Field L]

namespace Loop

variable (d : Loop K R L)

variable [IsDomain R] [CharZero L]

/-- Representability via a function of differential-finite type. -/
structure Post (f : K⟦X⟧) (x : R) : Prop extends Rep d f x where
  core : x ∈ d.spin

lemma post_C (a : K) : d.Post (C a) (algebraMap K R a) :=
  ⟨d.rep_C a, d.spin.algebraMap_mem a⟩
lemma post_X : d.Post X d.s := ⟨d.rep_X, d.spin_s⟩
lemma post_zero : d.Post 0 0 := ⟨d.rep_zero, d.spin.zero_mem⟩
lemma post_one : d.Post 1 1 := ⟨d.rep_one, d.spin.one_mem⟩

namespace Post

variable {d} {f g : K⟦X⟧} {x y : R}

lemma add (h : d.Post f x) (j : d.Post g y) : d.Post (f + g) (x + y) :=
  ⟨h.toRep.add j.toRep, d.spin.add_mem h.core j.core⟩
lemma mul (h : d.Post f x) (j : d.Post g y) : d.Post (f * g) (x * y) :=
  ⟨h.toRep.mul j.toRep, d.spin.mul_mem h.core j.core⟩
lemma neg (h : d.Post f x) : d.Post (-f) (-x) := by
  simpa using (d.post_C (-1)).mul h

lemma deriv (h : d.Post f x) : d.Post (derivative (R := K) f) (d.D x) :=
  ⟨h.toRep.D, d.spin_D h.core⟩

lemma inv (h : d.Post f x) (hg : f*g = 1) (hy : x*y = 1) : d.Post g y :=
  have hf : f ≠ 0 := by rintro rfl; simp at hg
  ⟨h.toRep.sat hf (by rw [hg,hy]; exact d.rep_one), d.spin_mul_eq_one h.core hy⟩

lemma sum {ι : Type*} {s : Finset ι} (a : ι → K⟦X⟧) (b : ι → R)
    (h : ∀ i ∈ s, d.Post (a i) (b i)) :
    d.Post (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using d.post_zero
  | @insert _ _ hn ih =>
    simp only [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hn, Finset.sum_insert hn]
    exact h.1.add (ih h.2)

end Post

open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

lemma post_ode {ι : Type*} [Fintype ι]
    (B Y : Matrix ι ι K⟦X⟧) (b y : Matrix ι ι R)
    (h : ∀ i j, d.Post (B i j) (b i j))
    (hi : y.map d.ev = (Y.map constantCoeff).map d.σ)
    (hf : Y.map (derivative (R := K)) = Y * B)
    (ha : y.map d.D = y * b)
    (i j : ι) : d.Post (Y i j) (y i j) := by
  have hy := d.spin_ode b y (fun r s => (h r s).core)
    (fun _ _ => congr_fun (congr_fun ha _) _) i j

  refine ⟨⟨d.le_sheen hy, ?_⟩, hy⟩
  have hb : b.map d.ts = B.map (map d.σ) :=
    Matrix.ext fun r s => (h r s).ts
  suffices e : y.map d.ts = Y.map (map d.σ) from congr_fun (congr_fun e i) j
  refine IVP.unique (B := b.map d.ts) ?_ ?_ ?_
  · rw [← Matrix.map_mul, ← ha]
    exact Matrix.ext fun _ _ => (d.ts_D _).symm
  · rw [hb, ← Matrix.map_mul, ← hf]
    exact Matrix.ext fun r s => derivative_map d.σ (Y r s)
  · ext r s
    simp only [Matrix.map_apply, const_ts]
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map,
      coeff_zero_eq_constantCoeff_apply]
    exact congr_fun (congr_fun hi r) s

end Loop

end OAI.AlgebraicGeometry.ZilberPink.Availability
