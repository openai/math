module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ProLattice.Convex
public import OAI.NumberTheory.Langlands.BlochKato.TP.TanShift.Shift
public import Mathlib.LinearAlgebra.Quotient.Basic

/-! # Scaled tangent and lattice embedding -/

@[expose] public section

noncomputable section
open Set Filter
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace ProLattice

variable {E : Point}
variable {X : Type} [AddCommGroup X] [Module E.R X]
variable {Y : Type} [AddCommGroup Y] [Module E.R Y]

variable (A : ProLattice E X) (B : ProLattice E Y) (T : TanShift E)

def scale (i : ℕ) : ℕ := 2^i

lemma scale_one (i : ℕ) : 1 ≤ (scale i : ℝ) := by
  exact_mod_cast one_le_pow₀ (by decide : 1 ≤ 2) (n := i)

lemma scale_square_one (i : ℕ) : 1 ≤ (scale i : ℝ)^2 := one_le_pow₀ (scale_one i)

/-- Convexified gauge at the tangent scale. -/
def micro (r : ℝ) (i : ℕ) : Set X :=
  A.convexify ((scale i : ℝ)^2) (r * scale i)

/-- All genuine tight radii, on the copied ambient space. -/
def tight (r : ℝ) : Set (T.copy X) :=
  {x | ∀ t : ℝ, r < t → x ∈ T.set (A.micro t)}

lemma tight_zero {r : ℝ} (hr : 0 ≤ r) : 0 ∈ A.tight T r := by
  intro t ht
  rw [T.mem_set]
  filter_upwards [T.rep_zero (X := fun _ => X)] with ω h
  rw [h]
  exact A.cv_zero _ (mul_nonneg (hr.trans ht.le) (Nat.cast_nonneg _))

lemma tight_stable (r : ℝ) : T.target.Stable (A.tight T r) := by
  intro m x hx t ht
  have h : T.target.Stable (T.set (A.micro t)) :=
    T.stable_set (Eventually.of_forall fun i => A.cv_stable _ (scale_square_one i) _)
  exact h m (hx t ht)

lemma tight_add {x y : T.copy X} {r s : ℝ} (hx : x ∈ A.tight T r) (hy : y ∈ A.tight T s) :
    x+y ∈ A.tight T (r+s) := by
  intro t ht
  obtain ⟨u,hu,h⟩ := exists_between (show r < t - s by linarith)
  have hv : s < t - u := by linarith
  rw [T.mem_set]
  filter_upwards [T.rep_add x y, T.mem_set.mp (hx u hu), T.mem_set.mp (hy (t-u) hv)]
    with ω e a b
  rw [e]
  unfold micro at *
  rw [← add_sub_cancel u t, add_mul]
  exact A.cv_add _ a b

lemma tight_neg {x : T.copy X} {r} (hx : x ∈ A.tight T r) : -x ∈ A.tight T r := by
  intro t ht
  rw [T.mem_set]
  filter_upwards [T.rep_neg x, T.mem_set.mp (hx t ht)] with ω e a
  rw [e]
  exact A.cv_neg _ a

/-- The subgroup of infinitesimals. -/
def tiny : Submodule T.target.R (T.copy X) :=
  Point.Stable.submodule (by exact A.tight_stable T 0) (A.tight_zero T le_rfl) (by
    intro x hx y hy
    simpa only [sub_eq_add_neg, add_zero] using A.tight_add T hx (A.tight_neg T hy))

/-- Ambient tangent. -/
def Fiber : Type :=
  T.copy X ⧸ A.tiny T

instance : AddCommGroup (A.Fiber T) := inferInstanceAs (AddCommGroup (_ ⧸ _))

instance : Module T.target.R (A.Fiber T) := inferInstanceAs (Module _ (_ ⧸ _))

def proj : T.copy X →ₗ[T.target.R] A.Fiber T :=
  (A.tiny T).mkQ

lemma proj_surjective : Function.Surjective (A.proj T) := (A.tiny T).mkQ_surjective

lemma proj_zero {x} : A.proj T x = 0 ↔ x ∈ A.tight T 0 :=
  Submodule.Quotient.mk_eq_zero (A.tiny T)

def weight (X : Type) [AddCommGroup X] [Module E.R X] :
    T.copy X →ₗ[T.target.R] T.copy X :=
  T.lin fun i => scale i • LinearMap.id

lemma rep_weight (x : T.copy X) :
    ∀ᶠ ω in T.env, T.rep (weight T X x) ω = scale (T.idx ω) • T.rep x ω :=
  T.rep_lin (fun i => scale i • LinearMap.id) _

/-- Lattice embedding. -/
def lat : T.copy X →ₗ[T.target.R] A.Fiber T :=
  A.proj T ∘ₗ weight T X

open scoped Classical in
/-- Tangent map (junk if not well-defined; later we prove that
`Lip` suffices). -/
def map (f : X →ₗ[E.R] Y) : A.Fiber T →ₗ[T.target.R] B.Fiber T :=
  if h : A.tiny T ≤ (B.tiny T).comap (T.extend f)
  then (A.tiny T).mapQ (B.tiny T) (T.extend f) h
  else 0

lemma map_proj_of_le (f : X →ₗ[E.R] Y) (h : A.tiny T ≤ (B.tiny T).comap (T.extend f))
    (x : T.copy X) :
    A.map B T f (A.proj T x) = B.proj T (T.extend f x) := by
  erw [map, dite_eq_left h]
  exact (A.tiny T).mapQ_apply (B.tiny T) (T.extend f) x

/-- Radius-`r` ball. -/
def disk (r : ℝ) : Set (A.Fiber T) :=
  A.proj T '' A.tight T r

end ProLattice
end OAI.NumberTheory.Langlands.BlochKato.TP
