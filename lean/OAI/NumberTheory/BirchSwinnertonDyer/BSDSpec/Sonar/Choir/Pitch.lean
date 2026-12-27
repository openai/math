module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Blur.SonarBlur
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic


set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Choir

open Set MeasureTheory Filter
open scoped Topology
open scoped ContDiff

/-- Fixed once and for all (including when varying the scales `L,w`). -/
structure Profile where
  /-- The band-limited Schwartz function `P`. -/
  p : SchwartzMap ℝ ℝ
  p_even : Function.Even p
  p_norm : ∫ t : ℝ, p t ^ 2 = 1
  band (ξ : ℝ) : 1/16 < |ξ| →
    ∫ t : ℝ, Complex.exp (-Complex.I * t * ξ) * p t = 0
  /-- The smooth density to be scaled to `[-h/8,h/8]`. -/
  bump : ℝ → ℝ
  bump_even : Function.Even bump
  smooth : ContDiff ℝ ∞ bump
  nonneg (t) : 0 ≤ bump t
  density : ∫ t, bump t = 1
  vanishes (t) : 1 < |t| → bump t = 0

structure Pitch where
  L : ℝ
  w : ℝ

variable (P : Profile) (q : Pitch)

namespace Pitch

def D : ℝ := q.w * q.L
def h : ℝ := q.L / 16
def k : ℕ := ⌊q.D / 10000⌋₊
def range : Set ℝ := Icc q.L (2*q.L)

structure Valid : Prop where
  L : 2 ≤ q.L
  w_pos : 0 < q.w
  w_le : q.w ≤ 1
  large : 60000 ≤ q.D

/-- No regularity needed. Ignore values off the closed left half-plane. -/
def Taper (B : ℝ) (χ : ℂ → ℝ) : Prop :=
  ∀ z : ℂ, z.re ≤ 0 →
    χ z ∈ Icc 0 1 ∧
    (χ z ≠ 0 → -(B/q.L) ≤ z.re ∧ |z.im| ≤ q.w) ∧
    (-(B/(2*q.L)) ≤ z.re → |z.im| ≤ q.w/2 → χ z = 1)

/-- The particular product of linear cutoffs. -/
def tent (B : ℝ) (z : ℂ) : ℝ :=
  min 1 (max 0 (2 + 2*q.L*z.re/B)) * min 1 (max 0 (2 - 2*|z.im|/q.w))

end Pitch

def density (t : ℝ) : ℝ := (8/q.h) * P.bump (8/q.h*t)

def core (t : ℝ) : ℝ := ∫ u in -(q.h/2)..(q.h/2), density P q (t+u)

def V : ℝ → ℝ := Blur.mist (q.h/(8*q.k)) q.k (core P q)

def raw (t : ℝ) : ℝ := Real.sqrt q.w * P.p (q.w*t) * V P q t

def gain : ℝ := (Real.sqrt (∫ t, raw P q t ^ 2))⁻¹

def psi (t : ℝ) : ℝ := gain P q * raw P q t

def K (u : ℝ) (z : ℂ) : ℂ :=
  (∫ s : ℝ, Complex.exp (z*s) * psi P q (s-u)) / Real.sqrt q.L

def overlap (u v : ℝ) : ℝ :=
  (∫ s, s * psi P q (s-u) * psi P q (s-v)) / q.L

structure KernelLaws : Prop where
  exists_profile : Nonempty Profile
  tent {q : Pitch} (hq : q.Valid) {B : ℝ} : 1 ≤ B →
    q.Taper B (q.tent B) ∧ Continuous (q.tent B)
  time (P : Profile) {q : Pitch} (hq : q.Valid) :
    ContDiff ℝ ∞ (psi P q) ∧ Function.Even (psi P q) ∧
    (∫ t, psi P q t ^ 2) = 1 ∧
    ∀ t, q.h < |t| → psi P q t = 0
  diagonal (P : Profile) {q : Pitch} (hq : q.Valid) (u : ℝ) :
    overlap P q u u = u/q.L
  decay (P : Profile) (j : ℕ) :
    ∃ C : ℝ, ∀ q : Pitch, q.Valid →
      ∀ u ∈ q.range, ∀ v ∈ q.range,
      |overlap P q u v| ≤ C / (1+q.w*|u-v|)^j

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Choir
