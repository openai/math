module

public import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Fine
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic

/-!
# Fine gauges

Normalized seminorms, measuring degree per unit rank on an event.
We isolate the numerical hypotheses for coarse-to-fine propagation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C12

open scoped Quaternion

variable {a : ℕ} {I : Type} [Fintype I] {Z : Type*} {s : Z → ℍ} {S : FrameSet a I}

structure Gauges (S : FrameSet a I) (Z : Type*) where
  weight : Set S.Fine → ℝ
  mass : Set (S.Fine × S.Fine) → ℝ
  unary : Setting Z → Set S.Fine → Seminorm ℝ (I → ℝ)
  pair : Setting Z → Setting Z → Set (S.Fine × S.Fine) → Seminorm ℝ ((I → ℝ) × (I → ℝ))

namespace Gauges

variable (g : Gauges S Z)

structure Thick (J : Set S.Fine) : Prop where
  meas : MeasurableSet J
  pos : 0 < g.weight J

def deg (ρ τ : Setting Z) (E : Set (S.Fine × S.Fine)) (x y : I → ℝ) : ℝ :=
  g.mass E * g.pair ρ τ E (x,y) ^ 2

structure Sound (s : Z → ℍ) : Prop where
  ne (t) : s t ≠ 0
  full : g.Thick Set.univ
  mass_nonneg (E) : 0 ≤ g.mass E
  mass_rect {J K} : MeasurableSet J → MeasurableSet K →
    g.mass (J ×ˢ K) = g.weight J * g.weight K
  mass_add {E F} : MeasurableSet E → MeasurableSet F → Disjoint E F →
    g.mass (E ∪ F) = g.mass E + g.mass F
  deg_add (ρ τ) {E F} : MeasurableSet E → MeasurableSet F → Disjoint E F → ∀ x y,
    g.deg ρ τ (E ∪ F) x y = g.deg ρ τ E x y + g.deg ρ τ F x y
  left (ρ τ) {J K} : g.Thick J → g.Thick K → ∀ x,
    g.pair ρ τ (J ×ˢ K) (x,0) = g.unary ρ J x
  right (ρ τ) {J K} : g.Thick J → g.Thick K → ∀ y,
    g.pair ρ τ (J ×ˢ K) (0,y) = g.unary τ K y
  coarse (ρ τ : Setting Z) {H : Set S.PairVal} (hH : MeasurableSet H)
      (x y : I → ℝ) {b} (hb : 0 ≤ b)
      (h : ∀ p ∈ H, ‖S.pairRead (ρ.val s) (τ.val s) p x y‖ ≤ b) :
    g.deg ρ τ (S.rough ⁻¹' H) x y ≤ g.mass (S.rough ⁻¹' H) * b ^ 2

/-- The desired uniform bound on the finer rectangle events. -/
structure FineBound (s : Z → ℍ) (R : ℝ) : Prop where
  nonneg : 0 ≤ R
  bound (ρ τ : Setting Z) {J K} (hJ : g.Thick J) (hK : g.Thick K)
      (x y : I → ℝ) {b} (hb : 0 ≤ b)
      (h : ∀ l ∈ J, ∀ k ∈ K, ‖S.read (ρ.val s) l x + S.read (τ.val s) k y‖ ≤ b) :
    g.pair ρ τ (J ×ˢ K) (x,y) ≤ R * b

structure Score (s : Z → ℍ) (R : ℝ) (σ : QCol (Fin a) → ℝ) : Prop where
  continuous : Continuous σ
  nonneg (v) : 0 ≤ σ v
  scale {r : ℝ} : 0 < r → ∀ v, σ (r • v) = r * σ v
  approx (ρ : Setting Z) {J} (hJ : g.Thick J) (x : I → ℝ)
      (v : QCol (Fin a)) {δ} (hδ : 0 ≤ δ)
      (h : ∀ l ∈ J, ‖S.read (ρ.val s) l x - v‖ ≤ δ) :
    |g.unary ρ J x - σ v| ≤ R * δ

namespace Sound

variable {g} (hg : g.Sound s) {J K : Set S.Fine} {E F : Set (S.Fine × S.Fine)}
include hg

lemma deg_nonneg (ρ τ : Setting Z) (E) (x y : I → ℝ) :
    0 ≤ g.deg ρ τ E x y :=
  mul_nonneg (hg.mass_nonneg E) (sq_nonneg _)

lemma deg_mono (ρ τ : Setting Z) (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hle : E ⊆ F) (x y : I → ℝ) : g.deg ρ τ E x y ≤ g.deg ρ τ F x y := by
  rw [← Set.union_sdiff_cancel hle, hg.deg_add ρ τ hE (hF.diff hE) Set.disjoint_sdiff_right]
  exact le_add_of_nonneg_right (hg.deg_nonneg ..)

lemma mass_pos (hJ : g.Thick J) (hK : g.Thick K) : 0 < g.mass (J ×ˢ K) := by
  rw [hg.mass_rect hJ.meas hK.meas]
  exact mul_pos hJ.pos hK.pos

lemma mass_empty : g.mass ∅ = 0 := by
  simpa using (hg.mass_add .empty .empty (by simp)).symm

lemma nonempty (hJ : g.Thick J) : J.Nonempty := by
  by_contra! he
  have h := hg.mass_pos hJ hJ
  rw [he, Set.empty_prod, hg.mass_empty] at h
  exact lt_irrefl _ h

end Sound
end Gauges
end OAI.NumberTheory.BSD.RADCOM.C12
