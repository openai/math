module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Sections
public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Ring

/-! # Width polynomial algebra -/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse

open Section Filter Topology

lemma polar_comm (u v) : polar u v = polar v u := by unfold polar; ring

lemma polar_eq (i) (u v) : polar u v = u i * v (!i) + u (!i) * v i := by
  cases i
  · rfl
  · exact add_comm ..

lemma polar_self (u) : polar u u = 2 * quad u := by unfold polar quad; ring

lemma polar_zero (u) : polar u 0 = 0 := by simp [polar]
lemma zero_polar (u) : polar 0 u = 0 := by simp [polar]

lemma polar_add (u v w) : polar u (v + w) = polar u v + polar u w := by simp [polar]; ring
lemma add_polar (u v w) : polar (u + v) w = polar u w + polar v w := by simp [polar]; ring

lemma polar_sub (u v w) : polar u (v - w) = polar u v - polar u w := by simp [polar]; ring
lemma sub_polar (u v w) : polar (u - v) w = polar u w - polar v w := by simp [polar]; ring

lemma polar_neg (u v) : polar u (-v) = -polar u v := by simp [polar]; ring
lemma neg_polar (u v) : polar (-u) v = -polar u v := by simp [polar]; ring

lemma polar_smul (u) (a : ℝ) (v) : polar u (a • v) = a * polar u v := by simp [polar]; ring
lemma smul_polar (a : ℝ) (u v) : polar (a • u) v = a * polar u v := by simp [polar]; ring

lemma polar_nonneg {u v : Width} (hu : 0 ≤ u) (hv : 0 ≤ v) : 0 ≤ polar u v :=
  add_nonneg (mul_nonneg (hu _) (hv _)) (mul_nonneg (hu _) (hv _))

lemma polar_mono_left {u v w : Width} (hw : 0 ≤ w) (h : u ≤ v) : polar u w ≤ polar v w :=
  add_le_add (mul_le_mul_of_nonneg_right (h _) (hw _)) (mul_le_mul_of_nonneg_right (h _) (hw _))

lemma polar_mono_right {u v w : Width} (hw : 0 ≤ w) (h : u ≤ v) : polar w u ≤ polar w v := by
  rw [polar_comm, polar_comm w]; exact polar_mono_left hw h

lemma quad_zero : quad 0 = 0 := by simp [quad]

lemma quad_add (u v) : quad (u + v) = quad u + quad v + polar u v := by simp [quad, polar]; ring

lemma quad_sub (u v) : quad (u - v) = quad u + quad v - polar u v := by simp [quad, polar]; ring

lemma quad_neg (u) : quad (-u) = quad u := by simp [quad]

lemma quad_smul (a : ℝ) (u) : quad (a • u) = a ^ 2 * quad u := by simp [quad]; ring

lemma quad_nonneg {u : Width} (hu : 0 ≤ u) : 0 ≤ quad u :=
  mul_nonneg (hu _) (hu _)

lemma vol_eq_quad {u : Width} (hu : 0 ≤ u) : vol u = quad u := by
  change ∀ i, 0 ≤ u i at hu
  rw [vol, max_eq_left (hu _), max_eq_left (hu _), quad]

variable {α : Type*} {l : Filter α} {f g : α → Width} {u v : Width}

lemma tendsto_polar (hf : Tendsto f l (𝓝 u)) (hg : Tendsto g l (𝓝 v)) :
    Tendsto (fun i => polar (f i) (g i)) l (𝓝 (polar u v)) := by
  rw [tendsto_pi_nhds] at hf hg
  exact ((hf _).mul (hg _)).add ((hf _).mul (hg _))

lemma tendsto_quad (hf : Tendsto f l (𝓝 u)) :
    Tendsto (fun i => quad (f i)) l (𝓝 (quad u)) := by
  rw [tendsto_pi_nhds] at hf
  exact (hf _).mul (hf _)

end OAI.NumberTheory.Langlands.BlochKato.Transverse
