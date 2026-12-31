module

public import OAI.NumberTheory.Langlands.CAT0Projection
public import Mathlib.Topology.MetricSpace.Bounded
import OAI.NumberTheory.Langlands.CAT0ConvexMinimization
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.LinearCombination

/-!
# Circumcenters and fixed points
-/

public section

open Bornology Filter
open scoped Topology

namespace OAI.Geometry.Langlands

open NumberTheory.Langlands

variable {X : Type*} [MetricSpace X] [CAT0 X] [CompleteSpace X] {s : Set X}

private lemma center_exists (hne : s.Nonempty) (hs : IsBounded s) :
    ∃ c r, (∀ x ∈ s, dist c x ^ 2 ≤ r) ∧
      ∀ p a, (∀ x ∈ s, dist p x ^ 2 ≤ a) → r + dist c p ^ 2 ≤ a := by
  obtain ⟨o, ho⟩ := hne
  obtain ⟨R, hR⟩ := hs.subset_closedBall o
  let P := fun c r => ∀ x ∈ s, dist c x ^ 2 ≤ r
  have h : StrongGeoLevels 1 P := by
    intro c a hca d b hdb t ht ht'
    refine ⟨_, fun x hx => ?_, le_rfl⟩
    have := sub_nonneg.mpr ht'
    linear_combination dist_interp_sq_le c d x ht ht' + (1 - t) * hca x hx + t * hdb x hx
  have hne : ∃ c r, P c r :=
    ⟨o, R ^ 2, fun x hx => by rw [dist_comm]; exact pow_le_pow_left₀ dist_nonneg (hR hx) 2⟩
  have hc : ∀ (u : ℕ → X) (a : ℕ → ℝ) (m : ℝ), (∀ n, P (u n) (a n)) →
      CauchySeq u → Tendsto a atTop (𝓝 m) → ∃ y b, P y b ∧ b ≤ m := by
    intro u a m ha hu ht
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hu
    exact ⟨y, m, fun x hx => le_of_tendsto_of_tendsto'
      ((hy.dist tendsto_const_nhds).pow 2) ht (fun n => ha n x hx), le_rfl⟩
  simpa only [P, one_mul] using h.exists_min zero_lt_one hne
    ⟨0, fun _ _ h => (sq_nonneg _).trans (h o ho)⟩ hc

variable [Nonempty X]

lemma geoCenter_bound (hne : s.Nonempty) (hs : IsBounded s) :
    ∀ (p : X) r, (∀ x ∈ s, dist p x ^ 2 ≤ r) →
      ∀ x ∈ s, dist (geoCenter s) x ^ 2 + dist (geoCenter s) p ^ 2 ≤ r := by
  obtain ⟨c, r, hr, hc⟩ := center_exists hne hs
  exact @Classical.epsilon_spec X
    (fun c => ∀ (p : X) r, (∀ x ∈ s, dist p x ^ 2 ≤ r) →
      ∀ x ∈ s, dist c x ^ 2 + dist c p ^ 2 ≤ r)
    ⟨c, fun p a h x hx => (add_le_add_left (hr x hx) _).trans (hc p a h)⟩

lemma geoCenter_exists_sqRadius (hne : s.Nonempty) (hs : IsBounded s) :
    ∃ r, (∀ x ∈ s, dist (geoCenter s) x ^ 2 ≤ r) ∧
      ∀ p a, (∀ x ∈ s, dist p x ^ 2 ≤ a) → r + dist (geoCenter s) p ^ 2 ≤ a := by
  obtain ⟨c, r, hr, hc⟩ := center_exists hne hs
  have hle (x) (hx : x ∈ s) : dist (geoCenter s) x ^ 2 ≤ r :=
    (le_add_of_nonneg_right (sq_nonneg _)).trans (geoCenter_bound hne hs c r hr x hx)
  have he : c = geoCenter s := by
    rw [← dist_eq_zero, ← sq_eq_zero_iff]
    apply le_antisymm _ (sq_nonneg _)
    linear_combination hc (geoCenter s) r hle
  subst c
  exact ⟨_, hr, hc⟩

lemma eq_geoCenter (hne : s.Nonempty) (hs : IsBounded s) (p : X)
    (hp : ∀ x ∈ s, ∃ y ∈ s, dist p x ≤ dist (geoCenter s) y) :
    p = geoCenter s := by
  obtain ⟨r, hr, hc⟩ := geoCenter_exists_sqRadius hne hs
  have h (x) (hx : x ∈ s) : dist p x ^ 2 ≤ r := by
    obtain ⟨y, hy, hd⟩ := hp x hx
    exact (pow_le_pow_left₀ dist_nonneg hd 2).trans (hr y hy)
  rw [← dist_eq_zero, dist_comm, ← sq_eq_zero_iff]
  apply le_antisymm _ (sq_nonneg _)
  linear_combination hc p r h

/-- In particular the center is fixed by isometries preserving s (both ways). -/
lemma geoCenter_fixed (hne : s.Nonempty) (hs : IsBounded s) (f : X → X)
    (hf : ∀ x y, dist (f x) (f y) ≤ dist x y) (hsurj : s ⊆ f '' s) :
    f (geoCenter s) = geoCenter s := by
  apply eq_geoCenter hne hs
  intro x hx
  obtain ⟨y, hy, rfl⟩ := hsurj hx
  exact ⟨y, hy, hf _ _⟩

lemma geoCenter_mem (hne : s.Nonempty) (hs : IsBounded s) {t : Set X} (ht : GeoConvex t)
    (hc : IsClosed t) (hsub : s ⊆ t) : geoCenter s ∈ t := by
  have hp := ht.isGeoProj hc.isComplete (hne.mono hsub)
  have he : geoProj t (geoCenter s) = geoCenter s := by
    apply eq_geoCenter hne hs
    intro x hx
    refine ⟨x, hx, ?_⟩
    simpa only [geoProj_of_mem (hsub hx)] using (hp (geoCenter s)).dist_le (hp x)
  exact he ▸ (hp (geoCenter s)).mem

end OAI.Geometry.Langlands
