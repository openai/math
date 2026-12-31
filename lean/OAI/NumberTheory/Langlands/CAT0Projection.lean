module

public import OAI.NumberTheory.Langlands.CenterDefs
public import OAI.NumberTheory.Langlands.ConvexSet
import OAI.NumberTheory.Langlands.CAT0ConvexMinimization
import OAI.NumberTheory.Langlands.CAT0FourPointComparison
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.LinearCombination

/-!
# Projection

As in Paper 7 wave-spaces: projection onto a nonempty complete convex
set exists, satisfies the obtuse inequality, and is nonexpanding.
-/

public section

namespace OAI.NumberTheory.Langlands

section

variable {X : Type*} [PseudoMetricSpace X] {s : Set X} {x y p q : X}

lemma IsGeoProj.min (hp : IsGeoProj s x p) (hy : y ∈ s) : dist x p ≤ dist x y := by
  apply le_of_sq_le_sq _ dist_nonneg
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans (hp.obtuse y hy)

lemma isGeoProj_self (hx : x ∈ s) : IsGeoProj s x x := ⟨hx, by simp⟩

lemma IsGeoProj.exists_geoProj (hp : IsGeoProj s x p) : IsGeoProj s x (geoProj s x) :=
  Classical.epsilon_spec ⟨p, hp⟩

variable [CAT0 X]

lemma IsGeoProj.dist_le (hp : IsGeoProj s x p) (hq : IsGeoProj s y q) :
    dist p q ≤ dist x y := by
  rcases (dist_nonneg (x := p) (y := q)).eq_or_lt with hz | hz
  · exact hz ▸ dist_nonneg
  have he := hq.obtuse p hp.mem
  rw [dist_comm q p] at he
  apply (mul_le_mul_iff_right₀ hz).mp
  linear_combination (hp.obtuse q hq.mem + he + CAT0.quadrilateral x y p q) / 2

lemma isGeoProj_of_min (hs : GeoConvex s) (hp : p ∈ s) (he : ∀ y ∈ s, dist x p ≤ dist x y) :
    IsGeoProj s x p := by
  refine ⟨hp, fun y hy => ?_⟩
  simpa only [one_mul] using (hs.strong_dist_sq x).gap hp
    (fun z hz => pow_le_pow_left₀ dist_nonneg (he z hz) 2) y hy

lemma GeoConvex.isGeoProj (hs : GeoConvex s) (hc : IsComplete s) (hne : s.Nonempty) (x : X) :
    IsGeoProj s x (geoProj s x) := by
  obtain ⟨p, hp, h⟩ := (hs.strong_dist_sq x).exists_min zero_lt_one hc hne
    ((continuous_const.dist continuous_id).pow 2).continuousOn ⟨0, fun _ _ => sq_nonneg _⟩
  have : IsGeoProj s x p := ⟨hp, by simpa only [one_mul] using h⟩
  exact this.exists_geoProj

lemma GeoConvex.lipschitz_geoProj (hs : GeoConvex s) (hc : IsComplete s) (hne : s.Nonempty) :
    LipschitzWith 1 (geoProj s) :=
  .of_dist_le_mul (fun x y => by
    simpa using (hs.isGeoProj hc hne x).dist_le (hs.isGeoProj hc hne y))

end

variable {X : Type*} [MetricSpace X] {s : Set X} {x p q : X}

lemma IsGeoProj.unique (hp : IsGeoProj s x p) (hq : IsGeoProj s x q) : p = q := by
  rw [← dist_eq_zero, ← sq_eq_zero_iff]
  apply le_antisymm _ (sq_nonneg _)
  linear_combination hp.obtuse q hq.mem + pow_le_pow_left₀ dist_nonneg (hq.min hp.mem) 2

lemma IsGeoProj.eq (hp : IsGeoProj s x p) : p = geoProj s x := hp.unique hp.exists_geoProj

lemma geoProj_of_mem (hx : x ∈ s) : geoProj s x = x := (isGeoProj_self hx).eq.symm

/-- If a map fixes x, takes s to itself, and does not expand the distance to x,
it fixes the projection. -/
lemma IsGeoProj.fixed (hp : IsGeoProj s x p) (f : X → X) (h : f p ∈ s)
    (hd : dist x (f p) ≤ dist x p) : f p = p := by
  rw [← dist_eq_zero, dist_comm, ← sq_eq_zero_iff]
  apply le_antisymm _ (sq_nonneg _)
  linear_combination hp.obtuse _ h + pow_le_pow_left₀ dist_nonneg hd 2

end OAI.NumberTheory.Langlands
