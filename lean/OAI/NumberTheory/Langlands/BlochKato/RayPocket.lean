module

public import OAI.NumberTheory.Langlands.CAT0BusemannCocycles
public import OAI.NumberTheory.Langlands.CAT0Projection
import OAI.NumberTheory.Langlands.CAT0Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Algebra.Order.Field

/-!
# Rays in a convex hull by bounded specialization loss

Used to include combined fee directions without asserting any particular
compactness of lenses. To show a ray lies in a closed convex set,
it suffices that projecting that ray incurs a **bounded** Busemann loss.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open _root_.Filter Topology
variable {X : Type} [MetricSpace X] [CAT0 X]
  {o x : X} {S : Set X} {ξ : Tits X}

/-- A convex set containing the whole ray in ξ improves its pairing
under projection. -/
theorem proj_buse (hp : IsGeoProj S x (geoProj S x))
    (hr : ∀ t, 0 ≤ t → ξ.ray o t ∈ S) :
    ξ.busemann o (geoProj S x) ≤ ξ.busemann o x := by
  apply le_of_tendsto_of_tendsto (ξ.tendsto_Q o _) (ξ.tendsto_Q o _)
  filter_upwards [eventually_gt_atTop 0] with t ht
  have d := hp.dist_le (isGeoProj_self (hr t ht.le))
  unfold Tits.Q
  gcongr

private theorem proj_loss {L t : ℝ} (ho : o ∈ S)
    (hp : IsGeoProj S (ξ.ray o t) (geoProj S (ξ.ray o t))) (ht : 0 ≤ t)
    (hle : ξ.busemann o (geoProj S (ξ.ray o t)) ≤ ξ.busemann o (ξ.ray o t) + L) :
    dist (ξ.ray o t) (geoProj S (ξ.ray o t)) ^ 2 ≤ 2 * t * L := by
  apply (ξ.dist_ray_sq_le o _ ht).trans
  have d := (isGeoProj_self ho).dist_le hp
  have r : dist o (ξ.ray o t) = t * dist ξ 0 := by
    simpa [abs_of_nonneg ht] using ξ.dist_ray o le_rfl ht
  rw [ξ.busemann_ray o ht] at hle
  rw [r] at d
  linear_combination (2*t) * hle + pow_le_pow_left₀ dist_nonneg d 2

theorem inside_of_loss (co : GeoConvex S) (cl : IsComplete S) (ho : o ∈ S) (L : ℝ)
    (loss : ∀ t, 0 ≤ t →
      ξ.busemann o (geoProj S (ξ.ray o t)) ≤ ξ.busemann o (ξ.ray o t) + L)
    (s : ℝ) (hs : 0 ≤ s) : ξ.ray o s ∈ S := by
  have hp := co.isGeoProj cl ⟨o,ho⟩
  have h : dist (ξ.ray o s) (geoProj S (ξ.ray o s)) ^ 2 ≤ 0 := by
    apply ge_of_tendsto (tendsto_const_nhds (x := 2 * s^2 * L) |>.div_atTop tendsto_id)
    filter_upwards [eventually_gt_atTop s] with t ht
    have h0 := lt_of_le_of_lt hs ht
    have i := div_nonneg hs h0.le
    have j : s/t ≤ 1 := (div_le_one h0).mpr ht.le
    have d := dist_interp_interp_le o (ξ.ray o t) o (geoProj S (ξ.ray o t)) i j
    rw [ξ.interp_ray_div o hs ht.le, dist_self, mul_zero, zero_add] at d
    have p := (hp (ξ.ray o s)).min (co ho (hp (ξ.ray o t)).mem i j)
    apply (pow_le_pow_left₀ dist_nonneg (p.trans d) 2).trans
    rw [mul_pow]
    apply (mul_le_mul_of_nonneg_left
      (proj_loss ho (hp _) h0.le (loss _ h0.le)) (sq_nonneg _)).trans
    dsimp
    apply le_of_eq
    field_simp
  rw [dist_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _)))]
  exact (hp _).mem

/-- Sign pattern: a prospective sum ξ satisfies a uniform
superiority estimate for negative Busemann functions, and equality
along its own ray (or even reverse inequality there). The rays in
the sum are already in the hull. -/
theorem inside_pair (co : GeoConvex S) (cl : IsComplete S) (ho : o ∈ S)
    {η ζ : Tits X} (L : ℝ)
    (iη : ∀ t, 0 ≤ t → η.ray o t ∈ S) (iζ : ∀ t, 0 ≤ t → ζ.ray o t ∈ S)
    (low : ∀ p ∈ S, ξ.busemann o p ≤ η.busemann o p + ζ.busemann o p + L)
    (high : ∀ t, 0 ≤ t →
      η.busemann o (ξ.ray o t) + ζ.busemann o (ξ.ray o t) ≤ ξ.busemann o (ξ.ray o t)) :
    ∀ t, 0 ≤ t → ξ.ray o t ∈ S := by
  apply inside_of_loss co cl ho L
  intro t ht
  have h := co.isGeoProj cl ⟨o,ho⟩ (ξ.ray o t)
  exact (low _ h.mem).trans (add_le_add_left ((add_le_add (proj_buse h iη)
    (proj_buse h iζ)).trans (high t ht)) L)

end OAI.NumberTheory.Langlands.BlochKato
