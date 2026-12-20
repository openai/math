module

public import OAI.NumberTheory.RankCircuits.ModGeo.Basic
import all OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Kirsz

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.Star

namespace Growth
open OAI.NumberTheory.RankCircuits.Modular OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor.WireGeometry AffineMap Set Filter Topology

variable {S E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {p : MPrice S} {f : E → S} {k : E → ℝ}

private lemma transfer [Price.Geometry] (U : Set E)
    (iso : ∀ x y : E, x ∈ U → y ∈ U → p.d (f x) (f y) = dist x y)
    {a b : E} (ua : U ∈ 𝓝 a)
    (tip : p.d (f a) (f b) = dist a b)
    (le : ∀ x ∈ U, p.d (f x) (f b) ≤ dist x b)
    (x : E) (hx : x ∈ U) : p.d (f x) (f b) = dist x b := by
  have near : Tendsto (fun t : ℝ => lineMap x a t) (𝓝[>] 1) (𝓝 a) := by
    have c : Continuous (fun t : ℝ => lineMap x a t) := by fun_prop
    simpa [ContinuousWithinAt] using (c.continuousWithinAt (x := 1) (s := Ioi 1))
  obtain ⟨s,hy,hs⟩ := ((near.eventually ua).and (eventually_mem_nhdsWithin)).exists
  let y := lineMap x a s
  change y ∈ U at hy
  change 1 < s at hs
  let t := s⁻¹
  have ps := zero_lt_one.trans hs
  have pt : 0 < t := inv_pos.mpr ps
  have lt : t < 1 := inv_lt_one_of_one_lt₀ hs
  have eq : lineMap x y t = a := by
    rw [lineMap_lineMap_right, inv_mul_cancel₀ ps.ne', lineMap_apply_one]
  have bt : Between p.d (f x) (f y) (f a) t := by
    have ha := mem_of_mem_nhds ua
    rw [Between,iso _ _ hx ha,iso _ _ hx hy,iso _ _ ha hy,
      ← eq,dist_comm x,dist_lineMap_left,dist_lineMap_right,
      Real.norm_of_nonneg pt.le,Real.norm_of_nonneg (sub_pos.mpr lt).le]
    exact ⟨rfl,rfl⟩
  have g := p.cat ⟨pt.le,lt.le⟩ bt (f b)
  rw [tip,iso _ _ hx hy, ← eq, dist_move x y b pt.le] at g
  apply le_antisymm (le x hx)
  apply le_of_sq_le_sq _ (p.d_nonneg ..)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr lt)
  linear_combination g + t * pow_le_pow_left₀ (p.d_nonneg ..) (le y hy) 2

/-- Across two closed halfspaces with equality between witness tips. -/
theorem rigid [Price.Geometry] (ck : Continuous k)
    (plus : ∀ x y : E, 0 ≤ k x → 0 ≤ k y → p.d (f x) (f y) = dist x y)
    (minus : ∀ x y : E, k x ≤ 0 → k y ≤ 0 → p.d (f x) (f y) = dist x y)
    {a b : E} (ha : 0 < k a) (hb : k b < 0)
    (tip : p.d (f a) (f b) = dist a b)
    (x y : E) (hx : 0 ≤ k x) (hy : k y ≤ 0) :
    p.d (f x) (f y) = dist x y := by
  have le (u v : E) (hu : 0 ≤ k u) (hv : k v ≤ 0) :
      p.d (f u) (f v) ≤ dist u v := by
    have c : Continuous fun t : ℝ => k (lineMap u v t) := by fun_prop
    obtain ⟨t,ht,e⟩ := intermediate_value_Icc' zero_le_one c.continuousOn
      (show (0:ℝ) ∈ Icc (k (lineMap u v 1)) (k (lineMap u v 0)) by simp [hu,hv])
    refine (p.d_triangle _ (f (lineMap u v t)) _).trans_eq ?_
    rw [plus _ _ hu e.ge,minus _ _ e.le hv,dist_comm u,dist_lineMap_left,
      dist_lineMap_right, Real.norm_of_nonneg ht.1, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
    ring
  have xb := transfer (k ⁻¹' Ici 0) plus (ck.continuousAt (le_mem_nhds ha)) tip
    (fun z hz => le z b hz hb.le) x hx
  rw [p.d_comm, dist_comm]
  refine transfer (k ⁻¹' Iic 0) minus (ck.continuousAt (ge_mem_nhds hb))
    (by rw [p.d_comm, dist_comm, xb]) (fun z hz => ?_) y hy
  rw [p.d_comm, dist_comm]
  exact le x z hx hz

end Growth
end OAI.NumberTheory.EllipticRank.Star
