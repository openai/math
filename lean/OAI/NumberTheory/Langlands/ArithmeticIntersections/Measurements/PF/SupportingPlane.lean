module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Weight
public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.LinearAlgebra.Prod

/-!
# Supporting plane lemma

Algebraic separation for EReal-valued convex functions finite at zero
and bounded above somewhere along each ray.
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF

open Filter
open scoped Topology Pointwise

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable (f : V → EReal)
  (hb : ∀ (w : Weight Bool) (v : Bool → V),
    f (w.bary v) ≤ w.ebary (fun i => f (v i)))

include hb

set_option backward.isDefEq.respectTransparency.types false in
lemma secant_le {x y : V} {a b u v : ℝ}
    (ha : 0 ≤ a) (hb' : 0 ≤ b) (he : a + b = 1)
    (hx : f x ≤ u) (hy : f y ≤ v) :
    f (a • x + b • y) ≤ ((a*u + b*v : ℝ) : EReal) := by
  let w := Weight.pair b ⟨hb', by linarith⟩
  have h := (hb w (fun i => cond i y x)).trans (w.ebary_mono
    (g := fun i => (cond i v u : ℝ)) (by rintro (_|_) <;> assumption))
  rw [Weight.ebary_coe] at h
  simpa [w,Weight.pair_bary,show 1 - b = a by linarith] using h

lemma support_of_ray {x : V} {u L : ℝ} (h0 : f 0 = u)
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), f 0 + ((t * L : ℝ) : EReal) ≤ f (t • x)) :
    f 0 + (L : EReal) ≤ f x := by
  rw [h0, ← EReal.coe_add]
  by_contra! bad
  obtain ⟨y,h1,h2⟩ := EReal.exists_between_coe_real bad
  obtain ⟨t,ht,h3',h4⟩ := (h.and
    (show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t < 1 from
      Eventually.and self_mem_nhdsWithin
        (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)))).exists
  rw [h0, ← EReal.coe_add] at ht
  have hg := secant_le f hb (sub_nonneg.mpr h4.le) h3'.le (sub_add_cancel ..) h0.le h1.le
  rw [smul_zero,zero_add] at hg
  nlinarith [EReal.coe_le_coe_iff.mp (ht.trans hg),
    mul_lt_mul_of_pos_left (EReal.coe_lt_coe_iff.mp h2) h3']

omit hb in
lemma exists_support (h0 : ⊥ < f 0)
    (hb : ∀ (w : Weight Bool) (v : Bool → V), f (w.bary v) ≤ w.ebary (fun i => f (v i)))
    (hr : ∀ v : V, ∀ᶠ t in 𝓝[≥] (0 : ℝ), f (t • v) < ⊤) :
    ∃ l : V →ₗ[ℝ] ℝ, ∀ v, f 0 + (l v : EReal) ≤ f v := by
  have h0' : f 0 < ⊤ := by obtain ⟨_,h⟩ := (hr 0).exists; simpa using h
  let u := (f 0).toReal
  have e : f 0 = u := (EReal.coe_toReal h0'.ne h0.ne').symm
  let S : Set (V × ℝ) := {y | f y.1 ≤ ((u + y.2 : ℝ) : EReal)}
  have hS : Convex ℝ S := by
    intro x hx y hy a b ha hb' he
    change f (a • x.1 + b • y.1) ≤ ((u + (a*x.2 + b*y.2) : ℝ) : EReal)
    rw [show u + (a*x.2 + b*y.2) = a * (u+x.2) + b * (u+y.2) by
      linear_combination -u * he]
    exact secant_le f hb ha hb' he hx hy
  let C := (ConvexCone.hull ℝ S).toPointedCone
    (ConvexCone.subset_hull (show 0 ∈ S by simp [S,e]))
  let D := LinearMap.ker (LinearMap.fst ℝ V ℝ)
  let φ : V × ℝ →ₗ.[ℝ] ℝ := ⟨D,(LinearMap.snd ℝ V ℝ).comp D.subtype⟩
  have hφ (x : φ.domain) (hx : x.val ∈ C) : 0 ≤ φ x := by
    rcases x with ⟨x,h⟩
    obtain ⟨r,hr,y,hy,rfl⟩ := (ConvexCone.mem_hull_of_convex hS).mp hx
    have : r • y.1 = 0 := h
    change f y.1 ≤ ((u+y.2 : ℝ) : EReal) at hy
    rw [(smul_eq_zero.mp this).resolve_left hr.ne', e, EReal.coe_le_coe_iff] at hy
    exact mul_nonneg hr.le (by linarith)
  have dense (y : V × ℝ) : ∃ x : φ.domain, x.val + y ∈ C := by
    have h : ∀ᶠ t in 𝓝[>] (0 : ℝ), f (t • y.1) < ⊤ :=
      (hr y.1).filter_mono (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)
    obtain ⟨t,ht,h0'⟩ := (h.and self_mem_nhdsWithin).exists
    have ht' : 0 < t := h0'
    obtain ⟨r,h1,-⟩ := EReal.exists_between_coe_real ht
    refine ⟨⟨(0,t⁻¹ * (r-u) - y.2), rfl⟩, (ConvexCone.mem_hull_of_convex hS).mpr
      ⟨t⁻¹, inv_pos.mpr ht', (t • y.1, r-u), ?_, ?_⟩⟩
    · simpa [S, -EReal.coe_add] using h1.le
    ext <;> simp [inv_smul_smul₀ ht'.ne', smul_eq_mul]
  obtain ⟨g,hg,hg'⟩ := riesz_extension C φ hφ dense
  refine ⟨-(g.comp (LinearMap.inl ..)), fun v => ?_⟩
  rw [e, ← EReal.coe_add]
  change ((u + -g (v,0) : ℝ) : EReal) ≤ _
  by_contra! h
  obtain ⟨r,h1,h2⟩ := EReal.exists_between_coe_real h
  have e' : g (0,r-u) = r-u := hg ⟨_,rfl⟩
  have h3 := hg' ((v,0)+(0,r-u))
    (ConvexCone.subset_hull (show _ ∈ S by simpa [S, -EReal.coe_add] using h1.le))
  rw [map_add,e'] at h3
  linarith [EReal.coe_lt_coe_iff.mp h2]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF
