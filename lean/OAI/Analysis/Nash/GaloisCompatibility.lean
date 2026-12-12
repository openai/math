module

public import OAI.Analysis.Nash.GaloisOrbit
public import OAI.Analysis.GenericTuples
import OAI.NumberTheory.Transcendence.Geo.RET.Removal
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Order
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Topology.Separation.Lemmas

/-!
# Local constancy on independent tuples

The locus of algebraically independent complex tuples is locally connected
in small open neighborhoods. A continuous germ with countable image on this
locus is constant, including when the image condition is given on nearby
Galois conjugates.
-/

namespace OAI.Analysis.Nash

open OAI.NumberTheory.Transcendence

open OAI.Analysis Set Filter Topology

variable {ι : Type}

private lemma countable_exceptional {U : Set ℂ} (hU : IsConnected U)
    {P : Type} [Countable P] (f : P → ℂ → ℂ)
    (ha : ∀ p, AnalyticOnNhd ℂ (f p) U) {z} (hz : z ∈ U) :
    {w ∈ U | ∃ p, f p z ≠ 0 ∧ f p w = 0}.Countable := by
  have h (p : {p // f p z ≠ 0}) : ((f p ⁻¹' {0}) ∩ U).Countable :=
    (isLindelof_iff_lindelofSpace.mpr inferInstance).countable_of_isDiscrete
      (isDiscrete_of_codiscreteWithin
        ((ha p).preimage_zero_mem_codiscreteWithin p.2 hz hU))
  refine (countable_iUnion h).mono ?_
  rintro w ⟨hw, p, hp, h0⟩
  exact mem_iUnion.mpr ⟨⟨p, hp⟩, h0, hw⟩

open Analytic Metric in
private lemma large_ai [Fintype ι] :
    HolLarge {y : ι → ℂ | AlgebraicIndependent ℚ y} := by
  refine ⟨dense_algebraicIndependent ℚ ℂ ι, ?_⟩
  intro r hr g hg hg0
  have ha (i : ι) : AnalyticOnNhd ℂ (fun z => g z i) (ball 0 r) := fun z hz =>
    ((ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ).analyticAt _).comp
      (hg z hz).analyticAt
  have : Countable (MvPolynomial ι ℚ) := AddMonoidAlgebra.coeffEquiv.injective.countable
  have h0 : (0 : ℂ) ∈ ball 0 r := mem_ball_self hr
  refine (countable_exceptional ⟨⟨_, h0⟩, (convex_ball ..).isPreconnected⟩
    (fun p : MvPolynomial ι ℚ => fun z => MvPolynomial.aeval (g z) p)
    (AnalyticOnNhd.aeval_mvPolynomial ha) h0).mono ?_
  rintro z ⟨hz, hz'⟩
  refine ⟨hz, ?_⟩
  by_contra he
  apply hz'
  exact algebraicIndependent_iff.mpr fun p hp => algebraicIndependent_iff.mp hg0 p
    (by_contra fun h => he ⟨p, h, hp⟩)

public lemma locally_connected_ai [Finite ι] (x : ι → ℂ) {V : Set (ι → ℂ)}
    (hV : V ∈ 𝓝 x) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ U ⊆ V ∧ IsConnected (U ∩ {y | AlgebraicIndependent ℚ y}) := by
  let := Fintype.ofFinite ι
  exact large_ai.locally_connected x hV

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]

private lemma subsingleton_in_compact {s t : Set Y}
    (hs : s.Countable) (hc : IsPreconnected s) (ht : IsCompact t) (h : s ⊆ t) :
    s.Subsingleton := by
  have := isCompact_iff_compactSpace.mp ht
  have : T35Space s := (IsEmbedding.inclusion h).t35Space
  have : Countable s := hs.to_subtype
  have : PreconnectedSpace s := isPreconnected_iff_preconnectedSpace.mp hc
  intro x hx y hy
  have : (⟨x, hx⟩ : s) = ⟨y, hy⟩ :=
    isPreconnected_univ.subsingleton trivial trivial
  exact congrArg Subtype.val this

variable [Finite ι] {x : ι → ℂ} {f : (ι → ℂ) → Y} {s : Set Y}

public lemma eq_const_of_countable_ai (hx : AlgebraicIndependent ℚ x)
    (hf : ∀ᶠ y in 𝓝 x, ContinuousAt f y) (hs : s.Countable)
    (h : ∀ᶠ y in 𝓝[{y | AlgebraicIndependent ℚ y}] x, f y ∈ s) :
    f =ᶠ[𝓝 x] fun _ => f x := by
  let A := {y : ι → ℂ | AlgebraicIndependent ℚ y}
  obtain ⟨K, ⟨hK, hk⟩, he⟩ :=
    (compact_basis_nhds x).eventually_iff.mp (hf.and (eventually_nhdsWithin_iff.mp h))
  obtain ⟨U, ho, hxU, hsub, hconn⟩ := locally_connected_ai x hK
  have hc : ContinuousOn f K := fun y hy => (he hy).1.continuousWithinAt
  have hcount : (f '' (U ∩ A)).Countable :=
    hs.mono (image_subset_iff.mpr fun _ hy => (he (hsub hy.1)).2 hy.2)
  have hsub' : U ∩ A ⊆ K := inter_subset_left.trans hsub
  have hconst := subsingleton_in_compact hcount (hconn.2.image _ (hc.mono hsub'))
    (hk.image_of_continuousOn hc) (image_mono hsub')
  have heq : EqOn f (fun _ => f x) (U ∩ A) :=
    fun _ hy => hconst (mem_image_of_mem _ hy) (mem_image_of_mem _ ⟨hxU, hx⟩)
  filter_upwards [ho.mem_nhds hxU]
  exact fun _ hy => heq.of_subset_closure (hc.mono hsub) continuousOn_const
    inter_subset_left ((dense_algebraicIndependent ℚ ℂ ι).open_subset_closure_inter ho) hy

public lemma eq_const_of_countable_galNear_top (hx : AlgebraicIndependent ℚ x)
    (hf : ∀ᶠ y in 𝓝 x, ContinuousAt f y) (hs : s.Countable)
    (hz : ∀ᶠ (σ : ℂ ≃+* ℂ) in galNear ⊤, f (σ ∘ x) ∈ s) :
    f =ᶠ[𝓝 x] fun _ => f x :=
  eq_const_of_countable_ai hx hf hs (by rw [← map_galNear_top hx]; exact hz)

public lemma eq_const_of_countable_galNear (hx : AlgebraicIndependent ℚ x)
    (hf : ∀ᶠ y in 𝓝 x, ContinuousAt f y) (hs : s.Countable)
    (h : ∀ᶠ (σ : ℂ ≃+* ℂ) in galNear (aclQ x), f (σ ∘ x) ∈ s) :
    f =ᶠ[𝓝 x] fun _ => f x :=
  eq_const_of_countable_ai hx hf hs (by rw [← map_galNear hx]; exact h)

end OAI.Analysis.Nash
