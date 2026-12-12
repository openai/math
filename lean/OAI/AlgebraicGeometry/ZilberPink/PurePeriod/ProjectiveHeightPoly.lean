module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.ProjectiveHeight
public import OAI.AlgebraicGeometry.ZilberPink.AG.CPProjection
public import OAI.NumberTheory.Transcendence.Exponential.Heights.Bound
import OAI.AlgebraicGeometry.ZilberPink.AG.AffineZ
import Mathlib.RingTheory.Nullstellensatz

/-!
# Chart certificates for a coordinate projection

Adapting the chart-poly technique of `OAI.NumberTheory.Transcendence.Exponential.Heights`.
Our setting is slightly simpler; we will be projecting a closed
set in projective space disjoint from the projection center.
For the certificate it's a short application of Nullstellensatz,
using the Zariski closure of algebraic points.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence Arith
open Analytic AG Set _root_.AlgebraicGeometry.PSpace

variable {ι κ : Type}

open OAI.NumberTheory.Transcendence.Exponential.Heights MvPolynomial
variable [Finite ι] [Finite κ]

def inflate (v : ι → qbar) := fun i => (v i : ℂ)

lemma proj_cert_aff {S : Set (ι → ℂ)} (hc : ZC S) (f : κ → ι)
    (h : ∀ x ∈ S, x ∘ f ≠ 0) :
    ∃ P : ChartPoly qbar ι κ, (∀ z, P.vec z = z ∘ f) ∧
      ∀ z, inflate z ∈ S → P.Good z := by
  let := Fintype.ofFinite κ
  let T := zcl (S ∩ {x | QPt x})
  have dt : Defined T := (defined_of_qpt fun _ hx => hx.2).zcl
  have st : T ⊆ S := zcl_minimal inter_subset_left hc
  let p (j) : MvPolynomial ι qbar := X (f j)
  let I := vanishingIdeal qbar T ⊔ Ideal.span (range p)
  have z : zeroLocus ℂ I = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
    rw [mem_zeroLocus_iff] at hx
    have xt : x ∈ T := by
      by_contra n
      obtain ⟨g,ng,r⟩ := Imm.id.sep_poly_q .id zc_zcl dt n
      exact ng (hx _ (Submodule.mem_sup_left (mem_vanishingIdeal_iff.mpr r)))
    apply h x (st xt)
    ext j
    simpa [p] using hx (p j) (Submodule.mem_sup_right (Ideal.subset_span (mem_range_self j)))
  have rad := vanishingIdeal_zeroLocus_eq_radical (K := ℂ) I
  rw [z,vanishingIdeal_empty] at rad
  have : 1 ∈ I.radical := rad ▸ Submodule.mem_top
  obtain ⟨_,hi⟩ := this
  rw [one_pow] at hi
  obtain ⟨u,hu,v,hv,e⟩ := Submodule.mem_sup.mp hi
  obtain ⟨q,rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hv
  refine ⟨⟨p,q,.univ⟩,fun z => funext fun j => eval_X ..,fun z hz => ?_⟩
  have hu' : eval z u = 0 := by
    have e := mem_vanishingIdeal_iff.mp hu (algebraMap qbar ℂ ∘ z)
      (subset_zcl ⟨hz,qpt_pi_iff.mpr fun i => qpt_complex.mpr (z i).property⟩)
    rwa [aeval_algebraMap_apply,aeval_eq_eval,map_eq_zero] at e
  have := congrArg (eval z) e
  simp only [map_add,hu',zero_add,map_sum,map_mul,map_one] at this
  exact this

lemma proj_cert {S : Set (CP ι)} (hc : ZC S) (f : κ → ι)
    (h : ∀ x ∈ repSet S, x ∘ f ≠ 0) (i : ι) :
    ∃ P : ChartPoly qbar ι κ, (∀ z, P.vec z = z ∘ f) ∧
      ∀ z, inflate z ∈ repSet S → z i = 1 → P.Good z := by
  let T := zcl (repSet S) ∩ {x | x i = 1}
  have sub : T ⊆ repSet S := by
    rintro x ⟨hx,hi⟩
    rw [← hc.zcl_eq,repSet_zcl]
    exact ⟨hx,by rintro rfl; exact zero_ne_one hi⟩
  have ct : ZC T := zc_zcl.inter (zc_singleton.preimage (morph_apply i))
  obtain ⟨P,p,q⟩ := proj_cert_aff ct f (fun _ hx => h _ (sub hx))
  exact ⟨P,p,fun z hz hi => q z ⟨subset_zcl hz,by change (z i : ℂ) = 1; rw [hi]; rfl⟩⟩

end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
