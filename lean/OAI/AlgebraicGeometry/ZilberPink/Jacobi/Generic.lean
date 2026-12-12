module

public import OAI.NumberTheory.Transcendence.Deep.RZ.Place
public import OAI.NumberTheory.Transcendence.Geo.Analytic.Chart
public import OAI.NumberTheory.Transcendence.Basic
import OAI.NumberTheory.Transcendence.Geo.An.HolDomain
import OAI.Analysis.GenericTuples
import OAI.NumberTheory.Transcendence.Geo.An.Polynomial
import OAI.AlgebraicGeometry.ZilberPink.AG.QSupport

/-!
# Generic analytic values and specialization
-/

@[expose] public section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open OAI.NumberTheory.Transcendence Analytic _root_.Topology Filter

variable {D : Type} [TopologicalSpace D] [Plots D] [CManifold D] [PreconnectedSpace D]

lemma identity_lemma {f g : D → ℂ} (hf : ∀ x, HolAt f x) (hg : ∀ x, HolAt g x)
    {x} (h : f =ᶠ[𝓝 x] g) :
    f = g := by
  let E := {y | f =ᶠ[𝓝 y] g}
  have : IsClopen E := And.symm ⟨isOpen_iff_mem_nhds.mpr fun y a => (show f =ᶠ[𝓝 y] g from a).eventually.eventually_nhds,
    isClosed_of_closure_subset fun y hy =>
      (hasDim_cdim y).eventuallyEq (hf y) (hg y) (mem_closure_iff_frequently.mp hy)⟩
  funext y
  have : f =ᶠ[𝓝 y] g := show y ∈ E from (this.eq_univ ⟨_,h⟩).symm ▸ Set.mem_univ y
  exact this.self_of_nhds

abbrev SpecPlace := RZ.Place ℂ ℂ

open MvPolynomial

lemma residual_place {ι : Type} [Countable ι] {f : D → ι → ℂ}
    (hf : ∀ i x, HolAt (fun y => f y i) x) :
    ∀ᶠ x in residual D, ∀ y : D, ∃ p : SpecPlace, ∀ a : MvPolynomial ι qbar,
      p.Maps (aeval (f x) a) (aeval (f y) a) := by
  have cf : Continuous f := continuous_pi fun i => continuous_iff_continuousAt.mpr
    fun x => (hf i x).continuousAt
  have := AG.countable_qbar
  filter_upwards [OAI.Analysis.eventually_aeval_zero_residual (k:=qbar) isOpen_univ cf.continuousOn]
    with x hx y
  refine RZ.Place.exists_maps (A := MvPolynomial ι qbar) (aeval (f x)).toRingHom (aeval (f y)).toRingHom ?_
  intro a ha
  have hol z : HolAt (fun y => aeval (f y) a) z :=
    RegAt.mvEval₂Hom (f := fun _ => algebraMap qbar ℂ) (v := f) a (fun _ => regAt_const) (fun i => hf i z)
  exact congrFun (identity_lemma hol (fun _ => regAt_const) (hx trivial a ha)) y

end OAI.AlgebraicGeometry.ZilberPink.Jacobi
