module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.PurePolarization
public import OAI.AlgebraicGeometry.ZilberPink.Pink.ComplexCharts

/-!
# Horizontality of domain flags
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set OAI.NumberTheory.Transcendence.MumfordTate Spec Analytic Filter Topology

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped OAI.NumberTheory.Transcendence.PeriodRelations.ZetaDeterminant

open scoped RealApproximation Matrix.Norms.Operator Satin Plot

lemma Hodge.lowersF {G : QGrp} (h : Hodge G) (t : h.Types)
    (p : ℤ) (X : G.lie) {v} (hv : v ∈ h.F p) :
    X.val *ᵥ v ∈ h.F (p-1) := by
  rw [h.F_eq] at hv ⊢
  rw [← lieDeriv_taut_apply]
  refine G.tautTorch.d_part (h := h) (fun _ => True) X (fun j => p ≤ j.1) (fun j => p-1 ≤ j.1)
    (by rw [h.adj.internal.part_top]; trivial) ?_ v hv
  intro i _ ne j hj
  obtain ⟨Y,inY,n⟩ := (Submodule.ne_bot_iff _).mp ne
  have := h.types_iff.mp t i Y inY n
  dsimp; omega

namespace PointedDomain

lemma horizontal (m : PointedDomain) {I : Type} [Fintype I]
    (f : (I → ℂ) → m.dom) (z) (a : HolAt f z) :
    H.VHS.Horizontal (m.flag ∘ f) z where
  rank p := .of_forall fun y => by
    obtain ⟨g,-,e⟩ := transitive (f z) (f y)
    rw [Function.comp_apply, ← e, flag_push]
    exact Submodule.finrank_map_le ..
  lift p v hv := by
    obtain ⟨c⟩ := face_exists (f z)
    let q : (I → ℂ) → m.P.lie := Subtype.val ∘ c.chart.symm ∘ f
    have hq : AnalyticAt ℂ q z := by
      apply RegAt.analyticAt
      exact (c.symm_hol.comp a).subtype_val
    have he : q z = 0 := congrArg Subtype.val c.symm_center
    let L : m.P.Mat →L[ℂ] m.P.V :=
      LinearMap.toContinuousLinearMap ⟨⟨fun A => A *ᵥ v,fun _ _ => add_mulVec ..⟩,fun _ _ => smul_mulVec ..⟩
    refine ⟨L ∘ (m.P.mat ∘ m.P.ex) ∘ q, ⟨(L.analyticAt _).comp ((m.P.analytic_ex _).comp hq),?_⟩,?_,?_⟩
    · filter_upwards [a.continuousAt.eventually c.symm_align] with y hy using (hy p v).mp hv
    · rw [Function.comp_apply,Function.comp_apply,he,Function.comp_apply,m.P.ex_zero,m.P.mat_one]
      exact one_mulVec _
    · intro d
      have h : HasFDerivAt (m.P.mat ∘ m.P.ex) m.P.incL (q z) := he.symm ▸ m.P.deriv_ex
      rw [(L.hasFDerivAt.comp z (h.comp z hq.differentiableAt.hasFDerivAt)).fderiv]
      exact (m.h (f z)).lowersF (m.D.varnish _).shape.types p _ hv
