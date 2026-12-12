module

import Mathlib.Analysis.Calculus.FDeriv.Mul
public import OAI.AlgebraicGeometry.ZilberPink.AG.ChartDeriv
public import OAI.NumberTheory.Transcendence.Geo.Smooth.RingTangent

/-!
# Derivative in a holomorphic chart: tangent characterization
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

variable {X ι : Type*} [TopologicalSpace X] [Plots X] {x : X} [Fintype ι]
variable {z : X → ι → ℂ} {f g : X → ℂ}

lemma chartDeriv_add (h : HolIsoAt z x) (hf : HolAt f x) (hg : HolAt g x) (v) :
    chartDeriv z (fun y => f y + g y) x v =
    chartDeriv z f x v + chartDeriv z g x v :=
  DFunLike.congr_fun ((hasFDerivAt_chartDeriv h hf).add
    (hasFDerivAt_chartDeriv h hg)).fderiv v

lemma chartDeriv_mul (h : HolIsoAt z x) (hf : HolAt f x) (hg : HolAt g x) (v) :
    chartDeriv z (fun y => f y * g y) x v =
    f x * chartDeriv z g x v + g x * chartDeriv z f x v := by
  have e := ((hasFDerivAt_chartDeriv h hf).mul (hasFDerivAt_chartDeriv h hg)).fderiv
  rw [Function.comp_apply,Function.comp_apply,localInv_apply h] at e
  exact DFunLike.congr_fun e v

omit [Plots X] in
lemma chartDeriv_const (z : X → ι → ℂ) (c : ℂ) (x) :
    chartDeriv z (fun _ => c) x = 0 :=
  congrFun (fderiv_fun_const _) _

lemma chartDeriv_coord (h : HolIsoAt z x) (i : ι) (v) :
    chartDeriv z (fun y => z y i) x v = v i := by
  rw [chartDeriv_eq h (fun y => z y i) (g := fun u => u i) .rfl,(hasFDerivAt_apply i _).fderiv]
  rfl

variable {R A : Type*} [CommRing R] [CommRing A]

lemma chartDeriv_eq_tangent {c : R →+* A} {Z : ι → A} (hc : c.FormalChart Z)
    (val : X → A →+* ℂ) (hv : ∀ a, HolAt (fun y => val y a) x)
    (hs : ∀ r y, val y (c r) = val x (c r))
    (hz : ∀ i y, val y (Z i) = z y i) (h : HolIsoAt z x)
    (d : c.Tangent (val x)) (v : ι → ℂ) (dv : ∀ i, d (Z i) = v i) (a) :
    chartDeriv z (fun y => val y a) x v = d a := by
  have same (r) := funext (hs r)
  let t : c.Tangent (val x) :=
    .mk (fun a => chartDeriv z (fun y => val y a) x v)
      (fun a b => by simp [chartDeriv_add h (hv a) (hv b)])
      (fun a b => by simp [chartDeriv_mul h (hv a) (hv b)])
      (fun r => by rw [same, chartDeriv_const]; rfl)
  change t a = _
  exact DFunLike.congr_fun (hc.unramCoord.ext_tangent (by simp [t,dv,hz, chartDeriv_coord h])) _

lemma exists_chartDeriv_val {c : R →+* A} {Z : ι → A} (hc : c.FormalChart Z)
    (val : X → A →+* ℂ) (hv : ∀ a x, HolAt (fun y => val y a) x)
    (hs : ∀ r x y, val y (c r) = val x (c r))
    (hz : ∀ i x, val x (Z i) = z x i) (h : ∀ x, HolIsoAt z x)
    (w : ι → A) (a) :
    ∃ b, ∀ x, val x b = chartDeriv z (fun y => val y a) x (fun i => val x (w i)) := by
  obtain ⟨t,ht⟩ := (hc.bijective_evalPi (RingHom.id A)).surjective w
  refine ⟨t a, fun x => ?_⟩
  exact (chartDeriv_eq_tangent hc val (fun s => hv s x) (fun r => hs r x) hz (h x)
    (RingHom.Tangent.map (val x) t) _ (fun i => congrArg (val x) (congrFun ht i)) a).symm

lemma chartDeriv_comp {Y : Type*} [TopologicalSpace Y] [Plots Y] {e : Y → X} {y : Y}
    (he : HolIsoAt e y) (h : HolIsoAt z (e y)) (f : X → ℂ) :
    chartDeriv (z ∘ e) (f ∘ e) y = chartDeriv z f (e y) :=
  chartDeriv_eq (h.comp he) (f ∘ e) (g := f ∘ localInv z (e y))
    (((localInv_left h).symm.fun_comp f).comp_tendsto he.holAt.continuousAt)

end OAI.AlgebraicGeometry.ZilberPink.AG
