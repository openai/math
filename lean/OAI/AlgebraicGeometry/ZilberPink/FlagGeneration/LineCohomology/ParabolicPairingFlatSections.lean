module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.ParabolicPairingBoundaryTest
import OAI.Analysis.MatrixDerivatives
import OAI.Analysis.MatrixCalculus
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Descending to the punctured line and rigidity of flat sections
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.ParabolicPairing
open Topology Filter Matrix Set FiberVariation
open scoped Matrix.Norms.Operator

variable {n Y : Type} [DecidableEq n] [Fintype n] {C : FiberVariation n Y}

open OAI.NumberTheory.Transcendence
variable [TopologicalSpace Y] {f : Y → n → ℂ}

lemma read_out (h : C.Good) (af : C.Agrees f)
    (d : ∀ y t, Branch C.z y t → DifferentiableAt ℂ (f ∘ y) t) :
    ∃ g : ℂ → n → ℂ, AnalyticOnNhd ℂ g (range C.z) ∧
      ∀ x, g (C.z x) = (C.P x)⁻¹.val *ᵥ f x := by
  have through : Function.FactorsThrough (fun x => (C.P x)⁻¹.val *ᵥ f x) C.z := by
    intro x y e
    beta_reduce
    rw [af x y e, change, Units.val_mul, mulVec_mulVec, ← mul_assoc, Units.inv_mul, one_mul]
  obtain ⟨g,e⟩ := (Function.factorsThrough_iff _).mp through
  refine ⟨g, ?_, fun x => (congrFun e x).symm⟩
  apply DifferentiableOn.analyticOnNhd _ (local_z h).isOpenMap.isOpen_range
  rintro _ ⟨x,rfl⟩
  obtain ⟨y,hy,-⟩ := branch h x
  have hp := OAI.Analysis.DifferentiableAt.matrix_inv (h.hol hy) (Units.isUnit _)
  apply DifferentiableAt.differentiableWithinAt
  apply (OAI.Analysis.DifferentiableAt.matrix_mulVec hp (d _ _ hy)).congr_of_eventuallyEq
  filter_upwards [hy.2] with t ht
  have et := congrFun e (y t)
  rw [Function.comp_apply, show C.z (y t) = t from ht, Matrix.coe_units_inv] at et
  exact et.symm

omit [TopologicalSpace Y] in
lemma rewind {g : ℂ → n → ℂ}
    (e : ∀ x, g (C.z x) = (C.P x)⁻¹.val *ᵥ f x) (x) :
    f x = (C.P x).val *ᵥ g (C.z x) := by
  rw [e, mulVec_mulVec, Units.mul_inv, one_mulVec]

lemma rigid (h : C.Good) (af : C.Agrees f)
    (d : ∀ y t, Branch C.z y t → HasDerivAt (f ∘ y) 0 t) (x) : f x = 0 := by
  obtain ⟨g,ag,eg⟩ := read_out h af (fun _ _ hy => (d _ _ hy).differentiableAt)
  obtain ⟨y,w⟩ := lift h none
  have dy : ∀ᶠ z in sky, HasDerivAt (f ∘ y) 0 z := by
    filter_upwards [w.factor] with z hx
    obtain ⟨x,hx,e⟩ := hx
    have hz := (d x _ hx).scomp z (base_der _ _)
    rw [smul_zero] at hz
    exact hz.congr_of_eventuallyEq (e.mono (fun _ h => congrArg f h))
  obtain ⟨c,-,dc⟩ := sky_basis.mem_iff.mp dy
  obtain ⟨A,r⟩ := w.turn (w.mild h.infinity band_half) af
  have t : ∀ᶠ z in sky, f (y z) = 0 := by
    filter_upwards [in_sky c, sky_one (in_sky c), r] with z hz hz' r
    have e : f (y z) = f (y (z+1)) :=
      (plane_open c).is_const_of_deriv_eq_zero (f := f ∘ y) (plane_convex c).isPreconnected
        (fun _ h => (dc h).differentiableAt.differentiableWithinAt)
        (fun _ h => (dc h).deriv) hz hz'
    rw [r, e, sub_self, mulVec_zero]
  have v : ∀ᶠ z in cocompact ℂ, z ∈ range C.z ∧ g z = 0 := by
    change ∀ᶠ z in tide none, _
    rw [← w.full, Filter.map_map, eventually_map]
    filter_upwards [t.filter_mono (strip_le _)] with z hz
    exact ⟨mem_range_self _, by rw [Function.comp_apply, eg, hz, mulVec_zero]⟩
  obtain ⟨s,k,e⟩ := mem_cocompact.mp v
  obtain ⟨z,hz⟩ := Filter.nonempty_of_mem k.compl_mem_cocompact
  have p : IsPreconnected (range C.z) := by
    rw [← compl_compl (range C.z)]
    exact (h.finite.countable.isConnected_compl_of_one_lt_rank (by simp)).2
  have g0 : g (C.z x) = 0 :=
    ag.eqOn_zero_of_preconnected_of_eventuallyEq_zero p (e hz).1
      (eventually_of_mem (k.isClosed.isOpen_compl.mem_nhds hz) (fun _ h => (e h).2))
      (mem_range_self x)
  rw [rewind eg x, g0, mulVec_zero]

lemma bounds (h : C.Good) : Bounds C :=
  ⟨fun d => d.clear_dry h, fun d => d.short_dry h, rigid h⟩
