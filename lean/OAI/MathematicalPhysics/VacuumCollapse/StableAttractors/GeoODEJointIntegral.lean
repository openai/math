module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEJoint
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Primitive -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEJointTools

-- internal

/-!
# Integration over a compact interval with parameters

Integration preserves `Joint` dependence if we regard the integration
variable as a continuous (not differentiated) parameter. Also the
derivative formulas for integrating out the only continuous parameter.

Proof: bundle t into the target using `joint_curry`; then both integration
and evaluation at t are continuous linear maps. For the formula,
test the multilinear maps on an arbitrary v. Both sides applied to v
are given by integrating Dⁿg(v), with g the bundled function: this
is the chain rule with those two different maps.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

open scoped Accelerate FastAdditive

public section

set_option autoImplicit false

open Filter Function Set

variable {P E F : Type*} [TopologicalSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {k : ℕ∞} {x : E} {a b : ℝ}

open Ode -- internal

open scoped Topology -- internal

attribute [local instance] compact_uIcc -- internal

/-- Jointly C^k uniformly in the compact integration parameter. -/
theorem joint_intervalIntegral {f : P → ℝ → E → F} {p : P}
    (hf : ∀ t ∈ uIcc a b, Joint k (uncurry f) (p, t) x) :
    Joint k (fun p x => ∫ t in a..b, f p t x) p x := /-impl-/ by
  obtain ⟨g, hg, he⟩ := joint_curry (K := uIcc a b)
    (f := fun z => f z.1 z.2) (p := p) (x := x) (fun t =>
      (hf t t.property).param' (q := (p, t)) (g := fun z => (z.1, z.2.1))
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
  let L := (ContinuousMap.evalCLM ℝ (⟨b, right_mem_uIcc⟩ : uIcc a b)).comp
    (prim (E := F) a b)
  refine (hg.post' L.contDiff).congr ?_
  filter_upwards [he] with z hz
  exact (prim_eq _ (g := fun t => f z.1 t z.2) hz ⟨b, right_mem_uIcc⟩).symm

theorem contDiffAt_intervalIntegral {f : ℝ → E → F}
    (hf : ∀ t ∈ uIcc a b, Joint k f t x) :
    ContDiffAt ℝ k (fun x => ∫ t in a..b, f t x) x := /-impl-/ by
  have h := joint_intervalIntegral (f := fun (_ : Unit) => f) (p := ())
    (fun t ht => (hf t ht).param' (q := ((), t)) (g := Prod.snd) continuous_snd)
  exact h.contDiffAt

theorem iteratedFDeriv_intervalIntegral_apply {n : ℕ} {f : ℝ → E → F}
    (hf : ∀ t ∈ uIcc a b, Joint n f t x) (v : Fin n → E) :
    iteratedFDeriv ℝ n (fun x => ∫ t in a..b, f t x) x v =
      ∫ t in a..b, iteratedFDeriv ℝ n (f t) x v := /-impl-/ by
  obtain ⟨g, hg, he⟩ := joint_curry (K := uIcc a b)
    (f := fun z => f z.2) (p := ()) (x := x) (fun t =>
      (hf t t.property).param' (q := ((), t)) (g := fun z => z.2.1)
        (continuous_subtype_val.comp continuous_snd))
  let ev (r : uIcc a b) : C(uIcc a b, F) →L[ℝ] F := ContinuousMap.evalCLM ℝ r
  let L := (ev ⟨b, right_mem_uIcc⟩).comp (prim a b)
  have he' := (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually he
  have eq : L ∘ g () =ᶠ[𝓝 x] fun y => ∫ t in a..b, f t y :=
    he'.mono fun y hy => prim_eq _ (g := fun t => f t y) hy ⟨b, right_mem_uIcc⟩
  rw [← (eq.iteratedFDeriv ℝ n).self_of_nhds,
    L.iteratedFDeriv_comp_left hg.contDiffAt le_rfl]
  refine prim_eq (iteratedFDeriv ℝ n (g ()) x v) ?_ ⟨b, right_mem_uIcc⟩
  intro r
  have eq' : (ev r) ∘ g () =ᶠ[𝓝 x] f r := he'.mono fun y hy => hy r
  rw [← (eq'.iteratedFDeriv ℝ n).self_of_nhds,
    (ev r).iteratedFDeriv_comp_left hg.contDiffAt le_rfl]
  rfl

theorem iteratedFDeriv_intervalIntegral {n : ℕ} {f : ℝ → E → F}
    (hf : ∀ t ∈ uIcc a b, Joint n f t x) :
    iteratedFDeriv ℝ n (fun x => ∫ t in a..b, f t x) x =
      ∫ t in a..b, iteratedFDeriv ℝ n (f t) x := /-impl-/ by
  have hc : ContinuousOn (fun t => iteratedFDeriv ℝ n (f t) x) (uIcc a b) :=
    fun t ht => (((hf t ht).continuousAt_iteratedFDeriv le_rfl).comp_of_eq
      (continuousAt_id.prodMk continuousAt_const) rfl).continuousWithinAt
  ext v
  exact (iteratedFDeriv_intervalIntegral_apply hf v).trans
    ((ContinuousMultilinearMap.apply ℝ _ F v).intervalIntegral_comp_comm hc.intervalIntegrable)

theorem fderiv_intervalIntegral_apply {f : ℝ → E → F}
    (hf : ∀ t ∈ uIcc a b, Joint 1 f t x) (v : E) :
    fderiv ℝ (fun x => ∫ t in a..b, f t x) x v =
      ∫ t in a..b, fderiv ℝ (f t) x v := /-impl-/ by
  simpa only [iteratedFDeriv_one_apply] using
    iteratedFDeriv_intervalIntegral_apply (n := 1) hf (fun _ => v)

theorem fderiv_intervalIntegral {f : ℝ → E → F}
    (hf : ∀ t ∈ uIcc a b, Joint 1 f t x) :
    fderiv ℝ (fun x => ∫ t in a..b, f t x) x =
      ∫ t in a..b, fderiv ℝ (f t) x := /-impl-/ by
  let L := (continuousMultilinearCurryFin1 ℝ E F).toLinearIsometry
  have e (g : E → F) : fderiv ℝ g x = L (iteratedFDeriv ℝ 1 g x) :=
    ContinuousLinearMap.ext fun y => (iteratedFDeriv_one_apply (fun _ => y)).symm
  simp_rw [e, L.intervalIntegral_comp_comm, iteratedFDeriv_intervalIntegral (n := 1) hf]

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
