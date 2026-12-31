module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Flow
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Gronwall
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEJoint -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Primitive -- internal
import Mathlib.Analysis.Calculus.Deriv.Mul

-- internal

/-!
# Linear systems

Our propagator `prop A s t` is oriented from `s` to `t`.
Assume `A` is defined and continuous near the interval. In particular,
for a closed interval problem extend it continuously first. We formulate
this as `Coeff A s t`.

`Coeff.duhamel` (variation of constants) is proved by testing against
the backwards propagator in the fundamental theorem of calculus.
See also `Coeff.norm_prop_le_of_close`: stability under an L¹ error.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode

open scoped Accelerate FastAdditive

@[expose] public noncomputable section

set_option autoImplicit false

open scoped Topology
open Filter Function Set MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : ℝ → E →L[ℝ] E} {s t u : ℝ}

/-- Coefficient continuous near the interval. -/
def Coeff (A : ℝ → E →L[ℝ] E) (s t : ℝ) :=
  ∀ r ∈ uIcc s t, ContDiffAt ℝ 0 A r

@[simp] theorem prop_self : prop A s s = .id ℝ E :=
  flow_self

namespace Coeff

variable (h : Coeff A s t)
include h

theorem symm : Coeff A t s := by unfold Coeff; rwa [uIcc_comm]

theorem mono {s' t' : ℝ} (hs : s' ∈ uIcc s t) (ht : t' ∈ uIcc s t) : Coeff A s' t' :=
  fun r hr => h r (uIcc_subset_uIcc hs ht hr)

theorem trans (h' : Coeff A t u) : Coeff A s u := /-impl-/ by
  intro r hr
  exact Or.elim (uIcc_subset_uIcc_union_uIcc hr) (h r) (h' r)

theorem cont : ContinuousOn A (uIcc s t) :=
  fun r hr => (h r hr).continuousAt.continuousWithinAt

theorem joint (x : E) : Joint 1 (fun r x => A r x) t x := /-impl-/ by
  refine (joint_const_space ?_).clm_apply joint_id
  exact ((h t right_mem_uIcc).eventually (by decide)).mono fun _ h => h.continuousAt

theorem regular (x : E) : Regular (fun r x => A r x) t x :=
  regular_of_joint (h.joint x) le_rfl

theorem localCoeff : ∀ᶠ r in 𝓝 t, Coeff A t r := /-impl-/ by
  exact (tendsto_const_nhds.uIcc tendsto_id).eventually
    ((h t right_mem_uIcc).eventually (by decide)).smallSets

theorem eventually : ∀ᶠ p in 𝓝 (s, t), Coeff A p.1 p.2 := /-impl-/ by
  filter_upwards [continuousAt_fst.eventually h.symm.localCoeff,
    continuousAt_snd.eventually h.localCoeff] with p hs ht
  exact hs.symm.trans (h.trans ht)

theorem lift_compL : Coeff (fun r => ContinuousLinearMap.compL ℝ E E E (A r)) s t := /-impl-/
  fun r hr => (ContinuousLinearMap.compL ℝ E E E).contDiff.comp_contDiffAt r (h r hr)

/-! ### Global existence and the propagator -/

variable [CompleteSpace E]

-- begin internal

private theorem bound {x : E} (hf : Flows (fun r x => A r x) s t x) :
    ‖flow (fun r x => A r x) s t x‖ ≤ ‖x‖ * Real.exp (∫ r in uIcc s t, ‖A r‖) := by
  simpa using gronwall_norm (fun r hr => (hf.sol r hr).2)
    (h.cont.clm_apply hf.sol.continuousOn).intervalIntegrable
    h.cont.norm.intervalIntegrable (fun _ _ => norm_nonneg _)
    (b := fun _ => 0) intervalIntegrable_const (fun _ _ => le_rfl)
    (fun r _ => ((A r).le_opNorm _).trans_eq (add_zero _).symm)

-- end internal

theorem flows (x : E) : Flows (fun r x => A r x) s t x := /-impl-/ by
  obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn h.cont
  refine (flows_continue (D := uIcc s t ×ˢ univ)
    (B := C * (‖x‖ * Real.exp (∫ r in uIcc s t, ‖A r‖)))
    (isClosed_Icc.prod isClosed_univ)
    (fun _ hp => (h.mono left_mem_uIcc hp.1).regular _) ⟨left_mem_uIcc, trivial⟩ ?_).1
  intro u hu hf _
  refine ⟨?_, eventually_mem_nhdsWithin.mono fun _ hr => ⟨hr, trivial⟩⟩
  refine ((A u).le_opNorm _).trans (mul_le_mul (hC u hu)
    (((h.mono left_mem_uIcc hu).bound hf).trans ?_)
    (norm_nonneg _) ((norm_nonneg _).trans (hC u hu)))
  gcongr ?_ * Real.exp ?_
  exact absInterval_mono h.cont.norm.intervalIntegrable (fun _ _ => norm_nonneg _)
    left_mem_uIcc hu

theorem flows_prop : Flows (fun r U => (A r).comp U) s t (.id ℝ E) := /-impl-/ by
  exact h.lift_compL.flows _

theorem hasDerivAt : HasDerivAt (prop A s) ((A t).comp (prop A s t)) t := /-impl-/ by
  exact h.flows_prop.hasDerivAt

theorem hasDerivAt_apply (x : E) :
    HasDerivAt (fun r => prop A s r x) (A t (prop A s t x)) t := /-impl-/ by
  simpa using (h.hasDerivAt.clm_apply (hasDerivAt_const t x))

theorem prop_apply (x : E) :
    prop A s t x = flow (fun r x => A r x) s t x := /-impl-/ by
  refine ((h.flows x).flow_of_sol (z := fun r => prop A s r x) ?_ (by simp)).symm
  exact fun _ hr => ((h.mono left_mem_uIcc hr).hasDerivAt_apply x).hasDerivWithinAt

theorem prop_trans (h' : Coeff A t u) : (prop A t u).comp (prop A s t) = prop A s u := /-impl-/ by
  ext x
  rw [ContinuousLinearMap.comp_apply, h.prop_apply, h'.prop_apply, (h.trans h').prop_apply]
  exact (h.flows x).flow_trans (h'.flows _)

theorem continuousAt : ContinuousAt (uncurry (prop A)) (s, t) := /-impl-/ by
  have := h.flows_prop.continuousAt.tendsto.comp
    (continuousAt_fst.prodMk (continuousAt_snd.prodMk continuousAt_const)
      (x := (s, t)))
  exact this

theorem hasDerivAt_left :
    HasDerivAt (fun r => prop A r t) (-((prop A s t).comp (A s))) s := /-impl-/ by
  -- Subtract the groupoid law; identify the limit via the slope at the diagonal.
  rw [hasDerivAt_iff_tendsto_slope]
  have h1 := hasDerivAt_iff_tendsto_slope.mp ((h.trans h.symm).hasDerivAt)
  rw [prop_self, ContinuousLinearMap.comp_id] at h1
  have h2 : ContinuousAt (fun r => prop A r t) s :=
    h.continuousAt.comp (x := s) (f := fun r => (r, t)) (continuousAt_id.prodMk continuousAt_const)
  refine (h2.continuousWithinAt.tendsto.mul h1).neg.congr' ?_
  filter_upwards [h.symm.localCoeff.filter_mono nhdsWithin_le_nhds] with r hr
  simp only [slope, vsub_eq_sub, prop_self, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_sub,
    ContinuousLinearMap.comp_id, hr.prop_trans (hr.symm.trans h), ← smul_neg, neg_sub]

theorem norm_le_exp :
    ‖prop A s t‖ ≤ Real.exp (∫ r in uIcc s t, ‖A r‖) := /-impl-/ by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le
  intro x
  rw [h.prop_apply, mul_comm]
  exact h.bound (h.flows x)

theorem continuousOn_prop : ContinuousOn (prop A s) (uIcc s t) :=
  fun _ hr => (h.mono left_mem_uIcc hr).hasDerivAt.continuousAt.continuousWithinAt

theorem continuousOn_prop_left : ContinuousOn (fun r => prop A r t) (uIcc s t) :=
  fun _ hr => (h.mono hr right_mem_uIcc).hasDerivAt_left.continuousAt.continuousWithinAt

/-! ### Variation of constants -/

omit h [CompleteSpace E] in
theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.integrable_clm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ → E} (hg : IntervalIntegrable g volume s t)
    {P : ℝ → E →L[ℝ] F} (hp : ContinuousOn P (uIcc s t)) :
    IntervalIntegrable (fun r => P r (g r)) volume s t := /-impl-/ by
  obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn hp
  rw [intervalIntegrable_iff] at hg ⊢
  have hp' := (intervalIntegrable_iff.mp (hp.intervalIntegrable (μ := volume))).aestronglyMeasurable
  refine (hg.norm.const_mul C).mono' ?_ ?_
  · have := (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (hp'.prodMk hg.aestronglyMeasurable)
    exact this
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact (P r).le_of_opNorm_le (hC r (uIoc_subset_uIcc hr)) _

theorem duhamel {f g : ℝ → E}
    (hg : IntervalIntegrable g volume s t)
    (hf : ∀ r ∈ uIcc s t, HasDerivWithinAt f (A r (f r) + g r) (uIcc s t) r) :
    f t = prop A s t (f s) + ∫ r in s..t, prop A r t (g r) := /-impl-/ by
  rw [ftc_uIcc (f := fun r => prop A r t (f r)) ?_ (integrable_clm hg h.continuousOn_prop_left)]
  · simp
  · intro r hr
    have hd := (h.mono hr right_mem_uIcc).hasDerivAt_left
    simpa [map_add, ← add_assoc] using hd.hasDerivWithinAt.clm_apply (hf r hr)

theorem eq_prop_apply {f : ℝ → E}
    (hf : ∀ r ∈ uIcc s t, HasDerivWithinAt f (A r (f r)) (uIcc s t) r) :
    f t = prop A s t (f s) := /-impl-/ by
  have hs := h.flows (f s)
  rw [h.prop_apply, hs.flow_of_sol hf rfl]

omit h in
open ContinuousLinearMap in
theorem prop_compL {B : ℝ → E →L[ℝ] E} {a b : ℝ} (h : Coeff B a b)
    (L : E →L[ℝ] E) :
    prop (fun u => compL ℝ E E E (B u)) a b L = (prop B a b).comp L := /-impl-/ by
  let z (u : ℝ) := (prop B a u).comp L
  have he : z a = L := by simp [z]
  refine Eq.trans (congrArg _ he.symm) (h.lift_compL.eq_prop_apply (f := z) ?_).symm
  intro u hu
  have hd := (h.mono left_mem_uIcc hu).hasDerivAt
  exact (((compL ℝ E E E).flip L).hasFDerivAt.comp_hasDerivAt _ hd).hasDerivWithinAt

theorem duhamel_hasDerivWithinAt {g : ℝ → E}
    (hg : ContinuousOn g (uIcc s t)) (x : E) :
    let f := fun r => prop A s r x + ∫ u in s..r, prop A u r (g u)
    ∀ r ∈ uIcc s t, HasDerivWithinAt f (A r (f r) + g r) (uIcc s t) r := /-impl-/ by
  intro f
  -- Build a nice solution using a primitive (of g transported back to s),
  -- check the equation and conclude by Duhamel.
  have hc := h.symm.continuousOn_prop_left.mono (uIcc_comm s t).subset
  let G : C(uIcc s t, E) := ⟨_, (hc.clm_apply hg).domRestrict⟩
  let y := fun r => prop A s r (x + ∫ u in s..r, G (clamp s t u))
  have hy : ∀ r ∈ uIcc s t, HasDerivAt y (A r (y r) + g r) r := by
    intro r hr
    have ha := h.mono left_mem_uIcc hr
    have hG : G (clamp s t r) = prop A r s (g r) := by
      change prop A ↑(clamp s t r) s (g ↑(clamp s t r)) = _
      rw [clamp_mem hr]
    have de := ha.hasDerivAt.clm_apply ((prim_deriv G r).const_add x)
    rw [hG, ← ContinuousLinearMap.comp_apply (prop A s r) (prop A r s),
      ha.symm.prop_trans ha, prop_self] at de
    exact de
  have he : EqOn f y (uIcc s t) := by
    intro r hr
    have e := (h.mono left_mem_uIcc hr).duhamel (f := y)
      (hg.mono (uIcc_subset_uIcc_left hr)).intervalIntegrable
      (fun u hu => (hy u (uIcc_subset_uIcc_left hr hu)).hasDerivWithinAt)
    rwa [show y s = x by simp [y], eq_comm] at e
  intro r hr
  rw [he hr]
  exact (hy r hr).hasDerivWithinAt.congr (fun _ hs => he hs) (he hr)

/-! ### Stability estimate -/

theorem prop_sub_prop {B : ℝ → E →L[ℝ] E} (hB : Coeff B s t) :
    prop A s t - prop B s t =
      ∫ r in s..t, (prop A r t).comp ((A r - B r).comp (prop B s r)) := /-impl-/ by
  have hc := h.continuousOn_prop_left.clm_comp
    ((h.cont.sub hB.cont).clm_comp hB.continuousOn_prop)
  simp only [Pi.sub_apply] at hc
  rw [ftc_uIcc (f := fun r => -((prop A r t).comp (prop B s r))) ?_
    hc.intervalIntegrable]
  · simp [sub_eq_add_neg, add_comm]
  · intro r hr
    have d := ((h.mono hr right_mem_uIcc).hasDerivAt_left.clm_comp
      (hB.mono left_mem_uIcc hr).hasDerivAt).neg
    apply HasDerivAt.hasDerivWithinAt
    apply d.congr_deriv
    rw [ContinuousLinearMap.neg_comp, ContinuousLinearMap.sub_comp,
      ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_assoc]
    abel

/-- Perturb a reference propagator with growth controlled by w on all
forward subintervals (in orientation s to t); lose at most exponential
in L¹ size of the coefficient error. -/
theorem norm_prop_le_of_close {B : ℝ → E →L[ℝ] E} (hB : Coeff B s t)
    {C : ℝ} (hC : 0 ≤ C)
    {w : ℝ → ℝ} (hw : ContinuousOn w (uIcc s t)) (hw0 : ∀ r ∈ uIcc s t, 0 < w r)
    (hbound : ∀ v ∈ uIcc s t, ∀ u ∈ uIcc s v, ‖prop B u v‖ * w u ≤ C * w v) :
    ‖prop A s t‖ * w s ≤ C * Real.exp (C * ∫ r in uIcc s t, ‖A r - B r‖) * w t := /-impl-/ by
  let f := fun r => ‖prop A s r‖ / w r
  let a := fun r => C * ‖A r - B r‖
  have cf : ContinuousOn f (uIcc s t) := h.continuousOn_prop.norm.div hw
    (fun r hr => (hw0 r hr).ne')
  have ca : ContinuousOn a (uIcc s t) := continuousOn_const.mul (h.cont.sub hB.cont).norm
  have ws := hw0 s left_mem_uIcc
  have wt := hw0 t right_mem_uIcc
  suffices f t ≤ C / w s * Real.exp (∫ r in uIcc s t, a r) by
    unfold a f at this
    rw [integral_const_mul, div_mul_eq_mul_div, div_le_div_iff₀ wt ws] at this
    exact this
  apply gronwall ca.intervalIntegrable (fun _ _ => mul_nonneg hC (norm_nonneg _)) cf
  intro r hr
  apply (div_le_iff₀ (hw0 r hr)).mpr
  rw [add_mul]
  refine (norm_le_insert (prop B s r) _).trans (add_le_add ?_ ?_)
  · rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ ws).mpr (hbound r hr _ left_mem_uIcc)
  · rw [(hB.mono left_mem_uIcc hr).prop_sub_prop (h.mono left_mem_uIcc hr), ← integral_mul_const]
    refine norm_integral_le_absInterval
      ((((ca.mul cf).mono (uIcc_subset_uIcc_left hr)).mul continuousOn_const).intervalIntegrable) ?_
    intro x hx
    have h1 := (le_div_iff₀ (hw0 x (uIcc_subset_uIcc_left hr hx))).mpr (hbound r hr x hx)
    refine (ContinuousLinearMap.opNorm_comp_le ..).trans ?_
    refine (mul_le_mul h1 (ContinuousLinearMap.opNorm_comp_le ..) (norm_nonneg _)
      ((norm_nonneg _).trans h1)).trans ?_
    rw [norm_sub_rev]
    unfold a f
    exact le_of_eq (by ring)

end Coeff

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode
