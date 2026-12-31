module

public import OAI.Analysis.AsymptoticField.Flow.Definition
import OAI.Analysis.AsymptoticField.Implicit
import OAI.Analysis.AsymptoticField.KSet
import OAI.Analysis.AsymptoticField.MVT
import OAI.Analysis.AsymptoticField.Param
import OAI.Analysis.AsymptoticField.Derivative
import OAI.Analysis.AsymptoticField.Integral
import OAI.Analysis.AsymptoticField.NI
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Solvability via charts

Criteria for stability from
* fundamental matrix (linear system),
* a chart of trajectories with nonsingular Jacobian (general ODE).

If a linear system has a basis of solutions, it is stable.
The crucial step is that change to Lagrangian coordinates is a NI map,
as well as having derivative zero.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public section

namespace Flow
open Set Function Filter
open scoped Topology FastCol

variable [Scale] {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  {a b : 𝓡} {U : Set X}

section
variable [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X]

private theorem family
    {S : Type} {S₀ : ℕ → Type} [Model S S₀]
    [NormedAddCommGroup S] [NormedSpace 𝓡 S]
    {T : Set S} (L : S → X →L[𝓡] X) (h : ∀ x, NearlyInternalOn (fun t => L t x) T) :
    NearlyInternalOn (fun p => L p.1 p.2) (T ×ˢ univ) :=
  resolve_moving (f := Prod.snd) (fun g => NearlyInternalOn g (T ×ˢ univ))
    (fun p => (L p.1).isLinear)
    (fun _ _ u v => u.add v)
    (fun x _ l _ => (NearlyInternalOn.id.snd.clm l).smul
      ((h x).comp NearlyInternalOn.id.fst (fun _ hp => hp.1)))

/-- Stability from a fundamental matrix. -/
theorem linStable_of_matrix {A : 𝓡 → X → X}
    (hA : NearlyInternalOn (uncurry A) (uIcc a b ×ˢ univ))
    (hl : ∀ t ∈ uIcc a b, ∃ L : X →L[𝓡] X, A t = ⇑L)
    {F : 𝓡 → X →L[𝓡] X}
    (sol : ∀ x, CTraj A (fun t => F t x) (uIcc a b))
    (hf : ∀ t ∈ uIcc a b, Bijective (F t)) :
    ∃ M, LinStable A a b M := by
  obtain ⟨G, hGF, reg⟩ := linear_family_inverse F hf
  have hG : NearlyInternalOn (fun p => G p.1 p.2) (uIcc a b ×ˢ univ) :=
    reg 0 fun x => (sol x).ni
  have hF := family F fun x => (sol x).ni
  have hFG s hs := (hGF s hs).rightInverse_of_surjective (hf s hs).2
  obtain ⟨P, hP, p⟩ := kSet_uIcc.op_bound hF
  obtain ⟨Q, hQ, q⟩ := kSet_uIcc.op_bound hG
  refine ⟨_, mul_nonneg hP hQ, hA, hl, fun s hs t ht y hy => ?_⟩
  replace ht := uIcc_subset_uIcc hs right_mem_uIcc ht
  have i := uIcc_subset_uIcc hs ht
  have n : NearlyInternalOn (fun r => G r (y r)) (uIcc s t) :=
    hG.comp (.prod .id hy.ni) (fun _ h => ⟨i h, trivial⟩)
  have d r (hr : r ∈ uIcc s t) :
      HasDerivWithinAt (fun r => G r (y r)) 0 (uIcc s t) r := by
    -- y and F(·)d have same first jet here, for d = G r (y r)
    have z := (hy.deriv r hr).sub (((sol (G r (y r))).deriv r (i hr)).mono i)
    rw [hFG r (i hr), sub_self, hasDerivWithinAt_iff_tendsto_slope] at z
    have g := (hG.continuousOn (r, 0) ⟨i hr, trivial⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsWithin_of_tendsto_nhds tendsto_id |>.prodMk_nhds z,
        eventually_mem_nhdsWithin.mono (fun _ h => ⟨i h.1, trivial⟩)⟩)
    change Tendsto (fun u => G u (slope _ r u)) _ (𝓝 (G r 0)) at g
    rw [map_zero] at g
    rw [hasDerivWithinAt_iff_tendsto_slope]
    refine g.congr' (eventually_mem_nhdsWithin.mono ?_)
    intro u hu
    rw [slope_def_module, slope_def_module, Pi.sub_apply, Pi.sub_apply, hFG r (i hr),
      sub_self, sub_zero, map_smul, map_sub, hGF u (i hu.1)]
  have e : G t (y t) = G s (y s) := n.eq_of_deriv_zero d
  conv_lhs => rw [← hFG t ht (y t), e]
  rw [mul_assoc]
  exact ((F t).le_of_opNorm_le (p t ht) _).trans
    (mul_le_mul_of_nonneg_left ((G s).le_of_opNorm_le (q s hs) _) hP)

end

/-- Continuous (NI) in time, C¹ in space. -/
structure CNIDiff (F : 𝓡 → X → X) (I : Set 𝓡) (U : Set X) : Prop where
  ni : NearlyInternalOn (uncurry F) (I ×ˢ U)
  diff : ∀ t ∈ I, ∀ x ∈ U, DifferentiableAt 𝓡 (F t) x
  ni_d : ∀ d, NearlyInternalOn (fun p => fderiv 𝓡 (F p.1) p.2 d) (I ×ˢ U)

/-- A chart of trajectories, not required to be nonsingular. -/
structure CFlowChart (v F : 𝓡 → X → X) (I : Set 𝓡) (U : Set X) : Prop where
  isOpen : IsOpen U
  base : CNIDiff F I U
  velocity : CNIDiff (fun t z => v t (F t z)) I U
  diff : ∀ t ∈ I, ∀ z ∈ U, DifferentiableAt 𝓡 (v t) (F t z)
  ode : ∀ z ∈ U, ∀ t ∈ I, HasDerivWithinAt (fun t => F t z) (v t (F t z)) I t

variable {v F : 𝓡 → X → X} {I : Set 𝓡} {x : X}

theorem CNIDiff.mono {I'} (h : CNIDiff F I U) (s : I' ⊆ I) : CNIDiff F I' U where
  ni := h.ni.mono (prod_mono s .rfl)
  diff t ht := h.diff t (s ht)
  ni_d d := (h.ni_d d).mono (prod_mono s .rfl)

theorem CFlowChart.traj (h : CFlowChart v F I U) (hx : x ∈ U) :
    CTraj v (fun t => F t x) I :=
  ⟨h.base.ni.comp (.prod .id (.const x)) (fun _ ht => ⟨ht, hx⟩), h.ode x hx⟩

/-- Fundamental matrix identity by differentiating the integral equation. -/
theorem CFlowChart.jacobian [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X]
    (h : CFlowChart v F I U) (hI : I.OrdConnected) (hx : x ∈ U) (d : X) :
    CTraj (clin v (fun t => F t x)) (fun t => fderiv 𝓡 (F t) x d) I := by
  let G y t := v t (F t y)
  let D y t := fderiv 𝓡 (fun z => v t (F t z)) y
  have n : NearlyInternalOn (fun t => D x t d) I :=
    (h.velocity.ni_d d).comp (.prod .id (.const x)) (fun _ ht => ⟨ht, hx⟩)
  refine ⟨(h.base.ni_d d).comp (.prod .id (.const x)) (fun _ ht => ⟨ht, hx⟩), fun s hs => ?_⟩
  have de : D x s d = clin v (fun t => F t x) s (fderiv 𝓡 (F s) x d) := by
    change fderiv 𝓡 (v s ∘ F s) x d = _
    rw [fderiv_comp _ (h.diff s hs x hx) (h.base.diff s hs x hx)]
    rfl
  rw [← de]
  refine ((hasDerivWithinAt_intervalIntegral hI n hs hs).add_const (fderiv 𝓡 (F s) x d)).congr_of_mem
    (fun t ht => ?_) hs
  have i := hI.uIcc_subset hs ht
  obtain ⟨L, hL, e⟩ := (isNIFunctional_intervalIntegral s t).hasFDerivWithinAt (f := G) (D := D)
    (.of_isOpen h.isOpen)
    (h.velocity.ni.comp (.prod (.snd .id) (.fst .id)) (fun _ hu => ⟨i hu.2, hu.1⟩))
    (fun y hy r hr =>
      (h.velocity.diff r (i hr) y hy).hasFDerivAt.hasFDerivWithinAt)
    (fun z => (h.velocity.ni_d z).comp (.prod (.snd .id) (.fst .id))
      (fun _ hu => ⟨i hu.2, hu.1⟩)) hx
  have E : EqOn (F t) (fun y => intervalIntegral s t (G y) + F s y) U := by
    intro y hy
    exact sub_eq_iff_eq_add.mp
      (intervalIntegral_eq_sub_of_derivWithin hI (h.traj hy).ni (h.ode y hy) hs ht).symm
  have l := (hL.add (h.base.diff s hs x hx).hasFDerivAt.hasFDerivWithinAt).congr E (E hx)
  rw [(l.hasFDerivAt (h.isOpen.mem_nhds hx)).fderiv, add_apply, e]

theorem RegOn.toNIDiff (h : RegularOn (uncurry F) (I ×ˢ U)) (hu : IsOpen U) :
    CNIDiff F I U := by
  refine ⟨h.ni, fun t ht x hx => ?_, fun d => ?_⟩
  · exact ((h.comp ((RegularOn.const t).prod RegularOn.id) (fun _ hy => ⟨ht, hy⟩)).diff
      x hx).differentiableAt (hu.mem_nhds hx)
  · refine (h.sliceCds_right_prod hu [d]).ni.congr ?_
    exact fun _ _ => (dirDerivWithin_univ ..).symm

variable [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X]

theorem CNIDiff.ni_deriv (h : CNIDiff F I U) :
    NearlyInternalOn (fun p => fderiv 𝓡 (F p.1.1) p.1.2 p.2) ((I ×ˢ U) ×ˢ univ) :=
  family _ h.ni_d

theorem CNIDiff.comp {V : Set X} (hv : CNIDiff v I V) (hf : CNIDiff F I U)
    (m : ∀ t ∈ I, MapsTo (F t) U V) :
    CNIDiff (fun t z => v t (F t z)) I U := by
  have mm : MapsTo (fun p => (p.1, F p.1 p.2)) (I ×ˢ U) (I ×ˢ V) :=
    fun _ h => ⟨h.1, m _ h.1 h.2⟩
  have g t ht z hz := hv.diff t ht (F t z) (m t ht hz)
  refine ⟨hv.ni.comp (NearlyInternalOn.id.fst.prod hf.ni) mm,
    fun t ht z hz => (g t ht z hz).comp z (hf.diff t ht z hz), fun d => ?_⟩
  refine (hv.ni_deriv.comp ((NearlyInternalOn.id.fst.prod hf.ni).prod (hf.ni_d d))
    (fun _ h => ⟨mm h, trivial⟩)).congr fun p hp => ?_
  exact DFunLike.congr_fun (fderiv_comp _ (g _ hp.1 _ hp.2) (hf.diff _ hp.1 _ hp.2)) d

theorem CNIDiff.clin_ni (hv : CNIDiff v I univ) {y : 𝓡 → X} (hy : NearlyInternalOn y I) :
    NearlyInternalOn (uncurry (clin v y)) (I ×ˢ univ) :=
  hv.ni_deriv.comp
    ((NearlyInternalOn.id.fst.prod
      (hy.comp NearlyInternalOn.id.fst (fun _ hp => hp.1))).prod NearlyInternalOn.id.snd)
    (fun _ hp => ⟨⟨hp.1, trivial⟩, trivial⟩)

theorem CNIDiff.chartOn {V : Set X} (hv : CNIDiff v I V) (hf : CNIDiff F I U)
    (m : ∀ t ∈ I, MapsTo (F t) U V) (hu : IsOpen U)
    (hd : ∀ z ∈ U, ∀ t ∈ I, HasDerivWithinAt (fun t => F t z) (v t (F t z)) I t) :
    CFlowChart v F I U :=
  ⟨hu, hf, hv.comp hf m, fun t ht _ hz => hv.diff t ht _ (m t ht hz), hd⟩

theorem CNIDiff.chart (hv : CNIDiff v I univ) (hf : CNIDiff F I U) (hu : IsOpen U)
    (hd : ∀ z ∈ U, ∀ t ∈ I, HasDerivWithinAt (fun t => F t z) (v t (F t z)) I t) :
    CFlowChart v F I U :=
  hv.chartOn hf (fun _ _ => mapsTo_univ _ _) hu hd

theorem CFlowChart.stable (h : CFlowChart v F (uIcc a b) U)
    (hv : CNIDiff v (uIcc a b) univ) (hx : x ∈ U)
    (hj : ∀ t ∈ uIcc a b, Bijective (fderiv 𝓡 (F t) x)) :
    StableFlow v a b (F a x) :=
  ⟨_, h.traj hx, rfl, linStable_of_matrix (hv.clin_ni (h.traj hx).ni)
    (fun _ _ => ⟨_, rfl⟩)
    (h.jacobian ordConnected_uIcc hx) hj⟩

theorem RegOn.chart (hv : RegularOn (uncurry v) (I ×ˢ univ))
    (hf : RegularOn (uncurry F) (I ×ˢ U)) (hu : IsOpen U)
    (hd : ∀ z ∈ U, ∀ t ∈ I, HasDerivWithinAt (fun t => F t z) (v t (F t z)) I t) :
    CFlowChart v F I U :=
  (RegOn.toNIDiff hv isOpen_univ).chart (RegOn.toNIDiff hf hu) hu hd

end Flow

end

end OAI.Analysis.AsymptoticField
