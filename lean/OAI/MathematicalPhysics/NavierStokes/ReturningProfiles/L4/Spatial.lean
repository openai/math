module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.L4.Local
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.L4FlowTheory
import all OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.L4FlowTheory

open OAI.Analysis
open Calculus.JointSpatial HeatKernel VectorCalculus
open scoped NormEstimates


/-!
# L⁴ regular evolution, II

* Analytic translation orbits into L⁴ upgrade to bounded continuous fields
* Spatial estimates into Wʲ⁴
-/

public noncomputable section
open Set Filter _root_.MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.L4
open scoped Analysis.NormEstimates.FastNormed Analysis.VectorCalculus.FastVector
  Analysis.HeatKernel.FastLp Analysis.Fourier.WeightedSobolev.FastSob FastSpace

local notation "B" => (R3 →ᵇ R3)

private noncomputable def reps : Submodule ℝ (E × B) where
  carrier := {p | p.1.val =ᵐ[volume] p.2}
  zero_mem' := Lp.coeFn_zero ..
  add_mem' hx hy := (Lp.coeFn_add ..).trans (EventuallyEq.add hx hy)
  smul_mem' c x (hx : x.1.val =ᵐ[volume] x.2) :=
    (Lp.coeFn_smul ..).trans (EventuallyEq.const_smul hx c)

private theorem closed_reps : IsClosed (reps : Set (E × B)) := by
  have hc := lp_ae_closed.preimage
    ((Esub.subtypeL.continuous.comp continuous_fst).prodMk
      ((bcfToLp (E := R3) ℝ).continuous.comp continuous_snd))
  convert! hc using 1
  refine Set.ext fun p => ?_
  change (p.1.val =ᵐ[volume] p.2) ↔ p.1.val =ᵐ[volume] bcfToLp ℝ p.2
  exact ⟨fun h => h.trans (bcfToLp_ae ℝ p.2).symm, fun h => h.trans (bcfToLp_ae ℝ p.2)⟩

section Calculus
variable {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {x : X}

-- Iterate a partial derivative.
private theorem analytic_partial [CompleteSpace Z] (u : X → Y → Z) (y : X → Y)
    (h : AnalyticAt ℝ (Function.uncurry u) (x, y x))
    (hy : AnalyticAt ℝ y x) (k : ℕ) :
    AnalyticAt ℝ (fun p => iteratedFDeriv ℝ k (u p) (y p)) x := by
  obtain ⟨I, U, hI, hx, hU, hy', hs⟩ :=
    mem_nhds_prod_iff'.mp h.eventually_analyticAt
  have hc : ContDiffOn ℝ ⊤ (Function.uncurry u) (I ×ˢ U) :=
    fun p hp => (hs hp).contDiffAt.contDiffWithinAt
  have hd := contDiffOn_iteratedPartial hc hU k (l := ⊤) le_top
  exact (hd.contDiffAt ((hI.prod hU).mem_nhds ⟨hx, hy'⟩)).analyticAt.comp
    (analyticAt_id.prod hy)

-- Differentiate an identity within a closed relation.
private theorem passes [CompleteSpace Y] [CompleteSpace Z]
    {M : Submodule ℝ (Y × Z)} (hm : IsClosed (M : Set (Y × Z)))
    {f : X → Y} {g : X → Z} (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x)
    (h : ∀ᶠ y in 𝓝 x, (f y, g y) ∈ M)
    (n : ℕ) (v : Fin n → X) :
    (iteratedFDeriv ℝ n f x v, iteratedFDeriv ℝ n g x v) ∈ M := by
  have ha := iteratedFDeriv_mem_closed hm (hf.prod hg).contDiffAt h v
  rw [iteratedFDeriv_prodMk hf.contDiffAt hg.contDiffAt le_rfl] at ha
  exact ha

end Calculus

/-!
## Analytic translations upgrade to bounded continuous fields

Use the identity
`f = heat 1 f - ∫ t in 0..1, heat t (Δ f)`:
heat smoothing costs just `t^(-3/8)`.
-/

section
variable {f : E} {t : ℝ}

local notation "X" => Leb 4 R3

-- Heat into B by factoring the L⁴ to L∞ operator through the
-- isometric inclusion. This gives integrability in operator norm.
attribute [local instance 101] secondCountableTopologyEither_of_left in
private theorem lifts :
    ∃ A : ℝ → X →L[ℝ] B, (∀ t > 0, ∀ f, ⇑(A t f) = heat t f) ∧ IntervalIntegrable A volume 0 1 := by
  let L := bcfToLp (d := 3) (E := R3) ℝ
  let T : (X →L[ℝ] B) →ₗᵢ[ℝ] (X →L[ℝ] Leb ⊤ R3) := L.postcomp
  let G : ℝ → X →L[ℝ] Leb ⊤ R3 := heatLp 4 ⊤
  have step (t : ℝ) (ht : 0 < t) :
      ∃ a, T a = G t ∧ ∀ f, ⇑(a f) = heat t f := by
    have h f : G t f =ᵐ[volume] heat t f := heatLp_ae le_top ht _
    have hc (f : X) := (contDiff_heat (z := t) ht Fact.out (Lp.memLp f)).continuous
    have hr f : G t f ∈ LinearMap.range L.toLinearMap := by
      have e := coe_contRep_eq (h f) (hc f)
      exact ⟨_, Lp.ext ((bcfToLp_ae ℝ _).trans (e ▸ (h f).symm))⟩
    let a := L.equivRange.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((G t).codRestrict _ hr)
    have e f : L (a f) = G t f :=
      congrArg Subtype.val (L.equivRange.apply_symm_apply ⟨_, hr f⟩)
    exact ⟨_, ContinuousLinearMap.ext e, fun f => ((a f).continuous.ae_eq_iff_eq volume (hc f)).mp
      ((bcfToLp_ae ℝ _).symm.trans ((e f) ▸ h f))⟩
  choose! A h e using step
  refine ⟨A, e, (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr ?_⟩
  obtain ⟨C, _, hb⟩ := norm_heatLp_le (𝕜 := ℝ) (d := 3) (E := R3) (p := 4) le_top 1
  have hc : ContinuousOn G (Ioi 0) :=
    fun t ht => (differentiableAt_heatLp le_top ht).continuousAt.continuousWithinAt
  have ha : ContinuousOn A (Ioi 0) :=
    T.isometry.comp_continuousOn_iff.mp (hc.congr h)
  have hi := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
    (by norm_num [heatGain] : -1 < heatGain 3 4 ⊤)
  refine (hi.1.const_mul C).mono'
    ((ha.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  simpa [← T.norm_map (A t), h t ht.1] using hb ht.1 (KernelOperators.sector_ofReal ht.1.le)

open Analysis.HeatKernel.KernelOperators BoundedContinuousFunction
variable [SpaceTheory] (A : ℝ → X →L[ℝ] B) (h : ∀ t > 0, ∀ f, ⇑(A t f) = heat t f)

include h in
private theorem smooth (ht : 0 < t) (f : E) : (heatE t f, A t f.val) ∈ reps := by
  change (heatE t f).val =ᵐ[volume] (A t f.val)
  rw [h _ ht, SpaceTheory.heatE_val ht.le]
  exact heatLp_ae le_rfl ht _

private def gen (f : E) := coordLaplacian (translate · f) 0

include h in
private theorem derivative (ht : 0 < t) (hf : AnalyticAt ℝ (translate · f) 0) (x : R3) :
    HasDerivAt (fun s => A s f.val x) (A t (gen f).val x) t := by
  refine ((evolutionOperator_heat.deriv ht Fact.out (Lp.memLp f.val) x).congr_of_eventuallyEq
    ((eventually_gt_nhds ht).mono fun s hs => congrFun (h s hs _) x)).congr_deriv ?_
  have point (u) := E.bcf_eq (show (heatE t u).val =ᵐ[volume] A t u.val from smooth A h ht u)
  let L := (evalCLM ℝ x).comp ((A t).comp Esub.subtypeL)
  have e : (fun y => L (translate y f)) = (fun y => heat t f.val (x + y)) := by
    funext y
    change A t (translate y f).val x = _
    rw [← point, heatE_translate ht.le, bcf_translate, point, h _ ht]
  change _ = L (coordLaplacian (translate · f) 0)
  rw [← coordLaplacian_clm L hf.contDiffAt, e, coordLaplacian_comp_add_left, add_zero]

open intervalIntegral in
include h in
private theorem resolve (hi : IntervalIntegrable A volume 0 1)
    (hf : AnalyticAt ℝ (translate · f) 0) :
    (f, A 1 f.val + (∫ s in (1 : ℝ)..0, A s) (gen f).val) ∈ reps := by
  have he := (SpaceTheory.continuousOn_heatE_apply f (0 : ℝ) self_mem_Ici).tendsto.mono_left
    (nhdsWithin_mono _ Ioi_subset_Ici_self)
  rw [SpaceTheory.heatE_zero] at he
  have hc := continuousOn_primitive_interval' hi right_mem_uIcc
  rw [uIcc_of_le zero_le_one] at hc
  have hp : ContinuousOn (fun t => (∫ s in (1 : ℝ)..t, A s) (gen f).val) (Icc 0 1) :=
    hc.clm_apply continuousOn_const
  have hp' := (hp 0 (left_mem_Icc.mpr zero_le_one)).tendsto.mono_left
    (nhdsWithin_le_of_mem (Icc_mem_nhdsGT zero_lt_one))
  refine closed_reps.mem_of_tendsto (he.prodMk_nhds (tendsto_const_nhds.add hp')) ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
  have e : A 1 f.val + (∫ s in (1 : ℝ)..t, A s) (gen f).val = A t f.val := by
    apply BoundedContinuousFunction.ext; intro x
    have hi' := hi.mono_set (uIcc_subset_uIcc right_mem_uIcc (mem_uIcc_of_le ht.1.le ht.2))
    let L := (evalCLM ℝ x).comp (ContinuousLinearMap.apply ℝ B (gen f).val)
    change _ + L (∫ s in (1 : ℝ)..t, A s) = _
    rw [← L.intervalIntegral_comp_comm hi']
    refine add_eq_of_eq_sub' (integral_eq_sub_of_hasDerivAt
      (f := fun s => A s f.val x) ?_ ⟨L.integrable_comp hi'.1, L.integrable_comp hi'.2⟩)
    rw [uIcc_of_ge ht.2]
    exact fun _ hs => derivative A h (ht.1.trans_le hs.1) hf _
  rw [e]; exact smooth A h ht.1 _

theorem analytic_bcf_of_translate {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {x : P} {u : P → E}
    (h : AnalyticAt ℝ (fun p : P × R3 => translate p.2 (u p.1)) (x, 0)) :
    GoodRep (u x) ∧ AnalyticAt ℝ (fun y => (u y).bcf) x := by
  have ev : ∀ᶠ y in 𝓝 x, AnalyticAt ℝ (translate · (u y)) 0 :=
    ((continuousAt_id.prodMk continuousAt_const).eventually h.eventually_analyticAt).mono
      fun y hy => hy.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have hu : AnalyticAt ℝ u x := by
    simpa [Function.comp_def] using h.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
  have hg : AnalyticAt ℝ (gen ∘ u) x := by
    simp only [Function.comp_def, gen, coordLaplacian_eq_sum_iteratedPartialDeriv]
    apply Finset.analyticAt_fun_sum _; intro i _
    exact (VectorCalculus.contDiffAt_uncurry_iteratedPartialDeriv (f := fun y z => translate z (u y)) (n := ⊤)
      h.contDiffAt [i, i] le_top).analyticAt.comp_of_eq
        (analyticAt_id.prod analyticAt_const) rfl
  obtain ⟨A, h, hi⟩ := lifts
  have h₁ := (((A 1).comp Esub.subtypeL).analyticAt _).comp hu
  have h₂ := (((∫ s in (1 : ℝ)..0, A s).comp Esub.subtypeL).analyticAt _).comp hg
  exact ⟨goodRep_of_ae (resolve A h hi ev.self_of_nhds),
    (h₁.add h₂).congr (ev.mono fun y hy => (E.bcf_eq (resolve A h hi hy)).symm)⟩

end

/-!
## Spatial jets

Translation analyticity now also in bounded continuous functions.
Thus any iterated spatial derivative is computed by translation
derivatives; working in parallel in L⁴, the L⁴ derivative
represents the classical derivative.
-/

variable [SpaceTheory] {f : E} {t : ℝ}

open BoundedContinuousFunction

private theorem rep_fixed (h : AnalyticAt ℝ (translate · f) 0) :
    GoodRep f ∧ AnalyticAt ℝ (fun y => (translate y f).bcf) 0 := by
  have ha : AnalyticAt ℝ (fun p : R3 × R3 => translate p.2 (translate p.1 f)) (0, 0) := by
    simp_rw [translate_translate]
    exact h.comp_of_eq (analyticAt_snd.add analyticAt_fst) (by simp)
  simpa using analytic_bcf_of_translate (u := (translate · f)) ha

private theorem point_iter
    (h : AnalyticAt ℝ (fun y => (translate y f).bcf) 0)
    (j : ℕ) (x : R3) :
    jetEval x (spatialJet j f) = iteratedFDeriv ℝ j (f.bcf : R3 → R3) x := by
  let L := evalCLM (β := R3) ℝ x
  have e : L ∘ (fun y => (translate y f).bcf) = fun y => f.bcf (x + y) :=
    funext fun _ => bcf_translate ..
  have h' := L.iteratedFDeriv_comp_left h.contDiffAt (le_refl (j : WithTop ℕ∞))
  rw [e, iteratedFDeriv_comp_add_left, add_zero] at h'
  exact h'.symm

theorem smooth_orbit (h : AnalyticAt ℝ (translate · f) 0) :
    GoodRep f ∧ ContDiff ℝ ⊤ (f.bcf : R3 → R3) ∧
      ∀ (j : ℕ) (v : Fin j → R3),
        (iteratedFDeriv ℝ j (translate · f) 0 v).val =ᵐ[volume]
          fun x => iteratedFDeriv ℝ j (f.bcf : R3 → R3) x v := by
  obtain ⟨hr, hb⟩ := rep_fixed h
  refine ⟨hr, contDiff_iff_contDiffAt.mpr (fun x => ?_), fun j v => ?_⟩
  · have ha : AnalyticAt ℝ (fun y => (translate y f).bcf) (x - x) := by simpa
    have he := ((evalCLM ℝ x).analyticAt _).comp
      (ha.comp (f := fun y => y - x) (analyticAt_id.sub analyticAt_const))
    simpa [Function.comp_def, bcf_translate] using he.contDiffAt (n := ⊤)
  · simp_rw [← point_iter hb]
    exact passes closed_reps h hb (Eventually.of_forall fun y => hr.translate y) j v

private theorem bcf_joint (ht : 0 < t) (h : t < life f) (x : R3) :
    GoodRep (translate x (S t f)) ∧
    AnalyticAt ℝ (fun p : ℝ × E × R3 => (translate p.2.2 (S p.1 p.2.1)).bcf) (t, f, x) := by
  refine analytic_bcf_of_translate (x := (t, f, x))
    (u := fun p : ℝ × E × R3 => translate p.2.2 (S p.1 p.2.1)) ?_
  simp_rw [translate_translate]
  exact (analytic_translate ht h x).comp_of_eq
    (f := fun p : (ℝ × E × R3) × R3 => (p.1.1, p.1.2.1, p.2 + p.1.2.2))
    (by apply ContDiffAt.analyticAt; fun_prop) (by simp)

theorem bcf_regular (ht : 0 < t) (h : t < life f) :
    GoodRep (S t f) ∧ AnalyticAt ℝ (fun p : ℝ × E => (S p.1 p.2).bcf) (t, f) := by
  obtain ⟨h, ha⟩ := bcf_joint ht h 0
  refine ⟨by simpa using h, ?_⟩
  simpa using ha.fun_comp_of_eq (x := (t, f))
    (analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const)) rfl

theorem analytic_point (ht : 0 < t) (h : t < life f) (x : R3) :
    AnalyticAt ℝ (fun p : ℝ × E × R3 => (S p.1 p.2.1).bcf p.2.2) (t, f, x) := by
  simpa [bcf_translate] using ((evalCLM ℝ (0 : R3)).analyticAt _).fun_comp (bcf_joint ht h x).2

theorem fderiv_bcf_ae (ht : 0 < t) (h : t < life f) (v : E) :
    (fderiv ℝ (S t) f v).val =ᵐ[volume] fderiv ℝ (fun g => (S t g).bcf) f v := by
  have hb : AnalyticAt ℝ (fun g => (S t g).bcf) f :=
    (bcf_regular ht h).2.fun_comp (analyticAt_const.prod analyticAt_id)
  have hd := passes closed_reps (analytic_S h) hb
    ((eventually_lt_life h).mono fun _ hg => (bcf_regular ht hg).1) 1 (fun _ => v)
  rw [iteratedFDeriv_one_apply, iteratedFDeriv_one_apply] at hd
  exact hd

theorem analytic_spatialJet (ht : 0 < t) (h : t < life f) (j : ℕ) :
    AnalyticAt ℝ (fun p : ℝ × E => spatialJet j (S p.1 p.2)) (t, f) := by
  refine analytic_partial (fun p : ℝ × E => fun y => (translate y (S p.1 p.2)).bcf) (fun _ => 0)
    ?_ analyticAt_const j
  exact (bcf_joint ht h 0).2.comp_of_eq
    (f := fun p : (ℝ × E) × R3 => (p.1.1, p.1.2, p.2))
    (by apply ContDiffAt.analyticAt; fun_prop) rfl

theorem spatialJet_apply (ht : 0 < t) (h : t < life f) (j : ℕ) (x : R3) :
    jetEval x (spatialJet j (S t f)) = iteratedFDeriv ℝ j ((S t f).bcf : R3 → R3) x := by
  have ha : AnalyticAt ℝ (fun y => (translate y (S t f)).bcf) 0 :=
    (bcf_joint ht h 0).2.comp_of_eq (analyticAt_const.prod (analyticAt_const.prod analyticAt_id)) rfl
  exact point_iter ha j x

/-! ## Spatial L⁴ estimates for all data derivatives -/

@[expose] def dataJet (k : ℕ) (t : ℝ) (f : E) (y : R3) :
    E [×k]→L[ℝ] E :=
  iteratedFDeriv ℝ k (fun g => translate y (S t g)) f

private theorem analytic_dataJet (ht : 0 < t) (h : t < life f) (k : ℕ) :
    AnalyticAt ℝ (fun p : (ℝ × E) × R3 => dataJet k p.1.1 p.1.2 p.2) ((t, f), 0) := by
  refine analytic_partial
    (fun p : (ℝ × E) × R3 => fun g => translate p.2 (S p.1.1 g)) (fun p => p.1.2)
    ?_ (analyticAt_snd.comp analyticAt_fst) k
  exact (analytic_translate ht h 0).comp_of_eq
    (f := fun p : ((ℝ × E) × R3) × E => (p.1.1.1, p.2, p.1.2))
    (by apply ContDiffAt.analyticAt; fun_prop) rfl

/-- A jointly analytic (in particular, locally bounded) family of
multilinear operators giving all order-`j` spatial derivatives of the
order-`k` data derivative in L⁴; includes evaluation by taking k=0. -/
@[expose] def mixed (k j : ℕ) (t : ℝ) (f : E) :
    R3 [×j]→L[ℝ] E [×k]→L[ℝ] E :=
  iteratedFDeriv ℝ j (dataJet k t f) 0

theorem analytic_mixed (ht : 0 < t) (h : t < life f) (k j : ℕ) :
    AnalyticAt ℝ (fun p : ℝ × E => mixed k j p.1 p.2) (t, f) :=
  analytic_partial (fun p : ℝ × E => dataJet k p.1 p.2) (fun _ => 0)
    (analytic_dataJet ht h k) analyticAt_const j

theorem mixed_ae (ht : 0 < t) (h : t < life f) (k : ℕ) (v : Fin k → E) :
    let g := iteratedFDeriv ℝ k (S t) f v
    GoodRep g ∧ ContDiff ℝ ⊤ (g.bcf : R3 → R3) ∧
      ∀ j (w : Fin j → R3), (mixed k j t f w v).val =ᵐ[volume]
        fun x => iteratedFDeriv ℝ j (g.bcf : R3 → R3) x w := by
  intro g
  let L := ContinuousMultilinearMap.apply ℝ (fun _ => E) E v
  have e : (translate · g) = L ∘ dataJet k t f := by
    funext y
    have hy := (translate y).iteratedFDeriv_comp_left (analytic_S h).contDiffAt
      (le_refl (k : WithTop ℕ∞))
    exact DFunLike.congr_fun hy.symm v
  have ha : AnalyticAt ℝ (dataJet k t f) 0 :=
    (analytic_dataJet ht h k).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have hg : AnalyticAt ℝ (translate · g) 0 := by
    rw [e]
    exact (L.analyticAt _).comp ha
  obtain ⟨hr, hc, hz⟩ := smooth_orbit hg
  refine ⟨hr, hc, fun j w => ?_⟩
  have hh := hz j w
  rw [e, L.iteratedFDeriv_comp_left ha.contDiffAt le_rfl] at hh
  exact hh

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.L4
