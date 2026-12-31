module

public import OAI.Analysis.IncompressibleFlow.Vorticity.Families
public import OAI.Analysis.IncompressibleFlow.Vorticity.Chamber.ParabolicContinuation
public import Mathlib.MeasureTheory.Integral.CircleIntegral
import OAI.Analysis.Analytic.BanachSpace.Holo.HolomorphicFamilies
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import OAI.Analysis.Volterra.Continuation

/-! # Holomorphic dependence for chambers

We handle classical solutions given pointwise holomorphic inputs
(`HolTheory`), and the mild equation varying all inputs in a Banach
space (`Knobs`). In both cases (and for the rough flux equation of
Paper I) we use `hol_poly`, specializing Volterra theory to the
polynomial equations here. This also gives the openness needed for
real-data probes. For raw PDE inputs, Cauchy's formula with separating
families of evaluations is useful to upgrade pointwise holomorphy; we
also use three-point tests for Banach-valued histories.
-/

open OAI.Analysis.Analytic.BanachSpace OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.Calculus.RightDerivative OAI.Analysis.HeatKernel OAI.Analysis.NormEstimates
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus

namespace OAI.Analysis.IncompressibleFlow

@[expose] public noncomputable section

open Set Filter _root_.MeasureTheory
open scoped Topology ContDiff

namespace Vorticity

open scoped FastNormed FastVector

/-! ## Physical-space holomorphy

Bounded periodic families holomorphic at points are holomorphic in BUC.
We use the measurability detection theorem together with Cauchy's integral formula.
-/

namespace Holo

open Metric Complex

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

private theorem circle_map {f : ℂ → E} {c : ℂ} {r : ℝ} (hf : CircleIntegrable f c r)
    (A : E →L[ℂ] F) :
    A (∮ z in C(c, r), f z) = ∮ z in C(c, r), A (f z) := by
  unfold circleIntegral
  rw [← A.intervalIntegral_comp_comm hf.out]
  simp only [map_smul]

theorem differentiableOn_of_probe {ι : Type*} {f : ℂ → E} {D : Set ℂ} (hD : IsOpen D)
    (A : ι → E →L[ℂ] F) (hA : ∀ x y, (∀ i, A i x = A i y) → x = y)
    (hi : ∀ c r, 0 < r → closedBall c r ⊆ D → CircleIntegrable f c r)
    (hol : ∀ i, DifferentiableOn ℂ (fun z => A i (f z)) D) :
    DifferentiableOn ℂ f D := by
  intro c hc
  obtain ⟨r, hr, sub⟩ := nhds_basis_closedBall.mem_iff.mp (hD.mem_nhds hc)
  have h := hi c r hr sub
  have hd := (hasFPowerSeriesOn_cauchy_integral (R := ⟨r, hr.le⟩) h hr).analyticAt.differentiableAt
  change DifferentiableAt ℂ (fun w => (2 * Real.pi * I)⁻¹ •
    ∮ z in C(c, r), (z-w)⁻¹ • f z) c at hd
  refine (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [ball_mem_nhds c hr] with w hw
  have hi' : CircleIntegrable (fun z => (z-w)⁻¹ • f z) c r := by
    refine h.continuousOn_smul (g := fun z => (z-w)⁻¹) ?_
    rw [abs_of_pos hr]
    exact (continuousOn_id.sub continuousOn_const).inv₀ fun z hz =>
      sub_ne_zero.mpr <| by rintro rfl; exact disjoint_left.mp sphere_disjoint_ball hz hw
  refine hA _ _ (fun i => ?_)
  rw [map_smul, circle_map hi']
  simp only [map_smul]
  rw [((hol i).mono sub).circleIntegral_sub_inv_smul hw,
    inv_smul_smul₀ two_pi_I_ne_zero]

end Holo

open scoped FastVorticity

theorem differentiableOn_toBUC {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [CompleteSpace E] [SecondCountableTopology E]
    {D : Set ℂ} {k d : ℕ} {L M : ℝ} {f : ℂ → V d → E}
    (hD : IsOpen D) (hL : 0 < L) (hf : ∀ z ∈ D, SpatiallyPeriodic k L (f z))
    (hb : ∀ z ∈ D, bcNorm k (f z) ≤ M)
    (hh : ∀ x, DifferentiableOn ℂ (f · x) D) :
    DifferentiableOn ℂ (fun z => toBUC k (f z)) D := by
  refine Holo.differentiableOn_of_probe hD (BUC.evalCLM ℂ) (fun _ _ => BUC.ext) ?_ ?_
  · intro c r hr sub
    have maps t := sub (Metric.sphere_subset_closedBall (circleMap_mem_sphere c hr.le t))
    have h : MeasPer k L (fun t => f (circleMap c r t)) (Icc 0 (2*Real.pi)) :=
      ⟨fun t _ => hf _ (maps t), ⟨M, fun t _ => hb _ (maps t)⟩,
       fun x => ((hh x).continuousOn.comp_continuous (continuous_circleMap c r)
         maps).aestronglyMeasurable⟩
    exact (h.histOn_toBUC hL measurableSet_Icc).intervalIntegrable (by positivity)
  · exact fun x => (hh x).congr fun z hz => congrFun ((hf z hz).coe_toBUC hL) x

namespace Chamber

/-! ## Holomorphic families of Volterra inputs -/
section

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] {D : Set P}

section
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  {I : Set ℝ}

/-- A family of bounded measurable histories with a uniform bound, holomorphic
at fixed time. -/
structure HolHist (D : Set P) (I : Set ℝ) (u : P → ℝ → V) : Prop where
  hist : ∀ z ∈ D, HistOn (u z) I
  bdd : ∃ M, ∀ z ∈ D, ∀ t ∈ I, ‖u z t‖ ≤ M
  hol : ∀ t ∈ I, DifferentiableOn ℂ (u · t) D

theorem HolHist.const (v : V) : HolHist D I (fun _ _ => v) :=
  ⟨fun _ _ => .const v, ⟨_, fun _ _ _ _ => le_rfl⟩, fun _ _ => differentiableOn_const _⟩

theorem HolHist.map {u : P → ℝ → V} (h : HolHist D I u) (A : V →L[ℂ] W) :
    HolHist D I (fun z t => A (u z t)) :=
  let ⟨M, hm⟩ := h.bdd
  ⟨fun z hz => (h.hist z hz).map A,
    ⟨‖A‖ * M, fun z hz t ht => A.le_of_opNorm_le_of_le le_rfl (hm z hz t ht)⟩,
    fun t ht => A.differentiable.comp_differentiableOn (h.hol t ht)⟩

lemma HolHist.fst {u : P → ℝ → V × W} (h : HolHist D I u) :
    HolHist D I (fun z t => (u z t).1) :=
  h.map (.fst ℂ _ _)

lemma HolHist.snd {u : P → ℝ → V × W} (h : HolHist D I u) :
    HolHist D I (fun z t => (u z t).2) :=
  h.map (.snd ℂ _ _)

lemma HolHist.run {u : P → MeasHist V} (h : HolHist D I (fun z _ => u z)) :
    HolHist D I (fun z => ⇑(u z)) :=
  let ⟨M, hm⟩ := h.bdd
  ⟨fun z _ => (u z).histOn, ⟨M, fun z hz t ht => ((u z).bound t).trans (hm z hz t ht)⟩,
    fun t ht => (MeasHist.eval ℂ t).differentiable.comp_differentiableOn (h.hol t ht)⟩

lemma HolHist.static {M : ℝ} {u : P → V}
    (hb : ∀ z ∈ D, ‖u z‖ ≤ M) (hd : DifferentiableOn ℂ u D) :
    HolHist D I (fun z _ => u z) :=
  ⟨fun _ _ => .const _, ⟨M, fun z hz _ _ => hb z hz⟩, fun _ _ => hd⟩

end

/-- Holomorphic family of viscosities with uniform parabolicity and sector condition. -/
structure Fluid (D : Set P) (I : Set ℝ) (ν : P → ℝ → ℂ) : Prop extends HolHist D I ν where
  lower : ∃ m > 0, ∀ z ∈ D, ∀ t ∈ I, m ≤ (ν z t).re
  sector : ∀ z ∈ D, ∀ t ∈ I, ‖ν z t‖ ≤ 4 * (ν z t).re

lemma Fluid.diffusive {I : Set ℝ} {ν : P → ℝ → ℂ} (h : Fluid D I ν) (z) (hz : z ∈ D) :
    Diffusive (ν z) I :=
  let ⟨_, hm, hb⟩ := h.lower
  ⟨h.hist z hz, ⟨_, hm, hb z hz⟩, h.sector z hz⟩

/-! ## Holomorphic selector

We use a post-operator on the kernel to allow the "flux" version of the
equation, in which one applies an exterior derivative after the propagator.
-/

open Volterra
variable {a b : ℝ}

lemma kernelOn_post {V W X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K : ℝ → ℝ → V →L[ℝ] W} {M p : ℝ} (h : KernelOn a b M p K) (A : W →L[ℝ] X) :
    KernelOn a b (‖A‖ * M) p (fun t s => A.comp (K t s)) where
  nonneg := mul_nonneg (norm_nonneg _) h.nonneg
  order := h.order
  cont x := A.continuous.comp_continuousOn (h.cont x)
  bound _ _ hs hst ht := (A.opNorm_comp_le _).trans
    ((mul_le_mul_of_nonneg_left (h.bound hs hst ht) (norm_nonneg A)).trans_eq (mul_assoc ..).symm)

-- Pin the codomain type to ease inference.
private lemma op_comp {Q V W : Type} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    {g : Q → V →L[ℂ] W} {f : P → Q} {S : Set Q}
    (hg : DifferentiableOn ℂ g S) (hf : DifferentiableOn ℂ f D) (hm : MapsTo f D S) :
    DifferentiableOn ℂ (g ∘ f) D := hg.comp hf hm

lemma Fluid.prop_hol
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [CompleteSpace E]
    {ν : P → ℝ → ℂ} (h : Fluid D (Icc a b) ν)
    (hD : IsOpen D) (d i j : ℕ) (t s : ℝ) (hs : a ≤ s) (hst : s < t) (ht : t ≤ b) :
    DifferentiableOn ℂ (fun z => prop (d := d) (E := E) (ν z) i j t s) D := by
  have sub := Icc_subset_Icc hs ht
  have hv z hz := (h.diffusive z hz).mono sub
  refine op_comp (g := heatBUC (d := d) (E := E) i j)
    (f := fun z => elapsed (ν z) t s) (S := {z : ℂ | 0 < z.re})
    (fun z hz => (differentiableAt_heatBUC i j hz).differentiableWithinAt)
    ?_ (fun z hz => (hv z hz).pos_elapsed hst)
  obtain ⟨M, hb⟩ := h.bdd
  simp only [elapsed, intervalIntegral.integral_of_le hst.le]
  refine Holo.differentiableOn_integral hD ?_ (fun z hz => ((hv z hz).iv hst.le).1)
    ?_ (integrable_const M)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact h.hol _ (sub (Ioc_subset_Icc_self hr))
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr z hz
    exact hb z hz _ (sub (Ioc_subset_Icc_self hr))

section
variable {d k n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedSpace ℂ E] [CompleteSpace E]
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- A holomorphic family of inputs. At parameters with at least one solution,
we suppose a solution is selected. Then near any such successful parameter:

* the selection is holomorphic;
* the family stays successful, with a uniform solution bound.

`good z` should be the notion of success convenient for the caller (so it
can be an equation in the unbundled formalism, etc.). -/
theorem hol_poly
    (B : W →L[ℂ] BUC k (V d) E →L[ℂ] BUC n (V d) E)
    (A : BUC (n+1) (V d) E →L[ℂ] BUC k (V d) E)
    (good : P → Prop) (u : P → ℝ → BUC k (V d) E)
    {ν : P → ℝ → ℂ} {H : P → ℝ → W} {F : P → ℝ → BUC n (V d) E}
    {L : P → ℝ → BUC k (V d) E →L[ℂ] W} {f : P → BUC k (V d) E}
    (hab : a ≤ b) (hD : IsOpen D)
    (h : Fluid D (Icc a b) ν)
    (hl : HolHist D (Icc a b) L)
    (hh : HolHist D (Icc a b) H)
    (hf : HolHist D (Icc a b) F)
    (hi : HolHist D (Icc a b) (fun z _ => f z))
    (sel : ∀ z ∈ D,
      let S := Solves a b (fun t s => (A.restrictScalars ℝ).comp (kernel (ν z) n (n+1) t s))
        (poly B (L z) (H z) (F z)) (fun t => prop (ν z) k k t a (f z))
      (good z → S (u z)) ∧ (∀ y, S y → good z)) :
    ∀ z ∈ D, good z →
    (∀ t ∈ Icc a b, DifferentiableAt ℂ (u · t) z) ∧
    ∃ R, ∀ᶠ w in 𝓝 z, good w ∧ Bound a b R (u w) := by
  obtain ⟨C, hc⟩ := exists_propBounds ℂ d E n
  have hd := h.prop_hol (E := E) hD d
  obtain ⟨R, bf⟩ := hi.bdd
  have df := hi.hol _ (left_mem_Icc.mpr hab)
  obtain ⟨m, hm, bm⟩ := h.lower
  have hlow z hz : Lower (ν z) (Icc a b) (max 1 m⁻¹) :=
    lower_of_inv (le_max_left ..) fun t ht =>
      (inv_le_of_inv_le₀ hm (le_max_right ..)).trans (bm z hz t ht)
  intro z hz hg
  refine (smooth_selector (u := u) (C := C * R)
    (N := fun z => poly B (L z) (H z) (F z))
    (v := fun z t => prop (ν z) k k t a (f z))
    hD
    (fun w hw => kernelOn_post (hc.kernelOn (h.diffusive w hw) hab (.inr rfl) (hlow w hw)
      (le_max_left ..) (le_max_right ..)) (A.restrictScalars ℝ)) ?_
    (fun w hw => .of_continuousOn ((h.diffusive w hw).continuousOn_free hab (f w)))
    ?_ ?_ ?_
    (fun w hw ⟨y, hy⟩ => (sel w hw).1 ((sel w hw).2 y hy)) hz ((sel z hz).1 hg)).imp
      (fun h t ht => (h t ht).differentiableAt (by simp))
      (fun ⟨r, hr⟩ => ⟨r, (hr.and (hD.mem_nhds hz)).mono fun w hw =>
        ⟨(sel w hw.2).2 _ hw.1.1, hw.1.2⟩⟩)
  · intro U _
    obtain ⟨N, bl⟩ := hl.bdd
    obtain ⟨V, bh⟩ := hh.bdd
    obtain ⟨S, bF⟩ := hf.bdd
    obtain ⟨M, hM⟩ := poly_ball (a := a) (b := b) B N V S U
    exact ⟨M, fun w hw => hM (hl.hist w hw) (hh.hist w hw) (hf.hist w hw)
      (fun t ht => bl w hw t ht) (fun t ht => bh w hw t ht) (fun t ht => bF w hw t ht)⟩
  · intro w hw t ht
    exact ContinuousLinearMap.le_of_opNorm_le_of_le _
      (hc.flat ((h.diffusive w hw).restrict le_rfl ht.2) ht.1 k) (bf w hw t ht)
  · intro t s hs hst ht
    have hs' : s ∈ Icc a b := ⟨hs, hst.le.trans ht⟩
    have hm : MapsTo Prod.fst (D ×ˢ (univ : Set (BUC k (V d) E))) D := fun _ h => h.1
    have hp := op_comp (hd n (n+1) t s hs hst ht) differentiableOn_fst hm
    have dh := ((hh.hol s hs').comp differentiableOn_fst hm).add
      ((op_comp (hl.hol s hs') differentiableOn_fst hm).clm_apply differentiableOn_snd)
    have dn := (B.isBoundedBilinearMap.differentiable.comp_differentiableOn
        (dh.prodMk differentiableOn_snd)).neg.add
      ((hf.hol s hs').comp differentiableOn_fst hm)
    exact A.differentiable.comp_differentiableOn (hp.clm_apply dn)
  · intro t ht
    rcases ht.1.eq_or_lt with rfl | lt
    · simpa only [prop_self] using df
    · exact (hd k k t a le_rfl lt ht.2).clm_apply df

end

/-! ## Classical families given pointwise holomorphy -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [CompleteSpace E] [SecondCountableTopology E]
  {L : ℝ} {k : ℕ} {U : Set ℂ} {ν : ℂ → ℝ → ℂ}

lemma holHist_toBUC {H : ℂ → ℝ → R3 → E}
    (ho : IsOpen U) (hL : 0 < L)
    (hr : ∀ z ∈ U, MeasPer k L (H z) (Icc a b))
    (hb : ∃ M, ∀ z ∈ U, ∀ t ∈ Icc a b, bcNorm k (H z t) ≤ M)
    (hd : ∀ t ∈ Icc a b, ∀ x, DifferentiableOn ℂ (H · t x) U) :
    HolHist U (Icc a b) (fun z => toBUC k ∘ H z) := by
  obtain ⟨M, bM⟩ := hb
  exact ⟨fun z hz => (hr z hz).histOn_toBUC hL measurableSet_Icc,
    ⟨M, fun z hz t ht => ((hr z hz).slice t ht).norm_toBUC hL |>.trans_le (bM z hz t ht)⟩,
    fun t ht => differentiableOn_toBUC ho hL (fun z hz => (hr z hz).slice t ht)
      (fun z hz => bM z hz t ht) (hd t ht)⟩

/-- When solutions are known on the full domain; it suffices to check that they
lift physically and have pointwise-holomorphic initial data with a bound. -/
lemma hol_solution
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] {n : ℕ}
    (B : W →L[ℂ] BUC k R3 E →L[ℂ] BUC n R3 E)
    (A : BUC (n+1) R3 E →L[ℂ] BUC k R3 E)
    (P : BUC k R3 E →L[ℂ] W)
    {H : ℂ → ℝ → W} {F : ℂ → ℝ → BUC n R3 E} {u : ℂ → ℝ → R3 → E}
    (ho : IsOpen U) (hL : 0 < L) (hab : a ≤ b) (hn : Fluid U (Icc a b) ν)
    (hh : HolHist U (Icc a b) H)
    (hf : HolHist U (Icc a b) F)
    (hr : ∀ z ∈ U, CxPer k L (u z) (Icc a b))
    (hb : ∃ M, ∀ z ∈ U, bcNorm k (u z a) ≤ M)
    (hd : ∀ x, DifferentiableOn ℂ (u · a x) U)
    (hs : ∀ z ∈ U, Solves a b
      (fun t s => (A.restrictScalars ℝ).comp (kernel (ν z) n (n+1) t s))
      (poly B (fun _ => P) (H z) (F z))
      (fun t => prop (ν z) k k t a (toBUC k (u z a))) (toBUC k ∘ u z)) :
    (∀ t ∈ Icc a b, ∀ x, DifferentiableOn ℂ (u · t x) U) ∧
    (∀ t ∈ Icc a b, DifferentiableOn ℂ (fun z => toBUC k (u z t)) U) := by
  have hi z hz : SpatiallyPeriodic k L (u z a) := (hr z hz).slice a (left_mem_Icc.mpr hab)
  obtain ⟨M, hM⟩ := hb
  have gain := hol_poly B A (fun _ => True) (fun z => toBUC k ∘ u z) hab ho hn
    (.const P) hh hf
    (.static (fun z hz => ((hi z hz).norm_toBUC hL).trans_le (hM z hz))
      (differentiableOn_toBUC ho hL hi hM hd))
    (fun z hz => ⟨fun _ => hs z hz, fun _ _ => trivial⟩)
  have g t (ht : t ∈ Icc a b) : DifferentiableOn ℂ (fun z => toBUC k (u z t)) U :=
    fun z hz => ((gain z hz trivial).1 t ht).differentiableWithinAt
  refine ⟨fun t ht x => ?_, g⟩
  have p := ((BUC.evalCLM (k := k) (F := E) ℂ x).differentiable.comp_differentiableOn (g t ht))
  exact p.congr
    fun z hz => congrFun ((hr z hz).coe_toBUC hL t ht).symm x

lemma hol_biotSavart [KernelTheory] {r : ℝ} {f : ℂ → R3 → C3}
    (hr : 0 < r) (hL : 0 < L)
    (hf : ∀ z ∈ U, SpatiallyPeriodic k L (f z))
    (hd : DifferentiableOn ℂ (fun z => toBUC k (f z)) U)
    (x) : DifferentiableOn ℂ (fun z => biotSavart r (f z) x) U :=
  (((BUC.evalCLM ℂ x).comp (BUC.bsCLM hr)).differentiable.comp_differentiableOn hd).congr
    fun z hz => congrArg (biotSavart r · x) ((hf z hz).coe_toBUC hL).symm

lemma HolVisc.fluid (h : HolVisc U (Icc a b) ν) : Fluid U (Icc a b) ν :=
  ⟨⟨fun z hz => (h.visc z hz).diffusive.toHistOn, h.bdd, h.hol⟩,
    h.lower, fun z hz => (h.visc z hz).sector⟩

lemma HolField.lift {f : ℂ → ℝ → R3 → E} (h : HolField U L (Icc a b) f)
    (ho : IsOpen U) (hL : 0 < L) :
    HolHist U (Icc a b) (fun z => toBUC 2 ∘ f z) :=
  holHist_toBUC ho hL (fun z hz => (h.reg z hz).measPer hL measurableSet_Icc) h.bdd h.hol

variable {B : (R3 → C3) → (R3 → E) → R3 → E}

omit [SecondCountableTopology E] in
private lemma tr_complex {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {S : (R3 → R3) → (R3 → X) → R3 → X}
    (hS : IsTransport S) (hB : IsTransport B)
    (j : X →L[ℝ] E) (he : ∀ v g x, ContDiff ℝ 2 g →
      B (complexify v) (fun y => j (g y)) x = j (S v g x))
    {μ : ℝ → ℝ} {v : ℝ → R3 → R3} {G : ℝ → R3 → X} {g : R3 → X}
    (hL : 0 < L) (hab : a ≤ b) (hn : Visc μ (Icc a b))
    (hv : CxRPer 2 L v (Icc a b)) (hF : CxRPer 2 L G (Icc a b)) (hf : SpatiallyPeriodic 2 L g) :
    EqOn (fun t x => j (trSelect S L μ v G a g t x))
      (trSelect B L (Complex.ofReal ∘ μ) (complexify ∘ v)
        (fun t x => j (G t x)) a (fun x => j (g x))) (Icc a b) := by
  obtain ⟨hu, h⟩ := hn.solve_tr hS hL hab le_rfl (by decide) hv hF hf
  refine hn.ofReal.eq_trSelect hB hL
    (hv.lin0 hL (.map (ofRealVec ℂ))) (hF.lin0 hL (.map j))
    (hu.lin0 hL (.map j)) ?_ ?_
  · refine (HasDtR.map h j).congr (eqOn_refl ..) (fun t ht => funext fun x => ?_)
    have hd := (hu.slice t ht).1
    dsimp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Function.comp_apply]
    rw [he _ _ _ hd, coordLaplacian_clm j hd.contDiffAt, map_add, map_sub, map_smul,
      ← Complex.coe_algebraMap, algebraMap_smul]
  · rw [trSelect_initial]

theorem holTheory [KernelTheory] : HolTheory where
  hol_toBUC := differentiableOn_toBUC
  passenger hB := by
    intro a b L D ν H F u ho hL hab hn hH hF hu he hb hi
    refine (hol_solution (hB.bucBil.lift 1) (.id ℂ _) 0 ho hL hab hn.fluid
      (hH.lift ho hL) ((hF.lift ho hL).map (BUC.orderCLM ℂ (Nat.le_succ 1)))
      hu hb hi ?_).1
    intro z hz
    have hv := hn.visc z hz
    have hh := hH.reg z hz
    have hf := hF.reg z hz
    exact (hv.diffusive.tr_setup (n := 1) hB hL hab (CxRPer.measPer hh hL measurableSet_Icc)
      hf).1.lift (hu z hz)
        ((hv.trEq_iff_duhamel hB hL (hh.of_le (by decide)) (hf.of_le (by decide))
          (hu z hz)).mp (he z hz))
  active {a b L D ν H F w} ho hL hab hn hH hF hw he hb hi := by
    refine (hol_solution (BUCBil.lieTwo.lift 1) (.id ℂ _)
      ((1 : ℂ) • BUC.bsCLM hL) ho hL hab hn.fluid (hH.lift ho hL)
      ((hF.lift ho hL).map (BUC.orderCLM ℂ (Nat.le_succ 1))) hw hb hi ?_).imp id
        (fun buc t ht x => (hH.hol t ht x).add
          (hol_biotSavart hL hL (fun z hz => (hw z hz).slice t ht) (buc t ht) x))
    intro z hz
    have hv := hn.visc z hz
    have adm : Admissible 2 L a b (ν z) 1 (H z) (F z) :=
      ⟨le_rfl, hL, hab, hv.diffusive, .const 1,
        CxRPer.measPer (hH.reg z hz) hL measurableSet_Icc,
        CxRPer.measPer (hF.reg z hz) hL measurableSet_Icc⟩
    exact (Admissible.setup (n := 1) adm).lift (hw z hz)
      ((hv.active_iff (σ := 1) hL (.const 1) (hH.reg z hz) (hF.reg z hz) (hw z hz)).mp
        (by rw [inducedSpeed_one]; exact he z hz))
  impulse_complex :=
    tr_complex .lieOne .lieOne (ofRealVec ℂ) (fun _ _ _ _ => lieOne_ofRealVec ..)
  passive_complex :=
    tr_complex .advect .advect Complex.ofRealCLM (fun v g x hg =>
      (advect_ofRealVec ..).trans (advect_clm v _ (hg.differentiable (by decide) x)))

end
end

open Knobs Metric

/-! ## Holomorphy into continuous histories -/

private theorem hol_hist {E F T : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    [TopologicalSpace T] [CompactSpace T] {f : E → C(T, F)}
    {S : Set E} (hs : IsOpen S)
    (hol : ∀ t, DifferentiableOn ℂ (fun x => f x t) S)
    (bd : ∀ x ∈ S, ∃ M, ∀ᶠ y in 𝓝 x, ‖f y‖ ≤ M) :
    ContDiffOn ℂ ∞ f S := by
  apply Holo.contDiffOn hs
  intro x hx
  obtain ⟨M, hm⟩ := bd x hx
  have hn := (norm_nonneg _).trans hm.self_of_nhds
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp (hm.and (hs.mem_nhds hx))
  suffices test : Holo.Tested F f (ball x r) M from
    ((test.differentiableOn isOpen_ball).differentiableAt
      (ball_mem_nhds _ hr)).differentiableWithinAt
  intro _ _ _ _ _ _ _ _ _ _ hK H
  exact (ContinuousMap.norm_le _ (mul_nonneg hK hn)).mpr fun t =>
    H (fun y => f y t) M ((hol t).mono fun _ hy => (sub hy).2)
      (fun y hy => ((f y).norm_coe_le_norm t).trans (sub hy).1)

/-! ## Use chamber paths in a complex neighborhood -/

section

variable {k : ℕ} {L a b : ℝ}

lemma knobs_admissible {𝕜 : Type} [RCLike 𝕜] {q : Knobs 𝕜 k L}
    (hk : 2 ≤ k) (hL : 0 < L) (hab : a ≤ b) (h : Diffusive q.ν (Icc a b)) :
    Admissible k L a b q.ν q.σ q.ambient 0 :=
  ⟨hk, hL, hab, h, q.2.2.1.histOn, meas_ambient q.2.2.2, .zero⟩

/-- Holomorphic selector on a ball of inputs, assuming uniform
parabolicity on that ball. -/
private lemma gain [KernelTheory]
    (hk : 2 ≤ k) (hL : 0 < L) (hab : a ≤ b)
    {S : Set (Knobs ℂ k L)} {m M : ℝ} (hs : IsOpen S) (hb : ∀ p ∈ S, ‖p‖ ≤ M)
    (hm : 0 < m) (hp : ∀ p ∈ S, ∀ t ∈ Icc a b, m ≤ (p.ν t).re ∧ ‖p.ν t‖ ≤ 4 * (p.ν t).re) :
    ∀ q ∈ S, Works a b q →
      (∀ t ∈ Icc a b, DifferentiableAt ℂ (fun z => toBUC k (run a z t)) q) ∧
      ∃ B, ∀ᶠ y in 𝓝 q, Works a b y ∧ Volterra.Bound a b B (toBUC k ∘ run a y) := by
  obtain _|n := k
  · contradiction
  have all : HolHist S (Icc a b) (fun p _ => p) := .static hb differentiableOn_id
  have hv : Fluid S (Icc a b) ν :=
    ⟨all.snd.fst.run, ⟨m, hm, fun p h t ht => (hp p h t ht).1⟩, fun p h t ht => (hp p h t ht).2⟩
  have hl : HolHist S (Icc a b) σ := all.snd.snd.fst.run
  let i := (perBUC ℂ (n+1) L 3 C3).subtypeL
  have hh : HolHist S (Icc a b) (fun p => toBUC (n+1) ∘ p.ambient) := by
    simp only [ambient, Function.comp_def, toBUC_coe]
    exact all.snd.snd.snd.run.map i
  -- Match to the active-equation setup (zero forcing input is constant).
  let v := BUC.bsCLM (𝕜 := ℂ) (k := n+1) hL
  refine hol_poly (BUCBil.lieTwo.lift n) (.id ℂ _) (Works a b)
    (fun z => toBUC (n+1) ∘ run a z) hab hs hv
    (hl.map (ContinuousLinearMap.smulRight (.id ℂ _) v)) hh
    (.const (BUC.orderCLM ℂ (Nat.le_succ n) (toBUC (n+1) 0)))
    (all.fst.map i) ?_
  intro q hq
  have hd := hv.diffusive q hq
  have adm := knobs_admissible hk hL hab hd
  constructor
  · intro w
    have g := adm.setup.lift w.regular.cx w.regular.eqn
    rw [chamberSpeed_initial, init, toBUC_coe] at g
    exact g
  · intro y hy
    obtain ⟨cx, eqn, start⟩ := adm.setup.raw hy q.1.property
    exact ⟨(adm.success cx eqn start).1, hd.pos⟩

private lemma hol_motion [KernelTheory]
    (hk : 2 ≤ k) (hL : 0 < L) (hab : a ≤ b) {q : Knobs ℂ k L}
    {r : ℝ} (hr : 0 < r)
    (hp : ∀ p ∈ ball q r, ∀ t ∈ Icc a b, r ≤ (p.ν t).re ∧ ‖p.ν t‖ ≤ 4 * (p.ν t).re)
    (w : Works a b q) :
    ContDiffAt ℂ ∞ (motion a b) q ∧ ∀ᶠ q' in 𝓝 q, Works a b q' := by
  have hb p (h : p ∈ ball q r) : ‖p‖ ≤ r + ‖q‖ := by
    rw [← dist_zero_right]
    exact (dist_triangle _ q _).trans (add_le_add h.le (dist_zero_right _).le)
  have g := gain hk hL hab isOpen_ball hb hr hp
  let W := {p ∈ ball q r | Works a b p}
  have ho : IsOpen W := by
    refine isOpen_iff_mem_nhds.mpr (fun p h => ?_)
    obtain ⟨_, b⟩ := (g p h.1 h.2).2
    exact ((eventually_mem_set.mpr (isOpen_ball.mem_nhds h.1)).and b).mono
      fun _ h => ⟨h.1, h.2.1⟩
  have nh := ho.mem_nhds (show q ∈ W from ⟨mem_ball_self hr, w⟩)
  refine ⟨(hol_hist ho ?_ ?_).contDiffAt nh, (eventually_mem_set.mpr nh).mono fun _ h => h.2⟩
  · intro t
    have d : DifferentiableOn ℂ (fun z => toBUC k (run a z t)) W :=
      fun p h => ((g p h.1 h.2).1 _ t.property).differentiableWithinAt
    exact d.congr fun _ h => h.2.motion_eq hL t
  · intro p h
    obtain ⟨M, b⟩ := (g p h.1 h.2).2
    refine ⟨max M 0, b.mono fun y hy => (ContinuousMap.norm_le _ (le_max_right ..)).mpr ?_⟩
    intro t
    rw [hy.1.motion_eq hL]
    exact (hy.2 t.property).trans (le_max_left ..)

/-! ## Complexify each input -/

private def promote : InitField ℝ k L →L[ℝ] InitField ℂ k L :=
  ((BUC.mapCLM (ofRealVec ℂ)).comp (perBUC ℝ k L 3 R3).subtypeL).codRestrict
    ((perBUC ℂ k L 3 C3).restrictScalars ℝ)
    (fun f x n => congrArg (ofRealVec ℂ) (f.property x n))

private def ascend : Knobs ℝ k L →L[ℝ] Knobs ℂ k L :=
  let u := MeasHist.map Complex.ofRealCLM
  promote.prodMap (u.prodMap (u.prodMap (MeasHist.map promote)))

private def descend :
    C(Icc a b, BUC k R3 C3) →L[ℝ] C(Icc a b, BUC k R3 R3) :=
  (BUC.mapCLM (reVec ℂ)).compLeftContinuous ℝ _

variable [KernelTheory]

private theorem ascend_works (hk : 2 ≤ k) (hL : 0 < L) (hab : a ≤ b) (q : Knobs ℝ k L) :
    (Works a b q ↔ Works a b (ascend q)) ∧
      (Works a b q → motion a b q = descend (motion a b (ascend q))) := by
  by_cases pos : ∃ c > 0, ∀ t ∈ Icc a b, c ≤ q.ν t
  · have hv := knobs_admissible hk hL hab (q := q) (.of_positive q.2.1.histOn pos)
    have h := hv.low.mild_complex (k := k) (f := q.init) (by exact_mod_cast hk)
      (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))
    have z : complexify ∘ (0 : ℝ → R3 → R3) = 0 := by
      funext t x
      exact map_zero _
    rw [z] at h
    have up : Works a b q → Works a b (ascend q) :=
      fun w => ⟨h.1.mp w.regular, pos⟩
    refine ⟨⟨up, fun w => ⟨h.1.mpr w.regular, pos⟩⟩, fun w => ContinuousMap.ext fun t => ?_⟩
    apply BUC.ext
    intro x
    change _ = reVec ℂ (motion a b (ascend q) t x)
    have e : complexify (run a q t) = run a (ascend q) t := h.2 w.regular t.property
    rw [w.raw hL, (up w).raw hL, ← e]
    exact (reVec_ofRealVec _).symm
  · exact ⟨iff_of_false (fun w => pos w.lower) (fun w => pos w.lower),
      fun w => (pos w.lower).elim⟩

end

private lemma transfer {E F V W : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    {f : E → V} {g : F → W} {P : E → Prop} {Q : F → Prop}
    (i : E →L[ℝ] F) (p : W →L[ℝ] V)
    (e : ∀ x, (P x ↔ Q (i x)) ∧ (P x → f x = p (g (i x))))
    {x} (h : ContDiffAt ℂ ∞ g (i x) ∧ ∀ᶠ y in 𝓝 (i x), Q y) :
    ContDiffAt ℝ ∞ f x ∧ ∀ᶠ y in 𝓝 x, P y :=
  have good : ∀ᶠ y in 𝓝 x, P y :=
    (i.continuous.continuousAt.eventually h.2).mono fun y => (e y).1.mpr
  have sm := p.contDiff.comp_contDiffAt x ((h.1.restrict_scalars ℝ).comp x i.contDiff.contDiffAt)
  ⟨sm.congr_of_eventuallyEq (good.mono fun y => (e y).2), good⟩

theorem families [KernelTheory] : Families := by
  constructor
  intro k L a b hk hL hab q w
  obtain ⟨d, hd, lo⟩ := w.lower
  -- Smoothness for real inputs by complexifying around the reference.
  let x := ascend q
  have hp (y) (hy : y ∈ ball x (d/2)) (t) (ht : t ∈ Icc a b) :
      d/2 ≤ (y.ν t).re ∧ ‖y.ν t‖ ≤ 4 * (y.ν t).re := by
    have hq : d ≤ q.ν t := lo t ht
    have near : Near (fun _ => y.ν t) univ (q.ν t) (1/2) := by
      refine ⟨continuousOnR_of_continuousOn continuousOn_const,
        hd.trans_le hq, by norm_num, le_rfl, fun _ _ => ?_⟩
      change ‖(y-x).ν t‖ ≤ _
      calc
        _ ≤ ‖y-x‖ := ((y-x).2.1.bound t).trans ((le_max_left ..).trans (le_max_right ..))
        _ ≤ d/2 := by rw [← dist_eq_norm]; exact hy.le
        _ ≤ _ := by linarith only [hq]
    have hhalf : d/2 ≤ q.ν t/2 := by gcongr
    exact ⟨hhalf.trans (near.lower t trivial), near.visc.sector t trivial⟩
  have c := ascend_works hk hL hab
  exact transfer _ _ c (hol_motion hk hL hab (half_pos hd) hp ((c q).1.mp w))

end Chamber
end Vorticity

end

end OAI.Analysis.IncompressibleFlow
