module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Paths.Msg
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix

/-!
# Differential and integral calculus of beams

Ordinary calculus of the kernel and message operators of a passage, and
of junction refractive integrals.

* Differentiate transversely through a beam by differentiating its spool.
* Integrate by parts in the old-label surfaces. Construct `Pane.charge`, an
  alternative integrand for the refractive step (times K) with its leading
  stationary gain visible.
* `exists_log_three`: estimate the resulting three-dimensional integral by
  pointwise estimates, with logarithmic losses.

See Ci5.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Paths

set_option autoImplicit false
public section
noncomputable section
open SmoothBranching.Extensions

open _root_.Filter Topology MeasureTheory
open Pass Micro
open EAlg hiding pack
open scoped Matrix Matrix.Norms.Elementwise _root_.ContDiff FastInstances FastInstances.Normed

section

variable {E F G : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
  [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
  {ι : Type} [Fintype ι] [DecidableEq ι] {K δ v u : ℝ} {X Y : V 3} {B : Spool}

/-! ### Differentiation under the integral sign -/

section

private theorem len_le {n : ℕ} : (n : ℕ∞ω) ≤ ∞ :=
  WithTop.coe_le_coe.mpr (le_top (α := ℕ∞) (a := n))

-- Continuous compact parameter.

variable {P : Type} [TopologicalSpace P] [MeasurableSpace P] [BorelSpace P]
  {μ : Measure P} [IsFiniteMeasureOnCompacts μ] {S : Set P} {g : P → F}

variable [SecondCountableTopology F]

omit [NormedSpace ℝ F] [IsFiniteMeasureOnCompacts μ] in
private theorem range_integral [MeasurableSpace F] [BorelSpace F] (hS : IsCompact S)
    (hg : Continuous g) {f : F → G} (hf : Continuous f) :
    ∫ p in S, f (g p) ∂μ = ∫ y in g '' S, f y ∂(μ.restrict S).map g := by
  have hM := (hS.image hg).measurableSet
  rw [Measure.restrict_map hg.measurable hM,
    Measure.restrict_restrict (hg.measurable hM),
    Set.inter_eq_self_of_subset_right (Set.subset_preimage_image ..),
    integral_map hg.measurable.aemeasurable hf.aestronglyMeasurable]

theorem smooth_setIntegral_cont (hS : IsCompact S) (hg : Continuous g)
    {f : E → F → G} (hf : ContDiff ℝ ∞ (Function.uncurry f)) :
    ContDiff ℝ ∞ (fun x => ∫ p in S, f x (g p) ∂μ) := by
  borelize F
  let : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.mpr hS.measure_lt_top.ne
  have h (x) : Continuous (f x) :=
    hf.continuous.comp (continuous_const.prodMk continuous_id)
  simp_rw [range_integral hS hg (h _)]
  exact contDiff_iff_contDiffAt.mpr fun _ =>
    contDiffAt_setIntegral_compact (hS.image hg) (fun _ _ => hf.contDiffAt) (by simp)

theorem pds_setIntegral_cont (hS : IsCompact S) (hg : Continuous g)
    {f : (ι → ℝ) → F → G} (hf : ContDiff ℝ ∞ (Function.uncurry f))
    (l : List ι) (x : ι → ℝ) :
    pds l (fun x => ∫ p in S, f x (g p) ∂μ) x = ∫ p in S, pds l (fun z => f z (g p)) x ∂μ := by
  borelize F
  let : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.mpr hS.measure_lt_top.ne
  have h (x) : Continuous (f x) :=
    hf.continuous.comp (continuous_const.prodMk continuous_id)
  have hd : Continuous (fun y => pds l (fun z => f z y) x) := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    exact (contDiffAt_pds_param (x := x) (y := y) (m := 0)
      hf.contDiffAt l (by rw [zero_add]; exact len_le)).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
  simp_rw [range_integral hS hg (h _)]
  rw [pds_setIntegral_compact (hS.image hg) _ (fun _ _ => hf.contDiffAt.of_le len_le),
    range_integral hS hg hd]

end

/-! ### Beam kernel -/

/-- Smooth symbol supported in an annulus. -/
structure Round (r : ℝ) (B : Spool) : Prop where
  smooth : ContDiff ℝ ∞ B
  pos : 0 < r
  band (z) : B z ≠ 0 → z .q ∈ Set.Icc r⁻¹ r

variable {r : ℝ}

namespace Round

theorem off (hB : Round r B) {z : Arg → ℝ} (hz : z .q ∉ Set.Icc r⁻¹ r) :
    B =ᶠ[𝓝 z] 0 :=
  (((continuous_apply Arg.q).continuousAt (x := z)).eventually
    (isClosed_Icc.isOpen_compl.eventually_mem (show z .q ∈ (Set.Icc r⁻¹ r)ᶜ from hz))).mono fun y hy =>
      not_ne_iff.mp fun h => hy (hB.band y h)

theorem partials (hB : Round r B) (l : List Arg) : Round r (pds l B) := by
  refine ⟨hB.smooth.pds l (WithTop.coe_le_coe.mpr (le_top (α := ℕ∞) (a := ⊤ + l.length))), hB.pos, fun z hz => ?_⟩
  by_contra h
  exact hz (((hB.off h).pds l).eq_of_nhds.trans pds_zero)

theorem partialOne (hB : Round r B) (i : Arg) : Round r (pd i B) :=
  hB.partials [i]

end Round

@[expose] def strand (K δ : ℝ) (B : Spool) (v : ℝ) (Y : V 3) (u : ℝ) (X : V 3) (q : ℝ) : Proc :=
  cis (K * q * (v + δ - u)) • B (pack q v X Y)

section

theorem pack_smooth {q v : E → ℝ} {X Y : E → V 3}
    (hq : ContDiff ℝ ∞ q) (hv : ContDiff ℝ ∞ v) (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y) :
    ContDiff ℝ ∞ (fun e => pack (q e) (v e) (X e) (Y e)) := by
  refine contDiff_pi.mpr fun i => ?_
  cases i with
  | q => exact hq
  | v => exact hv
  | src i => exact contDiff_pi.mp hX i
  | dst i => exact contDiff_pi.mp hY i

theorem strand_smooth {v u q : E → ℝ} {Y X : E → V 3}
    (hB : ContDiff ℝ ∞ B)
    (hv : ContDiff ℝ ∞ v) (hY : ContDiff ℝ ∞ Y) (hu : ContDiff ℝ ∞ u) (hX : ContDiff ℝ ∞ X)
    (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ (fun e => strand K δ B (v e) (Y e) (u e) (X e) (q e)) := by
  have hc : ContDiff ℝ ∞ cis :=
    (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
  exact (hc.comp ((contDiff_const.mul hq).mul ((hv.add contDiff_const).sub hu))).smul
    (hB.comp (pack_smooth hq hv hX hY))

theorem Round.beam_cut (hB : Round r B) :
    beam K δ B v Y u X =
      (K / (2 * Real.pi)) • ∫ q in Set.Icc r⁻¹ r, strand K δ B v Y u X q := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · rfl
  · intro q hq
    rw [strand, (hB.off (z := pack q v X Y) hq).self_of_nhds, Pi.zero_apply, smul_zero]

theorem Round.beam_smooth (hB : Round r B) {v u : E → ℝ} {Y X : E → V 3}
    (hv : ContDiff ℝ ∞ v) (hY : ContDiff ℝ ∞ Y) (hu : ContDiff ℝ ∞ u) (hX : ContDiff ℝ ∞ X) :
    ContDiff ℝ ∞ (fun e => beam K δ B (v e) (Y e) (u e) (X e)) := by
  simp_rw [hB.beam_cut]
  refine ContDiff.const_smul _ (contDiff_iff_contDiffAt.mpr fun _ =>
    contDiffAt_setIntegral_compact isCompact_Icc (fun _ _ => ?_) (by simp))
  exact (strand_smooth hB.smooth (hv.comp contDiff_fst) (hY.comp contDiff_fst)
    (hu.comp contDiff_fst) (hX.comp contDiff_fst) contDiff_snd).contDiffAt

end

theorem pd_line {f : (ι → ℝ) → E} {x : ι → ℝ} (hf : DifferentiableAt ℝ f x) (i : ι) :
    HasDerivAt (fun t => f (x + t • Pi.single i 1)) (pd i f x) (0 : ℝ) := by
  have hl : HasDerivAt (fun t => x + t • Pi.single i 1) (Pi.single i 1) (0 : ℝ) :=
    by simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single i (1 : ℝ))).const_add x
  exact HasFDerivAt.comp_hasDerivAt 0 (by simpa using hf.hasFDerivAt) hl

private theorem diff {f : E → F} (hf : ContDiff ℝ ∞ f) {x : E} : DifferentiableAt ℝ f x :=
  hf.differentiable (by simp) x

namespace Round

variable (hB : Round r B)
include hB

private theorem pd_cut {u : V 3 → ℝ} {X Y : V 3 → V 3}
    (hu : ContDiff ℝ ∞ u) (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y)
    (p : V 3) (i : Fin 3) :
    pd i (fun p => beam K δ B v (Y p) (u p) (X p)) p =
      (K / (2 * Real.pi)) • ∫ q in Set.Icc r⁻¹ r,
        pd i (fun p => strand K δ B v (Y p) (u p) (X p) q) p := by
  simp_rw [hB.beam_cut]
  refine (pd_fun_const_smul _).trans ?_
  rw [pd_setIntegral_compact isCompact_Icc]
  · rfl
  exact fun _ _ =>
    (strand_smooth hB.smooth contDiff_const (hY.comp contDiff_fst)
      (hu.comp contDiff_fst) (hX.comp contDiff_fst) contDiff_snd).contDiffAt.of_le (by simp)

private theorem pd_pack {u : V 3 → ℝ} {X Y : V 3 → V 3}
    (hu : ContDiff ℝ ∞ u) (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y)
    (p : V 3) (i : Fin 3) (j : Arg)
    (hu' : ∀ t : ℝ, u (p + t • Pi.single i 1) = u p)
    (h : ∀ q t : ℝ, pack q v (X (p + t • Pi.single i 1)) (Y (p + t • Pi.single i 1)) =
        pack q v (X p) (Y p) + t • Pi.single j 1) :
    pd i (fun p => beam K δ B v (Y p) (u p) (X p)) p =
      beam K δ (pd j B) v (Y p) (u p) (X p) := by
  rw [hB.pd_cut hu hX hY, (hB.partialOne j).beam_cut]
  refine congrArg (_ • ·) (integral_congr_ae (Eventually.of_forall fun q => ?_))
  refine (pd_line (diff (strand_smooth hB.smooth contDiff_const hY hu hX contDiff_const)) i).unique ?_
  simp_rw [strand, hu', h]
  exact (pd_line (diff hB.smooth) j).const_smul (cis (K * q * (v + δ - u p)))

theorem pd_dst (i : Fin 3) :
    pd i (fun Y => beam K δ B v Y u X) Y =
      beam K δ (pd (.dst i) B) v Y u X := by
  refine hB.pd_pack contDiff_const contDiff_const contDiff_id _ _ _ (fun _ => rfl) (fun q t => ?_)
  ext a; cases a <;> simp [pack, Pi.single_apply]

theorem pds_dst (l : List (Fin 3)) :
    pds l (fun Y => beam K δ B v Y u X) Y =
      beam K δ (pds (l.map Arg.dst) B) v Y u X := by
  induction l generalizing Y with
  | nil => rfl
  | cons i l ih =>
    rw [pds_cons, funext (@ih)]
    exact (hB.partials _).pd_dst _

end Round

/-! ### Primitive beam -/

@[expose] def base (p : V 3) : V 3 := tx 0 (sp p)

theorem base_smooth : ContDiff ℝ ∞ base :=
  contDiff_const.tx (contDiff_id.sp)

theorem base_side (p : V 3) (i : Fin 2) (t : ℝ) :
    base (p + t • Pi.single i.succ 1) = base p + t • Pi.single i.succ 1 := by
  funext j
  induction j using Fin.cases
  · simp [base]
  · simp [base, sp]

theorem base_label (p : V 3) (t : ℝ) :
    base (p + t • Pi.single 0 1) = base p := by
  unfold base; congr 1; ext i; simp [sp]

@[expose] def ray (K δ : ℝ) (B : Spool) (v : ℝ) (Y p : V 3) : Proc :=
  beam K δ B v Y (p 0) (base p)

theorem Round.ray_smooth (hB : Round r B) : ContDiff ℝ ∞ (ray K δ B v Y) :=
  hB.beam_smooth contDiff_const contDiff_const (contDiff_apply ℝ ℝ (0 : Fin 3)) base_smooth

theorem Round.ray_side (hB : Round r B) (p : V 3) (i : Fin 2) :
    pd i.succ (ray K δ B v Y) p =
      ray K δ (pd (.src i.succ) B) v Y p := by
  refine hB.pd_pack (contDiff_apply ℝ ℝ (0 : Fin 3)) base_smooth contDiff_const _ _ _ (by simp) ?_
  intro q t; rw [base_side]
  ext a; cases a <;> simp [pack, Pi.single_apply]

@[expose] def antider (B : Spool) : Spool :=
  fun z => (z .q)⁻¹ • Complex.I • B z

theorem Round.antider_round (hB : Round r B) : Round r (antider B) where
  smooth := contDiff_iff_contDiffAt.mpr fun z => by
    by_cases hz : z .q ∈ Set.Icc r⁻¹ r
    · have hn := ((inv_pos.mpr hB.pos).trans_le hz.1).ne'
      exact ((contDiff_apply ℝ ℝ Arg.q).contDiffAt.inv hn).smul (hB.smooth.contDiffAt.const_smul _)
    · refine contDiffAt_const (c := (0 : Proc)) |>.congr_of_eventuallyEq ?_
      filter_upwards [hB.off hz] with y hy
      simp [antider, hy]
  pos := hB.pos
  band z hz := hB.band z fun h => hz (by simp [antider, h])

theorem hasDerivAt_cis {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun t => cis (f t)) (cis (f t) * (Complex.I * f')) t :=
  (hf.ofReal_comp.const_mul Complex.I).cexp

theorem Round.ray_label (hB : Round r B) (p : V 3) :
    pd 0 (ray K δ (antider B) v Y) p = K • ray K δ B v Y p := by
  have h0 : ContDiff ℝ ∞ (fun p : V 3 => p 0) := contDiff_apply ..
  unfold ray
  rw [hB.antider_round.pd_cut h0 base_smooth contDiff_const,
    hB.beam_cut, smul_comm K, ← integral_smul K]
  refine congrArg (_ • ·) (setIntegral_congr_fun measurableSet_Icc fun q hq => ?_)
  refine (pd_line (diff (strand_smooth hB.antider_round.smooth contDiff_const contDiff_const
    h0 base_smooth contDiff_const)) 0).unique ?_
  simp only [strand, base_label, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
    smul_eq_mul, mul_one, antider, show pack q v (base p) Y .q = q from rfl]
  have hd : HasDerivAt (fun t => K * q * (v + δ - (p 0 + t))) (-(K * q)) 0 := by
    simpa using ((((hasDerivAt_id' (0 : ℝ)).const_add (p 0)).const_sub (v + δ)).const_mul (K * q))
  convert (hasDerivAt_cis hd).smul_const
    (q⁻¹ • Complex.I • B (pack q v (base p) Y)) using 1
  rw [add_zero, ← IsScalarTower.algebraMap_smul ℂ K, ← IsScalarTower.algebraMap_smul ℂ q⁻¹]
  simp only [smul_smul, Complex.coe_algebraMap, Complex.ofReal_neg, Complex.ofReal_mul,
    Complex.ofReal_inv]
  congr 1
  generalize cis _ = c
  have h : (q : ℂ) ≠ 0 := by exact_mod_cast ((inv_pos.mpr hB.pos).trans_le hq.1).ne'
  field_simp
  rw [Complex.I_sq]
  ring

/-! ### Kernel acting on continuous compactly supported data -/

theorem bil_mulVec :
    IsBoundedBilinearMap ℝ (Function.uncurry (Matrix.mulVec : Proc → _)) :=
  isBoundedBilinearMap_of_linear (Matrix.mulVecBilin (m := SymIx) (n := SymIx) (A := ℂ) ℝ ℝ)

def mv : Proc →L[ℝ] Ten ℂ →L[ℝ] Ten ℂ :=
  bil_mulVec.toContinuousLinearMap

theorem mv_apply (A x) : mv A x = A *ᵥ x := by rfl

structure Cpt {P V : Type} [TopologicalSpace P] [TopologicalSpace V] [Zero V]
    (f : P → V) : Prop where
  cont : Continuous f
  compact : HasCompactSupport f

section

variable {P : Type} [TopologicalSpace P]

omit [NormedSpace ℝ E] in
theorem Cpt.integrable [MeasureSpace P] [OpensMeasurableSpace P]
    [IsFiniteMeasureOnCompacts (volume : Measure P)] {f : P → E} (hf : Cpt f) :
    Integrable f :=
  hf.cont.integrable_of_hasCompactSupport hf.compact

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem Cpt.of_mask {χ : P → E} {f : P → F} (hχ : HasCompactSupport χ)
    (h : ∀ p, χ p = 0 → f p = 0) (hc : ∀ p ∈ tsupport χ, ContinuousAt f p) : Cpt f := by
  have hs : Function.support f ⊆ Function.support χ := fun p hp hz => hp (h p hz)
  refine ⟨continuous_iff_continuousAt.mpr fun p => ?_,
    hχ.of_isClosed_subset (isClosed_tsupport f) (closure_mono hs)⟩
  by_cases hp : p ∈ tsupport χ
  · exact hc p hp
  · have hn : p ∉ tsupport f := fun he => hp (closure_mono hs he)
    exact (continuousAt_const (y := (0 : F))).congr (notMem_tsupport_iff_eventuallyEq.mp hn).symm

theorem Cpt.mulVec {A : P → Proc} {f : P → Ten ℂ} (hf : Cpt f)
    (hA : Continuous A) : Cpt (fun p => A p *ᵥ f p) :=
  of_mask hf.compact (fun p hp => by simp [hp])
    (fun _ _ => (hA.matrix_mulVec hf.cont).continuousAt)

theorem Round.beam_cont {v u : P → ℝ} {Y X : P → V 3} (hB : Round r B)
    (hv : Continuous v) (hY : Continuous Y) (hu : Continuous u) (hX : Continuous X) :
    Continuous (fun p => beam K δ B (v p) (Y p) (u p) (X p)) :=
  have h := (hB.beam_smooth (K := K) (δ := δ)
    contDiff_fst contDiff_snd.fst contDiff_snd.snd.fst contDiff_snd.snd.snd).continuous.comp
    (hv.prodMk (hY.prodMk (hu.prodMk hX)))
  h

end

section

variable {P : Type} [TopologicalSpace P] [MeasureSpace P] [BorelSpace P]
  [IsFiniteMeasureOnCompacts (volume : Measure P)]
  {u : P → ℝ} {X : P → V 3} {g : P → Ten ℂ}
  (hB : Round r B) (hu : Continuous u) (hX : Continuous X) (hg : Cpt g)

private def applyTo (K δ : ℝ) (B : Spool) (u : P → ℝ) (X : P → V 3) (g : P → Ten ℂ) : Msg :=
  fun v Y => intV fun p => beam K δ B v Y (u p) (X p) *ᵥ g p

include hB hu hX hg

private theorem applyTo_eq :
    applyTo K δ B u X g v Y =
      ∫ p in tsupport g, beam K δ B v Y (u p) (X p) *ᵥ g p := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact intV_eq (hg.mulVec (hB.beam_cont continuous_const continuous_const hu hX)).integrable
  · intro p hp; rw [image_eq_zero_of_notMem_tsupport hp, Matrix.mulVec_zero]

private theorem applyTo_smooth :
    ContDiff ℝ ∞ (Function.uncurry (applyTo K δ B u X g)) := by
  unfold Function.uncurry
  simp_rw [applyTo_eq hB hu hX hg]
  exact smooth_setIntegral_cont
    (f := fun (z : ℝ × V 3) p => beam K δ B z.1 z.2 p.1 p.2.1 *ᵥ p.2.2)
    hg.compact (hu.prodMk (hX.prodMk hg.cont))
    (bil_mulVec.contDiff_comp (hB.beam_smooth contDiff_fst.fst contDiff_fst.snd
      contDiff_snd.fst contDiff_snd.snd.fst) contDiff_snd.snd.snd)

private theorem applyTo_pds (l : List (Fin 3)) :
    pds l (applyTo K δ B u X g v) Y =
      applyTo K δ (pds (l.map Arg.dst) B) u X g v Y := by
  change pds l (fun Y => applyTo K δ B u X g v Y) Y = _
  simp_rw [applyTo_eq hB hu hX hg, applyTo_eq (hB.partials _) hu hX hg]
  refine (pds_setIntegral_cont
    (f := fun Y p => beam K δ B v Y p.1 p.2.1 *ᵥ p.2.2)
    hg.compact (hu.prodMk (hX.prodMk hg.cont))
    (bil_mulVec.contDiff_comp (hB.beam_smooth contDiff_const contDiff_fst
      contDiff_snd.fst contDiff_snd.snd.fst) contDiff_snd.snd.snd) l Y).trans ?_
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  dsimp only
  rw [← hB.pds_dst]
  exact pds_clm_comp (mv.flip (g p)) ((hB.beam_smooth contDiff_const contDiff_id
    contDiff_const contDiff_const).contDiffAt.of_le len_le)

end

/-! ### Message operators -/

@[expose] def readAt (g : Msg) (z : V 4) : Ten ℂ := g (label z) (transverse z)

theorem label_cont : Continuous label :=
  joinIso.symm.continuous.fst

theorem transverse_cont : Continuous transverse :=
  joinIso.symm.continuous.snd

variable (hB : Round r B)
include hB

namespace Round

section

variable {g : Msg} (hg : Cpt (readAt g))
include hg

omit hB hg in
private theorem send_eq_applyTo : send K δ B g = applyTo K δ B label transverse (readAt g) :=
  funext fun v => funext fun Y => send_apply K δ B g v Y

theorem send_smooth : ContDiff ℝ ∞ (Function.uncurry (send K δ B g)) := by
  rw [send_eq_applyTo]
  exact applyTo_smooth hB label_cont transverse_cont hg

theorem send_pds (l : List (Fin 3)) :
    pds l (send K δ B g v) Y =
      send K δ (pds (l.map Arg.dst) B) g v Y := by
  rw [send_eq_applyTo, send_eq_applyTo]
  exact applyTo_pds hB label_cont transverse_cont hg l

end

section

variable {s : ℝ} {g : V 3 → Ten ℂ}

omit hB in
private theorem relay_eq_applyTo :
    relay K δ B s g = applyTo K δ B (fun p => p 0) (fun p => tx s (sp p)) g :=
  funext fun v => funext fun Y => relay_apply K δ B s g v Y

theorem relay_smooth (hg : Cpt g) : ContDiff ℝ ∞ (Function.uncurry (relay K δ B s g)) := by
  rw [relay_eq_applyTo]
  exact applyTo_smooth hB (continuous_apply _) (continuous_const.tx continuous_id.sp) hg

theorem relay_pds (hg : Cpt g) (l : List (Fin 3)) :
    pds l (relay K δ B s g v) Y =
      relay K δ (pds (l.map Arg.dst) B) s g v Y := by
  rw [relay_eq_applyTo, relay_eq_applyTo]
  exact applyTo_pds hB (continuous_apply _) (continuous_const.tx continuous_id.sp) hg l

end

variable {χ Ψ : V 3 → ℝ} {g : Msg}

omit hB in
theorem shiftLabel_cpt (hχ : Cpt χ) (hΨ : ∀ p ∈ tsupport χ, ContinuousAt Ψ p)
    (hg : Continuous (Function.uncurry g)) : Cpt (shiftLabel χ Ψ g) := by
  change Cpt (fun p => χ p • g (p 0 + Ψ p) (base p))
  refine Cpt.of_mask hχ.compact (fun p hp => by simp [hp]) (fun p hp => ?_)
  exact hχ.cont.continuousAt.smul (hg.continuousAt.comp
    (((continuous_apply _).continuousAt.add (hΨ p hp)).prodMk base_smooth.continuous.continuousAt))

variable (hs : Cpt (shiftLabel χ Ψ g))
include hs

theorem refract_smooth :
    ContDiff ℝ ∞ (Function.uncurry (refract K δ B χ Ψ g)) :=
  hB.relay_smooth hs

theorem refract_pds (l : List (Fin 3)) :
    pds l (refract K δ B χ Ψ g v) Y =
      refract K δ (pds (l.map Arg.dst) B) χ Ψ g v Y :=
  hB.relay_pds hs l

end Round

omit hB

section

variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure]

theorem total_deriv {f : E → F} (hc : HasCompactSupport f) (hf : ContDiff ℝ 1 f) (v : E) :
    Cpt (fun x => fderiv ℝ f x v) ∧ ∫ x, fderiv ℝ f x v = 0 := by
  have hd : Cpt (fun x => fderiv ℝ f x v) := by
    refine ⟨(hf.continuous_fderiv one_ne_zero).clm_apply continuous_const,
      .of_support_subset_isCompact hc (fun x hx => ?_)⟩
    by_contra hn
    have h := (notMem_tsupport_iff_eventuallyEq.mp hn).fderiv_eq (𝕜 := ℝ)
    exact hx (by simp [h])
  refine ⟨hd, ?_⟩
  have h := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (f := fun _ => (1 : ℝ)) (g := f) (μ := volume) (v := v)
    (by simp)
    (by simpa using hd.integrable)
    (by simpa using hf.continuous.integrable_of_hasCompactSupport hc (μ := volume))
    (fun _ _ => differentiableAt_const _) (fun x _ => hf.differentiable one_ne_zero x)
  simpa using h

end

end

theorem intV_pd {f : V 3 → Ten ℂ} (hc : HasCompactSupport f) (hf : ContDiff ℝ 1 f) (i : Fin 3) :
    intV (pd i f) = 0 := by
  have h := total_deriv hc hf (Pi.single i 1)
  exact (intV_eq h.1.integrable).trans h.2

/-! ### Integration by parts at a refractive junction

Once the q-integral is made, this can be done with **one** divergence.
We integrate along the old-label surfaces. We leave a residual term,
which corresponds to stationary phase near Match, but we don't need
an expansion here.
-/

/-- Data of a single junction integral. R is a Hessian size used to
regularise the gradient division; it will be optimised externally. -/
structure Pane where
  K : ℝ
  R : ℝ
  δ : ℝ
  B : Spool
  χ : V 3 → ℝ
  Ψ : V 3 → ℝ
  g : Msg
  v : ℝ
  Y : V 3

namespace Pane

variable (s : Pane)

@[expose] section

def w (p : V 3) := p 0 + s.Ψ p

def F (i : Fin 2) := pd i.succ s.Ψ

def a (p : V 3) := 1 + pd 0 s.Ψ p

def m (p : V 3) := s.R / s.K + ∑ i, s.F i p * s.F i p

def A (i : Fin 2) (p : V 3) := s.F i p / s.m p

def left (i : Fin 2) (p : V 3) := s.χ p * s.A i p * s.a p

def right (i : Fin 2) (p : V 3) := s.χ p * s.A i p * s.F i p

def read (p : V 3) := s.g (s.w p) (base p)

def dRead (i : Fin 2) (p : V 3) := pd i.succ (s.g (s.w p)) (base p)

def beam := ray s.K s.δ s.B s.v s.Y

def prim := ray s.K s.δ (antider s.B) s.v s.Y

end

private def core (p : V 3) := s.beam p *ᵥ s.read p

private def side (p : V 3) := s.prim p *ᵥ s.read p

private def flux (L : V 3 → ℝ) (p : V 3) := L p • s.side p

private def drift (i : Fin 2) (p : V 3) :=
  pd i.succ (s.flux (s.left i)) p - pd 0 (s.flux (s.right i)) p

/-- Corrected integrand for K times refract. -/
def charge (p : V 3) :=
  (s.K * s.χ p) • s.core p + ∑ i, s.drift i p

structure Good : Prop where
  K : 0 < s.K
  R : 0 < s.R
  round : ∃ r, Round r s.B
  smooth : ContDiff ℝ 1 s.χ
  compact : HasCompactSupport s.χ
  phase (p) : p ∈ tsupport s.χ → ContDiffAt ℝ 2 s.Ψ p
  msg : ContDiff ℝ 1 (Function.uncurry s.g)

/-- Local first-order calculus. -/
@[expose] def Here (p : V 3) := s.Good ∧ p ∈ tsupport s.χ

variable {s} {p : V 3}

theorem Good.m_pos (hs : s.Good) : 0 < s.m p :=
  add_pos_of_pos_of_nonneg (div_pos hs.R hs.K)
    (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

section

variable (hs : s.Good)
include hs

private theorem Good.smooth_beam : ContDiff ℝ 1 s.beam := by
  obtain ⟨_, hb⟩ := hs.round
  exact hb.ray_smooth.of_le (by simp)

private theorem Good.smooth_prim : ContDiff ℝ 1 s.prim := by
  obtain ⟨_, hb⟩ := hs.round
  exact hb.antider_round.ray_smooth.of_le (by simp)

end

namespace Here

variable (h : s.Here p)
include h

private theorem f_smooth (i) : ContDiffAt ℝ 1 (s.F i) p :=
  (h.1.phase p h.2).pd _ le_rfl

private theorem a_smooth : ContDiffAt ℝ 1 s.a p :=
  contDiffAt_const.add ((h.1.phase p h.2).pd _ le_rfl)

private theorem m_smooth : ContDiffAt ℝ 1 s.m p :=
  contDiffAt_const.add (ContDiffAt.sum fun i _ => (h.f_smooth i).mul (h.f_smooth i))

private theorem A_smooth (i) : ContDiffAt ℝ 1 (s.A i) p :=
  (h.f_smooth i).div h.m_smooth h.1.m_pos.ne'

private theorem left_smooth (i) : ContDiffAt ℝ 1 (s.left i) p :=
  (h.1.smooth.contDiffAt.mul (h.A_smooth i)).mul h.a_smooth

private theorem right_smooth (i) : ContDiffAt ℝ 1 (s.right i) p :=
  (h.1.smooth.contDiffAt.mul (h.A_smooth i)).mul (h.f_smooth i)

private theorem w_smooth : ContDiffAt ℝ 1 s.w p :=
  (contDiff_apply ℝ ℝ (0 : Fin 3)).contDiffAt.add
    ((h.1.phase p h.2).of_le (by norm_num))

private theorem read_smooth : ContDiffAt ℝ 1 s.read p :=
  h.1.msg.contDiffAt.comp _ (h.w_smooth.prodMk (base_smooth.contDiffAt.of_le (by simp)))

private theorem core_smooth : ContDiffAt ℝ 1 s.core p :=
  bil_mulVec.contDiffAt_comp h.1.smooth_beam.contDiffAt h.read_smooth

private theorem side_smooth : ContDiffAt ℝ 1 s.side p :=
  bil_mulVec.contDiffAt_comp h.1.smooth_prim.contDiffAt h.read_smooth

end Here

/-! #### Corrected integrand is continuous and has the right integral -/

private theorem off_flux {L : V 3 → ℝ} (hL : ∀ p, s.χ p = 0 → L p = 0)
    (hp : p ∉ tsupport s.χ) : s.flux L =ᶠ[𝓝 p] 0 := by
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hp] with z hz
  simp [flux, hL z hz]

private theorem off_left (i) (p) (hp : s.χ p = 0) : s.left i p = 0 := by simp [left, hp]

private theorem off_right (i) (p) (hp : s.χ p = 0) : s.right i p = 0 := by simp [right, hp]

theorem off_charge (hp : p ∉ tsupport s.χ) : s.charge p = 0 := by
  rw [charge, image_eq_zero_of_notMem_tsupport hp, mul_zero, zero_smul, zero_add]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [drift, ((off_flux (off_left i) hp).pd i.succ).eq_of_nhds,
    ((off_flux (off_right i) hp).pd 0).eq_of_nhds, pd_zero, pd_zero, sub_self]

namespace Good

variable (hs : s.Good)
include hs

private theorem flux_smooth {L : V 3 → ℝ} (hL : ∀ p, s.χ p = 0 → L p = 0)
    (hc : ∀ {p}, s.Here p → ContDiffAt ℝ 1 L p) : ContDiff ℝ 1 (s.flux L) := by
  refine contDiff_iff_contDiffAt.mpr fun p => ?_
  by_cases hp : p ∈ tsupport s.χ
  · have h : s.Here p := ⟨hs, hp⟩
    exact (hc h).smul h.side_smooth
  · exact contDiffAt_const.congr_of_eventuallyEq (off_flux hL hp)

private theorem flux_compact {L : V 3 → ℝ} (hL : ∀ p, s.χ p = 0 → L p = 0) :
    HasCompactSupport (s.flux L) :=
  .of_support_subset_isCompact hs.compact fun _ hp =>
    by_contra fun hn => hp ((off_flux hL hn).self_of_nhds)

private theorem left_smooth (i) : ContDiff ℝ 1 (s.flux (s.left i)) :=
  hs.flux_smooth (off_left i) (fun h => h.left_smooth i)

private theorem right_smooth (i) : ContDiff ℝ 1 (s.flux (s.right i)) :=
  hs.flux_smooth (off_right i) (fun h => h.right_smooth i)

theorem charge_cpt : Cpt s.charge := by
  constructor
  · have hc : Cpt (fun p => (s.K * s.χ p) • s.core p) :=
      Cpt.of_mask hs.compact (fun p hp => by simp [hp]) fun p hp =>
        have h : s.Here p := ⟨hs, hp⟩
        (continuousAt_const.mul hs.smooth.continuous.continuousAt).smul h.core_smooth.continuousAt
    refine hc.cont.add (continuous_finsetSum _ (fun i _ => ?_))
    exact ((hs.left_smooth i).pd (m := 0) _ (by simp)).continuous.sub
      ((hs.right_smooth i).pd (m := 0) _ (by simp)).continuous
  · refine .of_support_subset_isCompact hs.compact (fun p hp => ?_)
    by_contra hn
    exact hp (off_charge hn)

theorem integral_charge :
    ∫ p, s.charge p = s.K • refract s.K s.δ s.B s.χ s.Ψ s.g s.v s.Y := by
  have zero (i) : intV (s.drift i) = 0 := by
    unfold Pane.drift
    rw [intV_sub, intV_pd (hs.flux_compact (off_left i)) (hs.left_smooth i),
      intV_pd (hs.flux_compact (off_right i)) (hs.right_smooth i), sub_self]
  rw [← intV_eq hs.charge_cpt.integrable]
  unfold Pane.charge
  rw [intV_add, intV_sum, Finset.sum_eq_zero fun i _ => zero i, add_zero,
    refract_apply, ← intV_smul_real]
  refine intV_congr fun p => ?_
  rw [Matrix.mulVec_smul, smul_smul]
  rfl

end Good

/-! #### Computing the divergence -/

namespace Here

private theorem pd_base_side (i : Fin 2) :
    pd i.succ base p = Pi.single i.succ 1 := by
  refine (pd_line (diff base_smooth) _).unique ?_
  simp_rw [base_side]
  simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single i.succ (1 : ℝ))).const_add (base p)

private theorem pd_base_label : pd 0 base p = 0 := by
  refine (pd_line (diff base_smooth) _).unique ?_
  simp_rw [base_label]
  exact hasDerivAt_const ..

variable (h : s.Here p)
include h

/-- Avoid differentiating the message in the label direction. -/
private theorem pd_read (i : Fin 2) :
    s.left i p • pd i.succ s.read p - s.right i p • pd 0 s.read p =
      s.left i p • s.dRead i p := by
  let D := fderiv ℝ (Function.uncurry s.g) (s.w p, base p)
  have wd := h.w_smooth.differentiableAt one_ne_zero
  have gd := h.1.msg.differentiable one_ne_zero
  have pdR (j) : pd j s.read p = D (pd j s.w p, pd j base p) := by
    rw [← pd_prodMk wd (diff base_smooth)]
    exact pd_comp (gd _) (wd.prodMk (diff base_smooth))
  have pdG : s.dRead i p = D (0, Pi.single i.succ 1) := by
    have e : pd i.succ (fun x => (s.w p, id x)) (base p) = (0, Pi.single i.succ 1) := by
      rw [pd_prodMk (differentiableAt_const _) differentiableAt_id, pd_id, pd_const]
    rw [← e]
    exact pd_comp (gd _) ((differentiableAt_const _).prodMk differentiableAt_id)
  rw [pdR, pdR, pdG, ← D.map_smul, ← D.map_smul, ← D.map_smul, ← map_sub]
  refine congrArg D (Prod.ext ?_ ?_)
  · have h0 : DifferentiableAt ℝ (fun x : V 3 => x 0) p := differentiableAt_apply ..
    unfold w
    simp [left, right, pd_fun_add h0 ((h.1.phase p h.2).differentiableAt (by norm_num)),
      pd_proj, (Fin.succ_ne_zero i).symm, a, F]
    ring
  · simp [pd_base_side, pd_base_label]

private theorem pd_flux {L : V 3 → ℝ} (hL : ContDiffAt ℝ 1 L p) (j) :
    pd j (s.flux L) p = pd j L p • s.side p +
      L p • (pd j s.prim p *ᵥ s.read p + s.prim p *ᵥ pd j s.read p) := by
  have ph : pd j s.side p = pd j s.prim p *ᵥ s.read p + s.prim p *ᵥ pd j s.read p :=
    bil_mulVec.pd_comp (h.1.smooth_prim.differentiable one_ne_zero p)
      (h.read_smooth.differentiableAt one_ne_zero)
  rw [← ph]
  exact pd_fun_smul (hL.differentiableAt one_ne_zero) (h.side_smooth.differentiableAt one_ne_zero)

theorem pd_prim : pd 0 s.prim p = s.K • s.beam p := by
  obtain ⟨_, hb⟩ := h.1.round
  exact hb.ray_label p

end Here

@[expose] def residual (s : Pane) (i : Fin 2) (p : V 3) : Ten ℂ :=
  (pd i.succ (s.left i) p - pd 0 (s.right i) p) • (s.prim p *ᵥ s.read p) +
  s.left i p • (pd i.succ s.prim p *ᵥ s.read p + s.prim p *ᵥ s.dRead i p)

namespace Here

variable (h : s.Here p)
include h

private theorem drift_eq (i) :
    s.drift i p = s.residual i p - (s.right i p * s.K) • s.core p := by
  rw [Pane.drift, h.pd_flux (h.left_smooth i), h.pd_flux (h.right_smooth i), h.pd_prim,
    Matrix.smul_mulVec, Pane.residual, side, core]
  rw [smul_add, smul_add (s.right i p), smul_add (s.left i p),
    ← Matrix.mulVec_smul (s.prim p) (s.left i p) (s.dRead i p),
    ← h.pd_read, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
    sub_smul, mul_smul]
  abel

private theorem residue :
    s.K * s.χ p - (∑ i, s.right i p * s.K) = s.χ p * s.R / s.m p := by
  have e (i) : s.right i p * s.K =
      s.K * s.χ p / s.m p * (s.F i p * s.F i p) := by unfold right A; ring
  have sum : (∑ i, s.F i p * s.F i p) = s.m p - s.R / s.K := by unfold m; abel
  simp_rw [e]
  rw [← Finset.mul_sum, sum]
  field_simp [h.1.K.ne', h.1.m_pos.ne']
  ring

theorem charge_eq :
    s.charge p = (s.χ p * s.R / s.m p) • (s.beam p *ᵥ s.read p) + ∑ i, s.residual i p := by
  unfold charge
  simp_rw [h.drift_eq]
  rw [Finset.sum_sub_distrib, ← Finset.sum_smul, ← add_sub_assoc, add_sub_right_comm,
    ← sub_smul, h.residue]
  rfl

/-! #### Coefficient derivative identities used for the estimate -/

theorem pd_m (j) :
    pd j s.m p = ∑ i, 2 * s.F i p * pd j (s.F i) p := by
  have hf (i) := (h.f_smooth i).differentiableAt one_ne_zero
  have hm (i) (_ : i ∈ Finset.univ) :
      DifferentiableAt ℝ (fun p => s.F i p * s.F i p) p := (hf i).mul (hf i)
  unfold m
  rw [pd_fun_add (differentiableAt_const _) (DifferentiableAt.fun_sum hm),
    pd_const, zero_add, pd_fun_sum hm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [pd_fun_mul (hf i) (hf i)]
  ring

theorem pd_A (j i) :
    s.m p * pd j (s.A i) p = pd j (s.F i) p - pd j s.m p * s.A i p := by
  have eq : s.F i = (fun p => s.m p * s.A i p) :=
    funext fun _ => (mul_div_cancel₀ _ h.1.m_pos.ne').symm
  rw [eq, pd_fun_mul (h.m_smooth.differentiableAt one_ne_zero)
    ((h.A_smooth i).differentiableAt one_ne_zero)]
  abel

private theorem pd_side_coeff {g : V 3 → ℝ} (hg : ContDiffAt ℝ 1 g p) (j i) :
    pd j (fun p => s.χ p * s.A i p * g p) p =
      (pd j s.χ p * s.A i p + s.χ p * pd j (s.A i) p) * g p +
      s.χ p * s.A i p * pd j g p := by
  have hc := h.1.smooth.differentiable one_ne_zero p
  have hA := (h.A_smooth i).differentiableAt one_ne_zero
  rw [pd_fun_mul (hc.fun_mul hA) (hg.differentiableAt one_ne_zero), pd_fun_mul hc hA]

theorem pd_left (j i) :
    pd j (s.left i) p =
      (pd j s.χ p * s.A i p + s.χ p * pd j (s.A i) p) * s.a p +
      s.χ p * s.A i p * pd j s.a p :=
  h.pd_side_coeff h.a_smooth j i

theorem pd_right (j i) :
    pd j (s.right i) p =
      (pd j s.χ p * s.A i p + s.χ p * pd j (s.A i) p) * s.F i p +
      s.χ p * s.A i p * pd j (s.F i) p :=
  h.pd_side_coeff (h.f_smooth i) j i

theorem pd_a (j) : pd j s.a p = pd j (pd 0 s.Ψ) p := by
  unfold a
  rw [pd_fun_add (differentiableAt_const _)
    (((h.1.phase p h.2).pd (m := 1) _ le_rfl).differentiableAt one_ne_zero), pd_const, zero_add]

end Here

end Pane

/-! ### Logarithmic integration -/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

theorem integral_tx {f : V (n + 1) → E} (hf : Integrable f) :
    ∫ p, f p = ∫ u, ∫ y, f (tx u y) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  let g := fun z : ℝ × V n => f (tx z.1 z.2)
  have he : MeasurePreserving e volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove _ _
  have eq : g ∘ e = f := by
    funext p
    change f (tx (p 0) (fun i => p (Fin.succAbove 0 i))) = f p
    simp only [Fin.succAbove_zero]
    exact congrArg f (tx_sp p)
  have hi : Integrable g (volume.prod volume) := (he.integrable_comp_emb e.measurableEmbedding).mp
    (by rwa [eq])
  calc
    ∫ p, f p = ∫ p, g (e p) := by rw [← eq]; rfl
    _ = _ := (he.integral_comp' g).trans (integral_prod g hi)

omit [NormedSpace ℝ E] in
theorem Cpt.slice {f : V (n + 1) → E} (hf : Cpt f) (u : ℝ) : Cpt (fun y => f (tx u y)) := by
  refine ⟨hf.cont.comp (continuous_const.tx continuous_id),
    .of_support_subset_isCompact (hf.compact.image continuous_id.sp) (fun y hy => ?_)⟩
  exact ⟨tx u y, subset_tsupport f hy, sp_tx ..⟩

@[expose] def logWeight (K c x : ℝ) := |x - max (-1) (min 1 c)| + K⁻¹

@[expose] def logLoss (K : ℝ) := 1 + 2 * Real.log (2 * K + 1)

variable {K c x : ℝ}

theorem logWeight_pos (h : 0 < K) : 0 < logWeight K c x :=
  add_pos_of_nonneg_of_pos (abs_nonneg _) (inv_pos.mpr h)

theorem logWeight_le (hx : |x| ≤ 1) :
    logWeight K c x ≤ |x - c| + K⁻¹ ∧ logWeight K c x ≤ 2 + K⁻¹ := by
  unfold logWeight
  constructor
  · apply add_le_add_left
    have e : max (-1) (min 1 x) = x := by
      rw [min_eq_right (abs_le.mp hx).2, max_eq_right (abs_le.mp hx).1]
    conv_lhs => rw [← e]
    refine (abs_max_sub_max_le_max ..).trans (max_le (by simp) ?_)
    exact (abs_min_sub_min_le_max ..).trans (max_le (by simp) le_rfl)
  · apply add_le_add_left
    rw [show (2 : ℝ) = 1 + 1 by norm_num]
    exact (abs_sub ..).trans (add_le_add hx (abs_le.mpr
      ⟨le_max_left .., max_le (by norm_num) (min_le_left ..)⟩))

theorem logLoss_pos (h : 0 < K) : 0 < logLoss K := by
  unfold logLoss
  have := Real.log_nonneg (by linarith : 1 ≤ 2*K+1)
  linarith

private theorem log_integral (h : 0 < K) :
    ∫ x in Set.Icc (-2 : ℝ) 2, (|x| + K⁻¹)⁻¹ = 2 * Real.log (2 * K + 1) := by
  let g := fun x : ℝ => (|x| + K⁻¹)⁻¹
  have hc : Continuous g :=
    (continuous_id.abs.add continuous_const).inv₀
      (fun x => show |x| + K⁻¹ ≠ 0 by positivity)
  have neg : ∫ x in (-2 : ℝ)..0, g x = ∫ x in (0 : ℝ)..2, g x := by
    simpa [g] using (intervalIntegral.integral_comp_neg (a := 0) (b := 2) g).symm
  have pos : ∫ x in (0 : ℝ)..2, g x = Real.log (2 * K + 1) := by
    have eq : Set.EqOn g (fun x => (x + K⁻¹)⁻¹) (Set.uIcc 0 2) := by
      rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 2)]
      exact fun x hx => by simp [g, abs_of_nonneg hx.1]
    rw [intervalIntegral.integral_congr eq,
      intervalIntegral.integral_comp_add_right (fun x => x⁻¹),
      integral_inv_of_pos (by positivity) (by positivity)]
    congr 1; field_simp; ring
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ 0)
      (hc.intervalIntegrable 0 _), neg, pos, ← two_mul]

private theorem log_est (h : 0 < K) {f : ℝ → E} (hs : ∀ x, f x ≠ 0 → |x| ≤ 1)
    {A : ℝ} (hf : ∀ x, logWeight K c x * ‖f x‖ ≤ A) :
    ‖∫ x, f x‖ ≤ (2 * Real.log (2 * K + 1)) * A := by
  let d := max (-1) (min 1 c)
  have dlo : -1 ≤ d := le_max_left ..
  have dhi : d ≤ 1 := max_le (by norm_num) (min_le_left ..)
  have zero (x) (hx : x ∉ Set.Icc (-2) 2) : f (x + d) = 0 := by
    by_contra hn
    have := abs_le.mp (hs _ hn)
    exact hx ⟨by linarith only [this.1, dhi], by linarith only [this.2, dlo]⟩
  rw [← integral_add_right_eq_self f d,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero zero,
    ← log_integral h, ← integral_mul_const]
  have hc : Continuous (fun x : ℝ => (|x| + K⁻¹)⁻¹) :=
    (continuous_id.abs.add continuous_const).inv₀
      (fun x => show |x| + K⁻¹ ≠ 0 by positivity)
  refine norm_integral_le_of_norm_le ((hc.mul continuous_const).integrableOn_Icc)
    (Eventually.of_forall fun x => ?_)
  rw [le_inv_mul_iff₀ (by positivity)]
  simpa [logWeight, d] using hf (x+d)

theorem exists_log (h : 0 < K) {f : ℝ → E} (hs : ∀ x, f x ≠ 0 → |x| ≤ 1) (c : ℝ) :
    ∃ x, ‖∫ x, f x‖ ≤ logLoss K * logWeight K c x * ‖f x‖ := by
  let A := ‖∫ x, f x‖ / logLoss K
  have hl := logLoss_pos h
  by_contra! hn
  have hf (x) : logWeight K c x * ‖f x‖ < A := by
    unfold A; rw [lt_div_iff₀' hl, ← mul_assoc]
    exact hn x
  have ha : 0 < A := (mul_nonneg (logWeight_pos h).le (norm_nonneg _)).trans_lt (hf 0)
  have he := log_est h hs (fun x => (hf x).le)
  rw [show ‖∫ x, f x‖ = logLoss K * A from (mul_div_cancel₀ _ hl.ne').symm] at he
  unfold logLoss at he
  linarith

private def UnitData (f : V n → E) : Prop :=
  Cpt f ∧ ∀ p, f p ≠ 0 → ‖p‖ ≤ 1

private theorem UnitData.pick {f : V (n + 1) → E} (hf : UnitData f)
    (h : 0 < K) (c : ℝ) :
    ∃ x, UnitData (fun y => f (tx x y)) ∧
      ‖∫ p, f p‖ ≤ logLoss K * logWeight K c x * ‖∫ y, f (tx x y)‖ := by
  have hs (x) (hx : ∫ y, f (tx x y) ≠ 0) : |x| ≤ 1 := by
    by_contra hn
    have zero (y) : f (tx x y) = 0 := by
      by_contra hny
      have := hf.2 _ hny
      rw [norm_tx, max_le_iff] at this
      exact hn this.1
    exact hx (by simp [zero])
  rw [integral_tx hf.1.integrable]
  obtain ⟨x, hx⟩ := exists_log h hs c
  refine ⟨x, ⟨hf.1.slice x, fun y hy => ?_⟩, hx⟩
  have := hf.2 _ hy
  rw [norm_tx, max_le_iff] at this
  exact this.2

private theorem integral_zero_dim [CompleteSpace E] (f : V 0 → E) : ∫ p, f p = f 0 := by
  have m : (volume : Measure (V 0)).real Set.univ = 1 := by simp [Measure.real, volume_pi]
  rw [integral_unique, m, one_smul]
  exact congrArg f (Subsingleton.elim _ _)

@[expose] def two (x y : ℝ) : V 2 := tx x (tx y 0)

@[simp] theorem two_first (x y) : two x y 0 = x := rfl

@[simp] theorem two_second (x y) : two x y 1 = y := rfl

/-- Logarithmic volume extraction, with centres allowed to depend on
earlier coordinates. -/
theorem exists_log_three [CompleteSpace E] (h : 0 < K) {f : V 3 → E} (hf : Cpt f)
    (hs : ∀ p, f p ≠ 0 → ‖p‖ ≤ 1) (c : ℝ) :
    ∃ u, ∀ d : ℝ, ∃ x, ∀ e : ℝ, ∃ y, ‖∫ p, f p‖ ≤
      logLoss K ^ 3 * (logWeight K c u * logWeight K d x * logWeight K e y *
        ‖f (tx u (two x y))‖) := by
  obtain ⟨u, fu, hu⟩ := UnitData.pick (n := 2) (f := f) ⟨hf, hs⟩ h c
  refine ⟨u, fun d => ?_⟩
  obtain ⟨x, fx, hx⟩ := fu.pick h d
  refine ⟨x, fun e => ?_⟩
  obtain ⟨y, _, hy⟩ := fx.pick h e
  rw [integral_zero_dim] at hy
  have nn (z t) := (mul_pos (logLoss_pos h) (logWeight_pos (c := z) (x := t) h)).le
  refine ⟨y, hu.trans ((mul_le_mul_of_nonneg_left
    (hx.trans (mul_le_mul_of_nonneg_left hy (nn ..))) (nn ..)).trans ?_)⟩
  unfold two
  exact le_of_eq (by ring)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Paths
