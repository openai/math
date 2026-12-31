module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Salt.Kernel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsRoughAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.CapsRaysZ
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.PastLeakCapsInterpolation
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRootPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyIBP

/-!
# Integration and commutation for smooth kernels of ties

Use trilinear forms, so that the three slots of the operator
can play symmetric roles and to streamline integrations by parts.
These are applied to move momentum operators between slots.
The cost is a derivative on the kernel, but importantly this is
a *simultaneous* motion in all three points of the kernel.

The last section proves transfer of width for the Z generators,
assuming a uniform kernel cost `Stencil` after any standard word
of such simultaneous differentiations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Salt

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix Ultra.Grow

open Ultra RM Years Action Micro Matrix Filter
open scoped Matrix.Norms.Elementwise Topology ContDiff ComplexConjugate
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

sb_fix_matrix

open MeasureTheory

/-! ## Integration on the cylinder -/

local notation "μ" => cylVol
local notation "hnt" => hintegral cylVol

section
variable [Period]

private theorem cyl_eq :
    μ = volESU.restrict (Set.Icc 0 Period.len ×ˢ Set.univ) := by
  rw [volESU, ← Measure.prod_restrict, Measure.restrict_univ,
    cylVol, timeVol, restrict_Ioc_eq_restrict_Icc]

theorem int_cyl {E : Type} [NormedAddCommGroup E] {f : ESU → E} (hf : Continuous f) :
    Integrable f μ := by
  rw [cyl_eq]
  exact hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_univ)

theorem hnt_eq {f : ESU → ℂ} (hf : Continuous f) :
    hnt f = ∫ x, f x ∂μ :=
  hintegral_eq _ (int_cyl hf)

theorem continuous_hnt {X : Type} [TopologicalSpace X] [LocallyCompactSpace X]
    [FirstCountableTopology X] {f : X → ESU → ℂ}
    (hf : Continuous (Function.uncurry f)) : Continuous (fun x => hnt (f x)) := by
  have h (x : X) : Continuous (f x) := hf.comp (continuous_const.prodMk continuous_id)
  simp_rw [hnt_eq (h _)]
  rw [cyl_eq]
  exact continuous_parametric_integral_of_continuous hf (isCompact_Icc.prod isCompact_univ)

theorem hnt_double {f : ESU → ESU → ℂ} (hf : Continuous (Function.uncurry f)) :
    hnt (fun x => hnt (f x)) = ∫ x, ∫ y, f x y ∂μ ∂μ := by
  rw [hnt_eq (continuous_hnt hf)]
  exact integral_congr_ae (.of_forall fun _ =>
    hnt_eq (hf.comp (continuous_const.prodMk continuous_id)))

theorem hnt_comm {f : ESU → ESU → ℂ} (hf : Continuous (Function.uncurry f)) :
    hnt (fun x => hnt (f x)) = hnt (fun y => hnt (fun x => f x y)) := by
  rw [hnt_double hf, hnt_double]
  · apply integral_integral_swap
    rw [cyl_eq, Measure.prod_restrict]
    exact hf.continuousOn.integrableOn_compact
      ((isCompact_Icc.prod isCompact_univ).prod (isCompact_Icc.prod isCompact_univ))
  · exact hf.comp (continuous_snd.prodMk continuous_fst)

theorem hnt_congr {f g : ESU → ℂ} (h : ∀ x, f x = g x) :
    hnt f = hnt g := congrArg _ (funext h)

theorem hnt_cycle {f : ESU → ESU → ESU → ℂ}
    (hf : Continuous (fun p : ESU × ESU × ESU => f p.1 p.2.1 p.2.2)) :
    hnt (fun x => hnt fun y => hnt fun z => f x y z) =
    hnt (fun y => hnt fun z => hnt fun x => f x y z) := by
  rw [hnt_comm]
  · refine hnt_congr fun _ => hnt_comm ?_
    exact hf.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  · exact continuous_hnt
      (hf.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)))

theorem hnt_add {f g h : ESU → ℂ} (he : ∀ x, f x = g x + h x) :
    hnt f = hnt g + hnt h := by
  rw [← map_add]
  exact hnt_congr he

theorem hnt_neg {f g : ESU → ℂ} (he : ∀ x, f x = -g x) :
    hnt f = -hnt g := by
  rw [← map_neg]
  exact hnt_congr he

theorem hnt_mul (a : ℂ) (f : ESU → ℂ) :
    hnt (fun x => a * f x) = a * hnt f :=
  map_smul hnt a f

theorem hnt_sum {ι : Type} (s : Finset ι) (f : ι → ESU → ℂ) :
    hnt (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, hnt (f i) := by
  rw [← map_sum]
  exact hnt_congr fun _ => (Finset.sum_apply ..).symm

def tab (u : StateFn) := lpNorm u 1 μ

theorem hnt_le {f : ESU → ℂ} (hf : Continuous f) {u : StateFn} (hu : Continuous u)
    {a : ℝ} (h : ∀ x, ‖f x‖ ≤ ‖u x‖ * a) :
    ‖hnt f‖ ≤ tab u * a := by
  rw [hnt_eq hf, tab, lpNorm_one_eq_integral_norm (int_cyl hu).aestronglyMeasurable,
    ← integral_mul_const]
  exact norm_integral_le_of_norm_le (int_cyl (hu.norm.mul continuous_const)) (.of_forall h)

theorem tab_coeff [BaseAPI] {u : StateFn} (hu : Continuous u) :
    tab u ≤ wnorm 1 (coeff u) * Real.sqrt (cylVol.real Set.univ) := by
  have hm : MemLp u 2 μ := memLp_cylVol hu
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (lpNorm_le_wnorm_coeff hm) (Real.sqrt_nonneg _))
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (by norm_num : (1 : ENNReal) ≤ 2) hm.aestronglyMeasurable
  rw [tab, ← toReal_eLpNorm, ← toReal_eLpNorm,
    Measure.real, Real.sqrt_eq_rpow, ENNReal.toReal_rpow, ← ENNReal.toReal_mul]
  apply ENNReal.toReal_mono
  · exact ENNReal.mul_ne_top hm.eLpNorm_lt_top.ne (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _))
  · convert h using 3
    norm_num

end

/-! ## Trilinear form -/

def turn (K : TieTensor) : TieTensor :=
  fun y z x j => of fun k i => K x y z i j k

theorem turn_cube (K : TieTensor) : turn (turn (turn K)) = K := rfl

section
variable [Period]

def crumb (K : TieTensor) (u v w : StateFn) (i j k : Ix.State) : ℂ :=
  hnt fun x => hnt fun y => hnt fun z =>
    u x i * (v y j * (K x y z i j k * w z k))

def tri (K : TieTensor) (u v w : StateFn) : ℂ :=
  ∑ i, ∑ j, ∑ k, crumb K u v w i j k

theorem tri_eq (K : TieTensor) (u v w : StateFn) :
    tri K u v w = hnt (fun x => u x ⬝ᵥ tieAct K v w x) := by
  simp -index only [tri, crumb, dotProduct, tieAct, mulVec, Finset.mul_sum, ← hnt_mul, ← hnt_sum]

theorem tri_plus (K L : TieTensor) (u v w : StateFn) :
    tri (K + L) u v w = tri K u v w + tri L u v w := by
  simp only [tri, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => hnt_add fun _ => hnt_add fun _ => hnt_add fun _ => ?_
  simp only [Pi.add_apply, Matrix.add_apply, add_mul, mul_add]

theorem tri_zero (K : TieTensor) (u v w : StateFn)
    (h : ∀ x y z, K x y z = 0 ∨ u x = 0 ∨ v y = 0 ∨ w z = 0) : tri K u v w = 0 := by
  have h0 : hnt (fun _ => hnt fun _ => hnt fun _ => 0) = 0 := by
    rw [show hnt (fun _ => 0) = 0 from map_zero _, show hnt (fun _ => 0) = 0 from map_zero _]
    exact map_zero _
  refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
    Eq.trans (hnt_congr fun x => hnt_congr fun y => hnt_congr fun z => ?_) h0
  rcases h x y z with he | he | he | he <;>
    simp only [he, Pi.zero_apply, Matrix.zero_apply, zero_mul, mul_zero]

theorem tri_sub (K : TieTensor) (u u' v w : StateFn) :
    tri K (u - u') v w = tri K u v w - tri K u' v w := by
  simp only [tri_eq, ← map_sub, Pi.sub_apply, sub_dotProduct]
  rfl

theorem tri_neg (K : TieTensor) (u v w : StateFn) :
    tri K (-u) v w = -tri K u v w := by
  simp only [tri_eq, ← map_neg, Pi.neg_apply, neg_dotProduct]
  rfl

theorem tri_sum (K : TieTensor) {ι : Type} (s : Finset ι) (u : ι → StateFn) (v w : StateFn) :
    tri K (∑ i ∈ s, u i) v w = ∑ i ∈ s, tri K (u i) v w := by
  simp only [tri_eq, ← hnt_sum, Finset.sum_apply, sum_dotProduct]

end

variable {K : TieTensor}

theorem Smooth.entry {X : Type} [TopologicalSpace X] (h : Smooth K)
    {x y z : X → ESU} (hx : Continuous x) (hy : Continuous y) (hz : Continuous z) (i j k) :
    Continuous (fun t => K (x t) (y t) (z t) i j k) :=
  ((continuous_apply i).comp (h.continuous.comp (hx.prodMk (hy.prodMk hz)))).matrix_elem j k

section
variable [Period] (h : Smooth K) {u v w : StateFn}
  (hu : Continuous u) (hv : Continuous v) (hw : Continuous w)

include h hv hw

theorem tieAct_continuous : Continuous (tieAct K v w) := by
  refine continuous_pi fun i => continuous_hnt (continuous_hnt ?_)
  simp only [dotProduct, mulVec]
  refine continuous_finsetSum _ fun j _ =>
    (((continuous_apply j).comp hv).comp continuous_fst.snd).mul
      (continuous_finsetSum _ fun k _ =>
        (h.entry continuous_fst.fst continuous_fst.snd continuous_snd i j k).mul
          (((continuous_apply k).comp hw).comp continuous_snd))

include hu

omit [Period] in
private theorem crumb_cont {X : Type} [TopologicalSpace X] {x y z : X → ESU}
    (hx : Continuous x) (hy : Continuous y) (hz : Continuous z) (i j k) :
    Continuous (fun t => u (x t) i * (v (y t) j * (K (x t) (y t) (z t) i j k * w (z t) k))) :=
  ((continuous_apply i).comp (hu.comp hx)).mul
    (((continuous_apply j).comp (hv.comp hy)).mul
      ((h.entry hx hy hz i j k).mul ((continuous_apply k).comp (hw.comp hz))))

theorem tri_turn : tri K u v w = tri (turn K) v w u := by
  rw [tri, tri, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  rw [crumb, crumb, hnt_cycle]
  · refine hnt_congr fun _ => hnt_congr fun _ => hnt_congr fun _ => ?_
    rw [turn, of_apply]
    ac_rfl
  · exact crumb_cont h hu hv hw continuous_fst continuous_snd.fst continuous_snd.snd i j k

variable {A : ℝ} (bd : ∀ x y z, ‖K x y z‖ ≤ A)

include bd

private theorem crumb_le (i j k) :
    ‖crumb K u v w i j k‖ ≤ tab u * (tab v * (tab w * A)) := by
  refine hnt_le (continuous_hnt (continuous_hnt (crumb_cont h hu hv hw
    continuous_fst.fst continuous_fst.snd continuous_snd i j k))) hu fun x => ?_
  rw [mul_left_comm ‖u x‖]
  refine hnt_le ?_ hv fun y => ?_
  · exact continuous_hnt (crumb_cont h hu hv hw
      continuous_const continuous_fst continuous_snd i j k)
  rw [mul_left_comm ‖u x‖, mul_left_comm ‖v y‖]
  refine hnt_le (crumb_cont h hu hv hw
    continuous_const continuous_const continuous_id i j k) hw fun z => ?_
  rw [norm_mul, norm_mul, norm_mul]
  apply le_trans (b := ‖u x‖ * (‖v y‖ * (A * ‖w z‖)))
  · have hA := (norm_nonneg _).trans (bd x y z)
    refine mul_le_mul_of_nonneg (norm_le_pi_norm _ _) ?_ (norm_nonneg _) (by positivity)
    refine mul_le_mul_of_nonneg (norm_le_pi_norm _ _) ?_ (norm_nonneg _) (by positivity)
    exact mul_le_mul_of_nonneg
      ((norm_entry_le_entrywise_sup_norm _).trans ((norm_le_pi_norm _ _).trans (bd x y z)))
      (norm_le_pi_norm _ _) (norm_nonneg _) (norm_nonneg _)
  · exact le_of_eq (by ac_rfl)

theorem tri_le :
    ‖tri K u v w‖ ≤
      Fintype.card Ix.State ^ 3 * (tab u * tab v * tab w * A) := by
  refine le_trans (norm_sum_le_of_le _ (fun _ _ => norm_sum_le_of_le _ (fun _ _ =>
    norm_sum_le_of_le _ fun _ _ => crumb_le h hu hv hw bd _ _ _))) ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pow_succ, pow_zero, one_mul,
    mul_assoc, le_refl]

end

section
variable [Period] [BaseAPI]

theorem pair_tri (h : Smooth K) {u v w : StateFn}
    (hu : Continuous u) (hv : Continuous v) (hw : Continuous w) :
    pair (coeff u) (coeff (tieAct K v w)) = tri K (star u) v w := by
  have hc := tieAct_continuous h hv hw
  rw [pair_coeff (memLp_cylVol hu) (memLp_cylVol hc), tri_eq]
  exact (hnt_eq (hu.star.dotProduct hc)).symm

omit [Period] [BaseAPI] in
theorem cbar_eq (x : StateField) : cbar x = barOp x := by
  funext i
  rw [cbar_apply]
  rfl

theorem cbra_tri (h : Smooth K) {u v w : StateFn}
    (hu : Continuous u) (hv : Continuous v) (hw : Continuous w) :
    cbra (coeff u) (coeff (tieAct K v w)) = tri K u v w := by
  have hb : cbar (coeff u) = coeff (star u) := by
    rw [cbar_eq, barOp_coeff]
    rfl
  rw [cbra, hb, pair_tri (u := star u) h hu.star hv hw, star_star]

end

theorem RealKernel.turn (h : RealKernel K) : RealKernel (turn K) :=
  fun _ _ _ _ _ _ => h ..

theorem tieAct_star [Period] (h : RealKernel K) (v w : StateFn) :
    star (tieAct K v w) = tieAct K (star v) (star w) := by
  funext x i
  rw [Pi.star_apply, Pi.star_apply, tieAct, tieAct, ← hintegral_star]
  refine hnt_congr fun y => ?_
  rw [Pi.star_apply, ← hintegral_star]
  refine hnt_congr fun z => ?_
  simp only [Pi.star_apply, dotProduct, mulVec, Complex.star_def, map_sum, map_mul, h x y z i]

/-! ## Physical momenta -/

variable {Vf : ESU → V 4}

structure TestFn [Period] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ESU → E) : Prop where
  per : Per f
  cm : Cm ESU 1 f

theorem div_cm (hv : Cm ESU ∞ Vf) : Cm ESU ∞ (vfDiv Vf) :=
  Cm.sum fun i _ => (hv.apply i).Ederiv i

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ESU → E}

theorem ederiv_cont (hf : Cm ESU 1 f) (i) : Continuous (Ederiv i f) :=
  (hf.frD (r := 0) ESU.isDFrame i (by simp)).continuous

theorem TestFn.map [Period] (hf : TestFn f) (L : E →L[ℝ] F) :
    TestFn (fun x => L (f x)) :=
  ⟨hf.per.map L, hf.cm.postcomp L.contDiff⟩

theorem vfDer_comp (Vf : ESU → V 4) (hf : Cm ESU 1 f) {x : ESU}
    {g : E → F} (hg : DifferentiableAt ℝ g (f x)) :
    vfDer Vf (fun y => g (f y)) x = fderiv ℝ g (f x) (vfDer Vf f x) := by
  simp only [vfDer, Ederiv, frD_postcomp _ hf.cmAt hg, map_sum, map_smul]

theorem vfDer_map (Vf : ESU → V 4) (hf : Cm ESU 1 f)
    (L : E →L[ℝ] F) (x) : vfDer Vf (fun y => L (f y)) x = L (vfDer Vf f x) := by
  rw [vfDer_comp Vf hf L.differentiableAt, L.fderiv]

theorem vfMom_cont [NormedSpace ℂ E] (hv : Cm ESU 1 Vf) (hf : Cm ESU 1 f) :
    Continuous (vfMom Vf f) := by
  have hd : Continuous (vfDiv Vf) :=
    continuous_finsetSum _ fun i _ => ederiv_cont (hv.apply i) i
  exact continuous_const.smul
    ((continuous_finsetSum _ (fun i _ =>
      (hv.apply i).continuous.smul (ederiv_cont hf i))).add
        ((hd.div_const 2).smul hf.continuous))

theorem vfMom_per [Period] [BaseAPI] [NormedSpace ℂ E]
    (hv : TestFn Vf) (hf : TestFn f) : Per (vfMom Vf f) := by
  intro x
  have hd (i) : Per (Ederiv i (fun y => Vf y i)) :=
    (hv.per.map (· i)).ederiv (hv.cm.apply i) i
  simp only [vfMom, vfDer, vfDiv, hf.per x, hd _ x, hv.per x, hf.per.ederiv hf.cm _ x]

theorem vfMom_map [NormedSpace ℂ E] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ E] [IsScalarTower ℝ ℂ F]
    (Vf : ESU → V 4) (hf : Cm ESU 1 f) (L : E →L[ℂ] F) (x) :
    vfMom Vf (fun y => L (f y)) x = L (vfMom Vf f x) := by
  have he : vfDer Vf (fun y => L (f y)) x = L (vfDer Vf f x) :=
    vfDer_map Vf hf (L.restrictScalars ℝ) x
  rw [vfMom, vfMom, he, map_smul, map_add, L.map_smul_of_tower]

end

theorem TestFn.star [Period] {u : StateFn} (hu : TestFn u) : TestFn (star u) :=
  hu.map (starL' ℝ).toContinuousLinearMap

theorem TestFn.index [Period] {u : StateFn} (hu : TestFn u) (i) : TestFn (fun x => u x i) :=
  hu.map (ContinuousLinearMap.proj i)

theorem vfMom_star (Vf : ESU → V 4) {u : StateFn} (hu : Cm ESU 1 u) :
    vfMom Vf (star u) = -star (vfMom Vf u) := by
  funext x
  have he : vfDer Vf (star u) x = star (vfDer Vf u x) :=
    vfDer_map Vf hu (starL' ℝ).toContinuousLinearMap x
  rw [Pi.neg_apply, Pi.star_apply, vfMom, vfMom, he, star_smul, star_add, star_smul,
    star_trivial (_ : ℝ), star_neg, Complex.star_def, Complex.conj_I, neg_neg, neg_smul]
  rfl

section
variable [Period] {f g : ESU → ℂ}

theorem hnt_Ederiv (hf : TestFn f) (i) : hnt (Ederiv i f) = 0 := by
  have he : (Set.Icc 0 Period.len ×ˢ Set.univ) = Slab (Set.Icc 0 Period.len) :=
    Set.ext fun _ => and_iff_left (Set.mem_univ _)
  rw [hnt_eq (ederiv_cont hf.cm _), cyl_eq, he, ← slabVol]
  cases i using Fin.cases with
  | zero =>
    rw [integral_Ederiv_time_slab Period.len_pos.le (fun _ _ => hf.cm.cmAt)]
    exact sub_eq_zero.mpr (integral_congr_ae (.of_forall fun q => by
      simpa [ESU.shift] using hf.per (0, q)))
  | succ i => exact integral_Ederiv_space_slab isCompact_Icc (fun _ _ => hf.cm.cmAt) i

omit [Period] in
private theorem flux (hv : Cm ESU 1 Vf) (hf : Cm ESU 1 f) (hg : Cm ESU 1 g) (x) :
    f x * vfMom Vf g x + vfMom Vf f x * g x =
    -Complex.I * ∑ i, Ederiv i (fun y => Vf y i • (f y * g y)) x := by
  simp only [vfMom, vfDer, vfDiv, Complex.real_smul, smul_eq_mul,
    Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_sum,
    Finset.sum_div, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Ederiv, ← Complex.real_smul]
  rw [frD_smul _ (hv.apply i).cmAt (hf.mul hg).cmAt, frD_mul _ hf.cmAt hg.cmAt]
  simp only [Complex.real_smul]
  ring

theorem hnt_vfMom (hv : TestFn Vf) (hf : TestFn f) (hg : TestFn g) :
    hnt (fun x => f x * vfMom Vf g x) = -hnt (fun x => vfMom Vf f x * g x) := by
  rw [eq_neg_iff_add_eq_zero, ← map_add]
  refine (hnt_congr (flux hv.cm hf.cm hg.cm)).trans ?_
  rw [hnt_mul, hnt_sum, Finset.sum_eq_zero, mul_zero]
  intro i _
  refine hnt_Ederiv ⟨?_, (hv.cm.apply i).smul (hf.cm.mul hg.cm)⟩ _
  intro x
  simp only [hv.per x, hf.per x, hg.per x]

end

/-! ## Differentiating kernels -/

abbrev Fiber := Ix.State → Matrix Ix.State Ix.State ℂ

def wheel : Fiber →L[ℂ] Fiber :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M j => of fun k i => M i j k
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem turn_at (K : TieTensor) (x y z) : turn K y z x = wheel (K x y z) := rfl

def extract (i j k : Ix.State) : Fiber →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => M i j k
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem turn_add (K L : TieTensor) :
    turn (K + L) = turn K + turn L := rfl

theorem Smooth.turn (h : Smooth K) : Smooth (turn K) := by
  intro E _ _ v x y z hx hy hz
  exact (wheel.restrictScalars ℝ).contDiff.contDiffAt.comp v (h hz hx hy)

theorem Smooth.cm (h : Smooth K) (x y) : Cm ESU 1 (K x y) := by
  apply Cm.of_le (k := ∞) _ (by simp)
  intro z
  exact cmAt_of_retract (h (plot_const _ x) (plot_const _ y) (plot_retract z))

section
variable [Period]

/-- Smooth periodic tensor. -/
structure Polish (K : TieTensor) : Prop where
  smooth : Smooth K
  per1 (y z : ESU) : Per (fun x => K x y z)
  per2 (x z : ESU) : Per (fun y => K x y z)
  per3 (x y : ESU) : Per (K x y)

theorem Polish.turn (h : Polish K) : Polish (turn K) :=
  ⟨Smooth.turn h.smooth, fun _ _ => (h.per2 _ _).map wheel, fun _ _ => (h.per3 _ _).map wheel,
    fun _ _ => (h.per1 _ _).map wheel⟩

theorem Polish.test (h : Polish K) (x y) : TestFn (K x y) :=
  ⟨h.per3 x y, Smooth.cm h.smooth x y⟩

theorem Polish.add (h : Polish K) {L : TieTensor} (g : Polish L) : Polish (K + L) where
  smooth hx hy hz := (h.smooth hx hy hz).add (g.smooth hx hy hz)
  per1 y z := (h.per1 y z).add (g.per1 y z)
  per2 x z := (h.per2 x z).add (g.per2 x z)
  per3 x y := (h.per3 x y).add (g.per3 x y)

end

/-- Ambient velocity. -/
def vel (Vf : ESU → V 4) := vfDer Vf ESU.incl

theorem vel_cm (hv : Cm ESU ∞ Vf) : Cm ESU ∞ (vel Vf) :=
  Cm.sum (I := Finset.univ) fun i _ => (hv.apply i).smul (ESU.cm_incl.Ederiv i)

def step (Vf : ESU → V 4) (t : ℝ) (x : ESU) : ESU :=
  retract (ESU.incl x + t • vel Vf x)

theorem step_zero (Vf : ESU → V 4) (x) : step Vf 0 x = x := by
  rw [step, zero_smul, add_zero, retract_incl]

section
variable (Vf : ESU → V 4)

/-- Directional derivative with separate speeds. -/
def sway (K : TieTensor) (a b c : ℝ) : TieTensor :=
  fun x y z => fderiv ℝ (over K) (place x y z)
    (a • vel Vf x, b • vel Vf y, c • vel Vf z)

def strike (K : TieTensor) (a b c : ℝ) : TieTensor :=
  fun x y z => (-Complex.I) • (sway Vf K a b c x y z +
    ((a * vfDiv Vf x + b * vfDiv Vf y + c * vfDiv Vf z) / 2) • K x y z)

/-- Simultaneous half-density momentum on the kernel. -/
def kick (K : TieTensor) : TieTensor := strike Vf K 1 1 1

theorem kick_sum (K : TieTensor) :
    kick Vf K = strike Vf K 1 0 0 + strike Vf K 0 1 0 + strike Vf K 0 0 1 := by
  funext x y z
  simp only [kick, strike, sway, Pi.add_apply, one_smul, zero_smul, one_mul, zero_mul,
    add_zero, zero_add, ← smul_add]
  rw [add_add_add_comm _ (_ • _) _ (_ • _), add_add_add_comm _ (_ + _)]
  simp only [← map_add, ← add_smul, ← add_div, Prod.mk_add_mk, zero_add, add_zero]

private theorem line_direction {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x} (hf : DifferentiableAt ℝ f x)
    (v : E) :
    HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℝ f x v) 0 := by
  have h : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x)
  exact hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 h (by rw [zero_smul, add_zero])

theorem sway_deriv (h : Smooth K) (a b c : ℝ) (x y z) :
    HasDerivAt (fun t : ℝ => K (step Vf (t*a) x) (step Vf (t*b) y) (step Vf (t*c) z))
      (sway Vf K a b c x y z) 0 := by
  simp only [step, mul_smul]
  exact line_direction ((smooth_iff.mp h x y z).differentiableAt (by simp))
    (a • vel Vf x, b • vel Vf y, c • vel Vf z)

theorem turn_strike (h : Smooth K) (a b c : ℝ) :
    turn (strike Vf K a b c) = strike Vf (turn K) b c a := by
  funext y z x
  have hs : sway Vf (turn K) b c a y z x = wheel (sway Vf K a b c x y z) :=
    (sway_deriv Vf h.turn b c a y z x).unique
      ((wheel.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (sway_deriv Vf h a b c x y z))
  rw [turn_at, strike, strike, hs, turn_at, map_smul, map_add, wheel.map_smul_of_tower,
    add_assoc, add_comm (a * _)]

theorem strike_last (h : Smooth K) (x y z) :
    strike Vf K 0 0 1 x y z = vfMom Vf (K x y) z := by
  have hg : ContDiffAt ℝ ∞ (K x y ∘ retract) (ESU.incl z) :=
    h (plot_const _ x) (plot_const _ y) (plot_retract z)
  have he := vfDer_comp Vf ESU.cm_incl (hg.differentiableAt (by simp))
  simp only [Function.comp_apply, retract_incl] at he
  have hd : HasDerivAt (fun t => K x y (step Vf t z)) (vfDer Vf (K x y) z) 0 := by
    rw [he]
    refine HasFDerivAt.comp_hasDerivAt_of_eq 0
      (hg.differentiableAt (by simp)).hasFDerivAt
      (f := fun t => ESU.incl z + t • vel Vf z) ?_ (by rw [zero_smul, add_zero])
    simpa only [one_smul, vel] using
      (((hasDerivAt_id' (0 : ℝ)).smul_const (vel Vf z)).const_add (ESU.incl z))
  have hs := sway_deriv Vf h 0 0 1 x y z
  simp only [mul_zero, step_zero, mul_one] at hs
  rw [strike, hs.unique hd, zero_mul, zero_mul, one_mul, zero_add, zero_add, vfMom]

theorem kick_eq (h : Smooth K) (x y z) :
    kick Vf K x y z = (-Complex.I) •
      (deriv (fun t => K (step Vf t x) (step Vf t y) (step Vf t z)) 0 +
        ((vfDiv Vf x + vfDiv Vf y + vfDiv Vf z) / 2) • K x y z) := by
  have hd := sway_deriv Vf h 1 1 1 x y z
  simp only [mul_one] at hd
  rw [kick, strike, hd.deriv, one_mul, one_mul, one_mul]

end

theorem Smooth.strike (h : Smooth K) (hv : Cm ESU ∞ Vf) (a b c) :
    Smooth (strike Vf K a b c) := by
  intro E _ _ v x y z hx hy hz
  have hp : ContDiffAt ℝ ∞ (fun u => place (x u) (y u) (z u)) v :=
    ContDiffAt.prodMk hx (ContDiffAt.prodMk hy hz)
  have hd := ((smooth_iff.mp h (x v) (y v) (z v)).fderiv_right (m := ∞) (by simp)).comp v hp
  have hm := vel_cm hv
  have hb := div_cm hv
  unfold Salt.strike sway
  exact (contDiffAt_const (c := -Complex.I)).smul
    ((hd.clm_apply (((contDiffAt_const (c := a)).smul (hx.post hm.cmAt)).prodMk
      (((contDiffAt_const (c := b)).smul (hy.post hm.cmAt)).prodMk
        ((contDiffAt_const (c := c)).smul (hz.post hm.cmAt))))).add
      (((((contDiffAt_const.mul (hx.post hb.cmAt)).add
          (contDiffAt_const.mul (hy.post hb.cmAt))).add
          (contDiffAt_const.mul (hz.post hb.cmAt))).div_const 2).smul (h hx hy hz)))

section
variable [Period]

/-- Smooth periodic field. -/
structure Driver (Vf : ESU → V 4) : Prop where
  per : Per Vf
  cm : Cm ESU ∞ Vf

theorem Driver.test (hv : Driver Vf) : TestFn Vf :=
  ⟨hv.per, hv.cm.of_le (by simp)⟩

variable [BaseAPI] (h : Polish K) (hv : Driver Vf)
include h hv

theorem Polish.last : Polish (strike Vf K 0 0 1) where
  smooth := Smooth.strike h.smooth hv.cm _ _ _
  per1 y z x := by
    dsimp only
    have he : K (ESU.shift Period.len x) y = K x y := funext fun _ => h.per1 _ _ _
    rw [strike_last Vf h.smooth, strike_last Vf h.smooth, he]
  per2 x z y := by
    dsimp only
    have he : K x (ESU.shift Period.len y) = K x y := funext fun _ => h.per2 _ _ _
    rw [strike_last Vf h.smooth, strike_last Vf h.smooth, he]
  per3 x y := by
    intro z
    rw [strike_last Vf h.smooth, strike_last Vf h.smooth]
    exact vfMom_per hv.test (h.test x y) z

theorem Polish.first : Polish (strike Vf K 1 0 0) := by
  suffices hs : Polish (Salt.turn (strike Vf K 1 0 0)) from hs.turn.turn
  rw [turn_strike Vf h.smooth]
  exact h.turn.last hv

theorem Polish.middle : Polish (strike Vf K 0 1 0) := by
  suffices hs : Polish (Salt.turn (strike Vf K 0 1 0)) from hs.turn.turn
  rw [turn_strike Vf h.smooth]
  exact h.turn.first hv

theorem Polish.kick : Polish (kick Vf K) := by
  rw [kick_sum]
  exact ((h.first hv).add (h.middle hv)).add (h.last hv)

end

/-! ## Integration by parts -/

section
variable [Period] (h : Polish K) (hV : Driver Vf) {u v w : StateFn}
include h hV

private theorem hnt_last (hw : TestFn w) (x y : ESU) (i j k) :
    hnt (fun z => K x y z i j k * vfMom Vf w z k) =
      -hnt (fun z => strike Vf K 0 0 1 x y z i j k * w z k) := by
  have hg : TestFn (fun z => K x y z i j k) :=
    (h.test x y).map ((extract i j k).restrictScalars ℝ)
  refine Eq.trans (hnt_congr ?_) ((hnt_vfMom hV.test hg (hw.index k)).trans
    (congrArg _ (hnt_congr ?_)))
  · exact fun z => congrArg (_ * ·)
      (vfMom_map Vf hw.cm (ContinuousLinearMap.proj k) z).symm
  · intro z
    rw [strike_last Vf h.smooth]
    exact congrArg (· * _) (vfMom_map Vf (h.test x y).cm (extract i j k) z)

theorem tri_last (hw : TestFn w) :
    tri K u v (vfMom Vf w) = -tri (strike Vf K 0 0 1) u v w := by
  simp only [tri, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => hnt_neg fun x => hnt_neg fun y => ?_
  rw [hnt_mul, hnt_mul, hnt_last h hV hw, hnt_mul, hnt_mul, mul_neg, mul_neg]

variable [BaseAPI] (hu : TestFn u) (hv : TestFn v) (hw : TestFn w)
include hu hv hw

theorem tri_first :
    tri K (vfMom Vf u) v w = -tri (strike Vf K 1 0 0) u v w := by
  rw [tri_turn h.smooth (vfMom_cont hV.test.cm hu.cm) hv.cm.continuous hw.cm.continuous,
    tri_turn (h.first hV).smooth hu.cm.continuous hv.cm.continuous hw.cm.continuous,
    turn_strike Vf h.smooth]
  exact tri_last h.turn hV hu

theorem tri_middle :
    tri K u (vfMom Vf v) w = -tri (strike Vf K 0 1 0) u v w := by
  rw [tri_turn h.smooth hu.cm.continuous (vfMom_cont hV.test.cm hv.cm) hw.cm.continuous,
    tri_turn (h.middle hV).smooth hu.cm.continuous hv.cm.continuous hw.cm.continuous,
    turn_strike Vf h.smooth]
  exact tri_first h.turn hV hv hw hu

theorem tri_ibp :
    tri K (star (vfMom Vf u)) v w = tri K (star u) (vfMom Vf v) w +
      tri K (star u) v (vfMom Vf w) + tri (kick Vf K) (star u) v w := by
  have he := tri_first h hV hu.star hv hw
  rw [vfMom_star Vf hu.cm, tri_neg, neg_inj] at he
  rw [he, tri_middle h hV hu.star hv hw, tri_last h hV hw, kick_sum, tri_plus, tri_plus]
  abel

end

/-! ## Standard-word iteration -/

open Leak

def triHat [Period] (K : TieTensor) (x y z : StateField) :=
  tri K (star (toFn x)) (toFn y) (toFn z)

variable [Request] [Design] [Scene]

open scoped Years.TimePrice in
theorem period_cost [Sparse] : Period.len ≲[faint] 1 := by
  change Yperiod ≲[faint] 1
  have hm : Huge 0 m⁻¹ := by
    intro t ht
    obtain ⟨a, ha⟩ := std_zero_iff.mp ht
    price [ha]
  apply hm.bound_subpow_iff.mpr
  intro ε hε h
  obtain ⟨a, ha⟩ := std_zero_iff.mp hε
  price [Yperiod_bounds, ha, h]

theorem volume_cost [Sparse] : Real.sqrt (cylVol.real Set.univ) ≲[faint] 1 := by
  have he : Ev (cylVol.real Set.univ = Period.len * area3.real Set.univ) := .of_forall (by
    intro i
    rw [Measure.real, cylVol, ← Set.univ_prod_univ, Measure.prod_prod, timeVol,
      Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal Period.len_pos.le, Measure.real])
  ugrow [he, period_cost]

structure PriceTag (P : Hy ℝ) (K : Hy TieTensor) : Prop where
  polish : Ev (Polish K)
  cost (x y z : Hy ESU) : ‖K x y z‖ ≲[faint] P

/-- Uniform cost including any standard number of kicks. -/
def Stencil (P : Hy ℝ) (K : Hy TieTensor) : Prop :=
  ∀ l : List ZIdx, PriceTag P (l.foldl (fun R i => kick (Z i) R) K)

section
variable {P : Hy ℝ} {R : Hy TieTensor}

theorem Stencil.tag (h : Stencil P R) : PriceTag P R := h []

theorem Stencil.kick (h : Stencil P R) (i : ZIdx) : Stencil P (kick (Z i) R) :=
  fun l => h (i :: l)

theorem PriceTag.uniform (h : PriceTag P R) :
    ∃ A : Hy ℝ, A ≲[faint] P ∧ Ev (∀ x y z, ‖R x y z‖ ≤ A) := by
  obtain ⟨C, hc, -, hu⟩ := faint.uniform (fun _ : ESU × ESU × ESU => True)
    (fun x => ‖R x.1 x.2.1 x.2.2‖) (fun _ => P)
    (fun _ _ => h.cost ..)
  refine ⟨C * |P|, ((faint.bound_one.mpr hc).mul_left Budget.Bound.rfl.abs), hu.mono fun h x y z =>
    (le_abs_self _).trans (h (x,y,z) trivial)⟩

variable [RoughAPI] {x y z : Hy StateField}

theorem fullTest (hx : Full x) : Ev (TestFn (toFn x)) :=
  (hx.cm 1).mono fun h => ⟨toFn_per _, by simpa only [Nat.cast_one] using h⟩

theorem fullCont (hx : Full x) : Ev (Continuous (toFn x)) :=
  (fullTest hx).mono fun h => h.cm.continuous

variable [BaseAPI]

theorem fullTab [Sparse] (hx : Full x) : tab (toFn x) ≲[faint] wnorm 1 x := by
  refine Budget.Bound.trans ?_ (Budget.Bound.rfl.mul_right volume_cost)
  apply Budget.Bound.of_le (.of_forall lpNorm_nonneg)
  filter_upwards [fullCont hx, hx.l2] with i hc hf
  simpa only [tab, coeff_toFn hf] using tab_coeff hc

omit [Request] [Design] [Scene] [RoughAPI] [BaseAPI] in
theorem tab_star [Period] {u : StateFn} (hu : Continuous u) : tab (star u) = tab u := by
  rw [tab, tab, lpNorm_one_eq_integral_norm, lpNorm_one_eq_integral_norm]
  · simp only [Pi.star_apply, norm_star]
  · exact (int_cyl hu).aestronglyMeasurable
  · exact (int_cyl hu.star).aestronglyMeasurable

theorem tri_price [Sparse] (h : PriceTag P R) (hx : Full x) (hy : Full y) (hz : Full z) :
    ‖triHat R x y z‖ ≲[faint] wnorm 1 x * wnorm 1 y * wnorm 1 z * P := by
  obtain ⟨A, ha, hu⟩ := h.uniform
  refine Budget.Bound.trans ?_
    ((Budget.Bound.const ((Fintype.card Ix.State : ℝ) ^ 3)).mul_left
      ((((fullTab hx).mul (fullTab hy)).mul (fullTab hz)).mul ha))
  refine Budget.Bound.of_le (.of_forall (norm_nonneg _)) ?_
  filter_upwards [h.polish, fullCont hx, fullCont hy, fullCont hz, hu] with i h hx hy hz hu
  rw [← tab_star hx]
  exact tri_le h.smooth hx.star hy hz hu

variable [ZAPI]

omit [RoughAPI] [BaseAPI] in
theorem zDriver (i : ZIdx) : Ev (Driver (Z i)) := by
  exact (ZAPI.coeff i (b := faint)).per.mono fun h => ⟨h, ZAPI.cm i⟩

omit [BaseAPI] in
theorem zReady (i : ZIdx) :
    Ready (Full (I := Ix.State)) Full (zOp i) :=
  (RM.Smooth.ready ((ZAPI.coeff i (b := faint)).smooth_momOp))

theorem zPhysical (hx : Full x) (i : ZIdx) :
    Ev (toFn (zOp i x) = vfMom (Z i) (toFn x)) := by
  filter_upwards [fullTest hx, hx.l2, zDriver i] with j hx hf h
  have he := momOp_coeff h.per h.test.cm hx.per hx.cm
  rw [coeff_toFn hf] at he
  rw [zOp, he]
  exact toFn_coeff (vfMom_per h.test hx) (vfMom_cont h.test.cm hx.cm)

theorem tri_hat_ibp (h : Ev (Polish R)) (hx : Full x) (hy : Full y) (hz : Full z) (i : ZIdx) :
    Ev (triHat R (zOp i x) y z =
      triHat R x (zOp i y) z + triHat R x y (zOp i z) + triHat (kick (Z i) R) x y z) := by
  filter_upwards [h, fullTest hx, fullTest hy, fullTest hz, zDriver i,
    zPhysical hx i, zPhysical hy i, zPhysical hz i] with j h hx hy hz hd ex ey ez
  unfold triHat
  rw [ex, ey, ez]
  exact tri_ibp h hd hx hy hz

end

abbrev SaltOp := COp Ix.State Ix.State

omit [Request] [Design] [Scene] in
def word [Period] (w : List ZIdx) : SaltOp := wordsOp (w.map zOp)

structure Fine (l a : Hy ℝ) (x : Hy StateField) : Prop where
  full : Full x
  word_cost (w : List ZIdx) : OBall faint 1 (word w x) (l ^ w.length * a)

section
variable {l a : Hy ℝ} {x : Hy StateField}

theorem Fine.norm (hx : Fine l a x) : wnorm 1 x ≲[faint] a := by
  simpa [word] using (hx.word_cost []).norm

theorem Fine.width (hx : Fine l a x) : Width faint a (zFamily l) x :=
  Width.of_word hx.word_cost

theorem fine_of_width (hl : Ev (l ≠ 0)) (hx : Full x) (h : Width faint a (zFamily l) x) :
    Fine l a x :=
  ⟨hx, Width.word h hl⟩

variable [RoughAPI] [ZAPI]

theorem wordReady (w : List ZIdx) : Ready Full Full (word w) :=
  ready_wordsOp Full.testDom zReady w

theorem word_dag (w : List ZIdx) : Ev ((word w)† = word w.reverse) :=
  wordsOp_dag Full.testDom zReady (fun _ => .of_forall (dag_momOp _)) w

theorem Fine.z (hx : Fine l a x) (i : ZIdx) : Fine l (l * a) (zOp i x) where
  full := (zReady i).ap hx.full
  word_cost w := by
    have h := hx.word_cost (w ++ [i])
    simp only [List.length_append, List.length_cons, List.length_nil, pow_succ, mul_assoc] at h
    apply h.congr
    simpa [word] using wordsOp_append_ap Full.testDom zReady w [i] hx.full

end

omit [Request] [Design] [Scene] in
theorem triHat_sub [Period] (K : TieTensor) (x x' y z : StateField) :
    triHat K (x - x') y z = triHat K x y z - triHat K x' y z := by
  simp only [triHat, map_sub, star_sub, tri_sub]

omit [Request] [Design] [Scene] in
private def comm [Period] (i : ZIdx) (T : SaltOp) : SaltOp :=
  zOp i ⊚ T - T ⊚ zOp i

variable [RoughAPI] [ZAPI]

section
variable {T : Hy SaltOp} (ht : RM.Smooth faint 1 0 T)
include ht

private theorem comm_smooth (i : ZIdx) : RM.Smooth faint 1 0 (comm i T) := by
  simpa only [comm, zOp, one_mul] using ht.comm_momOp (ZAPI.coeff i (b := faint))

private theorem word_comm {x : Hy StateField} (hx : Full x) (w : List ZIdx) (i : ZIdx) :
    Ev (T (word (i :: w) x) =
      zOp i (T (word w x)) - comm i T (word w x)) := by
  have hy := (wordReady w).ap hx
  filter_upwards [(zReady i).mul_ap ht.ready hy, ht.ready.mul_ap (zReady i) hy,
    (zReady i).mul_ap (wordReady w) hx] with j h g e
  rw [show word (i :: w) = zOp i ⊚ word w from wordsOp_cons ..,
    e, comm, MatOp.sub_ap, h, g, sub_sub_cancel]

end

variable [BaseAPI]

section
variable {P l a b : Hy ℝ} {x y z : Hy StateField} {R : Hy TieTensor}
  {T : Hy SaltOp} (hl : 1 ≲[faint] l)

include hl in
/-- Estimate the pairing with a test hit by a word of generators and then by
an order zero operator. Induct: commute the last-applied letter through
this operator; then the letter can move to the inputs or hit the kernel. -/
theorem tri_hat_price [Sparse] (w : List ZIdx)
    (h : Stencil P R) (ht : RM.Smooth faint 1 0 T)
    (hx : Full x) (hy : Fine l a y) (hz : Fine l b z) :
    ‖triHat R (T (word w x)) y z‖ ≲[faint]
      wnorm 1 x * (l ^ w.length * (a * b * P)) := by
  induction w generalizing a b y z R T with
  | nil =>
    simp only [word, List.map_nil, wordsOp_nil, MatOp.one_ap, List.length_nil, pow_zero, one_mul]
    refine (tri_price h.tag (ht.ready.ap hx) hy.full hz.full).trans ?_
    have he := (ht.shift.l2.ap (RBall.iff.mpr ⟨hx.l2, .rfl⟩)).norm
    simpa only [one_mul, mul_assoc] using (((he.mul hy.norm).mul hz.norm).mul
      (Budget.Bound.rfl (x := P)))
  | cons i w ih =>
    have he := tri_hat_ibp h.tag.polish (ht.ready.ap ((wordReady w).ap hx)) hy.full hz.full i
    have hw := word_comm ht hx w i
    have hy' := ih h ht (hy.z i) hz
    have hz' := ih h ht hy (hz.z i)
    have hc := ih h (comm_smooth ht i) hy hz
    have hk := ih (h.kick i) ht hy hz
    have hc' :
        wnorm 1 x * (l ^ w.length * (a * b * P)) ≲[faint]
          wnorm 1 x * (l ^ w.length * (l * (a * (b * P)))) := by ugrow [hl]
    simp only [mul_assoc] at hy'
    have hc'' :
        wnorm 1 x * (l ^ w.length * (a * (l * b) * P)) ≲[faint]
          wnorm 1 x * (l ^ w.length * (l * (a * (b * P)))) :=
      .of_abs_le (.of_forall (by intro; rw [mul_left_comm a l]; simp only [mul_assoc, le_refl]))
    simp only [List.length_cons, pow_succ, mul_assoc]
    refine Budget.Bound.trans ?_
      (((hy'.add (hz'.trans hc'')).add (hk.trans hc')).add (hc.trans hc'))
    refine Budget.Bound.of_le (.of_forall (norm_nonneg _)) ?_
    filter_upwards [he, hw] with j he hw
    rw [hw, triHat_sub, he]
    exact (norm_sub_le ..).trans (add_le_add_left (norm_add₃_le ..) _)

omit [Request] [Design] [Scene] [BaseAPI] [RoughAPI] [ZAPI] in
theorem dualTest {I : Type} {y : Hy (Arr I)} {R : Hy ℝ → Hy ℝ → Prop} {b : Budget} [GRel R b]
    {a : Hy ℝ}
    (h : ∀ x : Hy (Arr I), Ev (FinSupp x) → Ev (Ball 1 x 1) → R (‖pair x y‖) a) :
    RBall R 1 y a := by
  obtain ⟨C, hc, -, hu⟩ := GRel.uniform (fun x => FinSupp x ∧ Ball 1 x 1)
    (fun x => ‖pair x y‖) (fun _ => a)
    (fun x hx => h x (hx.mono And.left) (hx.mono And.right))
  refine ⟨C * |a|, ?_, GRel.scale hc a⟩
  filter_upwards [hu] with _ hu
  refine Ball.of_dual fun x hx hb => (le_abs_self _).trans (hu x ⟨hx, ?_⟩)
  simpa only [inv_one] using hb

omit [Request] [Design] [Scene] [BaseAPI] [RoughAPI] [ZAPI] in
def pour [Period] (K : TieTensor) (y z : StateField) : StateField :=
  coeff (tieAct K (toFn y) (toFn z))

omit [ZAPI] in
theorem pour_fits (h : Ev (Polish R)) (hy : Full y) (hz : Full z) :
    Ev (Fits 1 (pour R y z)) := by
  filter_upwards [h, fullCont hy, fullCont hz] with i h hy hz
  exact fits_coeff (memLp_cylVol (tieAct_continuous h.smooth hy hz))

omit [ZAPI] in
theorem pour_pair (h : Ev (Polish R)) (hx : Full x) (hy : Full y) (hz : Full z) :
    Ev (pair x (pour R y z) = triHat R x y z) := by
  filter_upwards [h, fullCont hx, fullCont hy, fullCont hz, hx.l2] with i h hx hy hz hf
  exact (congrArg (fun x => pair x (pour R y z)) (coeff_toFn hf).symm).trans
    (pair_tri h.smooth hx hy hz)

omit [ZAPI] in
theorem pour_bound [Sparse] (h : PriceTag P R) (hy : Full y) (hz : Full z) :
    OBall faint 1 (pour R y z) (wnorm 1 y * wnorm 1 z * P) := by
  refine dualTest fun x hx hb => ?_
  have he := pour_pair h.polish (Full.of_fin hx) hy hz
  refine Budget.Bound.trans (.of_abs_le ?_)
    ((tri_price h (Full.of_fin hx) hy hz).trans ?_)
  · filter_upwards [he] with _ he
    exact le_of_eq (by rw [he])
  · simpa only [mul_assoc] using (RBall.of_ball hb (b := faint)).norm.mul_left
      (Budget.Bound.rfl (x := wnorm 1 y * wnorm 1 z * P))

omit [ZAPI] in
theorem T_pour_pair (h : Ev (Polish R)) (ht : RM.Smooth faint 1 0 T)
    (hx : Full x) (hy : Full y) (hz : Full z) :
    Ev (pair x (T (pour R y z)) = triHat R (T† x) y z) := by
  filter_upwards [pour_pair h (ht.dag.ready.ap hx) hy hz, pour_fits h hy hz,
    (RMB.iff.mp ht.shift.l2).1, hx.l2] with i he hf hm hx
  exact (hm.law' hf (by rw [inv_one]; exact hx)).trans he

include hl in
/-- Transfer of width to the output. Work in duality, testing against a finite array.
The output word passes to the test; now we can use the inductive estimate
(which also accounts for the adjoint of the output cutoff). -/
theorem T_pour_width [Sparse] (h : Stencil P R) (ht : RM.Smooth faint 1 0 T)
    (hy : Fine l a y) (hz : Fine l b z) :
    Width faint (a * b * P) (zFamily l) (T (pour R y z)) := by
  change Width _ _ (fun i => (l : ℂ)⁻¹ • zOp i) _
  refine Width.of_word fun w => dualTest fun x hx hb => ?_
  have he : Ev (pair x (word w (T (pour R y z))) = triHat R (T† (word w.reverse x)) y z) := by
    have hw := (wordReady w.reverse).ap (Full.of_fin hx)
    filter_upwards [T_pour_pair h.tag.polish ht hw hy.full hz.full, word_dag w, hx] with i he hd hx
    rw [← he, ← hd, MatOp.pair_finSupp hx, MatOp.dag_dag]
  refine Budget.Bound.trans (.of_abs_le ?_)
    ((tri_hat_price hl w.reverse h ht.dag (Full.of_fin hx) hy hz).trans ?_)
  · filter_upwards [he] with _ he
    exact le_of_eq (by rw [← he]; rfl)
  · rw [List.length_reverse]
    exact (RBall.of_ball hb).norm.mul_left .rfl

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Salt
