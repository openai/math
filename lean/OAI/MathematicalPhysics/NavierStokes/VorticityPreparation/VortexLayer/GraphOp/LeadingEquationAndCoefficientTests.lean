module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Bands
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Solver.ApproximateSolver
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.ChartTheory
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Spec.Vertical
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

import OAI.Analysis.Calculus.JetBounds.Taylor

/-! # Leading equation and coefficient tests

For a graph operator:
* fundamental solution for the diagonal damping;
* estimates of the leading diffusion using chart geometry;
* gauge estimates of what's left over, in reader form;
* in particular a local Lipschitz estimate on the readers, including on secants.

These will be used in comparison to other solutions, and in applying
the spectral solver with just the leading diffusion in the principal part.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.VortexLayer.GraphOp

open Set Filter Spec
open scoped Topology ContDiff FastNormed FastVector Principal.Fast

/-- Neighborhood accessible to coefficients. -/
def near (p : GraphOp) (E : ℝ) (x : R3) := box x p.B (E ^ 10)⁻¹

variable {p : GraphOp} {G K M E t s : ℝ}

/-! ## Damping -/

section
open scoped RealInnerProductSpace

def clamp (p : GraphOp) (t : ℝ) := max p.t₀ (min p.t₁ t)

lemma clamp_cont (p : GraphOp) : Continuous p.clamp :=
  continuous_const.max (continuous_const.min continuous_id)

lemma clamp_mono (p : GraphOp) : Monotone p.clamp :=
  fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h)

lemma clamp_eq (ht : t ∈ p.I) : p.clamp t = t := by
  rw [clamp, min_eq_right ht.2, max_eq_right ht.1]

lemma Prep.clamp_mem (h : p.Prep G K M E) (t : ℝ) : p.clamp t ∈ p.I :=
  (projIcc _ _ h.time t).property

lemma clamp_lip (p : GraphOp) (s t : ℝ) : |p.clamp s - p.clamp t| ≤ |s - t| :=
  (abs_max_sub_max_le_max ..).trans (max_le (by simp [abs_nonneg])
    ((abs_min_sub_min_le_max ..).trans (max_le (by simp [abs_nonneg]) le_rfl)))

lemma nhds_right (ht : t ∈ Ico p.t₀ p.t₁) : p.I ∈ 𝓝[≥] t :=
  mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)

lemma Prep.cont_clamp (h : p.Prep G K M E) {X : Type} [TopologicalSpace X] {f : ℝ → X}
    (hc : ContinuousOn f p.I) : Continuous (fun t => f (p.clamp t)) :=
  hc.comp_continuous p.clamp_cont (h.clamp_mem ·)

lemma power_nonneg (i : Fin 10) : 0 ≤ GS.power i := by
  fin_cases i <;> norm_num [GS.power]

def diagMap : (Fin 10 → ℝ) →L[ℝ] Solver.Endo :=
  Principal.mkLinear matDiag (by intros; ext; simp [add_mul, mul_assoc])

def scale (p : GraphOp) (t : ℝ) (i : Fin 10) :=
  if p.fast then 1 else p.R (p.clamp t) ^ GS.power i

def fund (p : GraphOp) : Solver.Fund where
  pos t := matDiag (p.scale t)
  neg t := matDiag (fun i => (p.scale t i)⁻¹)

namespace Prep
variable (h : p.Prep G K M E)
include h

lemma damp_nonneg (ht : t ∈ p.I) (x : GS) : 0 ≤ ⟪x, p.damp t x⟫ := by
  have hi i : 0 ≤ p.damping t i := by
    unfold Frame.damping
    split
    · exact le_rfl
    · next hf => exact mul_nonneg (h.gamma_nn (Bool.eq_false_iff.mpr hf) _ ht) (power_nonneg _)
  rw [Frame.damp, PiLp.inner_apply]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [matDiag_apply, Real.inner_apply, mul_left_comm]
  exact mul_nonneg (hi i) (mul_self_nonneg _)

lemma scale_pos (t : ℝ) (i : Fin 10) : 0 < p.scale t i := by
  unfold scale
  have := (h.scales _ (h.clamp_mem t)).R_pos
  split <;> positivity

lemma scale_anti (hst : s ≤ t) (i : Fin 10) : p.scale t i ≤ p.scale s i := by
  unfold scale
  split
  · exact le_rfl
  · next hf =>
    exact Real.rpow_le_rpow ((h.scales _ (h.clamp_mem t)).R_pos).le
      (h.R_anti (Bool.eq_false_iff.mpr hf) (h.clamp_mem s) (h.clamp_mem t)
        (p.clamp_mono hst)) (power_nonneg _)

lemma scale_cont (i : Fin 10) : Continuous (fun t => p.scale t i) := by
  unfold scale
  split
  · exact continuous_const
  · exact (h.cont_clamp h.R_cont).rpow_const
      (fun t => Or.inl ((h.scales _ (h.clamp_mem t)).R_pos).ne')

lemma pos_cont : Continuous p.fund.pos :=
  diagMap.continuous.comp (continuous_pi h.scale_cont)

lemma neg_cont : Continuous p.fund.neg :=
  diagMap.continuous.comp (continuous_pi fun i =>
    (h.scale_cont i).inv₀ fun t => (h.scale_pos t i).ne')

lemma scale_deriv (ht : t ∈ Ico p.t₀ p.t₁) :
    HasDerivWithinAt p.scale (fun i => -p.damping t i * p.scale t i) (Ici t) t := by
  refine hasDerivWithinAt_pi.mpr fun i => ?_
  unfold Frame.damping scale
  split
  · rw [neg_zero, zero_mul]
    exact hasDerivWithinAt_const ..
  · next hf =>
    have hm : t ∈ p.I := Ico_subset_Icc_self ht
    have hn := (h.scales _ hm).R_pos.ne'
    have hd := (h.R_deriv (Bool.eq_false_iff.mpr hf) _ hm).rpow_const (p := GS.power i) (Or.inl hn)
    rw [clamp_eq hm, show -(p.γ t * GS.power i) * p.R t ^ GS.power i =
      -p.γ t * p.R t * GS.power i * p.R t ^ (GS.power i - 1) by
        rw [Real.rpow_sub_one hn]; field_simp]
    apply HasDerivWithinAt.mono_of_mem_nhdsWithin _
      (inter_mem (nhds_right ht) self_mem_nhdsWithin)
    exact hd.congr (fun _ hs => by rw [clamp_eq hs.1]) (by rw [clamp_eq hm])

lemma pos_deriv (ht : t ∈ Ico p.t₀ p.t₁) :
    HasDerivWithinAt p.fund.pos (-((p.damp t).comp (p.fund.pos t))) (Ici t) t := by
  have h₁ : -((p.damp t).comp (p.fund.pos t)) =
      matDiag (fun i => -p.damping t i * p.scale t i) := by
    ext x i
    simp [fund, Frame.damp, mul_assoc]
  rw [h₁]
  exact diagMap.hasFDerivAt.comp_hasDerivWithinAt _ (h.scale_deriv ht)

lemma fund_cont (b : ℝ) : Continuous (p.fund.map b) :=
  continuous_const.clm_comp h.neg_cont

lemma neg_deriv (ht : t ∈ Ico p.t₀ p.t₁) :
    HasDerivWithinAt p.fund.neg ((p.fund.neg t).comp (p.damp t)) (Ici t) t := by
  have hd : HasDerivWithinAt (fun a i => (p.scale a i)⁻¹)
      (fun i => (p.scale t i)⁻¹ * p.damping t i) (Ici t) t := by
    refine hasDerivWithinAt_pi.mpr fun i => ?_
    have nz := (h.scale_pos t i).ne'
    rw [show (p.scale t i)⁻¹ * p.damping t i =
        -(- p.damping t i * p.scale t i) / p.scale t i ^ 2 by field_simp]
    exact (hasDerivWithinAt_pi.mp (h.scale_deriv ht) i).inv nz
  have eq : (p.fund.neg t).comp (p.damp t) =
      matDiag (fun i => (p.scale t i)⁻¹ * p.damping t i) := by
    ext x i; simp [GraphOp.fund, Frame.damp, mul_assoc]
  rw [eq]
  exact diagMap.hasFDerivAt.comp_hasDerivWithinAt _ hd

lemma fund_deriv (ht : t ∈ Ico p.t₀ p.t₁) (b : ℝ) :
    HasDerivWithinAt (p.fund.map b) ((p.fund.map b t).comp (p.damp t)) (Ici t) t := by
  have hd := (hasDerivWithinAt_const _ _ (p.fund.pos b)).clm_comp (neg_deriv h ht)
  rw [ContinuousLinearMap.zero_comp, zero_add] at hd
  exact hd

lemma fund_same (t : ℝ) : p.fund.map t t = 1 := by
  ext x i
  change p.scale t i * ((p.scale t i)⁻¹ * x i) = x i
  rw [mul_inv_cancel_left₀ (h.scale_pos t i).ne']

lemma fund_contract (he : s ≤ t) : ‖p.fund.map t s‖ ≤ 1 := by
  change ‖matDiag (p.scale t) * matDiag ((p.scale s)⁻¹)‖ ≤ 1
  rw [← matDiag_mul]
  refine norm_matDiag_le fun i => ?_
  rw [Pi.mul_apply, Pi.inv_apply, Real.norm_eq_abs]
  pay [h.scale_pos t i, h.scale_anti he i]

end Prep
end

/-! ## Leading diffusion -/

def diffusivity (p : GraphOp) (t z : ℝ) : ℝ :=
  ∑ i, (p.Q t z i) ^ 2

theorem diffusivity_zero (hv : p.vis = false) (t z : ℝ) : p.diffusivity t z = 0 := by
  simp [diffusivity, Q, Window.leadingQ, hv]

lemma lead_act (p : GraphOp) (t : ℝ) (f : R3 → GS) (x : R3) :
    (p.lead t x).act (p.sig t) f x =
    (p.diffusivity t (x 2) * p.vl t ^ 2) • Solver.vert₂ f x := by
  simp only [Principal.act, lead, Window.leading, Principal.zeroth, Principal.drift,
    Principal.dir, Principal.cross, map_zero, zero_apply,
    zero_add, add_zero, diffusivity, Finset.sum_mul, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_smul, vertScale_ez, smul_apply, smul_smul,
    sig, vl, Frame.σ, Frame.vert, Q, Window.leadingQ, Solver.vert₂]
  split
  · congr 1; ring
  · simp

lemma cont_time {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : ℝ → X → Y}
    {I : Set ℝ} {k : ℕ∞ω} (h : SpatialContDiffOn k f (I ×ˢ univ)) (x : X) :
    ContinuousOn (fun t => f t x) I :=
  h.continuousOn.comp (f := fun t => (t, x))
    (continuousOn_id.prodMk continuousOn_const) fun _ ht => ⟨ht, trivial⟩

def leadZ (p : GraphOp) (t z : ℝ) : Principal :=
  (0, 0, fun i => (p.Q t z i • ez, 0))

namespace Prep

variable (h : p.Prep G K M E)
include h

lemma pole_dom (z : ℝ) : p.pole z ∈ p.dom :=
  h.sub (box_mono (by norm_num) (p.pole_mem h.B_pos z))

lemma Q_cx (i : Fin 3) : SpatialContDiffOn ∞ (fun t z => p.Q t z i) (p.I ×ˢ univ) := by
  unfold Q Window.leadingQ
  by_cases hv : p.vis = true
  · simp only [ite_eq_left hv]
    have hp : SpatialContDiffOn ∞ (fun _ => p.pole) (p.I ×ˢ univ) :=
      cxOn_space fun _ _ _ => p.pole_contDiff.contDiffAt
    exact ((h.cx_inverse_L.comp hp fun _ hm => ⟨hm.1, h.pole_dom _⟩).clm_apply
      (cxOn_const (unitVec i))).postcomp _ (EuclideanSpace.proj 2).contDiff
  · simp only [ite_eq_right hv]; exact cxOn_const _

lemma diffusivity_cx : SpatialContDiffOn ∞ p.diffusivity (p.I ×ˢ univ) := by
  unfold diffusivity
  simp only [Fin.sum_univ_three, sq]
  exact (((h.Q_cx _).mul (h.Q_cx _)).add ((h.Q_cx _).mul (h.Q_cx _))).add
    ((h.Q_cx _).mul (h.Q_cx _))

lemma lead_cont (x : R3) : ContinuousOn (fun t => p.lead t x) p.I := by
  have hq (i) : ContinuousOn (fun t => p.Q t (x 2) i) p.I :=
    cont_time (h.Q_cx i) (x 2)
  exact continuousOn_const.prodMk (continuousOn_const.prodMk (continuousOn_pi.mpr fun i =>
    ((hq i).smul continuousOn_const).prodMk continuousOn_const))

-- Earlier vertical unit is small relative to the current physical
-- axes-lift. Even without monotonicity in the fast regime: compare both
-- to the frame unit (fixed there).
lemma vl_axes (hs : s ∈ p.I) (ht : t ∈ p.I) (le : s ≤ t) :
    M ^ 100 * p.vl s ≤ (p.R t ^ 2)⁻¹ := by
  have sc := h.scales _ hs
  have tc := h.scales _ ht
  by_cases hf : p.fast = false
  · pay [h.R_anti hf hs ht le, tc.R_one, h.vl_cube hs]
  have hv : p.vis = true := Bool.eq_true_of_not_eq_false
    fun he => hf ((h.euler _ hs he).1)
  have hk : p.k t = p.k s := by simp [Frame.k, Bool.eq_true_of_not_eq_false hf]
  have hu : (p.R s ^ 2 * p.k s)⁻¹ ≤ p.unit s := le_max_right _ _
  simp only [vl, Frame.vert, ite_eq_left hv, Frame.d]
  pay [tc.k_small, tc.R_pos, hk, sc.k_pos, sc.R_pos, sc.V_pos,
    hu, sc.c_one, sc.viscosity, sc.M_pos]

lemma pole_axes_jet (hs : s ∈ p.I) (ht : t ∈ p.I)
    (gap : M ^ 100 * p.vl s ≤ (p.R t ^ 2)⁻¹) (k : ℕ) (z : ℝ) :
    JetBoundAt k 2 (M ^ 2 * p.vl s)
      (fun y => (p.ax t).inverse (p.pole y - p.pole z)) z (4 * G)⁻¹ := by
  let d := 16384 * (M ^ 2 * p.vl s)
  have hd : 0 < d := by dsimp [d]; pay [h.cheap, h.vl_pos hs]
  have hdB : d ≤ p.B := by dsimp [d]; pay [h.cheap, h.vl_B hs, h.vl_pos hs]
  have hj := p.offset_jet_center hd hdB z k
  rw [show d / 16384 = M ^ 2 * p.vl s by dsimp [d]; ring] at hj
  simp only [Window.pole, add_sub_add_left_eq_sub, ← sub_smul]
  exact ((hj.smul (JetBoundAt.const ez)).map _).weaken
    (by pay [h.cheapG, h.vl_pos hs, gap, h.R_pos ht,
      h.norm_inverse_ax ht, norm_ez])

lemma Q_jet (hs : s ∈ p.I) (ht : t ∈ p.I)
    (gap : M ^ 100 * p.vl s ≤ (p.R t ^ 2)⁻¹)
    (k : ℕ) (z : ℝ) (i : Fin 3) :
    JetBoundAt k 2 (M ^ 2 * p.vl s) (fun y => p.Q t y i) z (K ^ 8) := by
  unfold Q Window.leadingQ
  by_cases hv : p.vis = true
  · simp only [ite_eq_left hv]
    let f (y : ℝ) := (p.ax t).inverse (p.pole y - p.pole z)
    have hj := h.jet_inverse_L ht (h.pole_dom z) k
    rw [show (0 : R3) = f z by simp [f]] at hj
    have j := hj.comp (f := f) (h.pole_axes_jet hs ht gap k z)
    simp only [f, (h.inv_ax ht).self_apply_inverse, add_sub_cancel] at j
    have hπ : ‖(EuclideanSpace.proj 2 : R3 →L[ℝ] ℝ)‖ ≤ 1 :=
      norm_euc_proj_le _
    refine ((j.clm_apply (JetBoundAt.const (unitVec i))).map (EuclideanSpace.proj 2)).weaken ?_
    pay [h.cheapG, hπ, norm_unitVec (𝕜 := ℝ) i]
  · simp only [ite_eq_right hv]
    exact JetBoundAt.zero.weaken (by positivity)

lemma diffusivity_jet (hs : s ∈ p.I) (ht : t ∈ p.I)
    (gap : M ^ 100 * p.vl s ≤ (p.R t ^ 2)⁻¹) (k : ℕ) (z : ℝ) :
    JetBoundAt k 2 (M ^ 2 * p.vl s) (p.diffusivity t) z (K ^ 20) := by
  refine (JetBoundAt.sum fun i _ => (h.Q_jet hs ht gap k z i).pow 2).weaken ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  pay [h.K10]

lemma diffusivity_slow (hs : s ∈ p.I) (ht : t ∈ p.I) (le : s ≤ t) (z : ℝ) (k : ℕ) :
    jetSeminorm k 2 (p.vl s) (p.diffusivity t) z ≤ M⁻¹ := by
  have he : p.vl s = (M ^ 2)⁻¹ * (M ^ 2 * p.vl s) := by pay [h.M_pos, h.vl_pos hs]
  rw [he]
  refine (jetSeminorm_shrink (by positivity) (by pay [h.cheap])).trans ?_
  pay [h.cheap, (h.diffusivity_jet hs ht (h.vl_axes hs ht le) k z).hle]

lemma elliptic (hv : p.vis = true) (ht : t ∈ p.I) (z : ℝ) :
    p.diffusivity t z ∈ Icc (K ^ 20)⁻¹ (K ^ 20) := by
  let L := p.L t (p.pole z)
  let v := L ez
  have h₀ : ∑ i, v i * p.Q t z i = 1 := by
    have h1 : L.inverse v = ez := (h.inv_L ht (h.pole_dom z)).inverse_apply_self ez
    rw [← sum_unitVec v, map_sum] at h1
    have h2 := congrArg (fun x : R3 => x 2) h1
    simpa [WithLp.ofLp_sum, Finset.sum_apply, Q, Window.leadingQ, hv] using h2
  have hlo : 1 ≤ ‖v‖ ^ 2 * p.diffusivity t z := by
    have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => v i) (p.Q t z)
    rw [h₀, one_pow] at hh
    simpa [EuclideanSpace.norm_sq_eq, diffusivity] using hh
  constructor
  · have hn : ‖v‖ ≤ G ^ 2 := (L.le_opNorm _).trans (by
      rw [norm_ez, mul_one]
      exact h.norm_L ht (h.pole_dom z))
    pay [h.cheapG, hlo, hn, show 0 ≤ p.diffusivity t z by unfold diffusivity; positivity]
  · exact (le_abs_self _).trans (h.diffusivity_jet ht ht (h.vl_axes ht ht le_rfl) 0 z).norm_le

lemma lead_jet (ht : t ∈ p.I) (k : ℕ) (z : ℝ) :
    JetBoundAt k 2 (p.vl t) (p.leadZ t) z (K ^ 10) := by
  have hi i : JetBoundAt k 2 (p.vl t)
      (fun y => (p.Q t y i • ez, (0 : Solver.Endo))) z (K ^ 8) := by
    have hj := h.Q_jet ht ht (h.vl_axes ht ht le_rfl) k z i
    refine (((hj.smul (JetBoundAt.const _)).prodMk JetBoundAt.zero).shrink ?_).weaken ?_
    · pay [h.cheap, h.vl_pos ht]
    · simp
  refine (JetBoundAt.zero.prodMk (JetBoundAt.zero.prodMk (JetBoundAt.pi hi))).weaken ?_
  simp
  pay [h.K10]

lemma Q_bound (ht : t ∈ p.I) (z : ℝ) (i : Fin 3) : |p.Q t z i| ≤ M :=
  (h.Q_jet ht ht (h.vl_axes ht ht le_rfl) 0 z i).norm_le.trans (by pay [h.cheap])

end Prep

/-! ## Reader error -/

open Principal Graph

section

def fee (q : ℕ) : ℝ := max (2 ^ (q + 3)) (q.factorial ^ 4)

variable {w : Weight} {q : ℕ} {a : ℝ}

lemma loss_le {q' : ℕ} (le : q ≤ q') : (p.test w q t a).loss ≤ fee q' := by
  refine le_trans ?_ (le_max_left _ _)
  rw [test, Gauge.pair_loss, Gauge.pair_loss, vert_loss,
    ← pow_succ', ← pow_succ']
  exact pow_le_pow_right₀ (by norm_num) (by omega)

lemma vert_of_jet {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {d A : ℝ} (hd : 0 < d) {f : ℝ → X} (jet : ∀ z, JetBoundAt q 2 d f z A) :
    (Vert w d q).Bounds (fun x => f (x 2)) (A * q.factorial ^ 2) := by
  refine (vert_iter ?_).mpr ?_
  · intro x; simp only [put_2]
    exact contDiff_iff_contDiffAt.mpr fun z => (jet z).smooth
  · intro i hi z; simp only [put_2]
    refine (Gauge.const _ _).mono ?_
    exact (row_term hd (jet z).one_of_two hi).trans_eq (by ring)

/-- Reader error relative to the leading diffusion. -/
def defect (p : GraphOp) (t : ℝ) (b : Bool) (f : R3 → GS) (x : R3) : Row :=
  (p.C t b f x).reader - (p.lead t x).reader

namespace Prep
variable (h : p.Prep G K M E)
include h

lemma fee_zero : fee 0 ≤ M := by
  unfold fee
  norm_num [Nat.factorial]
  pay [h.cheap]

lemma lead_bounds (ht : t ∈ p.I) (fee_le : fee q ≤ M) :
    (p.test w q t a).Bounds (fun i => p.lead t i.2.2) M := by
  have hj := vert_of_jet (w := w) (h.vl_pos ht) (h.lead_jet ht q)
  refine ((hj.pair p.s).pair a).mono ?_
  have hf : (q.factorial : ℝ) ^ 4 ≤ M := (le_max_right ..).trans fee_le
  pay [h.cheap, hf, show 0 ≤ (q.factorial : ℝ) by positivity]

lemma reader_error {D : Type} {g : Gauge D} {c l : D → Principal}
    (loss : g.loss ≤ M) (hl : g.Bounds l M)
    (hd : g.Bounds (fun x => c x - l x) (M ^ 10)⁻¹) :
    g.Bounds (fun x => (c x).reader - (l x).reader) (M ^ 6)⁻¹ := by
  have hc : g.Bounds c ((M ^ 10)⁻¹ + M) :=
    (hd.add hl).congr fun _ => sub_add_cancel ..
  exact (reader_sub_bounds hc hl hd).mono
    (by pay [h.cheap, h.reader, readerCost_nonneg, loss, g.loss_pos])

lemma defect_test (ht : t ∈ p.I) (fee_le : fee q ≤ M)
    (small : p.Small w q M) {f : Twice → GS}
    (hc : ∀ i j, Continuous (fun x => f (i, j, x)))
    (hb : (p.test w q t a).Bounds f (M ^ 2)) :
    (p.test w q t a).Bounds (fun z => p.defect t z.2.1 (fun y => f (z.1, z.2.1, y)) z.2.2)
      (M ^ 6)⁻¹ := by
  unfold defect
  exact h.reader_error
    ((loss_le le_rfl).trans fee_le) (h.lead_bounds ht fee_le) (small t ht a f hc hb)

end Prep
end

/-! ## Local Lipschitz -/

variable {S : ℝ} {x : R3}

def Close (p : GraphOp) (M t : ℝ) (x : R3) (c : Principal) : Prop :=
  ‖c - p.lead t x‖ ≤ (M ^ 10)⁻¹

abbrev Slice := Bool → R3 → GS

def coeff (p : GraphOp) (t : ℝ) (x : R3) (u : Slice) (b : Bool) :=
  p.C t b (u b) x

def row (p : GraphOp) (t : ℝ) (x : R3) (u : Slice) (b : Bool) :=
  (p.coeff t x u b).reader

def gapRow (p : GraphOp) (t : ℝ) (x : R3) (u v : Slice) (b : Bool) :=
  p.row t x u b - p.row t x v b

/-- Pointwise costs for comparison: coefficient bounds, reader bounds, reader change. -/
structure Fees (p : GraphOp) (M S t : ℝ) (x : R3) (u v : Slice) : Prop where
  close (b : Bool) : p.Close M t x (p.coeff t x u b)
  defects : Both p.s (fun b => p.defect t b (u b) x) (M ^ 6)⁻¹ (M ^ 6)⁻¹
  gap : Both p.s (p.gapRow t x u v) (S / M ^ 6) (S / M ^ 6)

lemma Fees.delta {u v : Slice} (h : p.Fees M S t x u v) :
    ‖p.s • (p.row t x u true - p.row t x u false)‖ ≤ (M ^ 6)⁻¹ := by
  have hd := h.defects.2
  simp only [defect, sub_sub_sub_cancel_right] at hd
  exact hd

structure Regular (p : GraphOp) (M : ℝ) (N : Set R3) (u : Slice) : Prop where
  cont (b : Bool) : ContinuousOn (u b) N
  bounds : ∀ y ∈ N, Both p.s (fun b => u b y) (M ^ 2) (M ^ 2)

lemma Prep.regular (h : p.Prep G K M E) {d : ℝ} {S N : Set R3} {u : Slice}
    (hj : DJets 4 d p.s u S M) (hd : 0 < d) (hN : N ⊆ S) :
    p.Regular M N u where
  cont b _ hx := (hj.smooth hd b (hN hx)).continuousAt.continuousWithinAt
  bounds _ hx :=
    have le : M ≤ M ^ 2 := by pay [h.cheap]
    (hj.state (hN hx)).mono le le

variable {u v : Slice}

namespace Prep
variable (h : p.Prep G K M E)
include h

lemma local_test (ht : t ∈ p.I)
    (hS : 0 < S)
    {u : Bool → Slice} (hu : ∀ i, p.Regular M (p.near E x) (u i))
    (gap : ∀ y ∈ p.near E x, Both p.s (fun b => u true b y - u false b y) S S) :
    ∃ f : Twice → GS,
      (∀ i b, Continuous (fun y => f (i, b, y))) ∧
      (p.test Weight.trivial 0 t S⁻¹).Bounds f (M ^ 2) ∧
      ∀ i b, p.C t b (fun y => f (i, b, y)) x = p.coeff t x (u i) b := by
  obtain ⟨P, hP, hm, he⟩ := retract_box x p.B (r := (E ^ 10)⁻¹) (by pay [h.E_min])
  refine ⟨fun z => u z.1 z.2.1 (P z.2.2), fun i b => ((hu i).cont b).comp_continuous hP hm,
    Gauge.pair_iff.mpr ⟨fun i => ?_, ?_⟩, ?_⟩
  · exact trivial_pair fun y => (hu i).bounds (P y) (hm y)
  · exact ((trivial_pair (f := fun z => u true z.1 (P z.2) - u false z.1 (P z.2))
      (fun y => gap (P y) (hm y))).csmul S⁻¹).mono (by pay [hS, h.cheap])
  · exact fun i b => h.locality t ht b x _ (u i b) fun y hy => congrArg (u i b) (he y hy)

/-- Lipschitz in local-sup cost (including magnified difference).
Use continuous retraction, then the extra pairing hypothesis in the trivial gauge. -/
lemma fees (ht : t ∈ p.I)
    (hu : p.Regular M (p.near E x) u) (hv : p.Regular M (p.near E x) v)
    (hS : 0 < S)
    (gap : ∀ y ∈ p.near E x, Both p.s (fun b => u b y - v b y) S S) :
    p.Fees M S t x u v := by
  obtain ⟨f, hc, hf, eq⟩ := h.local_test ht hS (u := fun i => cond i u v)
    (Bool.rec hv hu) gap
  have harm := h.small_trivial _ ht _ f hc hf
  have fees := h.defect_test ht h.fee_zero h.small_trivial hc hf
  constructor
  · intro b
    change ‖p.coeff t x (cond true u v) b - p.lead t x‖ ≤ (M ^ 10)⁻¹
    rw [← eq]
    exact harm.norm_le (true, b, x)
  · exact ((fees.face true).both x).congr fun b => by
      rw [defect, eq]
      rfl
  · rw [div_eq_mul_inv, ← abs_of_pos hS]
    exact ((fees.delta.csmul S).both x).congr fun b => by
      rw [smul_inv_smul₀ hS.ne', defect, defect, sub_sub_sub_cancel_right, eq, eq]
      rfl

lemma defects (ht : t ∈ p.I)
    (reg : p.Regular M (p.near E x) u) :
    Both p.s (fun i => p.defect t i (u i) x) ((M ^ 6)⁻¹) ((M ^ 6)⁻¹) :=
  (h.fees ht reg reg zero_lt_one (fun _ _ => by simp [Both])).defects

end Prep

lemma defect_sample (p : GraphOp) (t : ℝ) (b) (f) (x) :
    p.defect t b f x (sample 1 (p.sig t) f x) =
      (p.C t b f x).act (p.sig t) f x - (p.lead t x).act (p.sig t) f x := by
  rw [defect, sub_apply, ← act_eq, ← act_eq]

lemma split_rhs (p : GraphOp) (t : ℝ) (i) (u) (x) :
    p.rhs t i u x =
      (p.diffusivity t (x 2) * p.vl t ^ 2) • Solver.vert₂ u x - p.damp t (u x) +
        p.defect t i u x (sample 1 (p.sig t) u x) := by
  rw [rhs, ← p.lead_act, defect_sample, add_comm, sub_add_sub_cancel]

end VorticityPreparation.VortexLayer.GraphOp

end

end OAI.MathematicalPhysics.NavierStokes
