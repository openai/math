module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIClip
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Jac.Tangent
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIFreight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyDNorm
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierWeight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyWindows

/-!
# Linearizing the action estimate

Apply the estimated-gradient formula to regular perturbations
obtained from a Jacobi field by a correction to the dual variable.
After rescaling, pass to a one-sided limit.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Jac

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped PolyFamily

open Micro RM Action

/-! ## Thin paths

We need continuity for fields obtained by multilinear operations on
paths generated from a few fixed fields, even after operators that are
a priori not known to be bounded. The following handles this situation.
-/

inductive Thin {X : Type} [AddCommGroup X] [Module ℂ X] : (ℝ → X) → Prop
  | basic (x : X) (c : ℝ → ℂ) (hc : Continuous c) : Thin (fun t => c t • x)
  | add {x y} (hx : Thin x) (hy : Thin y) : Thin (fun t => x t + y t)

namespace Thin

variable {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
  [Module ℂ X] [Module ℂ Y] [Module ℂ Z] {x : ℝ → X} {y : ℝ → Y}

theorem const (x : X) : Thin (fun _ => x) := by
  simpa only [one_smul] using basic x (fun _ => 1) continuous_const

theorem map (hx : Thin x) (f : X →ₗ[ℂ] Y) : Thin (fun t => f (x t)) := by
  induction hx with
  | basic x c hc => simp only [map_smul]; exact basic _ _ hc
  | add _ _ hx hy => simp only [map_add]; exact hx.add hy

theorem map₂ (hx : Thin x) (hy : Thin y) (f : X →ₗ[ℂ] Y →ₗ[ℂ] Z) :
    Thin (fun t => f (x t) (y t)) := by
  induction hx with
  | basic x c hc =>
    induction hy with
    | basic y d hd =>
      simp only [map_smul, LinearMap.smul_apply, smul_smul]
      exact basic _ _ (hd.mul hc)
    | add _ _ hy hy' => simp only [map_add]; exact hy.add hy'
  | add _ _ hx hx' => simp only [map_add, LinearMap.add_apply]; exact hx.add hx'

theorem smul (hx : Thin x) (c : ℂ) : Thin (fun t => c • x t) :=
  hx.map (c • LinearMap.id)

theorem continuous {x : ℝ → ℂ} (hx : Thin x) : Continuous x := by
  induction hx with
  | basic _ _ hc => exact hc.smul continuous_const
  | add _ _ hx hy => exact hx.add hy

theorem sum {I : Type} (s : Finset I) (x : I → ℝ → X)
    (hx : ∀ i, Thin (x i)) : Thin (fun t => ∑ i ∈ s, x i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const _
  | insert _ _ hi g => simp only [Finset.sum_insert hi]; exact (hx _).add g

/-! Scalar functions on a space. -/

variable {E I : Type}

theorem accum [Fintype I] {x : I → ℝ → E → ℂ} (hx : ∀ i, Thin (x i)) :
    Thin (fun t p => ∑ i, x i t p) := by
  convert sum Finset.univ x hx using 1
  funext t p; rw [Finset.sum_apply]

theorem mul {x y : ℝ → E → ℂ} (hx : Thin x) (hy : Thin y) :
    Thin (fun t p => x t p * y t p) :=
  hx.map₂ hy (LinearMap.mul ℂ _)

theorem coord {x : ℝ → E → I → ℂ} (hx : Thin x) (i : I) :
    Thin (fun t p => x t p i) :=
  hx.map (LinearMap.pi fun p => LinearMap.proj i ∘ₗ LinearMap.proj p)

theorem matrix [Fintype I] {x : ℝ → E → Matrix I I ℂ}
    (hx : ∀ i j, Thin (fun t p => x t p i j)) : Thin x := by
  classical
  let L (i j : I) : (E → ℂ) →ₗ[ℂ] (E → Matrix I I ℂ) :=
    LinearMap.pi fun p => Matrix.singleLinearMap ℂ i j ∘ₗ LinearMap.proj p
  have e : x = (fun t => ∑ i, ∑ j, L i j (fun p => x t p i j)) := by
    funext t p
    simp [L, Finset.sum_apply]
    exact Matrix.matrix_eq_sum_single _
  rw [e]
  exact sum _ _ fun i => sum _ _ fun j => (hx i j).map (L i j)

variable [RawKit] {x y z w : ℝ → ESU → Ix.Phase → ℂ}

theorem quartAt (hx : Thin x) (hy : Thin y) (hz : Thin z) (hw : Thin w) :
    Thin (fun t p => Action.quartAt p (x t p) (y t p) (z t p) (w t p)) := by
  unfold Action.quartAt
  exact accum fun _ => accum fun _ => accum fun _ => accum fun _ =>
    ((((const _).mul (hx.coord _)).mul (hy.coord _)).mul (hz.coord _)).mul (hw.coord _)

variable [StagePt]

theorem triAt (hx : Thin x) (hy : Thin y) (hz : Thin z) :
    Thin (fun t p => Action.triAt p (x t p) (y t p) (z t p)) := by
  unfold Action.triAt
  exact accum fun _ => accum fun _ => accum fun _ =>
    (((const _).mul (hx.coord _)).mul (hy.coord _)).mul (hz.coord _)

theorem powMatrix (hz : Thin z) : Thin (fun t p => Action.powMatrix p (z t p)) := by
  apply matrix; intro i j
  simp only [Action.powMatrix, Matrix.of_apply, triShuffle, quartShuffle, div_eq_mul_inv]
  have a := const (fun _ : ESU => unit i)
  have b := const (fun _ : ESU => unit j)
  have u := ((a.triAt b hz).add (b.triAt hz a)).add (hz.triAt a b)
  have v := ((((a.quartAt b hz hz).add (a.quartAt hz b hz)).add (b.quartAt hz a hz)).add
    (a.quartAt hz b hz)).add (b.quartAt hz a hz)
  exact u.add ((v.add (hz.quartAt hz a b)).mul (const _))

variable [Period]

theorem selfEnergy (hz : Thin z) : Thin (fun t => Action.selfEnergy (z t)) :=
  (const _).map₂ ((hz.powMatrix.map matrixOp).map₂ (const _) MatOp.mulLin) MatOp.mulLin

theorem induced [KitPt] (hz : Thin z) {v : ℝ → StateField} (hv : Thin v) :
    Thin (fun t => Action.induced (z t) (v t)) :=
  ((hv.map opK.run).add ((hz.selfEnergy.map₂ hv MatOp.runLin).smul _)).add
    (((hz.smul _).selfEnergy.map₂ hv MatOp.runLin).smul _)

end Thin

section

variable [RawKit] [Period] [StagePt] [KitPt]

theorem induced_zero (v : StateField) : induced 0 v = opK v := by
  have e : (fun p => powMatrix p (0 : Ix.Phase → ℂ)) = 0 := by
    funext p; ext
    show powMatrix p (fun _ => (0 : ℂ)) _ _ = 0
    simp [powMatrix, triShuffle, quartShuffle, triAt, quartAt]
  have h : selfEnergy 0 = 0 := by
    unfold selfEnergy
    simp [e]
  simp [induced, h]

theorem induced_smul (z : ESU → Ix.Phase → ℂ) (v : StateField) (a : ℝ) :
    induced z (a • v) = a • induced z v := by
  simp only [induced, LinearMap.map_smul_of_tower, smul_add]
  rw [smul_comm _ a, smul_comm _ a]

end

/-! ## The estimate -/

open CEFE MeasureTheory Filter
open scoped Topology FastInstances FastInstances.Normed

def defects [Period] [Primitive] [StagePt] (i : Pane) (v : ESU → Phase) : ℝ :=
  dNorm 2 (slabVol (unroll i)) (entryHa v) +
  dNorm 1 (slabVol (unroll i)) (entryR v) +
  lpNorm (residual (pump + v) - residual pump) 2 (iSlabVol (unroll i))

section

variable [RawKit] [Primitive] [EulerAPI] [ClipAPI] [StarFacts.Shutters] [StarFacts.Partitions]

theorem defects_pay :
    ∃ C : ℝ, ∀ [Period] [StagePt] [KitPt],
      Assembled → ∀ (i : Pane) {v}, Entry v →
      (∀ p ∈ ESU.half, (pump p + v p).Good p) →
      Ball 1 (tile i (entryForce v)) (C * defects i v) := by
  obtain ⟨C,h⟩ := EulerAPI.tile_bound
  use C
  intro _ _ _ asse i v hv g
  have e : clipError 0 = 0 := by
    simpa only [zero_smul] using ClipAPI.smul 0 (r := 0) MemLp.zero
  have k := h asse i hv (fun p hp => g p hp.2) (r := 0) (fun _ => rfl) MemLp.zero
  rw [e, sub_zero, sub_zero] at k
  have f := (EulerAPI.onPaper asse hv).force_fits
  exact ((tile_shutter i).mbd.ap f.self).fits.self.mono k

theorem path_estimate :
    ∃ C : ℝ, ∀ [Period] [StagePt] [KitPt],
      Assembled → ∀ (i : Pane)
      (v : ℝ → ESU → Phase) (w : ℝ → StateField) (A : ℝ),
      (∀ t, Entry (v t)) →
      (∀ t p, p ∈ ESU.half → (pump p + v t p).Good p) →
      (∀ t, entryData (v t) = t • w t) →
      Thin w → Thin (fun t => entryZ (v t)) → entryZ (v 0) = 0 →
      Tendsto (fun t => t⁻¹ * defects i (v t)) (𝓝[>] 0) (𝓝 A) →
      Ball 1 (tile i (opK (w 0))) (C * A) := by
  obtain ⟨C,h⟩ := defects_pay
  use C
  intro _ _ _ asse i v w A hv g hw thin tz ez lim
  let y := fun t => tile i (induced (entryZ (v t)) (w t))
  have ty : Thin y := (tz.induced thin).map _
  have cont : Continuous y :=
    continuous_pi (fun j => (ty.map (LinearMap.proj j)).continuous)
  have e : tile i (opK (w 0)) = y 0 := by rw [← induced_zero, ← ez]
  rw [e]
  apply Ball.of_tendsto₂ (cont.continuousWithinAt) (lim.const_mul C)
  filter_upwards [self_mem_nhdsWithin] with t ht
  have b := (h asse i (hv t) (g t)).rsmul t⁻¹
  rw [entryForce, hw, induced_smul, LinearMap.map_smul_of_tower,
      inv_smul_smul₀ (ne_of_gt ht), abs_of_pos (inv_pos.mpr ht),
      mul_left_comm _ C] at b
  exact b

end

/-! ## Residual term in the limit -/

open Set

theorem lp_path {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology E]
    {μ : Measure X} [IsFiniteMeasure μ] {S : Set X} (hs : IsCompact S) (hm : ∀ᵐ x ∂μ, x ∈ S)
    {f f' : ℝ → X → E} (hc : ∀ t, Continuous (f t)) (hc' : Continuous (Function.uncurry f'))
    (hf : ∀ t x, HasDerivAt (fun s => f s x) (f' t x) t) :
    Tendsto (fun t => t⁻¹ * lpNorm (f t - f 0) 2 μ) (𝓝[>] 0) (𝓝 (lpNorm (f' 0) 2 μ)) := by
  let g (t : ℝ) := t⁻¹ • (f t - f 0)
  have cg (t) : Continuous (g t) := ((hc t).sub (hc 0)).const_smul _
  have eq (v : X → E) (hv : Continuous v) :
      lpNorm v 2 μ = √(∫ x, ‖v x‖ ^ 2 ∂μ) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hv.aestronglyMeasurable,
        Real.sqrt_eq_rpow]
    norm_num
  have lim (x) : Tendsto (fun t => g t x) (𝓝[>] 0) (𝓝 (f' 0 x)) := by
    simpa only [zero_add, g, Pi.smul_apply, Pi.sub_apply] using (hf 0 x).tendsto_slope_zero_right
  rw [eq (f' 0) (hc'.comp ((continuous_const (y := (0 : ℝ))).prodMk continuous_id))]
  have h : Tendsto (fun t => ∫ x, ‖g t x‖ ^ 2 ∂μ) (𝓝[>] 0) (𝓝 (∫ x, ‖f' 0 x‖ ^ 2 ∂μ)) := by
    obtain ⟨C,hC⟩ := ((isCompact_Icc (a := 0) (b := 1)).prod hs).exists_bound_of_continuousOn
      hc'.continuousOn
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => C ^ 2)
      (.of_forall fun t => ((cg t).norm.pow _).aestronglyMeasurable) _ (integrable_const _)
      (.of_forall fun x => (lim x).norm.pow _)
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
    filter_upwards [hm] with x hx
    rw [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _)]
    apply pow_le_pow_left₀ (norm_nonneg _)
    dsimp only [g, Pi.smul_apply, Pi.sub_apply]
    rw [norm_smul, norm_inv, Real.norm_of_nonneg ht.1.le, inv_mul_le_iff₀ ht.1, mul_comm]
    have k := (convex_Icc 0 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ => (hf s x).hasDerivWithinAt) (fun s hs => hC (s, x) ⟨hs,hx⟩)
      (left_mem_Icc.mpr zero_le_one) (Ioc_subset_Icc_self ht)
    simpa only [sub_zero, Real.norm_of_nonneg ht.1.le] using k
  apply h.sqrt.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [← eq _ (cg t)]
  simp [g, lpNorm_const_smul, abs_of_pos (mem_Ioi.mp ht)]

/-! ## High variable and doubling -/

open Reflection
open scoped ContDiff

abbrev aw (u : ESU → Phase) (p : ESU) := (u p).a
abbrev cw (u : ESU → Phase) (p : ESU) := (u p).c
abbrev fw (u : ESU → Phase) (p : ESU) := (u p).F

abbrev Rly := Frm LorAlg
abbrev RlyJet := Rly × Frm Rly

def bird (z : RlyJet) : Two LorAlg :=
  curl z.1 z.2 + w11 TAlg.op ESU.A₀ z.1

theorem bird_lin : IsLinearMap ℝ bird := by
  unfold bird curl connectionD
  poly_fam

def birdL : RlyJet →L[ℝ] Two LorAlg := bird_lin.mk'.toContinuousLinearMap

variable {u v : ESU → Phase} {p : ESU}

theorem high_jet (u p) : high u p = birdL (jet (cw u) p) + fw u p := rfl

attribute [local irreducible] birdL high

theorem high_sub (hu : CmAt ESU 1 u p) (hv : CmAt ESU 1 v p) :
    high (u-v) p = high u p - high v p := by
  rw [high_jet, show cw (u-v) = cw u - cw v from rfl, jet_sub
    (show CmAt ESU 1 (cw u) p from hu.snd.snd.fst)
    (show CmAt ESU 1 (cw v) p from hv.snd.snd.fst), map_sub,
    high_jet, high_jet, add_sub_add_comm]
  rfl

theorem high_smul (u : ESU → Phase) (t : ℝ) : high (t • u) = t • high u := by
  funext p
  have e : jet (cw (t • u)) p = t • jet (cw u) p :=
    Prod.ext rfl (funext fun i => congrFun (frD_smul_field (f := cw u) _ i t) p)
  rw [Pi.smul_apply, high_jet, high_jet, e, map_smul, smul_add]
  rfl

theorem high_cm (hu : Cm ESU ∞ u) : Cm ESU ∞ (high u) := by
  rw [funext (high_jet u)]
  exact fun p => ((jet_cmAt (a := cw u) (hu p).snd.snd.fst).postcomp birdL.contDiff.contDiffAt).add (hu p).snd.snd.snd

theorem doubl_lin {E : Type} [AddCommGroup E] [Module ℝ E]
    {T : S3 → E → E} (h : ∀ q, IsLinearMap ℝ (T q)) :
    IsLinearMap ℝ (doubled T) where
  map_add x y := by
    funext p; rw [Pi.add_apply]; unfold doubled
    split
    · rfl
    · exact (h _).map_add _ _
  map_smul t x := by
    funext p; rw [Pi.smul_apply]; unfold doubled
    split
    · rfl
    · exact (h _).map_smul _ _

theorem aw_double (u) : aw (doublePhase u) = doubled (viaConn .wall) (aw u) := by
  funext p; unfold aw doublePhase doubled; split <;> rfl

theorem cw_double (u) : cw (doublePhase u) = doubled (turnOne turnLor) (cw u) := by
  funext p; unfold cw doublePhase doubled; split <;> rfl

/-! ## The kick -/

def boot (u : ESU → Phase) (p : ESU) := kick p (u p)
def perturb (u : ESU → Phase) (t : ℝ) := t • (u + t • boot u)

lemma aw_perturb (u t) : aw (perturb u t) = t • aw u :=
  funext fun p => congrArg (t • ·) (kick_a p (u p) t)

lemma cw_perturb (u t) : cw (perturb u t) = t • cw u :=
  funext fun p => congrArg (t • ·) (kick_c p (u p) t)

lemma fw_perturb (u t) : fw (perturb u t) = t • fw u :=
  funext fun p => congrArg (t • ·) (kick_f p (u p) t)

lemma high_perturb (u t) : high (perturb u t) = t • high u := by
  rw [← high_smul]; funext p
  rw [high_jet, high_jet, cw_perturb, fw_perturb]
  rfl

lemma residual_perturb (P u t) : residual (P + perturb u t) = residual (P + t • u) := by
  have e : toSplit (P + perturb u t) = toSplit (P + t • u) := funext fun p =>
    kick_split p (u p) (P p) t
  unfold Action.residual
  rw [e]

theorem entryZ_lin [ReflectionAPI] : IsLinearMap ℝ entryZ :=
  let d : IsLinearMap ℝ doublePhase :=
    doubl_lin (ReflectionAPI.viaPhase_unit .wall).lin
  ((LinearMap.pi fun p : ESU => Pack.enc Pack.phase ∘ₗ LinearMap.proj p).comp d.mk').isLinear

section
variable [Primitive]

lemma ha_eq (u) : entryHa u = ha₁ (doubled (viaConn .wall) (aw u)) :=
  congrArg ha₁ (aw_double u)

lemma r_eq (u) : entryR u = doubled (turnOne turnLor) (cw u) -
    hc₂ (doubled (turnTwo turnLor) (high u)) := by
  rw [← cw_double]
  rfl

variable [ReflectionAPI]

lemma ha_perturb (u t) : entryHa (perturb u t) = t • entryHa u := by
  rw [ha_eq, ha_eq, aw_perturb, (doubl_lin (ReflectionAPI.viaConn_unit _).lin).map_smul,
      map_smul]

lemma r_perturb (u t) : entryR (perturb u t) = t • entryR u := by
  have h := ReflectionAPI.turnLor_unit
  rw [r_eq, r_eq, cw_perturb, high_perturb,
      (doubl_lin (ReflectionAPI.turnOne_unit h).lin).map_smul,
      (doubl_lin (ReflectionAPI.turnTwo_unit h).lin).map_smul, map_smul, smul_sub]

end

structure Day [Period] (P u : ESU → Phase) : Prop where
  per : Per u
  smooth : Cm ESU ∞ u
  dawn : ∀ p ∈ ESU.half, Dawn p (P p) (u p)

section
variable [Period] {P : ESU → Phase}

lemma Day.entry (h : Day P u) : Entry u where
  per := h.per
  smooth := h.smooth
  adm p hp := (h.dawn p hp).adm
  wall p hp := (h.dawn p hp.ge).wall hp

lemma Day.good [StabilizerAPI] (h : Day P u) (hP : Background P)
    (t : ℝ) (p : ESU) (hp : p ∈ ESU.half) : (P p + perturb u t p).Good p :=
  (h.dawn p hp).kick_good (hP.good p) (hP.c_zero p) t

lemma Day.boot [StabilizerAPI] [EdgeAPI] (h : Day P u) (hP : Background P) :
    Entry (boot u) where
  per p := congrArg (kick p) (h.per p)
  smooth := kick_cm h.smooth
  adm p hp := by
    have hg := (h.dawn p hp).kick_good (hP.good p) (hP.c_zero p) 1
    have a := StabilizerAPI.sub (StabilizerAPI.good_admissible hg)
      (StabilizerAPI.add (StabilizerAPI.good_admissible (hP.good p)) (h.entry.adm p hp))
    rw [one_smul, one_smul, ← add_assoc, add_sub_cancel_left] at a
    exact a
  wall p _ :=
    let e := EdgeAPI.edge_zero p
    ⟨e.vanishes, e.c, e.f⟩

end

/-! ## Passing to the limit -/

attribute [local irreducible] fault Action.residual boot

lemma lp_fault {I : Set ℝ} (hI : IsCompact I) {P : ESU → Phase}
    (hP : Cm ESU ∞ P) (hu : Cm ESU ∞ u) :
    Tendsto (fun t : ℝ => t⁻¹ *
      lpNorm (residual (P + t • u) - residual P) 2 (iSlabVol I))
      (𝓝[>] 0) (𝓝 (lpNorm (fault P u) 2 (iSlabVol I))) := by
  have hc := SlabLaw.compact_half hI
  let : IsFiniteMeasure (iSlabVol I) :=
    ⟨by rw [iSlabVol, Measure.restrict_apply_univ]; exact hc.measure_lt_top⟩
  simpa only [zero_smul, add_zero] using
    lp_path (μ := iSlabVol I) (f := fun t => residual (P + t • u))
      (f' := fun t => fault (P + t • u) u)
      hc (ae_restrict_mem hc.measurableSet)
      (fun t => (residual_cm (hP.add ((cm_const (y := t)).smul hu))).continuous)
      (fault_line_cts hP hu)
      (fun t p => fault_line (hP p) (hu p) t)

lemma d_scale {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (μ) (f : ESU → E) {t : ℝ} (ht : 0 < t) :
    t⁻¹ * dNorm k μ (t • f) = dNorm k μ f := by
  change _ * dNorm _ _ (fun x => t • f x) = _
  rw [dNorm_const_smul, abs_of_pos ht, inv_mul_cancel_left₀ ht.ne']

lemma Thin.time {E : Type} [AddCommGroup E] [Module ℝ E] [Module ℂ E]
    [IsScalarTower ℝ ℂ E] {x : ℝ → E} (hx : Thin x) :
    Thin (fun t => t • x t) := by
  induction hx with
  | basic a c hc =>
    simp only [← smul_assoc]
    exact basic _ _ (continuous_id.smul hc)
  | add _ _ hx hy =>
    simp only [smul_add]
    exact hx.add hy

variable [Primitive]

def fees [Period] (P u : ESU → Phase) (i : Pane) :=
  dNorm 2 (slabVol (unroll i)) (entryHa u) +
  dNorm 1 (slabVol (unroll i)) (entryR u) +
  lpNorm (fault P u) 2 (iSlabVol (unroll i))

variable [ReflectionAPI]

lemma defect_limit [StagePt] [Period] (hP : Cm ESU ∞ pump) (hu : Cm ESU ∞ u) (i : Pane) :
    Tendsto (fun t => t⁻¹ * defects i (perturb u t)) (𝓝[>] 0) (𝓝 (fees pump u i)) := by
  unfold fees
  have h := lp_fault (show IsCompact (unroll i) from isCompact_Icc) hP hu
  apply (h.const_add _).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [defects, residual_perturb, ha_perturb, r_perturb,
      mul_add _ (_ + _) _, mul_add, d_scale _ _ _ ht, d_scale _ _ _ ht]

variable [RawKit] [EulerAPI] [ClipAPI] [StarFacts.Shutters] [StarFacts.Partitions]
  [FreightAPI] [StabilizerAPI] [EdgeAPI]

/-- Linear action estimate on a tile for a regular Jacobi perturbation,
allowing defects of the equations and gauge. -/
theorem day_bound :
    ∃ C : ℝ, ∀ [Period] [StagePt] [KitPt],
      Assembled → ∀ u, Day pump u → ∀ i : Pane,
      Ball 1 (tile i (opK (entryData u))) (C * fees pump u i) := by
  obtain ⟨C, h⟩ := path_estimate
  use C
  intro _ _ _ asse u d i
  let w := fun t : ℝ => entryData u + t • entryData (boot u)
  have wz : w 0 = entryData u := by simp only [w, zero_smul, add_zero]
  rw [← wz]
  have a := d.entry
  have b := d.boot asse.background
  have z := entryZ_lin
  apply h asse i (perturb u) w
  · exact fun t => (a.add (b.smul t)).smul t
  · exact d.good asse.background
  · intro t
    rw [perturb, FreightAPI.smul t (a.add (b.smul t)),
        FreightAPI.add a (b.smul t), FreightAPI.smul t b]
  · exact (Thin.const _).add (Thin.const _).time
  · simp only [perturb, z.map_add, z.map_smul]
    exact ((Thin.const _).add (Thin.const _).time).time
  · rw [perturb, z.map_smul, zero_smul]
  · exact defect_limit asse.background.smooth d.smooth i

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Jac
