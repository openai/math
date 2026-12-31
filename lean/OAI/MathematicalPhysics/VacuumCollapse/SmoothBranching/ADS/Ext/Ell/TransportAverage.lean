module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.CRSeal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.AnalysisCompactIntegral
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Axial averaging

Average vector or matrix fields for the rotation/reversal group on
Cartesian spacetime. Besides using this on stress corrections we can
prepare sources, e.g. to lift symmetric fields from the zoom calculus.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix
open Ax
open scoped Matrix Real Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

namespace AxMean

/-- The two circles of matrices for rotations, and rotations after reversal. -/
def R : Bool → ℝ → Mat 4 4
  | false, z => rotM z
  | true, z => rotM z * revM

variable (b : Bool) (z : ℝ)

theorem R_false : R false z = rotM z := rfl
theorem R_true : R true z = rotM z * revM := rfl

theorem R_mul_transpose : R b z * (R b z)ᵀ = 1 := by
  cases b
  · rw [R_false, transpose_rotM, ← rotM_add, add_neg_cancel, rotM_zero]
  · rw [R_true, Matrix.transpose_mul, transpose_revM, mul_assoc, ← mul_assoc revM,
      revM_mul_self, one_mul, transpose_rotM, ← rotM_add, add_neg_cancel, rotM_zero]

theorem transpose_mul_R : (R b z)ᵀ * R b z = 1 :=
  mul_eq_one_comm.mpr (R_mul_transpose b z)

theorem R_rot (t : ℝ) :
    R b z * rotM t = R b (z + if b then -t else t) := by
  have h : revM * rotM t = rotM (-t) * revM := by
    apply Matrix.ext_of_mulVec_single
    intro i
    simp only [← Matrix.mulVec_mulVec, revM_mulVec, rotM_mulVec, rev_rot]
  cases b
  · exact (rotM_add z t).symm
  · change _ = R true (z + -t)
    rw [R_true, R_true, mul_assoc, h, rotM_add, mul_assoc]

theorem R_rev : R b z * revM = R (!b) z := by
  cases b
  · rfl
  · rw [R_true, mul_assoc, revM_mul_self, mul_one]; rfl

theorem R_periodic : Function.Periodic (R b) (2 * π) := by
  intro t
  have h : rotM (t + 2 * π) = rotM t := by
    unfold rotM
    rw [Real.cos_add_two_pi, Real.sin_add_two_pi]
  cases b
  · exact h
  · rw [R_true, R_true, h]

def leftMul : Mat 4 4 →L[ℝ] Mat 4 4 →L[ℝ] Mat 4 4 :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (LinearMap.mul ℝ _))

def vec : Mat 4 4 →L[ℝ] V 4 →L[ℝ] V 4 :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp Matrix.toLin'.toLinearMap)

def tr : Mat 4 4 →L[ℝ] Mat 4 4 :=
  LinearMap.toContinuousLinearMap (Matrix.transposeLinearEquiv _ _ ℝ ℝ).toLinearMap

theorem rotM_smooth : ContDiff ℝ ∞ rotM := by
  change ContDiff ℝ ∞ (fun z (i : Fin 4) => rotM z i)
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact contDiff_const
  · exact contDiff_vec4 contDiff_const Real.contDiff_cos Real.contDiff_sin.neg contDiff_const
  · exact contDiff_vec4 contDiff_const Real.contDiff_sin Real.contDiff_cos contDiff_const
  · exact contDiff_const

theorem R_smooth : ContDiff ℝ ∞ (R b) := by
  cases b
  · exact rotM_smooth
  · exact (leftMul.flip revM).contDiff.comp rotM_smooth

structure Action (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  act : Mat 4 4 → E →L[ℝ] E
  cd : ContDiff ℝ ∞ act
  one : ∀ v, act 1 v = v
  mul : ∀ A B v, act (A * B) v = act A (act B v)

def vecAction : Action (V 4) where
  act := vec
  cd := vec.contDiff
  one := Matrix.one_mulVec
  mul A B x := (Matrix.mulVec_mulVec x A B).symm

def matAction : Action (Mat 4 4) where
  act A := (leftMul.flip (tr A)).comp (leftMul A)
  cd := (leftMul.flip.contDiff.comp tr.contDiff).clm_comp leftMul.contDiff
  one M := show 1 * M * (1 : Mat 4 4)ᵀ = M from by rw [one_mul, Matrix.transpose_one, mul_one]
  mul A B M := by
    change A * B * M * (A * B)ᵀ = A * (B * M * Bᵀ) * Aᵀ
    simp only [mul_assoc, Matrix.transpose_mul]

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

open MeasureTheory

def arc : Set ℝ := Set.Icc 0 (2 * π)

theorem compact : IsCompact arc := isCompact_Icc

def mean (u : Bool → ℝ → E) : E :=
  (2 * (2 * π))⁻¹ • ((∫ z in arc, u false z) + (∫ z in arc, u true z))

private theorem asInterval (g : ℝ → E) :
    (∫ z in arc, g z) = ∫ z in 0..2 * π, g z := by
  rw [arc, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by positivity)]

theorem mean_rev (u : Bool → ℝ → E) :
    mean (fun b => u (!b)) = mean u := by
  unfold mean
  rw [add_comm]
  rfl

theorem mean_shift {u : Bool → ℝ → E} (hu : ∀ b, Function.Periodic (u b) (2 * π))
    (s : Bool → ℝ) :
    mean (fun b z => u b (z + s b)) = mean u := by
  have eq (b : Bool) : (∫ z in arc, u b (z + s b)) = ∫ z in arc, u b z := by
    rw [asInterval, asInterval, intervalIntegral.integral_comp_add_right]
    simpa [add_comm] using (hu b).intervalIntegral_add_eq (s b) 0
  simp only [mean, eq]

theorem mean_const [CompleteSpace E] (x : E) : mean (fun _ _ => x) = x := by
  unfold mean
  rw [asInterval, intervalIntegral.integral_const, sub_zero, ← add_smul, ← two_mul, smul_smul,
    inv_mul_cancel₀ (by positivity), one_smul]

theorem mean_map [CompleteSpace E] [CompleteSpace F] {u : Bool → ℝ → E}
    (hu : ∀ b, Continuous (u b)) (L : E →L[ℝ] F) :
    L (mean u) = mean (fun b z => L (u b z)) := by
  unfold mean
  rw [map_smul, map_add]
  rw [← L.integral_comp_comm ((hu false).continuousOn.integrableOn_compact compact),
    ← L.integral_comp_comm ((hu true).continuousOn.integrableOn_compact compact)]

theorem mean_add {u v : Bool → ℝ → E}
    (hu : ∀ b, Continuous (u b)) (hv : ∀ b, Continuous (v b)) :
    mean u + mean v = mean (fun b z => u b z + v b z) := by
  have eq (b : Bool) : (∫ z in arc, u b z + v b z) =
      (∫ z in arc, u b z) + (∫ z in arc, v b z) :=
    integral_add ((hu b).continuousOn.integrableOn_compact compact)
      ((hv b).continuousOn.integrableOn_compact compact)
  unfold mean
  rw [← smul_add, eq, eq, add_add_add_comm]

theorem mean_sub {u v : Bool → ℝ → E}
    (hu : ∀ b, Continuous (u b)) (hv : ∀ b, Continuous (v b)) :
    mean u - mean v = mean (fun b z => u b z - v b z) := by
  have h (b) : Continuous (fun z => u b z - v b z) := (hu b).sub (hv b)
  rw [sub_eq_iff_eq_add, mean_add h hv]
  simp

theorem norm_mean_le {u : Bool → ℝ → E} {C : ℝ}
    (h : ∀ b, ∀ z ∈ arc, ‖u b z‖ ≤ C) :
    ‖mean u‖ ≤ C := by
  have est (b : Bool) : ‖∫ z in arc, u b z‖ ≤ (2 * π) * C := by
    have := norm_setIntegral_le_of_norm_le_const (μ := volume) compact.measure_lt_top (h b)
    simpa [arc, mul_comm, Measure.real, Real.pi_pos.le] using this
  unfold mean
  rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity),
    mul_assoc, two_mul ((2 * π) * C)]
  exact (norm_add_le ..).trans (add_le_add (est false) (est true))

theorem attain_le {u : Bool → ℝ → E} {v : Bool → ℝ → ℝ}
    (h : ∀ b, Continuous (v b)) (hle : ∀ b z, ‖u b z‖ ≤ v b z) :
    ∃ b, ∃ z ∈ arc, ‖mean u‖ ≤ v b z := by
  have hn : arc.Nonempty := Set.nonempty_Icc.mpr (by positivity)
  choose z hz hm using fun b => compact.exists_isMaxOn hn (h b).continuousOn
  obtain ⟨b, hb⟩ := Finite.exists_max (fun b => v b (z b))
  exact ⟨b, _, hz b, norm_mean_le fun b' _ hz' =>
    (hle b' _).trans ((hm b' hz').trans (hb b'))⟩

theorem attain {u : Bool → ℝ → E} (h : ∀ b, Continuous (u b)) :
    ∃ b, ∃ z ∈ arc, ‖mean u‖ ≤ ‖u b z‖ := by
  exact attain_le (fun b => (h b).norm) fun _ _ => le_rfl

section
variable {u : F → Bool → ℝ → E}
  (hu : ∀ b, ContDiff ℝ ∞ (fun p : F × ℝ => u p.1 b p.2))
include hu

private theorem cd_int :
    ContDiff ℝ ∞ (fun x => ∫ z in arc, u x b z) :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    contDiffAt_setIntegral_compact compact (fun _ _ => (hu b).contDiffAt) (by simp)

theorem mean_cd :
    ContDiff ℝ ∞ (fun x => mean (u x)) :=
  contDiff_const.smul ((cd_int false hu).add (cd_int true hu))

theorem mean_iterated (j : ℕ) (x : F) :
    iteratedFDeriv ℝ j (fun y => mean (u y)) x =
      mean (fun b z => iteratedFDeriv ℝ j (fun y => u y b z) x) := by
  have hi (b) := iteratedFDeriv_setIntegral_compact (μ := volume)
    (f := fun y z => u y b z) (m := j) (x := x) compact
    (fun _ _ => ((hu b).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt)
  have hd (b) := ((cd_int b hu).of_le
    (show (j : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)).contDiffAt (x := x)
  unfold mean
  rw [← hi false, ← hi true, ← iteratedFDeriv_add_apply (hd false) (hd true)]
  exact iteratedFDeriv_const_smul_apply (a := (2 * (2 * π))⁻¹) ((hd false).add (hd true))

theorem mean_fderiv (x : F) :
    fderiv ℝ (fun y => mean (u y)) x = mean (fun b z => fderiv ℝ (fun y => u y b z) x) := by
  have hi (b) := hasFDerivAt_setIntegral_compact (μ := volume)
    (f := fun y z => u y b z) (x := x) compact
    (fun _ _ => ((hu b).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt)
  exact (((hi false).add (hi true)).const_smul ((2 * (2 * π))⁻¹)).fderiv

end

namespace Action
variable (a : Action E)

def sample (f : V 4 → E) (x : V 4) (b : Bool) (z : ℝ) : E :=
  a.act (R b z)ᵀ (f (R b z *ᵥ x))

def avg (f : V 4 → E) (x : V 4) : E :=
  mean (a.sample f x)

variable {f : V 4 → E}

theorem cd_sample (hf : ContDiff ℝ ∞ f) (b : Bool) :
    ContDiff ℝ ∞ (fun p : V 4 × ℝ => a.sample f p.1 b p.2) := by
  have r := (R_smooth b).comp (contDiff_snd (𝕜 := ℝ) (E := V 4))
  exact (a.cd.comp (tr.contDiff.comp r)).clm_apply
    (hf.comp ((vec.contDiff.comp r).clm_apply contDiff_fst))

theorem continuous_sample (hf : ContDiff ℝ ∞ f) (x : V 4) (b : Bool) :
    Continuous (a.sample f x b) :=
  (a.cd_sample hf b).continuous.comp (continuous_const.prodMk continuous_id)

theorem cd_avg (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (a.avg f) :=
  mean_cd (u := a.sample f) (a.cd_sample hf)

theorem time (hf : ∀ x, StationaryAt f x) (x : V 4) :
    StationaryAt (a.avg f) x := by
  intro t
  unfold avg
  congr 1
  funext b z
  unfold sample
  cases b
  · rw [R_false, rotM_mulVec, rotM_mulVec, rot_shiftT, hf]
  · rw [R_true]
    simp only [← Matrix.mulVec_mulVec, revM_mulVec, rotM_mulVec,
      rev_shiftT, rot_shiftT]
    rw [hf]

variable [CompleteSpace E]

theorem axial (hf : ContDiff ℝ ∞ f) (t : ℝ) (x : V 4) :
    a.avg f (rot t x) = a.act (rotM t) (a.avg f x) := by
  suffices h : a.act (rotM t)ᵀ (a.avg f (rot t x)) = a.avg f x by
    rw [← h, ← a.mul, transpose_rotM, ← rotM_add, add_neg_cancel, rotM_zero, a.one]
  unfold avg
  rw [mean_map (a.continuous_sample hf _)]
  refine Eq.trans ?_ (mean_shift (u := a.sample f x) (fun b z => by
    simp only [sample, R_periodic b z]) (fun b => if b then -t else t))
  congr 1
  funext b z
  rw [sample, sample, ← a.mul, ← rotM_mulVec, Matrix.mulVec_mulVec,
    ← Matrix.transpose_mul, R_rot]

theorem reversal (hf : ContDiff ℝ ∞ f) (x : V 4) :
    a.avg f (rev x) = a.act revM (a.avg f x) := by
  unfold avg
  rw [mean_map (a.continuous_sample hf _)]
  symm
  refine Eq.trans ?_ (mean_rev _)
  congr 1
  funext b z
  rw [sample, sample, ← a.mul, ← R_rev, Matrix.transpose_mul, transpose_revM,
    ← revM_mulVec, Matrix.mulVec_mulVec, mul_assoc, revM_mul_self, mul_one]

theorem support {W : Set (V 4)}
    (hax : ∀ z, Set.MapsTo (rot z) W W) (hr : Set.MapsTo rev W W)
    (hs : Function.support f ⊆ W) :
    Function.support (a.avg f) ⊆ W := by
  intro x hx
  by_contra ho
  have hv (b z) : f (R b z *ᵥ x) = 0 := by
    by_contra hn
    have hw := hs hn
    apply ho
    cases b
    · rw [R_false, rotM_mulVec] at hw
      simpa only [rot_neg_rot] using hax (-z) hw
    · rw [R_true, ← Matrix.mulVec_mulVec, revM_mulVec, rotM_mulVec] at hw
      simpa only [rot_neg_rot, rev_rev] using hr (hax (-z) hw)
  apply hx
  have : a.sample f x = fun _ _ => 0 := by
    funext b z
    rw [sample, hv, map_zero]
  rw [avg, this, mean_const]

theorem fixes {x : V 4} (h : ∀ b z, f (R b z *ᵥ x) = a.act (R b z) (f x)) :
    a.avg f x = f x := by
  unfold avg
  simp only [show a.sample f x = fun _ _ => f x from by
    funext b z; rw [sample, h, ← a.mul, transpose_mul_R, a.one], mean_const]

omit [CompleteSpace E] in
theorem high (hf : ContDiff ℝ ∞ f) (j : ℕ) (x : V 4) :
    ∃ b, ∃ z ∈ arc, ‖iteratedFDeriv ℝ j (a.avg f) x‖ ≤
      ‖a.act (R b z)ᵀ‖ * (‖iteratedFDeriv ℝ j f (vec (R b z) x)‖ * ‖vec (R b z)‖ ^ j) := by
  unfold avg
  rw [mean_iterated (u := a.sample f) (a.cd_sample hf)]
  have hj : (j : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  apply attain_le
  · intro b
    have hv := vec.continuous.comp (R_smooth b).continuous
    exact (a.cd.continuous.comp (tr.continuous.comp (R_smooth b).continuous)).norm.mul
      (((hf.continuous_iteratedFDeriv hj).comp (hv.clm_apply continuous_const)).norm.mul
        (hv.norm.pow j))
  · intro b z
    let L := a.act (R b z)ᵀ
    let G := vec (R b z)
    change ‖iteratedFDeriv ℝ j (L ∘ f ∘ G) x‖ ≤ _
    rw [L.iteratedFDeriv_comp_left (hf.comp G.contDiff).contDiffAt hj,
      G.iteratedFDeriv_comp_right hf x hj]
    refine (L.norm_compContinuousMultilinearMap_le _).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg L))
    simpa using (iteratedFDeriv ℝ j f (G x)).norm_compContinuousLinearMap_le (fun _ => G)

end Action

/-! ## Estimates on representatives -/

open Ultra ZoomCalc

theorem ev_bool {P : Hy (Bool → Prop)} (h : Ev (∃ b, P b)) :
    ∃ b : Bool, Ev (P b) := by
  have : Ev (P false ∨ P true) := h.mono fun ⟨b, hb⟩ => by cases b <;> tauto
  rcases ev_or.mp this with l | r
  · exact ⟨_, l⟩
  · exact ⟨_, r⟩

variable {z : Hy ℝ} {B : Budget}

theorem bound_arc {G : Type} [NormedAddCommGroup G] {g : ℝ → G}
    (hg : Continuous g) (hz : Ev (z ∈ arc)) :
    ‖g z‖ ≲[B] 1 := by
  obtain ⟨C, hc⟩ := compact.exists_bound_of_continuousOn hg.continuousOn
  exact (Budget.Bound.of_le (.of_forall (norm_nonneg _)) (hz.mono (fun h => hc _ h))).trans
    (.const C)

theorem bound_vec (hz : Ev (z ∈ arc)) :
    ‖vec (R b z)‖ ≲[B] 1 :=
  bound_arc (vec.continuous.comp (R_smooth b).continuous) hz

namespace Action
variable (a : Action E)
variable {f : Hy (V 4 → E)}

theorem bound_act (hz : Ev (z ∈ arc)) :
    ‖a.act (R b z)ᵀ‖ ≲[B] 1 :=
  bound_arc (a.cd.continuous.comp (tr.continuous.comp (R_smooth b).continuous)) hz

theorem high_ultra (hf : Ev (ContDiff ℝ ∞ f)) (B : Budget) (j : ℕ) (x : Hy (V 4)) :
    ∃ b : Bool, ∃ z : Hy ℝ, Ev (z ∈ arc) ∧
      ‖iteratedFDeriv ℝ j (a.avg f) x‖ ≲[B]
        ‖iteratedFDeriv ℝ j f (vec (R b z) x)‖ := by
  obtain ⟨b, hb⟩ := ev_bool (hf.mono fun hi => a.high hi j x)
  obtain ⟨z, hz⟩ := ev_exists.mp hb
  obtain ⟨hz, h⟩ := ev_and.mp hz
  refine ⟨b, z, hz, (Budget.Bound.of_le (.of_forall (norm_nonneg _)) h).trans ?_⟩
  refine (a.bound_act b hz).mul_left (.mul_right .rfl ?_)
  simpa using (bound_vec b (B := B) hz).pow j

end Action

variable [Zoom]

private theorem vec_moderate {x : Hy (V 4)} (hx : Moderate ‖x‖) (hz : Ev (z ∈ arc)) :
    Moderate ‖vec (R b z) x‖ :=
  (Budget.Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall ((vec _).le_opNorm _))).trans
    ((bound_vec b hz).mul_left hx)

namespace Action
variable (a : Action E)
variable {f : Hy (V 4 → E)}

theorem tame (hf : Ev (ContDiff ℝ ∞ f)) (ht : TameZ f (Set.univ : Set (KV 4))) :
    TameZ (a.avg f) (Set.univ : Set (KV 4)) := by
  intro _ _ x hx j
  refine ⟨hf.mono fun hi =>
    ((a.cd_avg hi).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt, ?_⟩
  obtain ⟨b, z, hz, h⟩ := a.high_ultra hf wide j x
  exact h.trans (ht (Set.mem_univ _)
    (vec_moderate b hx.moderate_norm hz).reads_ofZ j).2

theorem rate {p r : ℝ} (hf : Ev (ContDiff ℝ ∞ f)) (ht : RateZ f (Set.univ : Set (KV 4)) p r) :
    RateZ (a.avg f) (Set.univ : Set (KV 4)) p r := by
  intro _ _ x hx j
  refine ⟨hf.mono fun hi =>
    ((a.cd_avg hi).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt, ?_⟩
  obtain ⟨b, z, hz, h⟩ := a.high_ultra hf thin j x
  exact h.trans (ht (Set.mem_univ _)
    (vec_moderate b hx.moderate_norm hz).reads_ofZ j).2

omit [Zoom] in
theorem attain_sub [CompleteSpace E] {u : Bool → ℝ → E}
    (hu : ∀ b, Continuous (u b)) (x : E) :
    ∃ b, ∃ z ∈ arc, ‖mean u - x‖ ≤ ‖u b z - x‖ := by
  have hb : mean u - x = mean (fun b z => u b z - x) := by
    nth_rw 1 [← mean_const x]
    exact mean_sub hu (fun _ => continuous_const)
  rw [hb]
  exact attain fun b => (hu b).sub continuous_const

theorem flat [CompleteSpace E] {x : Hy (V 4)} (hf : Ev (ContDiff ℝ ∞ f))
    (h : ∀ (b : Bool) (z : Hy ℝ), Ev (z ∈ arc) →
      Flat ‖f (R b z *ᵥ x) - a.act (R b z) (f x)‖) :
    Flat ‖a.avg f x - f x‖ := by
  have ev : Ev (∃ b, ∃ z ∈ arc, ‖a.avg f x - f x‖ ≤ ‖a.sample f x b z - f x‖) :=
    hf.mono fun hi => attain_sub (a.continuous_sample hi x) _
  obtain ⟨b, hb⟩ := ev_bool ev
  obtain ⟨z, hz⟩ := ev_exists.mp hb
  obtain ⟨hz, e⟩ := ev_and.mp hz
  apply (h b z hz).of_bound
  refine (Budget.Bound.of_le (.of_forall (norm_nonneg _)) e).trans ?_
  refine Budget.Bound.trans ?_ ((a.bound_act b hz).mul_left .rfl)
  refine .of_le (.of_forall (norm_nonneg _)) (.of_forall ?_)
  intro i
  have hm := (a.act (R b z)ᵀ).le_opNorm (f (R b z *ᵥ x) - a.act (R b z) (f x))
  rw [map_sub, ← a.mul, transpose_mul_R, a.one] at hm
  exact hm

end Action
end AxMean

/-! ## Application to source symmetries -/

open AxMean Ultra ZoomCalc

def avgV : FieldV → FieldV := vecAction.avg
def avgM : FieldM → FieldM := matAction.avg

theorem avgV_sym {f : FieldV} (hf : ContDiff ℝ ∞ f)
    (ht : ∀ x, StationaryAt f x) : SymV (avgV f) :=
  ⟨vecAction.time ht, vecAction.axial hf, vecAction.reversal hf⟩

private theorem sa_rot (z : ℝ) : Set.MapsTo (rot z) sourceAnn sourceAnn := by
  intro x
  simp only [sourceAnn, Set.mem_ofPred, srad_rot]
  exact id

private theorem sa_rev : Set.MapsTo rev sourceAnn sourceAnn := by
  intro x
  simp only [sourceAnn, Set.mem_ofPred, srad_rev]
  exact id

theorem avgV_source {f : FieldV} (hf : ContDiff ℝ ∞ f)
    (ht : ∀ x, StationaryAt f x) (hs : Function.support f ⊆ sourceAnn) :
    SourceV (avgV f) :=
  ⟨avgV_sym hf ht, vecAction.cd_avg hf, vecAction.support sa_rot sa_rev hs⟩

theorem avgM_sym {f : FieldM} (hf : ContDiff ℝ ∞ f)
    (ht : ∀ x, StationaryAt f x) (hsym : ∀ x, (f x).IsSymm) : SymM (avgM f) := by
  constructor
  · intro x
    change tr (mean (matAction.sample f x)) = _
    rw [mean_map (matAction.continuous_sample hf x)]
    unfold avgM Action.avg
    congr 1
    funext b z
    let A := R b z
    let M := f (A *ᵥ x)
    change (Aᵀ * M * Aᵀᵀ)ᵀ = Aᵀ * M * Aᵀᵀ
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, show Mᵀ = M from hsym _, mul_assoc]
  · intro x
    exact ⟨matAction.time ht x, fun z => matAction.axial hf z x⟩
  · intro x
    show avgM f (rev x) = revM * avgM f x * revM
    calc
      _ = revM * avgM f x * revMᵀ := matAction.reversal hf x
      _ = _ := by rw [transpose_revM]

theorem avgM_source {f : FieldM} (hf : ContDiff ℝ ∞ f)
    (ht : ∀ x, StationaryAt f x) (hsym : ∀ x, (f x).IsSymm)
    (hs : Function.support f ⊆ sourceAnn) :
    SourceM (avgM f) :=
  ⟨avgM_sym hf ht hsym, matAction.cd_avg hf, matAction.support sa_rot sa_rev hs⟩

theorem avgV_support {f : FieldV} {W : Set (V 4)}
    (ha : ∀ z, Set.MapsTo (rot z) W W) (hr : Set.MapsTo rev W W)
    (hs : Function.support f ⊆ W) :
    Function.support (avgV f) ⊆ W :=
  vecAction.support ha hr hs

theorem avgM_support {f : FieldM} {W : Set (V 4)}
    (ha : ∀ z, Set.MapsTo (rot z) W W) (hr : Set.MapsTo rev W W)
    (hs : Function.support f ⊆ W) :
    Function.support (avgM f) ⊆ W :=
  matAction.support ha hr hs

theorem avgV_tame [Zoom] {f : Hy FieldV} (hf : Ev (ContDiff ℝ ∞ f))
    (ht : TameZ f (Set.univ : Set (KV 4))) :
    TameZ (avgV f) (Set.univ : Set (KV 4)) :=
  vecAction.tame hf ht

theorem avgM_tame [Zoom] {f : Hy FieldM} (hf : Ev (ContDiff ℝ ∞ f))
    (ht : TameZ f (Set.univ : Set (KV 4))) :
    TameZ (avgM f) (Set.univ : Set (KV 4)) :=
  matAction.tame hf ht

/-- Averaging respects readings that already have axial symmetry over K. -/
class AverageTheory : Prop where
  avgV_model [Zoom] {f : Hy FieldV} {F : KFieldV} :
    Ev (ContDiff ℝ ∞ f) → KSymV F → ModelsOn F f Set.univ →
    ModelsOn F (avgV f) Set.univ
  avgM_model [Zoom] {f : Hy FieldM} {F : KFieldM} :
    Ev (ContDiff ℝ ∞ f) → KSymM F → ModelsOn F f Set.univ →
    ModelsOn F (avgM f) Set.univ

export AverageTheory (avgV_model avgM_model)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell
