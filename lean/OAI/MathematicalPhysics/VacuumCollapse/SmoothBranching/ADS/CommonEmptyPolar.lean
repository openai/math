module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyFields
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Geodesic polar coordinates

On S³, centered at 1; on the cylinder, spatially centered there
and leaving time unchanged.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
@[expose] public section
noncomputable section

open Set
open scoped Real ContDiff

lemma sinc_mul_self (r : ℝ) : Real.sinc r * r = Real.sin r := by
  obtain rfl | h := eq_or_ne r 0
  · simp
  rw [Real.sinc_of_ne_zero h, div_mul_cancel₀ _ h]

lemma sinc_pos {r : ℝ} (hr : 0 ≤ r) (hr' : r < π) : 0 < Real.sinc r := by
  obtain h|h := hr.eq_or_lt
  · simp [← h]
  rw [Real.sinc_of_ne_zero h.ne']
  exact div_pos (Real.sin_pos_of_pos_of_lt_pi h hr') h

namespace S3
open scoped RealArith

def chi (q : S3) := Real.arccos (z q)

def polar (r : ℝ) (u : S2) : S3 :=
  ⟨packQ (Real.sin r • u.1) (Real.cos r), by
    rw [dot_packQ, smul_dotProduct, dotProduct_smul, u.2, smul_eq_mul, smul_eq_mul,
      mul_one, ← sq, ← sq, Real.sin_sq_add_cos_sq]⟩

def exp (v : V 3) : S3 :=
  ⟨packQ (Real.sinc (rad v) • v) (Real.cos (rad v)), by
    rw [dot_packQ, smul_dotProduct, dotProduct_smul, ← rad_sq, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, ← sq, ← mul_pow, sinc_mul_self, ← sq, Real.sin_sq_add_cos_sq]⟩

def log (q : S3) : V 3 := (Real.sinc (chi q))⁻¹ • xyz q

lemma ext_xyz_z {p q : S3} (hi : xyz p = xyz q) (hr : z p = z q) : p = q :=
  Subtype.ext (Qext hi hr)

lemma xyz_polar (r : ℝ) (u : S2) : xyz (polar r u) = Real.sin r • u.1 := imQ_packQ ..
lemma z_polar (r : ℝ) (u : S2) : z (polar r u) = Real.cos r := rfl
lemma xyz_exp (v : V 3) : xyz (exp v) = Real.sinc (rad v) • v := imQ_packQ ..
lemma z_exp (v : V 3) : z (exp v) = Real.cos (rad v) := rfl
lemma xyz_one : xyz 1 = 0 := imQ_packQ ..
lemma z_one : z 1 = 1 := rfl

lemma sq_xyz_add_sq_z (q : S3) : rad (xyz q)^2 + (z q)^2 = 1 := by
  rw [rad_sq, sq, xyz, z, ← dot_Q]; exact q.2

lemma z_mem (q : S3) : z q ∈ Icc (-1) 1 :=
  ⟨by rarith [sq_xyz_add_sq_z q, sq_nonneg (rad (xyz q)), sq_nonneg (z q + 1)],
    by rarith [sq_xyz_add_sq_z q, sq_nonneg (rad (xyz q)), sq_nonneg (z q - 1)]⟩

lemma chi_nonneg (q : S3) : 0 ≤ chi q := Real.arccos_nonneg _
lemma chi_le_pi (q : S3) : chi q ≤ π := Real.arccos_le_pi _

lemma cos_chi (q : S3) : Real.cos (chi q) = z q :=
  Real.cos_arccos (z_mem q).1 (z_mem q).2

lemma sin_chi (q : S3) : Real.sin (chi q) = rad (xyz q) := by
  rw [chi, Real.sin_arccos, ← eq_sub_iff_add_eq.mpr (sq_xyz_add_sq_z q),
    Real.sqrt_sq (rad_nonneg _)]

lemma chi_exp {v : V 3} (hv : rad v ≤ π) : chi (exp v) = rad v :=
  Real.arccos_cos (rad_nonneg _) hv

lemma log_exp {v : V 3} (hv : rad v < π) : log (exp v) = v := by
  rw [log, xyz_exp, chi_exp hv.le, inv_smul_smul₀ (sinc_pos (rad_nonneg _) hv).ne']

lemma rad_log {q : S3} (hq : chi q < π) : rad (log q) = chi q := by
  have h := sinc_pos (chi_nonneg _) hq
  rw [log, rad_smul, abs_of_pos (inv_pos.mpr h), ← sin_chi, ← sinc_mul_self,
    inv_mul_cancel_left₀ h.ne']

lemma exp_log {q : S3} (hq : chi q < π) : exp (log q) = q := by
  apply ext_xyz_z
  · rw [xyz_exp, rad_log hq, log, smul_inv_smul₀ (sinc_pos (chi_nonneg _) hq).ne']
  · rw [z_exp, rad_log hq, cos_chi]

lemma exp_zero : exp 0 = 1 := by
  apply ext_xyz_z
  · rw [xyz_exp, xyz_one, smul_zero]
  · rw [z_exp, rad_zero, Real.cos_zero, z_one]

/-! ### Smoothness
Use the cosine series as entire function of squared radius. Its derivative
gives sinc, and is nonzero up to the cut.
-/

open Filter Topology FormalMultilinearSeries

def cs (x : ℝ) : ℝ :=
  ofScalarsSum (fun n => (-1 : ℝ)^n / (Nat.factorial (2*n) : ℝ)) x

private lemma series (r : ℝ) :
    HasSum (fun n => (-1 : ℝ)^n / (Nat.factorial (2*n) : ℝ) * (r^2)^n) (Real.cos r) := by
  convert Real.hasSum_cos r using 1
  ext n
  rw [← pow_mul, div_mul_eq_mul_div]

lemma cs_sq (r : ℝ) : cs (r^2) = Real.cos r := by
  rw [cs, ofScalars_sum_eq]
  exact (series r).tsum_eq

lemma analytic_cs (x : ℝ) : AnalyticAt ℝ cs x := by
  let p := ofScalars ℝ (fun n => (-1 : ℝ)^n / (Nat.factorial (2*n) : ℝ))
  have h : p.radius = ⊤ := by
    apply ENNReal.eq_top_of_forall_nnreal_le
    intro r
    apply p.le_radius_of_summable
    convert (series (Real.sqrt r)).summable.norm using 1
    ext n
    rw [norm_mul, Real.sq_sqrt r.coe_nonneg, norm_pow, Real.norm_of_nonneg r.coe_nonneg,
      ofScalars_norm]
  exact (p.hasFPowerSeriesOnBall (by simp [h])).analyticAt_of_mem (by simp [h])

lemma deriv_cs_sq (r : ℝ) : deriv cs (r^2) = -Real.sinc r / 2 := by
  have hl : Continuous (fun r : ℝ => deriv cs (r^2)) :=
    (continuous_iff_continuousAt.mpr fun x => (analytic_cs x).deriv.continuousAt).comp
      (continuous_id.pow 2)
  have hr : Continuous (fun r => -Real.sinc r / 2) :=
    Real.continuous_sinc.neg.div_const _
  refine congrFun (Continuous.ext_on (dense_compl_singleton (0 : ℝ)) hl hr ?_) r
  intro x hx
  have h := (analytic_cs _).differentiableAt.hasDerivAt.comp x (hasDerivAt_pow 2 x)
  rw [show cs ∘ (· ^ 2) = Real.cos from funext cs_sq] at h
  have hv := h.unique (Real.hasDerivAt_cos x)
  norm_num at hv
  apply mul_right_cancel₀ (show x ≠ 0 from hx)
  rarith [hv, sinc_mul_self x]

variable {k : ℕ∞ω} {m : ℕ} {M : Mfd m}

attribute [local irreducible] CdWithinAt

lemma cm_xyz : Cm S3 k xyz :=
  cm_pi.mpr fun i => (sph.cd_incl k).cm.apply i.castSucc

lemma cm_z : Cm S3 k z := (sph.cd_incl k).cm.apply 3

lemma continuous_chi : Continuous chi :=
  Real.continuous_arccos.comp (cm_z (k := 0)).continuous

lemma cmAt_sinc {f : M → ℝ} {x : M} (hf : CmAt M k (fun x => f x^2) x) :
    CmAt M k (Real.sinc ∘ f) x := by
  have eqn : Real.sinc ∘ f = fun x => -(deriv cs (f x ^ 2)) * 2 := by
    funext y
    rw [Function.comp_apply, deriv_cs_sq]
    rarith
  rw [eqn]
  exact (hf.postcomp (analytic_cs _).deriv.contDiffAt).neg.mul cmAt_const

lemma cdAt_iff_xyz_z {f : M → S3} {x : M} :
    CdAt M S3 k f x ↔ CmAt M k (xyz ∘ f) x ∧ CmAt M k (z ∘ f) x := by
  refine ⟨fun h => ⟨cm_xyz.cmAt.comp x h, cm_z.cmAt.comp x h⟩, ?_⟩
  rintro ⟨hx, hz⟩
  rw [sph.cdAt_iff_incl, cdAt_iff_cmAt, cmAt_pi]
  intro i
  induction i using Fin.lastCases
  · exact hz
  · rename_i j; exact hx.apply j

lemma cd_exp : Cd (flat 3) S3 k exp := by
  intro v
  have hi : CmAt (flat 3) k id v := cmAt_flat_iff.mpr contDiffAt_id
  have hv : CmAt (flat 3) k (fun x => (rad x)^2) v := by
    rw [show (fun x : V 3 => (rad x)^2) = _ from funext rad_sq]
    exact CmAt.sum fun i _ => (hi.apply i).mul (hi.apply i)
  rw [cdAt_iff_xyz_z]
  constructor
  · rw [show xyz ∘ exp = _ from funext xyz_exp]
    exact (cmAt_sinc hv).smul hi
  · rw [show z ∘ exp = cs ∘ (fun x => rad x ^ 2) from funext fun x => (cs_sq (rad x)).symm]
    exact hv.postcomp (analytic_cs _).contDiffAt

lemma cmAt_chi_sq {q : S3} (hq : chi q < π) :
    CmAt S3 k (fun q => chi q ^ 2) q := by
  have hd : deriv cs (chi q ^ 2) ≠ 0 := by
    rw [deriv_cs_sq]
    exact div_ne_zero (neg_ne_zero.mpr (sinc_pos (chi_nonneg _) hq).ne') (by norm_num)
  have hf : ContDiffAt ℝ ⊤ cs (chi q ^ 2) := (analytic_cs _).contDiffAt
  have he := (analytic_cs _).differentiableAt.hasDerivAt.hasFDerivAt_equiv hd
  have hn : (⊤ : ℕ∞ω) ≠ 0 := by simp
  let g := hf.localInverse he hn
  have hg : ContDiffAt ℝ k g (z q) := by
    rw [← cos_chi, ← cs_sq]
    exact (hf.to_localInverse he hn).of_le le_top
  refine (cm_z.cmAt.postcomp hg).congr_of_eventuallyEq ?_
  have hl : ∀ᶠ x in 𝓝 (chi q ^ 2), g (cs x) = x :=
    (hf.hasStrictFDerivAt' he hn).eventually_left_inverse
  filter_upwards [(continuous_chi.pow 2).continuousAt.eventually hl] with p hp
  rw [Function.comp_apply, ← cos_chi, ← cs_sq]
  exact hp.symm

lemma cdAt_log {q : S3} (hq : chi q < π) : CdAt S3 (flat 3) k log q :=
  (((cmAt_sinc (cmAt_chi_sq hq)).inv (sinc_pos (chi_nonneg _) hq).ne').smul
    cm_xyz.cmAt).cdAt (flat 3)

lemma cdAt_polar {r : M → ℝ} {u : M → S2} {x : M}
    (hr : CmAt M k r x) (hu : CdAt M S2 k u x) :
    CdAt M S3 k (fun x => polar (r x) (u x)) x := by
  rw [cdAt_iff_xyz_z]
  simp only [Function.comp_def, xyz_polar, z_polar]
  exact ⟨(hr.postcomp Real.contDiff_sin.contDiffAt).smul
    (((sph.cd_incl k).cdAt.comp x hu).cmAt), hr.postcomp Real.contDiff_cos.contDiffAt⟩

def logChart : OpenPartialHomeomorph S3 (V 3) where
  toFun := log
  invFun := exp
  source := {q | chi q < π}
  target := {v | rad v < π}
  map_source' := fun q h => show rad (log q) < π from (rad_log h).trans_lt h
  map_target' := fun v h => show chi (exp v) < π from (chi_exp (le_of_lt h)).trans_lt h
  left_inv' := fun _ h => exp_log h
  right_inv' := fun _ h => log_exp h
  open_source := isOpen_lt continuous_chi continuous_const
  open_target := isOpen_lt continuous_rad continuous_const
  continuousOn_toFun := fun _ h => (cdAt_log (k := 1) h).continuousAt.continuousWithinAt
  continuousOn_invFun := (cd_exp (k := 1)).continuous.continuousOn

lemma isChart_log : IsChart S3 k logChart :=
  ⟨fun _ h => (cdAt_log h).cdWithinAt, cd_exp.cdOn⟩

end S3

attribute [local irreducible] CdWithinAt

namespace ESU

def chi (p : ESU) : ℝ := S3.chi p.2

def exp (v : V 4) : ESU := (v 0, S3.exp (space v))

def log (p : ESU) : V 4 := vecT p.1 (S3.log p.2)

lemma chi_exp {v : V 4} (hv : rad (space v) ≤ π) : chi (exp v) = rad (space v) :=
  S3.chi_exp hv

lemma rad_log {p : ESU} (hp : chi p < π) : rad (space (log p)) = chi p := by
  rw [log, space_vecT]
  exact S3.rad_log hp

lemma exp_log {p : ESU} (hp : chi p < π) : exp (log p) = p := by
  unfold chi at hp
  rw [exp, log, vecT_zero, space_vecT, S3.exp_log hp]

lemma log_exp {v : V 4} (hv : rad (space v) < π) : log (exp v) = v := by
  simp only [log, exp, S3.log_exp hv, vecT_space]

variable {k : ℕ∞ω}

lemma reg : Reg ESU k := reg_line.prod (sph.reg _ _)

lemma continuous_chi : Continuous chi :=
  S3.continuous_chi.comp continuous_snd

lemma cm_space : Cm (flat 4) k (space (α := ℝ)) :=
  cm_pi.mpr fun i => reg_flat.id.cm.apply i.succ

lemma cd_exp : Cd (flat 4) ESU k exp :=
  ((reg_flat.id.cm.apply 0).cd line).prodMk
    (S3.cd_exp.comp (cm_space.cd (flat 3)))

lemma cdAt_log {p : ESU} (hp : chi p < π) : CdAt ESU (flat 4) k log p := by
  rw [cdAt_iff_cmAt, cmAt_pi]
  intro i
  induction i using Fin.cases with
  | zero => exact reg.id.fst.cm.cmAt
  | succ i =>
    simp only [log, vecT_succ]
    exact ((S3.cdAt_log hp).comp p reg.id.snd.cdAt).cmAt.apply i

def logChart : OpenPartialHomeomorph ESU (V 4) where
  toFun := log
  invFun := exp
  source := {q | chi q < π}
  target := {v | rad (space v) < π}
  map_source' := fun q h => show rad (space (log q)) < π from (rad_log h).trans_lt h
  map_target' := fun v h => show chi (exp v) < π from (chi_exp (le_of_lt h)).trans_lt h
  left_inv' := fun _ h => exp_log h
  right_inv' := fun _ h => log_exp h
  open_source := isOpen_lt continuous_chi continuous_const
  open_target := isOpen_lt (continuous_rad.comp (cm_space (k := 1)).continuous) continuous_const
  continuousOn_toFun := fun _ h => (cdAt_log (k := 1) h).continuousAt.continuousWithinAt
  continuousOn_invFun := (cd_exp (k := 1)).continuous.continuousOn

lemma isChart_log : IsChart ESU k logChart :=
  ⟨fun _ h => (cdAt_log h).cdWithinAt, cd_exp.cdOn⟩

end ESU

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
