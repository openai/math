module

public import OAI.NumberTheory.BSD.C09.Quaternion.Defs
import OAI.NumberTheory.BSD.C09.Quaternion.Det
import OAI.NumberTheory.BSD.C09.Quaternion.Schur

namespace OAI.NumberTheory.BSD.C10.Pair
open scoped RealInnerProductSpace Matrix Matrix.Norms.Frobenius Quaternion
open QHerm Set Filter Topology

noncomputable section
local notation "P" => QHerm Bool

@[expose] public section

abbrev Sites4 := Bool ⊕ Bool

def A : P := (1/2 : ℝ) • (1 + rankOne (QCol.ofFun fun _ => 1))
def passive : P := ((4:ℝ) • 1 - A)⁻¹
def installed : QHerm Sites4 := block ((4:ℝ) • 1) 1 passive
def active : Matrix Sites4 Bool ℍ := Matrix.fromRows 1 0
def residual (S : P) := installed + S⁻¹.cong active

def resolvent (S : P) := (S+A⁻¹)⁻¹
def targetMass (a : ℕ) (S : P) := (S+A⁻¹).det ^ a
def targetForm (a : ℕ) (S : P) := (a : ℝ) • resolvent S

theorem A_pd : A.PD :=
  (pd_one.add_nonneg (rankOne_nonneg _)).smul (by norm_num)

end

theorem shift_pd : ((4:ℝ) • 1 - A).PD := by
  refine (pd_one.smul (show 0 < (5/2:ℝ) by norm_num)).mono ?_
  rw [le_sub_comm]
  let v : QCol Bool := QCol.ofFun fun _ => 1
  have h := le_norm_smul (rankOne v)
  rw [norm_rankOne, show ‖v‖^2 = 2 by norm_num [v, Matrix.frobenius_norm_sq]] at h
  refine (smul_le_smul_of_nonneg_left (add_le_add (le_refl 1) h)
    (show (0:ℝ) ≤ 1/2 by norm_num)).trans_eq ?_
  module

public theorem passive_pd : passive.PD := shift_pd.inv

theorem inv_passive : passive⁻¹ = ((4:ℝ) • 1 - A) := shift_pd.inv_inv

public theorem installed_pd : installed.PD := by
  rw [installed, block_pd_iff_right, cong_one, inv_passive, sub_sub_cancel]
  exact ⟨passive_pd, A_pd⟩

theorem active_mul :
    activeᴴ * (installed⁻¹).m * active = (A⁻¹).m := by
  let B := (A⁻¹).m
  let W := Matrix.fromRows B (-((passive⁻¹).m * B))
  have : installed.m * W = active := by
    unfold installed active W
    rw [block_m, Matrix.fromBlocks_mul_fromRows, Matrix.one_mul, Matrix.conjTranspose_one,
      Matrix.one_mul, Matrix.mul_neg, ← Matrix.mul_assoc passive.m, passive_pd.mul_inv,
      Matrix.one_mul, add_neg_cancel, inv_passive, sub_m, Matrix.sub_mul, A_pd.mul_inv]
    simp
  rw [Matrix.mul_assoc, ← this, ← Matrix.mul_assoc (installed⁻¹).m, installed_pd.inv_mul,
    Matrix.one_mul, this]
  have hadj : activeᴴ = Matrix.fromCols 1 0 := by
    ext i (j|j) : 1 <;> simp [active, Matrix.one_apply, eq_comm, apply_ite star]
  rw [hadj]; unfold W; rw [Matrix.fromCols_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero]

variable {S : QHerm Bool}

public theorem residual_pd (hS : S.PD) : (residual S).PD :=
  installed_pd.add_nonneg (cong_nonneg hS.inv.nonneg _)

public theorem det_residual (hS : S.PD) :
    (residual S).det * S.det = installed.det * (S + A⁻¹).det := by
  have he : (residual S).m = installed.m *
      (1 + ((installed⁻¹).m * active) * ((S⁻¹).m * activeᴴ)) := by
    rw [residual, add_m, cong_m, Matrix.mul_add, Matrix.mul_one]
    simp only [← Matrix.mul_assoc, installed_pd.mul_inv, Matrix.one_mul]
  unfold det
  rw [he, Matrix.qdet_mul, Matrix.qdet_one_add_mul_comm, mul_assoc,
    Matrix.mul_assoc (S⁻¹).m, ← Matrix.mul_assoc activeᴴ, active_mul,
    mul_comm _ S.m.qdet, ← Matrix.qdet_mul, Matrix.mul_add, Matrix.mul_one,
    ← Matrix.mul_assoc, hS.mul_inv, Matrix.one_mul, add_m]

theorem inv_mix (hS : S.PD) :
    (residual S)⁻¹.cong ((S⁻¹).m * activeᴴ) = S⁻¹ - resolvent S := by
  have h : (S⁻¹).m * ((A⁻¹).m * (resolvent S).m) = (S⁻¹).m - (resolvent S).m := by
    unfold resolvent
    rw [show (A⁻¹).m = (S + A⁻¹).m - S.m by rw [add_m, add_sub_cancel_left],
      Matrix.sub_mul, (hS.add A_pd.inv).mul_inv, Matrix.mul_sub, Matrix.mul_one,
      ← Matrix.mul_assoc, hS.inv_mul, Matrix.one_mul]
  have hd : (residual S).m * ((installed⁻¹).m * (active * (resolvent S).m))
      = active * (S⁻¹).m := by
    rw [residual, add_m, cong_m, Matrix.add_mul, ← Matrix.mul_assoc,
      installed_pd.mul_inv, Matrix.one_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc activeᴴ, ← Matrix.mul_assoc (activeᴴ * _), active_mul, h,
      Matrix.mul_sub, add_sub_cancel]
  apply QHerm.ext
  rw [cong_m, sub_m, Matrix.conjTranspose_mul, herm, Matrix.conjTranspose_conjTranspose,
      ← hd, Matrix.mul_assoc, ← Matrix.mul_assoc ((residual S)⁻¹).m,
      (residual_pd hS).inv_mul, Matrix.one_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc activeᴴ, ← Matrix.mul_assoc (activeᴴ * _), active_mul, h]

public theorem query_pivot (hS : S.PD) (x : QCol Bool) :
    ((residual S)⁻¹).eval (active * ((S⁻¹).m * x)) =
      (S⁻¹).eval x - (resolvent S).eval x := by
  rw [← eval_sub, ← inv_mix hS, eval_cong, Matrix.conjTranspose_mul, herm,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

@[expose] public def center : P := (3:ℝ) • 1

public theorem center_pd : center.PD := pd_one.smul (by norm_num)

theorem center_eq : resolvent center =
    (1/5 : ℝ) • (1:P) + (2/55 : ℝ) • rankOne (QCol.ofFun fun _ => 1) := by
  apply QHerm.ext
  have h := center_pd.add A_pd.inv
  apply h.isUnit.mul_left_cancel
  rw [resolvent, h.mul_inv]
  apply A_pd.isUnit.mul_left_cancel
  rw [← Matrix.mul_assoc, add_m center, Matrix.mul_add, A_pd.mul_inv]
  let J : Matrix Bool Bool ℍ := (rankOne (QCol.ofFun fun _ => 1)).m
  have hJ : J * J = (2:ℝ) • J := by
    ext i j : 1
    norm_num [J, Matrix.mul_apply, two_smul]
  simp only [A, center, smul_m, one_m, add_m, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one]
  rw [hJ]
  module

public theorem offdiag {a : ℕ} {q : P} (hq : ‖q - targetForm a center‖ ≤ a/100) :
    (a:ℝ)/40 ≤ (q false true).re := by
  have ht : ((targetForm a center) false true).re = a * (2/55 : ℝ) := by
    norm_num [targetForm, center_eq, Matrix.mul_apply]
  have h (z : ℍ) : z.re ≤ ‖z‖ := by
    simpa [Quaternion.inner_def] using real_inner_le_norm z 1
  have hh := (h _).trans (((targetForm a center) - q).m.norm_apply_le_frobenius false true)
  rw [norm_m, norm_sub_rev, sub_m, Matrix.sub_apply, Quaternion.re_sub, ht] at hh
  linarith [show (0:ℝ) ≤ a from Nat.cast_nonneg _]

public theorem targetForm_pd {a : ℕ} (hS : S.PD) (ha : 0 < a) : (targetForm a S).PD :=
  (hS.add A_pd.inv).inv.smul (by positivity)

public theorem targetMass_pos (a : ℕ) (hS : S.PD) : 0 < targetMass a S :=
  pow_pos (hS.add A_pd.inv).det_pos _

@[expose] public section

def installedMass (a : ℕ) : ℝ := (a.factorial : ℝ)^4 * installed.det ^ a

/-- Predicted prefactor before multiplying by external scales. -/
def coeff (a : ℕ) (η : ℝ) : ℝ := (η ^ a)^2 * installedMass a

def cornerS (η : ℝ) : P := η⁻¹ • 1

theorem installedMass_pos (a : ℕ) : 0 < installedMass a :=
  mul_pos (pow_pos (by exact_mod_cast Nat.factorial_pos _) _) (pow_pos installed_pd.det_pos _)

theorem coeff_pos (a : ℕ) {η : ℝ} (hη : 0 < η) : 0 < coeff a η :=
  mul_pos (by positivity) (installedMass_pos a)

theorem residualMass (a : ℕ) (η : ℝ) (hS : S.PD) :
    ((η^a)^2 * S.det^a) * ((a.factorial:ℝ)^4 * (residual S).det^a) =
      coeff a η * targetMass a S := by
  calc
    _ = (η^a)^2 * ((a.factorial:ℝ)^4 * ((residual S).det * S.det)^a) := by rw [mul_pow]; ring
    _ = _ := by rw [det_residual hS, mul_pow]; simp [coeff, installedMass, targetMass, mul_assoc]

end

theorem corner_eq (a : ℕ) {η : ℝ} (hη : 0 < η) :
    coeff a η * targetMass a (cornerS η) =
      installedMass a * (1 + η • A⁻¹).det^a := by
  rw [show 1 + η • A⁻¹ = η • (cornerS η + A⁻¹) by
    rw [smul_add, cornerS, smul_smul, mul_inv_cancel₀ hη.ne', one_smul]]
  rw [det_smul, abs_of_pos hη, Fintype.card_bool, mul_pow, pow_right_comm η]
  unfold coeff targetMass
  ring

/-- Taking η small ensures the needed lower bound at the corner. -/
public theorem exists_eta (a : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1/4 ∧
      (1-δ) * (coeff a η * targetMass a (cornerS η)) < installedMass a := by
  let g (η : ℝ) := (1-δ) * (installedMass a * (1 + η • A⁻¹).det^a)
  have hc : Continuous g := by unfold g; fun_prop
  have h₀ : g 0 < installedMass a := by
    simp only [g, zero_smul, add_zero, det_one, one_pow, mul_one]
    exact mul_lt_of_lt_one_left (installedMass_pos a) (sub_lt_self _ hδ)
  have : ∀ᶠ η in 𝓝[>] (0:ℝ), g η < installedMass a :=
    (hc.tendsto 0).mono_left nhdsWithin_le_nhds (gt_mem_nhds h₀)
  obtain ⟨η, h, h₁, h₂⟩ := (this.and (eventually_mem_set.mpr (Ioc_mem_nhdsGT (by norm_num : (0:ℝ)<1/4)))).exists
  exact ⟨_, h₁, h₂, by rw [corner_eq _ h₁]; exact h⟩

@[expose] public def design : QHerm Sites4 :=
  installed + ((10:ℝ) • (1:P)).cong active

public theorem design_pd : design.PD :=
  installed_pd.add_nonneg (cong_nonneg (smul_nonneg (by norm_num) zero_le_one) _)

/-- An active-passive or active-active edge between different sites is never required. -/
public theorem design_local (i : Bool) (j : Sites4) (h : i ≠ Sum.elim id id j) :
    design (.inl i) j = 0 := by
  cases j <;>
    simp only [Sum.elim_inl, Sum.elim_inr, id] at h <;>
    simp [design, installed, active, h, Ne.symm h]

public theorem corner_inv {η : ℝ} (hη : 0 < η) : (cornerS η)⁻¹ = η • (1:P) := by
  have hc : (cornerS η).PD := pd_one.smul (inv_pos.mpr hη)
  apply QHerm.ext
  apply hc.isUnit.mul_left_cancel
  rw [hc.mul_inv, cornerS, smul_m, smul_m, one_m, Matrix.smul_mul, Matrix.one_mul,
    inv_smul_smul₀ hη.ne']

public theorem continuous_targetMass (a : ℕ) : Continuous (targetMass a) := by
  unfold targetMass
  fun_prop

public theorem continuousAt_residual (hS : S.PD) : ContinuousAt residual S := by
  unfold residual
  have := hS.continuousAt_inv
  fun_prop

public theorem continuousAt_targetForm (a : ℕ) (hS : S.PD) :
    ContinuousAt (targetForm a) S :=
  (continuousAt_const (y := (a:ℝ))).smul (((hS.add A_pd.inv).continuousAt_inv).comp
    (f := fun s => s + A⁻¹) (by fun_prop))

end
end OAI.NumberTheory.BSD.C10.Pair
