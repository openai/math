module

public import OAI.NumberTheory.Langlands.ArchGL.Two.RankTwoBasic
public import OAI.NumberTheory.Langlands.ArchGLDefs
import OAI.NumberTheory.Langlands.ArchGL.Discrete.Moments
import OAI.NumberTheory.Langlands.ArchGL.Mira.MirabolicMain
import OAI.NumberTheory.Langlands.HilbRep.Basic
import OAI.NumberTheory.Langlands.HilbRep.SmoothComplete
import OAI.NumberTheory.Langlands.LieAlg.LieExp
import Mathlib.Analysis.LocallyConvex.Barrelled
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Discrete series embedding into principal series

Use boundary functional on the wave model.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArchGL.Discrete

open Arch Two

variable (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsArch K]

@[expose] public def chars (k : ℕ) (s : ℂ) : Fin 2 → LocalChar K :=
  ![LocalChar.arch K (k+1) (s - k/2), LocalChar.normPow K (s + k/2)]

variable {K} (hd : absDegree K = 1) (k : ℕ) (s : ℂ)

omit [IsArch K] in
private lemma half (x : Kˣ) :
    (LocalChar.normPow K (k/2) x : ℂ) = (Real.sqrt (modulus K x) : ℂ)^k := by
  have hx : 0 < (modulus K x : ℝ) := by
    rw [coe_modulus]
    exact pow_pos (norm_pos_iff.mpr x.ne_zero) _
  rw [LocalChar.coe_normPow, div_mul_eq_mul_div, mul_div_assoc, Complex.exp_nat_mul]
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx]
  push_cast
  ring_nf

private lemma mod_real (x : K) :
    (modulus K x : ℝ) = |toReal hd x| := by
  rw [coe_modulus, hd, pow_one, ← Real.norm_eq_abs,
    (isometry_toReal hd).norm_map_of_map_zero (map_zero _)]

private lemma phase (x : Kˣ) :
    (LocalChar.phase K x : ℂ) = (modulus K x : ℝ) / (toReal hd x : ℂ) := by
  have he : archEmb K x = (toReal hd x : ℂ) := by
    rw [← archEmb_realHom K, ← toReal_symm hd, RingEquiv.symm_apply_apply]
  rw [LocalChar.coe_phase, he, ← show (modulus K x : ℝ) = ‖(x : K)‖ from by
    rw [coe_modulus, hd, pow_one], mod_real hd]
  norm_cast
  rcases le_total 0 (toReal hd x) with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, div_neg, neg_div]

private lemma mult_chars (a d : Kˣ) :
    mult (chars K k s) a d = (LocalChar.normPow K s (a*d) : ℂ) *
      (((Real.sqrt (modulus K a) * Real.sqrt (modulus K d)) : ℂ) / toReal hd a)^(k+1) := by
  simp only [mult, chars, Matrix.cons_val_zero, Matrix.cons_val_one, LocalChar.arch,
    sub_eq_add_neg, LocalChar.normPow_add, LocalChar.normPow_neg]
  rw [map_mul]
  rw [Real.sqrt_div (by positivity), Complex.ofReal_div]
  simp only [ContinuousMonoidHom.mul_apply, ContinuousMonoidHom.inv_apply,
    ContinuousMonoidHom.zpow_apply, Units.val_mul, Units.val_inv_eq_inv_val,
    Units.val_zpow_eq_zpow_val, phase hd, half]
  rw [← Int.natCast_succ, zpow_natCast]
  have hx : 0 < (modulus K a : ℝ) := by rw [mod_real hd]; simp
  have he : ((modulus K a : ℝ) : ℂ) = (Real.sqrt (modulus K a) : ℂ)^2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hx.le]
  rw [he]
  have : (Real.sqrt (modulus K a) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hx).ne'
  simp only [div_pow, mul_pow, pow_succ]
  field_simp
  simp

private lemma of_smul {v : H} (c : ℂˣ) (h : FiniteWeight k ((c:ℂ) • v)) :
    FiniteWeight k v := by
  unfold FiniteWeight at *
  refine (h.const_mul (c:ℂ)⁻¹).congr ?_
  filter_upwards [MeasureTheory.Lp.coeFn_smul (c:ℂ) v] with x hx
  rw [hx, Pi.smul_apply, smul_eq_mul, mul_left_comm, inv_mul_cancel_left₀ c.ne_zero]

private def U : Multiplicative ℝ →ₜ* MGL 2 K where
  toFun t := (toRealC hd).mgl.symm (upper t.toAdd)
  map_one' := by simp
  map_mul' _ _ := by simp [upper_add]
  continuous_toFun := by
    have h : Continuous (upper (R := ℝ)) := MGL.continuous_root (by decide)
    exact (toRealC hd).mgl.symm.continuous.comp
      (show Continuous (fun t : Multiplicative ℝ => upper t.toAdd) from h)

section
variable (π : HilbRep (MGL 2 K)) (E : π ≃ₗᵢ[ℂ] H)
  (he : ∀ g v, E (π.ρ g v) =
    (LocalChar.normPow K s (MGL.det g) : ℂ) • (rep k).ρ ((toRealC hd).mgl g) (E v))

include he

private lemma act_U (t : ℝ) (v : π) :
    E (π.ρ (U hd (.ofAdd t)) v) = (rep k).ρ (upper t) (E v) := by
  have hg : (toRealC hd).mgl (U hd (.ofAdd t)) = upper t :=
    (toRealC hd).mgl.apply_symm_apply _
  have h1 := congrArg MGL.det hg
  rw [ContinuousRingEquiv.det_mgl, upper_det, map_eq_one_iff _ (toRealC hd).units.injective] at h1
  rw [he, hg, h1]
  simp

open scoped ContDiff InnerProductSpace

private lemma finite (v : π.Smooth) : FiniteWeight k (E v.val) := by
  obtain ⟨X,hX⟩ := LieAlg.exists_exp_smul (U hd)
  apply finiteWeight
  have h : ContDiff ℝ ∞ (fun t : ℝ => E (π.ρ (1 * LieAlg.exp (t • X)) v.val)) :=
    (E.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ).contDiff.comp
      ((v.property 1).comp (contDiff_id.smul contDiff_const))
  convert h using 1
  funext t
  rw [one_mul, ← hX, act_U hd k s π E he, ← rho_mir, torus_one, mul_one]

private lemma functional :
    ∃ L : π.Smooth →L[ℂ] ℂ, ∀ v, L v = boundary k (E v.val) := by
  obtain ⟨P,hP⟩ := boundary_limit k
  let F := E.toLinearIsometry.toContinuousLinearMap.comp π.sVal
  let A := fun n => (InnerProductSpace.toDual ℂ H (P n)).comp F
  have h : Filter.Tendsto (fun n v => A n v) Filter.atTop
      (nhds (fun v => boundary k (E v.val))) :=
    tendsto_pi_nhds.mpr fun v => hP _ (finite hd k s π E he v)
  exact ⟨continuousLinearMapOfTendsto A h, fun _ => rfl⟩

private lemma covariant (p) (a d) (hp : Tri p a d) (v : π.Smooth) :
    boundary k (E (π.sρ p v).val) = mult (chars K k s) a d * boundary k (E v.val) := by
  let g := (toRealC hd).mgl p
  have hg : g 0 1 = 0 := by
    change toReal hd (p 0 1) = _
    rw [hp.zero, map_zero]
  have hga : g 0 0 = toReal hd a := congrArg (toReal hd) hp.top
  have hD : D g = toReal hd a * toReal hd d := by
    rw [D_formula, hga, hg, zero_mul, sub_zero, show g 1 1 = toReal hd d from
      congrArg (toReal hd) hp.bot]
  have hv := finite hd k s π E he v
  have hv' := finite hd k s π E he (π.sρ p v)
  rw [HilbRep.val_sρ, he] at hv' ⊢
  rw [boundary_smul, boundary_lower k hg hv (of_smul k _ hv'), ← mul_assoc,
    mult_chars hd, hp.det, hD, hga, abs_mul, Real.sqrt_mul (abs_nonneg _),
    ← mod_real hd, ← mod_real hd, Complex.ofReal_mul]

private lemma embed [HasArchInd] :
    ∃ T : π.Smooth →L[ℂ] (principal (chars K k s)).Smooth,
      (∀ g v, T (π.sρ g v) = (principal (chars K k s)).sρ g (T v)) ∧ Function.Injective T := by
  obtain ⟨L,hL⟩ := functional hd k s π E he
  obtain ⟨T,hT,hv⟩ := frobenius (chars K k s) π L (by
    simp only [hL]
    exact covariant hd k s π E he)
  refine ⟨T,hT, (injective_iff_map_eq_zero T).mpr fun v h => HilbRep.Smooth.ext ?_⟩
  apply E.injective
  rw [HilbRep.Smooth.val_zero, map_zero]
  refine boundary_zero_test _ _ (finite hd k s π E he v) (fun t => ?_)
  rw [← act_U hd k s π E he, ← HilbRep.val_sρ, ← hL, ← hv, hT, h, map_zero, map_zero]

end

include hd in
public lemma embed_plane [HasArchInd] (j : ℕ+) :
    let π : HilbRep (MGL 2 K) := (ArchBlock.plane j s).rep K
    ∃ T : π.Smooth →L[ℂ] (principal (chars K j s)).Smooth,
      (∀ g v, T (π.sρ g v) = (principal (chars K j s)).sρ g (T v)) ∧ Function.Injective T := by
  rw [rep_plane j s hd]
  obtain ⟨E,hE⟩ := (Mira.wave hd j (LocalChar.normPow K s)).symm
  exact embed hd j s _ E hE

end OAI.NumberTheory.Langlands.ArchGL.Discrete
