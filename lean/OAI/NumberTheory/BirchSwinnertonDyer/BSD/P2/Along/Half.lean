module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Along.Spec
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plateau
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass

/-!
# Identity-color tube, in half densities
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Along

open Filter Topology
open scoped Classical

open Real Set

structure Fine (F : Level) (δ z h : ℝ) (p : Seam) : Prop where
  pos : 0 < δ
  small : δ ≤ 1/100
  z_pos : 0 < z
  z_le : z ≤ δ
  height_pos : 0 < h
  height_le : h ≤ δ
  nonneg : 0 ≤ p
  level : p.AtLevel F
  support (x : TimeAxis) : p x ≠ 0 → |x.t| ≤ δ/2 ∧ F.res x.g = 1
  self : p.transpose = p
  mu : p.mu = z
  energy : p.energy ≤ δ * z
  sup (x) : p x ≤ 2*h
  plateau (x : TimeAxis) : |x.t| ≤ (1-δ)*δ/2 → F.res x.g = 1 →
    exp (-δ/2) * (F.degree * z / δ) ≤ p x

variable {F : Level} {δ : ℝ}
open Seam

-- Also used to compare times in the finite-place calculation.
lemma exp_lt_two (hδ : 0 < δ) (h : δ ≤ 1/100) : exp δ < 2 := by
  refine (exp_bound_div_one_sub_of_interval' hδ (by linarith)).trans ?_
  rw [div_lt_iff₀ (by linarith)]
  linarith

private lemma shape (F : Level) (hδ : 0 < δ) (small : δ ≤ 1/100) :
    ∃ p : Seam, 0 ≤ p ∧ p.AtLevel F ∧
      (∀ x, p x ≠ 0 → |x.t| ≤ δ/2 ∧ F.res x.g = 1) ∧
      p.transpose = p ∧ 0 < p.mu ∧
      (∀ x, p x ≤ 2) ∧
      ∀ (x : TimeAxis), |x.t| ≤ (1-δ)*δ/2 → F.res x.g = 1 →
        exp (-δ/2) * (F.degree * p.mu / δ) ≤ p x := by
  let d := δ/2
  let r := (1-δ)*δ/2
  have hr : 0 < r := half_pos (mul_pos (by linarith) hδ)
  have rd : r < d := by unfold r d; nlinarith
  have deg : 0 < (F.degree : ℝ) := by exact_mod_cast F.degree_pos

  let q := colPlateau F 1 (-d) (-r) r d
  have ql : q.AtLevel F := colPlateau_atLevel ..
  have qn : 0 ≤ q := colPlateau_nonneg _ _ _ _ _ _
  have even (x : TimeAxis) : q x⁻¹ = q x := by
    simp [q,trPlateau,mul_comm]
  have support (x) (hx : q x ≠ 0) : |x.t| ≤ δ/2 ∧ F.res x.g = 1 :=
    ⟨(abs_lt.mpr (colPlateau_support hx).1).le,
     (colPlateau_support hx).2⟩
  have pos : 0 < q.mu := by
    rw [colPlateau_mu]
    exact div_pos (lt_of_lt_of_le (by linarith) (le_plateau_mu (neg_lt_neg rd) rd)) deg
  have mass : F.degree * q.mu ≤ δ := by
    rw [colPlateau_mu, mul_div_cancel₀ _ deg.ne']
    exact (plateau_mu_le (by linarith) ..).trans (by unfold d; linarith)

  let f (x : TimeAxis) := exp (-x.t/2) * q x
  have level : Function.FactorsThrough f F.resTime := by
    intro x y h
    have ht : x.t = y.t := by simpa using congrArg TimeType.t h
    dsimp only [f]; rw [ht,ql h]
  let p := ofCompact f ⟨_,level⟩
    (fun g => ContDiff.mul (show ContDiff _ _ (fun t : ℝ => exp (-t/2)) by fun_prop)
      (q.smooth.contDiff g))
    ⟨_,fun _ h => (support _ (right_ne_zero_of_mul h)).1⟩
  have sandwich (x) : exp (-δ/4) * q x ≤ p x ∧ p x ≤ exp (δ/4) * q x := by
    change _ ≤ f x ∧ f x ≤ _
    by_cases e : q x = 0
    · simp [f,e]
    have := abs_le.mp (support x e).1
    constructor <;> exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith)) (qn x)
  have lo : exp (-δ/4) * q.mu ≤ p.mu := by
    rw [← Profile.mu_smul]
    exact Profile.mu_mono fun x => (sandwich x).1
  have hi : p.mu ≤ exp (δ/4) * q.mu := by
    rw [← Profile.mu_smul]
    exact Profile.mu_mono fun x => (sandwich x).2

  refine ⟨p,fun x => mul_nonneg (exp_pos _).le (qn x), level,
    fun _ h => support _ (right_ne_zero_of_mul h), ?_, lt_of_lt_of_le (by positivity) lo, ?_, ?_⟩
  · refine Seam.ext fun x => ?_
    rw [toProfile_transpose, Profile.transpose_apply]
    change x.R⁻¹ * f x⁻¹ = f x
    unfold f
    rw [even,TimeType.inv_t, TimeType.R, ← exp_neg, ← mul_assoc, ← exp_add]
    ring_nf
  · intro x
    have qx : q x ≤ 1 := by
      rw [colPlateau_apply]; split
      · exact trPlateau.le_one ..
      · norm_num
    exact (sandwich x).2.trans ((mul_le_of_le_one_right (exp_pos _).le qx).trans
      (exp_lt_two (by positivity) (by linarith)).le)
  · intro x hx e
    have qx : q x = 1 := by
      rw [colPlateau_apply, _root_.ite_eq_left e]
      exact trPlateau.one (neg_lt_neg rd) rd (abs_le.mp hx)
    have hi' : F.degree * p.mu / δ ≤ exp (δ/4) := by
      rw [div_le_iff₀ hδ]
      refine (mul_le_mul_of_nonneg_left hi deg.le).trans ?_
      rw [mul_left_comm]
      gcongr
    refine le_trans ?_ (sandwich x).1
    rw [qx,mul_one]
    refine (mul_le_mul_of_nonneg_left hi' (exp_pos _).le).trans ?_
    rw [← exp_add, exp_le_exp]
    linarith

private lemma exists_fine (F : Level) (hδ : 0 < δ) (small : δ ≤ 1/100) :
    ∀ᶠ z in 𝓝[>] (0:ℝ), ∃ h p, Fine F δ z h p := by
  obtain ⟨p,hp,lev,supp,e,pos,hi,lo⟩ := shape F hδ small
  have sy : Tendsto (fun z => z / p.mu) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from
      tendsto_id.mono_left nhdsWithin_le_nhds).div_const p.mu)
  filter_upwards [Ioc_mem_nhdsGT hδ, sy.eventually (ge_mem_nhds hδ),
    (sy.mul_const p.energy).eventually (ge_mem_nhds
      (show 0 * p.energy < δ * p.mu by rw [zero_mul]; positivity))] with z hz hy cost
  let h := z / p.mu
  have hh : 0 < h := div_pos hz.1 pos
  have mass : h * p.mu = z := div_mul_cancel₀ _ pos.ne'
  refine ⟨h,h • p,hδ,small,hz.1,hz.2,hh,hy,smul_nonneg hh.le hp,
    lev.smul _, fun _ hn => supp _ (right_ne_zero_of_mul hn), ?_,
    (p.mu_smul _).trans mass, ?_, ?_, ?_⟩
  · apply toProfile_injective
    rw [toProfile_transpose, toProfile_smul, Profile.transpose_smul, ← toProfile_transpose, e]
  · rw [toProfile_smul, Profile.energy_smul, sq, mul_assoc, ← mass, mul_left_comm δ]
    exact mul_le_mul_of_nonneg_left cost hh.le
  · intro x
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hi x) hh.le
  · intro x hx eq
    rw [← mass]
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left (lo x hx eq) hh.le)

theorem fine_tube :
    ∃ (T : TubeSeq) (F : ℕ → Level) (d h : ℕ → ℝ),
      Tendsto F atTop atTop ∧ Tendsto d atTop (𝓝 0) ∧
        ∀ n, Fine (F n) (d n) (T.z n) (h n) (T.edge n) := by
  obtain ⟨F,_,cof⟩ := exists_seq_monotone_tendsto_atTop_atTop Level
  let d (n : ℕ) := 1 / ((n:ℝ)+100)
  have lim : Tendsto d atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have dp (n) : 0 < d n := by unfold d; positivity
  have small (n) : d n ≤ 1/100 := by unfold d; gcongr; simp
  choose z h p fine using fun n => (exists_fine (F n) (dp n) (small n)).exists
  refine ⟨⟨z,p,fun n => (fine n).z_pos, ?_, fun n => (fine n).nonneg,
    fun n => ⟨_,fun x hx => ((fine n).support x hx).1⟩⟩, F,d,h,cof,lim,fine⟩
  exact squeeze_zero (fun n => (fine n).z_pos.le) (fun n => (fine n).z_le) lim

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Along
