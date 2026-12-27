module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Sum
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Prism.Series
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Entire

/-!
# The reference specialization

In particular, recover the L-value analytically by simplifying the spin
series at the two labels at level 4.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Prism

open Common _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star Complex Filter Topology
open Nat (Primes)

theorem entireL_spin [Palette] {d : ℕ} [NeZero d] (hd : gConductor = d) :
    refE.entireL = spinSeries (d := d) 1 := by
  refine refE.entireL_eq_of (diff_spin (dvd_of_eq hd) _) fun s hs =>
    (refE.hasSum_an hs).unique ?_ |>.symm
  have h := tw_sum (d := d) 1 s _ (sum_spin (dvd_of_eq hd) 1 hs)
  refine h.congr_fun fun n => ?_
  by_cases u : IsUnit (n : ZMod d)
  · obtain ⟨a,e⟩ := u
    rw [← e,MulChar.ofUnitHom_coe]
    simp
  · rw [ZMod.isUnit_iff_coprime, ← hd] at u
    have : IsEmpty {a // IsMain a ∧ gNorm a = n} :=
      ⟨fun a => u (a.property.2 ▸ a.property.1.coprime)⟩
    rw [← (an_gauss n).tsum_eq]
    simp

/-- Trace of the derivative in a fiber of two points. -/
theorem pair_trace [Palette] {u : Gauss ℤ} (nu : gNorm u = 2)
    {P Q R : Points} (dif : P ≠ Q) (p : cmC u P = R) (q : cmC u Q = R) (hr : R ≠ 0) :
    mirror.S P 1 + mirror.S Q 1 = gArch u * mirror.S R 1 := by
  classical
  have hu : u ≠ 0 := by intro e; simp [e] at nu
  have ep : stack hu R = {P,Q} := by
    apply Eq.symm
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · simp [Finset.subset_iff,mem_stack,p,q]
    · simp [(stack_trace hu hr).1,nu,dif]
  have often (z : ℂ) (n : cmC u (mirror.p z + P) ≠ 0) :
      mirror.view mirror.g P z =
      mirror.view mirror.g R (gArch u * z) - mirror.view mirror.g Q z := by
    rw [map_add,p,add_comm] at n
    have e := (stack_trace_shift hu _ _ n).2
    rw [ep,Finset.sum_pair dif] at e
    unfold Glass.view
    rw [show mirror.p = wave from rfl,← cmC_wave]
    rw [eq_sub_iff_add_eq,add_comm _ P,add_comm _ Q,add_comm _ R]
    exact e
  have r := (mirror.g_first (nz (v := u) (p.symm ▸ hr))).agree
    (((mirror.g_first hr).comp (gArch u)).sub (mirror.g_first (nz (v := u) (q.symm ▸ hr))))
    ((locally hu (p.symm ▸ hr)).mono often)
  linear_combination -r

open scoped West

private abbrev D₀ : Points := D 1 ℂ
private abbrev T : Points := refE.mapPts qbarComplex tip
private def u : Gauss ℤ := 1 - gI

private lemma T_ne : T ≠ 0 :=
  (map_eq_zero_iff _ (refE.mapPts_injective _)).not.mpr tip_ne

private lemma derivative_T :
    Omega * dbevel D₀ T = -4 * mirror.S T 1 := by
  have tt : T + T = D₀ := by rw [T,← map_add,dup_tip,map_D]
  have dd : -D₀ = D₀ := neg_eq_of_add_eq_zero_left dup_D
  have d : T + D₀ = -T := by
    rw [← add_eq_zero_iff_eq_neg,add_right_comm,tt]
    exact dup_D
  have d' : T - D₀ = -T := by rw [sub_eq_add_neg,dd,d]
  have c : Clear D₀ T := ⟨T_ne, by rw [d]; simpa using T_ne, by rw [d']; simpa using T_ne⟩
  rw [dbevel_S (D_ne _ _) c, pass,d,d',mirror.S_neg T_ne]
  ring

private lemma dnorm : ‖dbevel D₀ T‖^2 = 8 := by
  have s : x T^2 = -1 := by rw [T,x_mapPts,← map_pow,sq_x_tip]; simp
  have n : ‖x T‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← norm_pow,s]
    simp
  rw [dbevel,bevel,x_D,sub_zero,norm_div,n,div_one,norm_mul,mul_pow,← norm_pow (y T),eqnE]
  push_cast
  rw [show x T ^ 3 - 1^2 * x T = -2 * x T by linear_combination x T * s, norm_mul, n]
  norm_num

private lemma nu : gNorm u = 2 := by
  rw [← Int.ofNat_inj,gNorm_ref]; norm_num [u]

private lemma value_pair (a : Paint 4) (ha : a ≠ 1)
    (e : gCast _ (1 + gF) = a.val.val) (pair : Finset.univ = {1,a}) :
    4 * refE.entireL 1 = gArch u * mirror.S T 1 := by
  rw [entireL_spin gConductor_ref]
  convert! (spin_one (d := 4) 1).trans ?_ using 1
  rw [pair,Finset.sum_pair ha.symm]
  simp only [MonoidHom.one_apply,one_mul]
  have s : gCast (ZMod 4) (u*gF) = 0 := by
    rw [mul_comm,u,gF_axis,map_ofNat]
    ext <;> decide
  refine pair_trace nu (fun h => ha (badge_injective ((refE.mapPts_injective _) h.symm))) ?_ ?_ T_ne
  · rw [mark,badge,← map_cm,cm_tor]
    erw [mul_one]; rfl
  · rw [mark,badge,← map_cm,cm_tor,← e,← map_mul,mul_add,mul_one,map_add,s,add_zero]
    rfl

theorem norm_impl_ref : ‖refE.entireL 1‖ = Omega / 4 := by
  obtain ⟨a,ha,e,pair⟩ := pair_paint
  have w := congrArg (fun x => ‖x‖^2) (value_pair a ha e pair)
  have t := congrArg (fun x => ‖x‖^2) derivative_T
  simp only [norm_mul,mul_pow,dnorm,gNorm_arch,nu,norm_neg,Complex.norm_ofNat,norm_real,
    Real.norm_of_nonneg Omega_pos.le] at w t
  push_cast at w
  apply (sq_eq_sq₀ (norm_nonneg _) (div_nonneg Omega_pos.le (by norm_num))).mp
  linear_combination w/16 - t/128

theorem deriv_formula_impl (p : Primes) (hp : p.val ≠ 2)
    (ξ : GLabel p.val →* ℂ) (hξ : ξ ≠ 1) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      (∀ s : ℂ, 1 < s.re → HasProd
        (fun v : {v // v ∉ rayS p} =>
          (1 - ξ (ray p v.val.arithFrob) / (v.val.q : ℂ)^s)⁻¹) (F s)) ∧
      F 0 = 0 ∧
      ∀ (u : Gauss ℤ), Mild u →
      ∀ a : Paint (4*p.val), gCast _ u = a.val.val →
        ∑ b : Paint (4*p.val),
          ξ (pour p b) * (2 * Real.log ‖qbarComplex (thetaQ u (badge b))‖ : ℂ) =
          ((gNorm u : ℂ) - (ξ (pour p a))⁻¹) * deriv F 0 := by
  let χ := ξ.comp (pour p)
  have surj : Function.Surjective (pour p) := pour_surjective hp
  have n : χ ≠ 1 := by
    intro e
    refine hξ (MonoidHom.ext fun x => ?_)
    obtain ⟨b,rfl⟩ := surj x
    exact DFunLike.congr_fun e b
  have d : gConductor ∣ 4*p.val := by rw [gConductor_ref]; simp
  exact ⟨_,diff_flat d χ n,fun s h => ray_euler ξ s _ h (sum_flat d χ h),
    flat_zero χ,fun _ hu a ha => log_flat d χ hu a ha⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Prism
