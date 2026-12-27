module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Kite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.Gross
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.Indep
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Symbol.Lasso
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Note
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Symbol.Backed

/-!
# Regulator lines

Using a couple basis of strict classes.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open P4 P6 SampleSeed Patch
open scoped _root_.Matrix

variable {E : EC ℚ} {n : ℕ} {y : E.cofShape → ℤ}
variable {R : Symbol (E.cof.shift n)}

theorem line_prop (hn : 0 < n) (hb : R.Backed) (hk : R.BK) (hne : star R.arch ≠ R.arch)
    {X : Symbol (E.cof.shift n)} (hx : X.Backed) (hxk : X.BK) :
    ∃ (a : ℚ) (w : E.cofShape → ℚ),
      (E.cof.shift n).conj.castInt ℚ *ᵥ w = w ∧ X = a • R + Symbol.loop _ w := by
  obtain ⟨y,hy⟩ := E.exists_vane (neg_one_pow_eq_or _ n)
  obtain ⟨r,hr⟩ := (ell E).generate n _ hn (hy.couple_backed hb) (couple_bk hk)
    ((hy.couple_test hb).mpr hne) ⟨_, ell_frost E n hn ⟨2,Nat.prime_two⟩⟩ hx hxk
  refine ⟨r (E.scope 1), r (E.scope 0) • (fun i => (y i : ℚ)),?_,?_⟩
  · erw [Matrix.mulVec_smul, (shift_fixed hy ℚ _).mpr (hy.cast ℚ)]
    rfl
  · rw [Symbol.loop_smul,add_comm]
    erw [← E.scope.sum_comp, Fin.sum_univ_two, couple_scope, couple_scope] at hr
    exact hr

private lemma brace_star (hy : E.Vane ((-1)^n) y)
    {x : E.cofShape → ℂ} (hx : (E.cof.shift n).conj.castInt ℂ *ᵥ x = star x) :
    (starRingEnd ℂ) (E.brace (fun i => (y i : ℂ)) x) =
      - E.brace (fun i => (y i : ℂ)) x := by
  have h : (E.cof.shift n).conj.castInt ℂ *ᵥ star x = x := by
    funext i
    simpa [Matrix.mulVec, dotProduct] using congrArg star (congrFun hx i)
  rw [map_brace, Function.comp_def]
  simp only [map_intCast]
  apply eq_neg_of_add_eq_zero_left
  change E.brace _ (star x) + _ = _
  rw [← brace_add_right, ← hy.fixed_shift, Matrix.mulVec_add, h, hx, add_comm]

theorem line_arch (hb : R.Backed) (hne : star R.arch ≠ R.arch)
    (x : E.cofShape → ℂ) (hx : (E.cof.shift n).conj.castInt ℂ *ᵥ x = star x) :
    ∃! a : ℝ, star (x - (a : ℂ) • R.arch) = x - (a : ℂ) • R.arch := by
  obtain ⟨y,hy⟩ := E.exists_vane (neg_one_pow_eq_or _ n)
  let f := E.brace (fun i => (y i : ℂ))
  have hd : f R.arch ≠ 0 := by rwa [ne_eq, ← hy.fixed_shift, hb.arch_real]
  have e (a : ℝ) : star (x - (a : ℂ) • R.arch) = x - (a : ℂ) • R.arch ↔
      f x / f R.arch = (a : ℂ) := by
    have h : (E.cof.shift n).conj.castInt ℂ *ᵥ (x - (a : ℂ) • R.arch) = star (x - (a : ℂ) • R.arch) := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hx, hb.arch_real, star_sub, star_smul]
      simp
    rw [← h, hy.fixed_shift, sub_eq_add_neg, ← neg_smul,
      brace_add_right, brace_smul_right, neg_mul, ← sub_eq_add_neg, sub_eq_zero,
      div_eq_iff hd]
  simp_rw [e]
  have h : (starRingEnd ℂ) (f x / f R.arch) = f x / f R.arch := by
    rw [map_div₀, brace_star hy hx, brace_star hy hb.arch_real, neg_div_neg_eq]
  obtain ⟨a,ha⟩ := Complex.conj_eq_iff_real.mp h
  exact ⟨a,ha,fun _ e => Complex.ofReal_injective (e.symm.trans ha)⟩

variable {p : Nat.Primes}

/-- Strict lift, over any field of characteristic zero. -/
private lemma strict_lift {K : Type} [Field K] [CharZero K] (M : CRep K (GalAbs ℚ))
    (z : Γ → M) (hz : z ∈ M.cocycles) :
    ∃ w, z - (M.coboundary w : Γ → M) ∈ M.PrAbs := by
  let w := -((2 : K)⁻¹ • z qbarConj)
  refine ⟨w, M.cocycles.sub_mem hz (M.coboundary w).property, ?_⟩
  have h := hz.2 qbarConj qbarConj
  have h1 : z 1 = 0 := CRep.Z1.one ⟨z,hz⟩
  rw [qbarConj_mul_qbarConj, h1] at h
  have : M.ρ qbarConj (z qbarConj) = - z qbarConj := eq_neg_of_add_eq_zero_right h.symm
  change z qbarConj - (M.ρ qbarConj w - w) = 0
  dsimp only [w]
  rw [map_neg, map_smul, this, smul_neg, neg_neg, sub_neg_eq_add, ← two_smul K,
    smul_smul, mul_inv_cancel₀ (by norm_num), one_smul, sub_self]

variable (hn : 0 < n) (hb : R.Backed) (hk : R.BK) (hne : star R.arch ≠ R.arch)
include hn hb hk hne

private lemma spans (hy : E.Vane ((-1)^n) y) :
    Submodule.span ℚ_[p] (Set.range fun i => (E.couple y n R i).z p) = (E.cof.shift n).pool p := by
  have hf : Module.Finite ℚ_[p] ((E.cof.shift n).pool p) := (ell E).finite_pool n hn p
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨i,rfl⟩
    exact (hy.couple_backed hb i).mem_pool (couple_bk hk i) p
  · rw [finrank_span_eq_card (hy.couple_li hn hb hk hne p)]
    exact (((ell E).ready_iff_rank n hn p).mp (ell_frost E n hn p)).symm

private lemma coeff_unique (a b : ℚ_[p])
    (c : Coin ((E.cof.shift n).actQ p) (a • R.z p) (b • R.z p)) :
    a = b := by
  by_contra h
  have d := (c.sub (Coin.refl (b • R.z p))).smul (a-b)⁻¹
  rw [← sub_smul, sub_self, smul_zero, inv_smul_smul₀ (sub_ne_zero.mpr h)] at d
  exact z_nonsplit hn hb hk hne p d

private lemma line_strict (z : Γ → E.cofShape → ℚ_[p])
    (hz : z ∈ (E.cof.shift n).pool p) :
    ∃ a : ℚ_[p], Coin ((E.cof.shift n).actQ p) z (a • R.z p) := by
  obtain ⟨y,hy⟩ := E.exists_vane (neg_one_pow_eq_or _ n)
  rw [← spans hn hb hk hne hy, Submodule.mem_span_range_iff_exists_fun] at hz
  obtain ⟨c,rfl⟩ := hz
  erw [← E.scope.sum_comp, Fin.sum_univ_two, couple_scope, couple_scope]
  refine ⟨c (E.scope 1), c (E.scope 0) • (fun i => (y i : ℚ_[p])), ?_⟩
  erw [post_smul_ring, ← E.beat_z y n p, add_comm]
  rfl

theorem line_finite (z : Γ → E.cofShape → ℚ_[p]) (hz : Continuous z)
    (hc : ∀ g h, z (g*h) = z g + (E.cof.shift n).actQ p g *ᵥ z h)
    (hkz : z ∈ (E.cof.shift n).dwells p) :
    ∃! a : ℚ_[p], ∃ w, ∀ g, z g - a • R.z p g = (E.cof.shift n).actQ p g *ᵥ w - w := by
  let ρ := (E.cof.shift n).actQ p
  obtain ⟨w,hw⟩ := strict_lift ((E.cof.shift n).matRep p).V z ⟨hz,hc⟩
  have hs : z - post ρ w ∈ (E.cof.shift n).pool p :=
    ⟨hw, Submodule.sub_mem _ hkz (post_dwells _ _ _)⟩
  obtain ⟨a,ha⟩ := line_strict hn hb hk hne _ hs
  have ha : Coin ρ z (a • R.z p) := Coin.trans ⟨w, (sub_add_cancel ..).symm⟩ ha
  refine ⟨a, ?_, ?_⟩
  · obtain ⟨u,hu⟩ := ha
    refine ⟨u, fun g => ?_⟩
    rw [hu, Pi.add_apply, Pi.smul_apply, add_sub_cancel_left, post, act_eq]
  · rintro b ⟨v,hv⟩
    have c : Coin ρ z (b • R.z p) := by
      refine ⟨v, funext fun g => ?_⟩
      rw [Pi.add_apply, Pi.smul_apply, post, act_eq, ← hv, add_sub_cancel]
    exact coeff_unique hn hb hk hne _ _ (c.symm.trans ha)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
