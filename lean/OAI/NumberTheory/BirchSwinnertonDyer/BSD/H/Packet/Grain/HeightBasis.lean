module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Grain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model.Shade
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Grain.Reduction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Conjugate
import Mathlib.Analysis.Polynomial.CauchyBound

@[expose] public section
noncomputable section

/-!
Generators of bounded P2 height give an integral basis with controlled conditioning
(`Grain.of_generators`). We bound all minpoly coefficients by a common pole,
also controlling the least common denominator via its reciprocal lying
in their ℤ-span. This gives small integral generating elements. Finish by
determinant reduction.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Grain

open NumberField P2 Real Polynomial

private lemma denominator {f : ℚ[X]} (hf : f.Monic) {P : Pole} (hP : 0 ≤ P)
    (h : ∀ i, P.Fits (f.coeff i)) :
    ∃ n : ℤ, n ≠ 0 ∧ |(n : ℝ)| ≤ exp P.width ∧ ∀ i, ∃ z : ℤ, (z : ℚ) = f.coeff i * n := by
  let S := Submodule.span ℤ (Set.range f.coeff)
  have mem i : f.coeff i ∈ S := Submodule.subset_span (Set.mem_range_self i)
  have : Module.Finite ℤ S := Module.Finite.iff_fg.mpr (Submodule.fg_span f.finite_range_coeff)
  have : S.IsPrincipal := by
    apply S.rank_le_one_iff_isPrincipal.mp (S.rank_le.trans ?_)
    rw [← IsLocalization.rank_eq ℚ (nonZeroDivisors ℤ) le_rfl]
    simp
  obtain ⟨g,hg⟩ := Submodule.IsPrincipal.principal S
  have one : (1 : ℚ) ∈ S := hf.coeff_natDegree ▸ mem _
  obtain ⟨n,hn⟩ := Submodule.mem_span_singleton.mp (hg.le one)
  rw [zsmul_eq_mul] at hn
  have ne : n ≠ 0 := by rintro rfl; simp at hn
  have gi : g = (n : ℚ)⁻¹ := eq_inv_of_mul_eq_one_right hn
  have pg : P.Fits g := by
    intro x
    by_cases hx : x.IsArch
    · rw [hx.abs_ratCast,gi]
      push_cast
      rw [abs_inv]
      exact (inv_le_one_of_one_le₀ (by exact_mod_cast Int.one_le_abs ne)).trans
        (one_le_exp (hP _))
    · suffices ∀ q ∈ S, x.abs q ≤ exp (P (.inl x)) from
        this g (hg.ge (Submodule.mem_span_singleton_self _))
      intro q hq
      induction hq using Submodule.span_induction with
      | mem q hq => obtain ⟨i,rfl⟩ := hq; exact h i x
      | zero => simp [exp_nonneg]
      | add q r _ _ a b =>
        rw [Rat.cast_add]
        exact (AbsPlace.nonarch hx ..).trans (max_le a b)
      | smul z q _ a =>
        rw [zsmul_eq_mul,Rat.cast_mul,Rat.cast_intCast,map_mul]
        exact (mul_le_of_le_one_left (x.abs.nonneg _) (AbsPlace.abs_intCast_le_one hx _)).trans a
  refine ⟨n,ne,?_,fun i => ?_⟩
  · apply (log_le_iff_le_exp (by positivity)).mp
    simpa [gi] using pg.hgt_le hP
  · obtain ⟨z,hz⟩ := Submodule.mem_span_singleton.mp (hg.le (mem i))
    exact ⟨z,by rw [← hz,zsmul_eq_mul,mul_assoc,mul_comm g,hn,mul_one]⟩

open Pole in
private lemma arch {P : Pole} (hP : 0 ≤ P) {q : ℚ} (h : P.Fits q) :
    |(q : ℝ)| ≤ exp P.width := by
  obtain rfl|ne := eq_or_ne q 0
  · simp [exp_nonneg]
  have hz : 0 < |(q : ℝ)| := by positivity
  apply (log_le_iff_le_exp hz).mp
  have : log |(q : ℝ)| • H ≤ P := by
    rintro (x|z)
    · rw [smul_apply,H_inl]
      split
      · rename_i hx
        simpa only [mul_one,log_le_iff_le_exp hz,hx.abs_ratCast] using h x
      · rw [mul_zero]
        exact hP _
    · simpa [H] using hP (.inr z)
  simpa using width_le_width this

variable {K : IntermediateField ℚ Qbar}

private lemma clear_den {x : K} {f : ℚ[X]} (hf : f.Monic) (hx : (aeval x) f = 0)
    {n : ℤ} (hn : ∀ i, ∃ z : ℤ, (z : ℚ) = f.coeff i * n) :
    IsIntegral ℤ ((n : K) * x) := by
  have lift : f.scaleRoots n ∈ lifts (algebraMap ℤ ℚ) := by
    rw [lifts_iff_coeff_lifts]
    intro i
    rw [coeff_scaleRoots]
    rcases lt_trichotomy i f.natDegree with lt|rfl|gt
    · obtain ⟨z,hz⟩ := hn i
      obtain ⟨k,hk⟩ : ∃ k, f.natDegree - i = k + 1 := ⟨f.natDegree - i - 1,by omega⟩
      rw [hk,pow_succ',← mul_assoc,← hz]
      exact ⟨z * n^k,by simp⟩
    · exact ⟨1,by rw [hf.coeff_natDegree,Nat.sub_self,pow_zero,one_mul,map_one]⟩
    · exact ⟨0,by rw [coeff_eq_zero_of_natDegree_lt gt,zero_mul,map_zero]⟩
  obtain ⟨p,hp⟩ := lift
  change p.map _ = _ at hp
  refine ⟨p,?_,?_⟩
  · apply (Function.Injective.monic_map_iff (FaithfulSMul.algebraMap_injective ℤ ℚ)).mpr
    rwa [hp,monic_scaleRoots_iff]
  · change (aeval _) _ = _
    rw [← aeval_map_algebraMap ℚ,hp]
    simpa using scaleRoots_aeval_eq_zero (r := (n : ℚ)) hx

open scoped NNReal in
private lemma root_size {x : K} {f : ℚ[X]} (hf : f.Monic) (hx : (aeval x) f = 0)
    {P : Pole} (hP : 0 ≤ P) (h : ∀ i, P.Fits (f.coeff i)) (σ : K →ₐ[ℚ] ℂ) :
    ‖σ x‖ ≤ exp P.width + 1 := by
  have hr : (f.map (algebraMap ℚ ℂ)).IsRoot (σ x) := by
    rw [IsRoot.def,eval_map,← aeval_def,aeval_algHom_apply,hx,map_zero]
  let B : ℝ≥0 := ⟨_,exp_nonneg P.width⟩
  suffices ‖σ x‖₊ ≤ B + 1 by exact_mod_cast this
  have hm := hf.map (algebraMap ℚ ℂ)
  refine (hr.norm_lt_cauchyBound hm.ne_zero).le.trans ?_
  rw [cauchyBound,hm.leadingCoeff,nnnorm_one,div_one]
  gcongr
  refine Finset.sup_le (fun i _ => NNReal.coe_le_coe.mp ?_)
  rw [coeff_map]
  change ‖((f.coeff i : ℚ) : ℂ)‖ ≤ exp P.width
  rw [← Complex.ofReal_ratCast,Complex.norm_real,Real.norm_eq_abs]
  exact arch hP (h i)

variable {L : ℝ}

open Pole in
private lemma coeff_pole (s : Multiset Qbar) (hs : ∀ x ∈ s, hgt x ≤ L) :
    ∃ P : Pole, 0 ≤ P ∧ P.width ≤ s.card * (L + log 2) ∧
      ∀ i, P.Fits ((s.map (fun x => X - C x)).prod.coeff i) := by
  induction s using Multiset.induction_on with
  | empty =>
    refine ⟨0,le_rfl,by simp,fun i => ?_⟩
    rw [Multiset.map_zero,Multiset.prod_zero,coeff_one]
    split
    · exact Fits.one
    · exact Fits.zero _
  | @cons x s ih =>
    obtain ⟨P,hP,pw,pf⟩ := ih (fun y hy => hs _ (by simp [hy]))
    let f := (s.map (fun y => X - C y)).prod
    let P' := (growth x)⁺ + P
    have pa : 0 ≤ log 2 • H := smul_nonneg (log_nonneg (by norm_num)) H_nonneg
    refine ⟨P' + log 2 • H,add_nonneg (add_nonneg (posPart_nonneg _) hP) pa,?_,?_⟩
    · simp only [P',width_add,width_smul,width_H,Multiset.card_cons,Nat.cast_add,Nat.cast_one]
      change hgt x + _ + _ ≤ _
      linarith [hs x (by simp)]
    rw [Multiset.map_cons, Multiset.prod_cons]
    have pxf i : P'.Fits (x * f.coeff i) := (fits_posPart_growth x).mul (pf i)
    rintro (_|i)
    · simpa [f] using (pxf 0).neg.mono (le_add_of_nonneg_right pa)
    · rw [coeff_X_sub_C_mul]
      exact ((pf i).mono (le_add_of_nonneg_left (posPart_nonneg _))).sub (pxf _)

variable [NumberField K]
local notation "d" => (Module.finrank ℚ K : ℝ)

lemma integral_multiple {x : K} (hL : 1 ≤ L) (hx : hgt x ≤ L) :
    ∃ n : ℤ, n ≠ 0 ∧ ∃ y : 𝓞 K, (y : K) = n*x ∧ House y (exp (5*d*L)) := by
  have d1 := one_le_deg K
  have dl := one_le_mul_of_one_le_of_one_le d1 hL
  let f := minpoly ℚ x
  let F := f.map (algebraMap ℚ Qbar)
  have int : IsIntegral ℚ x := IsIntegral.of_finite ℚ x
  have hf : f.Monic := minpoly.monic int
  have hr : (aeval x) f = 0 := minpoly.aeval ℚ x
  have hF : F.Monic := hf.map _
  have sp : F.Splits := IsAlgClosed.splits F
  obtain ⟨P,hP,pw,pf⟩ := coeff_pole (L := L) F.roots (by
    intro z hz
    have he : f = minpoly ℚ z := minpoly.eq_of_irreducible_of_monic
      (minpoly.irreducible int) (by
        rw [aeval_def,← eval_map]
        exact (mem_roots hF.ne_zero).mp hz) hf
    obtain ⟨g,rfl⟩ := (Normal.minpoly_eq_iff_mem_orbit Qbar).mp
      (he.symm.trans (minpoly.algHom_eq K.val K.val.injective x).symm)
    exact (hgt_conjugate g x).trans_le hx)
  rw [← sp.eq_prod_roots_of_monic hF] at pf
  have pcoeff i : P.Fits (f.coeff i) := by simpa [F] using pf i
  have hd : (F.roots.card : ℝ) ≤ d := by
    rw [← sp.natDegree_eq_card_roots]
    simp only [F,natDegree_map]
    exact_mod_cast (minpoly.natDegree_le (A := ℚ) x)
  have pw' : P.width ≤ 2*d*L := by
    rw [show 2*d*L = d*(L+L) by ring]
    apply pw.trans
    have : 0 ≤ log 2 := log_nonneg (by norm_num)
    have : 0 ≤ L := by linarith
    gcongr
    linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 from by norm_num)]
  obtain ⟨n,hn,hb,hd⟩ := denominator hf hP pcoeff
  refine ⟨n,hn,⟨_,clear_den hf hr hd⟩,rfl,fun σ => ?_⟩
  change ‖σ ((n : K) * x)‖ ≤ _
  rw [show 5*d*L = 2*d*L + 3*d*L by ring,exp_add,map_mul,map_intCast,norm_mul]
  refine mul_le_mul ?_ ?_ (norm_nonneg _) (exp_pos _).le
  · simpa using hb.trans (exp_le_exp.mpr pw')
  · rw [show 3*d*L = 2*d*L+d*L by ring,exp_add]
    apply (root_size hf hr hP pcoeff σ).trans
    have a := exp_le_exp.mpr pw'
    have a1 := one_le_exp (show 0 ≤ 2*d*L from by linarith)
    have a2 : 2 ≤ exp (d*L) := by linarith [add_one_le_exp (d*L)]
    nlinarith

theorem of_generators (h : Model.Generators K L) :
    ∃ b : Basis K, Grain b (70*d^5*L) := by
  have dl := one_le_mul_of_one_le_of_one_le (one_le_deg K) h.1
  rw [show 70*d^5*L = 14*d^4*(5*d*L) by ring]
  apply of_adjoin (by linarith)
  let A := Algebra.adjoin ℚ ((↑) '' {x : 𝓞 K | House x (exp (5*d*L))} : Set K)
  have le : K.toSubalgebra ≤ A.map K.val := by
    have e : K.toSubalgebra = Algebra.adjoin ℚ {x | x ∈ K ∧ hgt x ≤ L} :=
      (congrArg IntermediateField.toSubalgebra h.2.symm).trans
        (IntermediateField.adjoin_toSubalgebra_of_isAlgebraic (fun x _ => Algebra.IsAlgebraic.isAlgebraic x))
    rw [e,Algebra.adjoin_le_iff]
    rintro z ⟨hz,hz'⟩
    let x : K := ⟨z,hz⟩
    obtain ⟨n,hn,y,e,hy⟩ := integral_multiple (x := x) h.1 hz'
    refine ⟨x,?_,rfl⟩
    have ny : (n : K) * x ∈ A := e ▸ Algebra.subset_adjoin ⟨y,hy,rfl⟩
    simpa [Rat.smul_def,hn] using! A.smul_mem ny ((n : ℚ)⁻¹)
  refine top_unique (fun x _ => ?_)
  obtain ⟨y,hy,e⟩ := le x.prop
  exact (Subtype.ext e : y = x) ▸ hy

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Grain
