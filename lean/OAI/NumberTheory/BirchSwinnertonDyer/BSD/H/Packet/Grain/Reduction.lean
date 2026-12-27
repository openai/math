module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Grain
import Mathlib.RingTheory.Discriminant

@[expose] public section
noncomputable section

/-!
Small integral bases from small spanning sets by determinant descent.
The determinant in embeddings is bounded away from zero for integral elements
when nonzero (square is an integer). Start with a ℚ-basis. If the ℤ-span
misses an element, round its coordinates to leave a nonzero element whose
coordinates are all ≤½ in absolute value. Use one nonzero coordinate to
exchange the corresponding basis element: reduces determinant by factor ≥2,
grows house by at most a degree factor. Iterate within a fuel proportional
to log of the initial determinant bound. The same update formula bounds
coordinate functionals of any basis.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Grain

open NumberField Matrix Real
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {b : Basis K} {v : Coord K → 𝓞 K}
  {A : ℝ} {x : 𝓞 K}

local notation "d" => (Module.finrank ℚ K : ℝ)

private def enum : Coord K ≃ (K →ₐ[ℚ] ℂ) :=
  Fintype.equivOfCardEq (by rw [card_coord,AlgHom.card])

private def M (v : Coord K → 𝓞 K) : Matrix (Coord K) (Coord K) ℂ :=
  .of fun i j => enum j (v i)

private def D (v : Coord K → 𝓞 K) := ‖(M v).det‖

private lemma D_sq :
    D v ^ 2 = ‖algebraMap ℚ ℂ (Algebra.discr ℚ (fun i => (v i : K)))‖ := by
  unfold D
  rw [← norm_pow, Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two _ _ _ enum]
  rfl

private lemma independent (hv : 0 < D v) : LinearIndependent ℚ (fun i => (v i : K)) := by
  by_contra h
  have hd := pow_pos hv 2
  rw [D_sq,Algebra.discr_zero_of_not_linearIndependent _ h,map_zero,norm_zero] at hd
  exact lt_irrefl _ hd

private lemma D_lower (hv : LinearIndependent ℚ (fun i => (v i : K))) : 1 ≤ D v := by
  have sp := hv.span_eq_top_of_card_eq_finrank' card_coord
  have ne := Algebra.discr_not_zero_of_basis ℚ (Module.Basis.mk hv sp.ge)
  obtain ⟨n,hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (Algebra.discr_isIntegral ℚ (b := fun i => (v i : K)) (R := ℤ) (fun i => (v i).prop))
  rw [Module.Basis.coe_mk,← hn] at ne
  have hn0 : n ≠ 0 := fun h => ne (by rw [h,map_zero])
  apply le_of_sq_le_sq _ (show 0 ≤ D v from norm_nonneg _)
  rw [one_pow,D_sq,← hn]
  simpa using (show 1 ≤ |(n : ℝ)| by exact_mod_cast Int.one_le_abs hn0)

private lemma D_update (c : Coord K → ℚ)
    (hx : (x : K) = ∑ i, c i • (v i : K)) (j) :
    D (Function.update v j x) = |(c j : ℝ)| * D v := by
  have e : M (Function.update v j x) =
      (M v).updateRow j (∑ i, (c i : ℂ) • (M v) i) := by
    ext i k
    by_cases h : i = j
    · subst i
      simp only [M, of_apply, Function.update_self, updateRow_self]
      rw [hx]
      simp [Rat.smul_def]
    · simp [M,h]
  unfold D
  rw [e,det_updateRow_sum]
  simp

private lemma D_upper (hA : d ≤ A) (h : Coord K → ℝ)
    (hv : ∀ i, House (v i) (h i * exp A)) :
    D v ≤ (∏ i, h i) * exp (2*d*A) := by
  have hprod : 0 ≤ ∏ i, (h i * exp A) :=
    Finset.prod_nonneg fun i _ => (hv i).nonneg
  unfold D
  rw [det_apply']
  apply le_trans (b := ∑ _σ : Equiv.Perm (Coord K), ∏ i, (h i * exp A))
  · refine norm_sum_le_of_le _ (fun σ _ => ?_)
    rw [norm_mul,norm_prod]
    have u (n : ℤˣ) : ‖((n : ℤ) : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or n with rfl|rfl <;> simp
    rw [u,one_mul,← Equiv.prod_comp σ (fun i => h i * exp A)]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hv (σ i) (enum i))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_perm,card_coord,nsmul_eq_mul]
  have hc : ((Module.finrank ℚ K).factorial : ℝ) ≤ exp A ^ Module.finrank ℚ K := by
    apply le_trans (b := d ^ Module.finrank ℚ K)
    · exact_mod_cast Nat.factorial_le_pow _
    exact pow_le_pow_left₀ (by positivity) (hA.trans (add_one_le_exp A |>.trans' (by linarith))) _
  refine (mul_le_mul_of_nonneg_right hc hprod).trans_eq ?_
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,card_coord,
    ← exp_nat_mul, show 2*d*A = d*A + d*A by ring, exp_add]
  ring

lemma of_basis (hA : d ≤ A) (hv : ∀ i, House (b i) (exp A)) :
    Grain b (2*d*A) := by
  have hd := one_le_deg K
  have he : 1 ≤ exp A := one_le_exp (by linarith)
  constructor
  · nlinarith
  · intro x B hx
    rw [← b.sum_repr x]
    refine (House.sum (M := fun _ => B * exp A) (fun i _ => ?_)).mono ?_
    · rw [zsmul_eq_mul]
      exact ((House.int _).mono (hx i)).mul (hv i)
    · rw [Finset.sum_const,Finset.card_univ,card_coord,nsmul_eq_mul,mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ hx.nonneg
      apply le_trans (b := exp A * exp A)
      · exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp A]) (exp_pos _).le
      rw [← exp_add,exp_le_exp]
      nlinarith
  · intro x B hx j
    have hdets : 1 ≤ D b :=
      D_lower (b.linearIndependent.localization_localization ℚ (nonZeroDivisors ℤ) K)
    have repr : (x : K) = ∑ i, (b.repr x i : ℚ) • (b i : K) := by
      simpa [Rat.smul_def] using congrArg (algebraMap (𝓞 K) K) (b.sum_repr x).symm
    have h := D_upper (v := Function.update b j x) hA (fun i => if i = j then B else 1) (by
      intro i
      split
      · subst i
        rw [Function.update_self]
        exact hx.mono (le_mul_of_one_le_right hx.nonneg he)
      · rw [Function.update_of_ne (by assumption),one_mul]
        exact hv i)
    rw [D_update _ repr] at h
    refine (le_mul_of_one_le_right (abs_nonneg _) hdets).trans ?_
    simpa using h

theorem exists_for (b : Basis K) : ∃ R, Grain b R := by
  let z (p : Coord K × (K →ₐ[ℚ] ℂ)) := ‖p.2 (b p.1)‖
  obtain ⟨B,hB⟩ := (Set.finite_range z).bddAbove
  refine ⟨_,of_basis (le_max_left _ B) (fun i σ => ?_)⟩
  refine (hB (Set.mem_range_self (i,σ))).trans ((le_max_right d _).trans ?_)
  exact (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)

private lemma descend (hv : 0 < D v) (hb : ∀ i, House (v i) (exp A))
    (hx : x ∉ Submodule.span ℤ (Set.range v)) :
    ∃ w : Coord K → 𝓞 K, 0 < D w ∧ D w ≤ D v / 2 ∧
      ∀ i, House (w i) (exp (A + d)) := by
  have hd := one_le_deg K
  have sp := (independent hv).span_eq_top_of_card_eq_finrank' card_coord
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun _ (x := (x : K))).mp
    (sp.ge Submodule.mem_top)
  let r i := round (c i)
  let f i := c i - (r i : ℚ)
  let y := x - ∑ i, r i • v i
  have hf i : |(f i : ℝ)| ≤ 1/2 := by
    have : (|f i| : ℚ) ≤ 1/2 := abs_sub_round _
    simpa using ((Rat.cast_le (K := ℝ)).mpr this)
  have hy : (y : K) = ∑ i, f i • (v i : K) := by
    simp only [f,sub_smul,Finset.sum_sub_distrib,hc]
    simp [y,Rat.smul_def]
  have ex : ∃ i, f i ≠ 0 := by
    by_contra! h
    simp only [h,zero_smul,Finset.sum_const_zero] at hy
    exact hx ((Submodule.mem_span_range_iff_exists_fun _).mpr
      ⟨r,(sub_eq_zero.mp (show y = 0 from Subtype.ext hy)).symm⟩)
  obtain ⟨j,hj⟩ := ex
  refine ⟨Function.update v j y,?_,?_,?_⟩
  · rw [D_update _ hy]
    exact mul_pos (by positivity) hv
  · rw [D_update _ hy]
    nlinarith [hf j]
  · intro i
    rcases eq_or_ne i j with rfl|hne
    · rw [Function.update_self]
      intro σ
      rw [hy,map_sum]
      apply le_trans (b := ∑ _ : Coord K, exp A)
      · refine norm_sum_le_of_le _ (fun k _ => ?_)
        rw [Rat.smul_def,map_mul,norm_mul,map_ratCast]
        refine le_trans (mul_le_of_le_one_left (norm_nonneg _) ?_) (hb k σ)
        simpa using (hf k).trans (show 1/2 ≤ (1:ℝ) from by norm_num)
      rw [Finset.sum_const,Finset.card_univ,card_coord,nsmul_eq_mul,exp_add,mul_comm]
      gcongr
      linarith [add_one_le_exp d]
    · rw [Function.update_of_ne hne]
      exact (hb i).mono (exp_le_exp.mpr (by linarith))

private lemma reduce (hv : 0 < D v) (hb : ∀ i, House (v i) (exp A)) (n : ℕ)
    (hf : D v < 2^n) :
    ∃ b : Basis K, ∀ i, House (b i) (exp (A + n * d)) := by
  induction n generalizing v A with
  | zero =>
    rw [pow_zero] at hf
    exact False.elim (hf.not_ge (D_lower (independent hv)))
  | succ n ih =>
    by_cases h : ∀ x, x ∈ Submodule.span ℤ (Set.range v)
    · have li : LinearIndependent ℤ v := LinearIndependent.of_comp
        (algebraMap (𝓞 K) K).toIntAlgHom.toLinearMap ((independent hv).restrict_scalars' ℤ)
      refine ⟨Module.Basis.mk li (fun x _ => h x),fun i => ?_⟩
      rw [Module.Basis.coe_mk]
      exact (hb i).mono (exp_le_exp.mpr (le_add_of_nonneg_right (by positivity)))
    push Not at h
    obtain ⟨x,hx⟩ := h
    obtain ⟨w,hw,hf',hb'⟩ := descend hv hb hx
    rw [show A + (n.succ : ℝ) * d = (A + d) + n*d by push_cast; ring]
    exact ih hw hb' (by rw [pow_succ] at hf; linarith)

lemma of_li (hA : d ≤ A) (hv : LinearIndependent ℚ (fun i => (v i : K)))
    (hb : ∀ i, House (v i) (exp A)) :
    ∃ b : Basis K, Grain b (14*d^3*A) := by
  have hd := one_le_deg K
  have ha := hd.trans hA
  have hda : 1 ≤ d*A := one_le_mul_of_one_le_of_one_le hd ha
  have hi := D_upper (v := v) hA (fun _ => 1) (by simpa)
  simp only [Finset.prod_const_one,one_mul] at hi
  let n := ⌊5*d*A⌋₊
  -- add one for strict inequality
  have hf : D v < 2^(n+1) := by
    refine hi.trans_lt ?_
    rw [← exp_log (show (0:ℝ) < 2^(n+1) from by positivity),exp_lt_exp,log_pow]
    have hl := one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 from by norm_num)
    have hn : 5*d*A < ((n+1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one _
    nlinarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) (n+1))]
  obtain ⟨b,hb'⟩ := reduce (zero_lt_one.trans_le (D_lower hv)) hb _ hf
  have hn : ((n+1 : ℕ) : ℝ) ≤ 6*d*A := by
    have : (n : ℝ) ≤ 5*d*A := Nat.floor_le (by linarith)
    push_cast
    linarith
  have hs : A + ((n+1 : ℕ) : ℝ) * d ≤ 7*d^2*A := by
    nlinarith [mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 2) hd) (show 0 ≤ A from by linarith)]
  refine ⟨b,(of_basis (hA.trans (le_add_of_nonneg_right (by positivity))) hb').mono ?_⟩
  rw [show 14*d^3*A = 2*d*(7*d^2*A) by ring]
  gcongr

lemma of_span (hA : d ≤ A)
    (h : Submodule.span ℚ ((↑) '' {x : 𝓞 K | House x (exp A)} : Set K) = ⊤) :
    ∃ b : Basis K, Grain b (14*d^3*A) := by
  obtain ⟨t,ht,sp,li⟩ := exists_linearIndependent ℚ ((↑) '' {x : 𝓞 K | House x (exp A)} : Set K)
  let e : Coord K ≃ t := (integralBasis K).indexEquiv (Module.Basis.mk li (by
    rw [Subtype.range_val,sp,h]))
  choose v hv hve using fun i => ht (e i).prop
  refine of_li hA ?_ hv
  simp_rw [hve]
  exact li.comp _ e.injective

lemma of_adjoin (hA : 1 ≤ A)
    (h : Algebra.adjoin ℚ ((↑) '' {x : 𝓞 K | House x (exp A)} : Set K) = ⊤) :
    ∃ b : Basis K, Grain b (14*d^4*A) := by
  let F (n : ℕ) := Submodule.span ℚ
    ((↑) '' {x : 𝓞 K | House x (exp (n*A))} : Set K)
  have ha : 0 ≤ A := by linarith
  have mo : Monotone F := by
    intro n m le
    apply Submodule.span_mono
    apply Set.image_mono
    exact fun _ hx => House.mono hx (by gcongr)
  have stop (n : ℕ) (hs : F (n+1) ≤ F n) : F n = ⊤ := by
    refine top_unique (fun x _ => ?_)
    have hm := Algebra.adjoin_induction (x := x)
      (p := fun x _ => ∀ y ∈ F n, x*y ∈ F n)
      (by
        rintro _ ⟨x,hx,rfl⟩ y hy
        have hx : House x (exp A) := hx
        induction hy using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨y,hy,rfl⟩ := hy
          refine hs (Submodule.subset_span ⟨x*y,?_,by simp⟩)
          refine (hx.mul hy).mono ?_
          rw [← exp_add]
          exact le_of_eq (by congr 1; push_cast; ring)
        | zero => simp
        | add y z _ _ a b => rw [mul_add]; exact (F n).add_mem a b
        | smul c y _ a => rw [mul_smul_comm]; exact (F n).smul_mem c a)
      (fun c y hy => Algebra.smul_def c y ▸ (F n).smul_mem c hy)
      (by intro x y _ _ a b z hz; rw [add_mul]; exact (F n).add_mem (a z hz) (b z hz))
      (by intro x y _ _ a b z hz; rw [mul_assoc]; exact a _ (b z hz))
      (h.ge (Algebra.mem_top))
    rw [← mul_one x]
    exact hm _ (Submodule.subset_span ⟨1,House.one.mono (one_le_exp (by positivity)),by simp⟩)
  rw [show 14*d^4*A = 14*d^3*(d*A) by ring]
  apply of_span (le_mul_of_one_le_right (by positivity) hA)
  have climb (n : ℕ) (hne : F n ≠ ⊤) : n ≤ Module.finrank ℚ (F n) := by
    induction n with
    | zero => omega
    | succ n ih =>
      have le := mo (Nat.le_succ n)
      have ho : F n ≠ ⊤ := fun h' => hne (top_unique (h'.ge.trans le))
      exact Nat.succ_le_of_lt ((ih ho).trans_lt (Submodule.finrank_lt_finrank_of_lt
        (lt_iff_le_not_ge.mpr ⟨le,fun hs => ho (stop n hs)⟩)))
  by_contra hh
  exact hh (Submodule.eq_top_of_finrank_eq ((F _).finrank_le.antisymm (climb _ hh)))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Grain
