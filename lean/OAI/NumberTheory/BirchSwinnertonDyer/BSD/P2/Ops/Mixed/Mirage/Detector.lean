module
public import Mathlib.Algebra.Polynomial.Taylor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AbsoluteValues
import Mathlib.Analysis.Complex.Liouville
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AbsoluteAction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed.Mirage

open Finset Polynomial

section Arch
open Metric

variable {F : ℂ[X]} {M : ℝ}

private theorem cauchy {z : ℂ} {R : ℝ} (hR : 0 < R)
    (h : ∀ w ∈ sphere z R, ‖F.eval w‖ ≤ M) (j : ℕ) :
    ‖(taylor z F).coeff j‖ * R^j ≤ M := by
  have e (p : ℂ[X]) (n : ℕ) : iteratedDeriv n (fun w => p.eval w) z =
      (derivative^[n] p).eval z := by
    induction n generalizing p with
    | zero => simp
    | succ n ih =>
      rw [iteratedDeriv_succ', show _root_.deriv (fun w => p.eval w) =
        fun w => p.derivative.eval w from funext (fun _ => p.deriv), ih,
        Function.iterate_succ_apply]
  have a := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
    j hR F.differentiable.diffContOnCl h
  rw [e,← factorial_smul_hasseDeriv, LinearMap.smul_apply, eval_smul, nsmul_eq_mul,
    ← taylor_coeff, norm_mul, Complex.norm_natCast, le_div_iff₀ (pow_pos hR j), mul_assoc] at a
  exact (mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < ↑(j.factorial))).mp a

end Arch

section Finite

theorem taylor_vanish {k : Type*} [Field k] {I : Type*} [Fintype I]
    {z : I → k} (hz : Function.Injective z) {f : k[X]} {L : ℕ}
    (big : f.natDegree < Fintype.card I * L)
    (h : ∀ i j, j < L → (taylor (z i) f).coeff j = 0) : f = 0 := by
  have divides : (∏ i, (X - C (z i)) ^ L) ∣ f := by
    apply Finset.prod_dvd_of_coprime
    · intro i _ j _ hij
      exact (pairwise_coprime_X_sub_C hz hij).pow
    · intro i _
      have d := map_dvd (taylorAlgHom (-(z i))) (X_pow_dvd_iff.mpr (h i))
      simpa [taylor_taylor, sub_eq_add_neg] using d
  by_contra ne
  have a := natDegree_le_of_dvd divides ne
  rw [natDegree_prod _ _ (fun i _ => pow_ne_zero _ (X_sub_C_ne_zero _))] at a
  apply big.not_ge
  simpa [natDegree_pow] using a

variable {v : AbsPlace}
open scoped NNReal

private def valuation (hv : ¬v.IsArch) : Valuation Qbar ℝ≥0 where
  toFun a := ⟨v.abs a, v.abs.nonneg _⟩
  map_one' := Subtype.ext (map_one v.abs)
  map_zero' := Subtype.ext (map_zero v.abs)
  map_mul' a b := Subtype.ext (map_mul v.abs a b)
  map_add_le_max' := fun a b => by
    apply NNReal.coe_le_coe.mp
    rw [NNReal.coe_max]
    exact AbsPlace.nonarch hv a b

variable {Z : Finset Qbar} {L D E : ℕ}

private theorem via_residue (A : Subring Qbar) {k : Type*} [Field k] (ρ : A →+* k)
    (ha : ∀ x, v.abs x ≤ 1 → x ∈ A) (hr : ∀ x, ρ x = 0 ↔ v.abs (x : Qbar) < 1)
    (hZ : ∀ z ∈ Z, v.abs z = 1) (sep : ∀ z ∈ Z, ∀ w ∈ Z, z ≠ w → v.abs (z-w) = 1)
    {f : Qbar[X]} (big : f.natDegree < Z.card * L)
    (hf : ∀ i, v.abs (f.coeff i) ≤ 1)
    (h : ∀ z ∈ Z, ∀ j < L, v.abs ((taylor z f).coeff j) < 1) :
    ∀ i, v.abs (f.coeff i) < 1 := by
  let F := f.toSubring A fun x hx => by
    obtain ⟨i,-,rfl⟩ := mem_coeffs_iff.mp hx
    exact ha _ (hf i)
  let z (w : Z) : A := ⟨w.1,ha _ (hZ w w.2).le⟩
  have inj : Function.Injective (fun w => ρ (z w)) := by
    intro a b e
    have lt := (hr (z a - z b)).mp (by rw [map_sub, sub_eq_zero]; exact e)
    exact Subtype.ext (of_not_not fun ne => lt.ne (sep a a.2 b b.2 ne))
  have zero : F.map ρ = 0 := by
    apply taylor_vanish inj (L := L)
    · exact natDegree_map_le.trans_lt (by simpa [F] using big)
    intro a j hj
    rw [← map_taylor,coeff_map,hr]
    change v.abs (A.subtype _) < 1
    rw [← coeff_map, map_taylor, map_toSubring]
    exact h a a.2 j hj
  intro i
  have k := (hr (F.coeff i)).mp (by rw [← coeff_map,zero,coeff_zero])
  rwa [coeff_toSubring] at k

theorem residue_read (hv : ¬v.IsArch)
    (hZ : ∀ z ∈ Z, v.abs z = 1) (sep : ∀ z ∈ Z, ∀ w ∈ Z, z ≠ w → v.abs (z-w) = 1)
    {f : Qbar[X]} (big : f.natDegree < Z.card * L)
    {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ z ∈ Z, ∀ j < L, v.abs ((taylor z f).coeff j) ≤ b)
    (i : ℕ) : v.abs (f.coeff i) ≤ b := by
    by_contra! hi
    obtain ⟨j,-,hj⟩ := exists_max_image (insert i f.support) (fun j => v.abs (f.coeff j))
      (insert_nonempty ..)
    have hmax := hi.trans_le (hj i (mem_insert_self ..))
    let c := f.coeff j
    have pos : 0 < v.abs c := hb.trans_lt hmax
    have less : ∀ k, v.abs ((C c⁻¹ * f).coeff k) < 1 := by
      let A := (valuation hv).valuationSubring
      apply via_residue A.toSubring (IsLocalRing.residue A) (fun x hx => hx)
        (fun x => (IsLocalRing.residue_eq_zero_iff (R := A) x).trans
          (Valuation.mem_maximalIdeal_iff Qbar (valuation hv))) hZ sep
        ((natDegree_C_mul_le ..).trans_lt big)
      · intro k
        rw [coeff_C_mul,map_mul,map_inv₀,inv_mul_le_iff₀ pos,mul_one]
        by_cases e : k ∈ f.support
        · exact hj k (mem_insert_of_mem e)
        · simp only [mem_support_iff,not_not] at e
          rw [e,map_zero]; exact pos.le
      · intro z hz i hi
        rw [taylor_mul,taylor_C,coeff_C_mul,map_mul,map_inv₀,inv_mul_lt_iff₀ pos,mul_one]
        exact lt_of_le_of_lt (h z hz i hi) hmax
    have bad := less j
    rw [coeff_C_mul,map_mul,map_inv₀,inv_mul_lt_iff₀ pos,mul_one] at bad
    exact lt_irrefl _ bad


end Finite


section Net
variable {n : ℕ}

theorem net_card {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    (hn : 0 < n) {a : k} (ha : a ≠ 0) : (nthRootsFinset n a).card = n := by
  classical
  rw [nthRootsFinset,nthRoots,
    Multiset.toFinset_card_of_nodup (nodup_roots (separable_X_pow_sub_C _ (by exact_mod_cast hn.ne' : (n:k) ≠ 0) ha)),
    splits_iff_card_roots.mp (IsAlgClosed.splits _),natDegree_X_pow_sub_C]

theorem net_cover (σ : Qbar →+* ℂ)
    (hn : 0 < n) {a : Qbar} (ha : ‖σ a‖ = 1)
    (w : ℂ) (hw : ‖w‖ = 1) :
    ∃ z ∈ nthRootsFinset n a, ‖w - σ z‖ ≤ Real.pi / n := by
  classical
  have hne : σ a ≠ 0 := by aesop
  have image : (nthRootsFinset n a).image σ = nthRootsFinset n (σ a) := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      rwa [mem_nthRootsFinset hn,← map_pow,σ.injective.eq_iff,← mem_nthRootsFinset hn]
    rw [card_image_of_injective _ σ.injective,net_card hn hne,
      net_card hn ((map_ne_zero σ).mp hne)]
  have nw : w ≠ 0 := by aesop
  let y := σ a / w^n
  have yn : ‖y‖ = 1 := by simp [y,hw,ha]
  let t := y.arg / n
  have e : (n : ℂ) * (Complex.I * (t : ℂ)) = (y.arg : ℂ) * Complex.I := by
    unfold t
    push_cast
    have : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  have mem : Complex.exp (Complex.I * (t : ℂ)) * w ∈ (nthRootsFinset n a).image σ := by
    rw [image,mem_nthRootsFinset hn,mul_pow,← Complex.exp_nat_mul,e]
    have eq := y.norm_mul_exp_arg_mul_I
    rw [yn,Complex.ofReal_one,one_mul] at eq
    rw [eq]
    exact div_mul_cancel₀ _ (pow_ne_zero _ nw)
  obtain ⟨z,hz,ez⟩ := mem_image.mp mem
  refine ⟨z,hz,?_⟩
  rw [norm_sub_rev,ez,← sub_one_mul,norm_mul,hw,mul_one]
  apply Real.norm_exp_I_mul_ofReal_sub_one_le.trans
  simp only [Real.norm_eq_abs,t,abs_div,Nat.abs_cast]
  gcongr
  exact Complex.abs_arg_le_pi _

variable {v : AbsPlace}

private theorem small_sum (hn : 1 ≤ v.abs n) {b : ℝ} (hb : 0 ≤ b)
    {i : ℕ} (hi : i ≤ n) (f : ℕ → Qbar) (h : ∀ j < i, v.abs (f j) ≤ b) :
    v.abs (∑ j ∈ range i, f j) ≤ v.abs n * b := by
  by_cases hv : v.IsArch
  · refine (v.abs.sum_le ..).trans ((sum_le_card_nsmul _ _ b (by simpa)).trans ?_)
    rw [hv.abs_natCast,card_range,nsmul_eq_mul]
    gcongr
  · exact (AbsPlace.abs_sum_le_of_not_isArch hv hb (by simpa)).trans
      (le_mul_of_one_le_left hb hn)

theorem net_sep (hn : 1 ≤ v.abs n) {x y : Qbar} (hx : v.abs x = 1) (hy : v.abs y = 1)
    (hw : x ^ n = y ^ n) (ne : x ≠ y) : 1 ≤ v.abs n * v.abs (x-y) := by
  let z := x/y
  have hn' := zero_lt_one.trans_le hn
  have ny : y ≠ 0 := by intro h; simp [h] at hy
  have sum : ∑ i ∈ range n, (z^i - 1) = -(n:Qbar) := by
    rw [sum_sub_distrib,geom_sum_eq (by simpa [z,div_eq_one_iff_eq ny])]
    simp [z,div_pow,hw,ny]
  have k : v.abs (z-1) = v.abs (x-y) := by rw [div_sub_one ny,map_div₀,hy,div_one]
  apply (mul_le_mul_iff_right₀ hn').mp
  rw [mul_one]
  conv_lhs => rw [← v.abs.map_neg,← sum]
  apply small_sum hn (mul_nonneg hn'.le (v.abs.nonneg _)) le_rfl
  intro i hi
  rw [← geom_sum_mul,map_mul,k]
  apply mul_le_mul_of_nonneg_right _ (v.abs.nonneg _)
  simpa using small_sum hn zero_le_one hi.le (fun j => z^j) (by simp [z,hx,hy])

end Net

open Metric

theorem circle_read {v : AbsPlace} (hv : v.IsArch) {f : Qbar[X]} {r s M : ℝ}
    (hr : 0 < r) (hs : r < s)
    (h : ∀ z, r < v.abs z → v.abs z < s → v.abs (f.eval z) ≤ M)
    (j : ℕ) :
    v.abs (f.coeff j) * r^j ≤ M := by
  obtain ⟨σ,hσ⟩ := hv.exists_complex
  let e := σ.toRingHom
  have he z : ‖e z‖ = v.abs z := hσ z
  let F := f.map e
  obtain ⟨q,hq,hqs⟩ := exists_rat_btwn hs
  have hpos := hr.trans hq
  suffices ∀ w ∈ sphere (0:ℂ) (q:ℝ), ‖F.eval w‖ ≤ M by
    have a := cauchy hpos this j
    rw [taylor_zero, coeff_map, he] at a
    apply le_trans _ a
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hq.le _) (v.abs.nonneg _)
  intro w hw
  have wz : ‖w / e (q:Qbar)‖ = 1 := by
    rw [norm_div,he,hv.abs_ratCast,abs_of_pos hpos,show ‖w‖ = _ by simpa using hw]
    exact div_self hpos.ne'
  by_contra! bad
  obtain ⟨δ,hδ,away⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const F.continuous.norm) w bad
  obtain ⟨n,hn⟩ := exists_nat_gt ((q:ℝ)*Real.pi/δ)
  have np : 0 < (n:ℝ) := lt_trans (by positivity) hn
  have np' : 0 < n := by exact_mod_cast np
  obtain ⟨z,hz,near⟩ := net_cover e np' (a := 1) (by simp) _ wz
  have hz : v.abs z = 1 := by
    have pow : v.abs z ^ n = 1 := by rw [← map_pow,(mem_nthRootsFinset np' _).mp hz,map_one]
    exact (pow_left_inj₀ (v.abs.nonneg _) zero_le_one np'.ne').mp (by rw [pow,one_pow])
  have vz : v.abs (z*q) = q := by rw [map_mul,hz,hv.abs_ratCast,abs_of_pos hpos,one_mul]
  have eu : ‖e (q:Qbar)‖ = q := by rw [he,hv.abs_ratCast,abs_of_pos hpos]
  have lt : e (z*q) ∈ ball w δ := by
    rw [mem_ball,dist_comm,dist_eq_norm,map_mul,show w - _ = (w / e (q:Qbar) - e z)*e q by
      rw [sub_mul,div_mul_cancel₀ _ (norm_pos_iff.mp (hpos.trans_eq eu.symm))],norm_mul,eu]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right near hpos.le)
    rwa [mul_comm,← mul_div_assoc,div_lt_iff₀ np,mul_comm δ,← div_lt_iff₀ hδ]
  have bad' : M < ‖F.eval (e (z*q))‖ := away lt
  rw [eval_map_apply,he] at bad'
  exact bad'.not_ge (h _ (by rwa [vz]) (by rwa [vz]))

theorem mono_inside {v : AbsPlace} {z : Qbar} (hz : v.abs z ≤ 1)
    {A : ℝ} (hA : 0 ≤ A)
    (room : v.IsArch → v.abs z + Real.exp (-A) ≤ 1)
    (t j : ℕ) :
    v.abs ((taylor z (X^t)).coeff j) ≤ Real.exp (j*A) := by
  by_cases hv : v.IsArch; swap
  · rw [taylor_X_pow,coeff_X_add_C_pow,map_mul,map_pow]
    exact (_root_.le_trans (_root_.mul_le_of_le_one_left (v.abs.nonneg _) (pow_le_one₀ (v.abs.nonneg _) hz))
        (AbsPlace.abs_natCast_le_one hv _)).trans
      (Real.one_le_exp (by positivity))
  obtain ⟨σ,hσ⟩ := hv.exists_complex
  let e := σ.toRingHom
  have he z : ‖e z‖ = v.abs z := hσ z
  rw [Real.exp_nat_mul,← he,← coeff_map,map_taylor,Polynomial.map_pow,map_X]
  rw [← inv_inv (Real.exp A),← Real.exp_neg,inv_pow]
  rw [← one_div,le_div_iff₀ (by positivity)]
  apply cauchy (Real.exp_pos _)
  intro w hw
  rw [mem_sphere,dist_eq_norm] at hw
  rw [eval_pow,eval_X,norm_pow]
  exact pow_le_one₀ (norm_nonneg _)
    ((norm_le_insert' w (e z)).trans (by rw [hw,he]; linarith [room hv]))

theorem inside_read (v : AbsPlace) (f : Qbar[X]) {z w : Qbar} {A b : ℝ}
    (near : v.abs (w-z) ≤ Real.exp (-A) / 2)
    (h : ∀ j, v.abs ((taylor z f).coeff j) ≤ Real.exp (b+j*A)) :
    v.abs (f.eval w) ≤ Real.exp (b+1) := by
  rw [← taylor_eval_sub z f w, eval_eq_sum_range]
  refine (v.abs.sum_le ..).trans ((sum_le_sum (g := fun j => Real.exp b * (1/2)^j)
    (fun j _ => ?_)).trans ?_)
  · rw [map_mul,map_pow]
    apply (mul_le_mul (h j) (pow_le_pow_left₀ (v.abs.nonneg _) near j)
      (pow_nonneg (v.abs.nonneg _) _) (Real.exp_nonneg _)).trans
    rw [Real.exp_add,Real.exp_nat_mul,mul_assoc,← mul_pow,← mul_div_assoc,
      ← Real.exp_add,add_neg_cancel,Real.exp_zero]
  · rw [← mul_sum,Real.exp_add]
    gcongr
    apply le_trans _ (show (2:ℝ) ≤ Real.exp 1 by linarith [Real.add_one_le_exp 1])
    rw [geom_sum_eq (by norm_num : (1:ℝ)/2 ≠ 1)]
    rw [div_le_iff_of_neg (by norm_num : (1:ℝ)/2 - 1 < 0)]
    linarith [pow_nonneg (by norm_num : (0:ℝ)≤1/2) ((taylor z f).natDegree + 1)]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed.Mirage
