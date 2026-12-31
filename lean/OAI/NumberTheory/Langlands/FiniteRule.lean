module

public import OAI.NumberTheory.Langlands.LocalSide
import OAI.NumberTheory.Langlands.LocalKernelBasic
import OAI.NumberTheory.Langlands.MulHaarFiltration
import OAI.NumberTheory.Langlands.MulHaarFinite
import OAI.NumberTheory.Langlands.LocalFieldModulus

/-!
# Nonarchimedean kernel calculation

Away from time zero the shells give prime powers; at zero the Uⱼ-cost up to
the last nontrivial level precisely counts the conductor.
-/

public section
noncomputable section

open MeasureTheory Set Filter
open scoped NNReal ComplexConjugate

namespace OAI.NumberTheory.Langlands

variable {K : Type} [NontriviallyNormedField K] [LocalFld K]

lemma localWeight_inv (x : Kˣ) : localWeight K x⁻¹ = localWeight K x := by
  let m := modulus K x
  let s := NNReal.sqrt m
  have p : 0 < m := modulus_coe_pos K x
  have t : 0 < s := NNReal.sqrt_pos.mpr p
  have e : m = s * s := (NNReal.mul_self_sqrt m).symm
  have d : modulus K (1 - (x : K)⁻¹) = modulus K (1-x) * m⁻¹ := by
    rw [show 1 - (x : K)⁻¹ = -((1-x)* (x : K)⁻¹) by simp [sub_mul]]
    have h (y : K) : modulus K (-y) = modulus K y := by
      ext; rw [coe_modulus, coe_modulus, norm_neg]
    rw [h, map_mul, map_inv₀]
  rw [localWeight, localWeight, Units.val_inv_eq_inv_val, d, map_inv₀, NNReal.sqrt_inv]
  calc
    _ = localStep K * (s⁻¹ * m) / modulus K (1-x) := by
      rw [div_mul_eq_div_div_swap, div_inv_eq_mul, mul_assoc]
    _ = _ := by rw [e, inv_mul_cancel_left₀ t.ne']

variable [MeasurableSpace K] [BorelSpace K]

lemma inv_preserving_localKernel (K : Type) [NontriviallyNormedField K] [LocalFld K]
    [MeasurableSpace K] [BorelSpace K] :
    MeasurePreserving Inv.inv (localKernel K) (localKernel K) := by
  refine ⟨measurable_inv, ?_⟩
  ext s hs
  rw [Measure.map_apply measurable_inv hs, localKernel, withDensity_apply _ (measurable_inv hs),
    withDensity_apply _ hs]
  simpa only [localWeight_inv, Measure.map_inv_eq_self] using
    (setLIntegral_map (μ := mulHaar K) hs
      (measurable_localWeight K).coe_nnreal_ennreal measurable_inv).symm

namespace LocalChar

open Langlands

private lemma integrable_gap {h : ℝ → ℂ} (ch : Continuous h) (kh : HasCompactSupport h)
    {f : Kˣ → ℂ} (cf : Continuous f) (ev : ∀ᶠ x in nhds 1, f x = 0) :
    Integrable (fun x => h (localTime K x).toAdd * f x) (localKernel K) := by
  let p := fun x => (localTime K x).toAdd
  have hp : IsProperMap p := isProperMap_localTime K
  apply (finiteOffOne_localKernel K).integrable ((ch.comp hp.continuous).mul cf)
  · refine HasCompactSupport.intro (hp.isCompact_preimage kh) fun x hx => ?_
    rw [Pi.mul_apply, Function.comp_apply, image_eq_zero_of_notMem_tsupport (show p x ∉ tsupport h from hx), zero_mul]
  · exact notMem_tsupport_iff_eventuallyEq.mpr (ev.mono fun x hx => by simp [hx])

private lemma kernel_eq {s : Set Kˣ} (ms : MeasurableSet s) (f : Kˣ → ℂ) :
    ∫ x in s, f x ∂localKernel K =
    ∫ x in s, ((localWeight K x : ℝ) : ℂ) * f x ∂mulHaar K := by
  rw [localKernel, setIntegral_withDensity_eq_setIntegral_smul (measurable_localWeight K)]
  · simp only [NNReal.smul_def, Complex.real_smul]
  · exact ms

variable [IsUltrametricDist K] (χ : LocalChar K)

private lemma vanish {j : ℕ} (l : j < χ.conductor) {s : Set Kˣ}
    (hs : ∀ u ∈ unitFiltration K j, ∀ x, u * x ∈ s ↔ x ∈ s) :
    ∫ x in s, (χ x : ℂ) ∂mulHaar K = 0 := by
  have h := mt (conductor_le χ).mpr l.not_ge
  change ¬ (unitFiltration K j : Set Kˣ) ⊆ χ.ker at h
  obtain ⟨u, hu, ne⟩ := not_subset.mp h
  have ne' : (χ u : ℂ) ≠ 1 := fun e => ne (Units.ext e)
  have e := (measurePreserving_mul_left (mulHaar K) u).setIntegral_preimage_emb
    (MeasurableEquiv.mulLeft u).measurableEmbedding (fun x => (χ x : ℂ)) s
  rw [show (u * ·) ⁻¹' s = s from Set.ext (hs u hu)] at e
  simp_rw [map_mul, Units.val_mul, integral_const_mul] at e
  by_contra nz
  exact ne' (mul_right_cancel₀ nz (e.trans (one_mul _).symm))

private def coeff (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K] :
    ℕ → ℝ
  | 0 => 1
  | n+1 => (resCard K : ℝ)^(n+1) - (resCard K : ℝ)^n

private def term (j : ℕ) : Kˣ → ℂ :=
  (unitFiltration K j : Set Kˣ).indicator fun x =>
    coeff K j * ((χ x : ℂ)-1)

omit [MeasurableSpace K] [BorelSpace K] in
private lemma expansion {x : Kˣ} (hx : x ∈ unitFiltration K 0) :
    ((localWeight K x : ℝ) : ℂ) * ((χ x : ℂ)-1) =
      (Real.log (resCard K) : ℂ) * ∑ j ∈ Finset.range χ.conductor, term χ j x := by
  by_cases hx' : x ∈ unitFiltration K χ.conductor
  · have e : χ x = 1 := χ.unitFiltration_conductor_le_ker hx'
    have t j : term χ j x = 0 := by simp [term, Set.indicator, e]
    simp [t, e]
  have nx := mem_unitFiltration_zero.mp hx
  have nz : 1 - (x : K) ≠ 0 := by
    intro h
    exact hx' (by rw [show x = 1 from Units.ext (sub_eq_zero.mp h).symm]; exact Subgroup.one_mem _)
  have mem j : x ∈ unitFiltration K j ↔ (j : ℤ) ≤ ordInt (1-(x : K)) := by
    rw [← WithTop.coe_le_coe, mem_unitFiltration, and_iff_right nx, coe_ordInt nz,
        ← neg_sub 1 (x : K), AddValuation.map_neg]
    norm_cast
  obtain ⟨k, ek⟩ : ∃ k : ℕ, ordInt (1-(x : K)) = k := ⟨_, (Int.toNat_of_nonneg ((mem 0).mp hx)).symm⟩
  have mk j : x ∈ (unitFiltration K j : Set Kˣ) ↔ j ∈ Finset.range (k+1) := by
    simp [mem, ek]
  have lt : k < χ.conductor := by rw [mem, ek] at hx'; omega
  have tel (n : ℕ) : ∑ j ∈ Finset.range (n+1), coeff K j = (resCard K : ℝ)^n := by
    induction n with
    | zero => simp [coeff]
    | succ n ih => rw [Finset.sum_range_succ, ih, coeff]; ring
  have s : ∑ j ∈ Finset.range χ.conductor, term χ j x =
      ∑ j ∈ Finset.range (k+1), (coeff K j : ℂ) * ((χ x : ℂ)-1) := by
    rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt lt))]
    · exact Finset.sum_congr rfl fun j hj => indicator_of_mem ((mk j).mpr hj) _
    · exact fun j _ hj => indicator_of_notMem ((mk j).not.mpr hj) _
  have one : modulus K x = 1 := by ext; simp [coe_modulus, nx]
  rw [s, ← Finset.sum_mul, ← Complex.ofReal_sum, tel, localWeight, one,
    NNReal.sqrt_one, mul_one, NNReal.coe_div, localStep_nonarch,
    coe_modulus_eq_zpow nz, ek, zpow_neg, zpow_natCast, div_inv_eq_mul,
    Complex.ofReal_mul, mul_assoc]

omit [MeasurableSpace K] [BorelSpace K] [IsUltrametricDist K] [LocalFld K] in
private lemma cc : Continuous (fun x => (χ x : ℂ)) :=
  Units.continuous_val.comp χ.continuous

private lemma term_int (j : ℕ) : Integrable (term χ j) (mulHaar K) := by
  apply IntegrableOn.integrable_indicator _ (isOpen_unitFiltration K j).measurableSet
  apply ContinuousOn.integrableOn_compact (isCompact_unitFiltration K j)
  exact (continuous_const.mul ((cc χ).sub continuous_const)).continuousOn

private lemma term_eq {j : ℕ} (hj : j < χ.conductor) :
    ∫ x in (unitFiltration K 0 : Set Kˣ), term χ j x ∂mulHaar K = -1 := by
  have sub : (unitFiltration K j : Set Kˣ) ⊆ unitFiltration K 0 :=
    unitFiltration_antitone K (Nat.zero_le _)
  have m : coeff K j * (mulHaar K).real (unitFiltration K j) = 1 := by
    cases j with
    | zero => simp [coeff, mulHaar_real_unitFiltration_zero]
    | succ j => exact mulHaar_real_unitFiltration K j
  rw [term, setIntegral_indicator (isOpen_unitFiltration K j).measurableSet,
    inter_eq_self_of_subset_right sub, integral_const_mul, integral_sub,
    vanish χ hj (fun u hu x => Subgroup.mul_mem_cancel_left _ hu),
    setIntegral_const, Complex.real_smul, mul_one, zero_sub, mul_neg,
    ← Complex.ofReal_mul, m, Complex.ofReal_one]
  · exact (cc χ).continuousOn.integrableOn_compact (isCompact_unitFiltration K j)
  · exact continuousOn_const.integrableOn_compact (isCompact_unitFiltration K j)

private def t (x : Kˣ) := (localTime K x).toAdd
private def testF (h : ℝ → ℂ) (χ : LocalChar K) (x : Kˣ) : ℂ :=
  h (t x) * ((χ x : ℂ)-1)

private lemma unit_eq (h : ℝ → ℂ) :
    ∫ x in (unitFiltration K 0 : Set Kˣ), testF h χ x ∂localKernel K =
      -(χ.conductor : ℂ) * Real.log (resCard K) * h 0 := by
  have ms := (isOpen_unitFiltration K 0).measurableSet
  have e (x : Kˣ) (hx : x ∈ (unitFiltration K 0 : Set Kˣ)) :
      ((localWeight K x : ℝ) : ℂ) * testF h χ x =
      (h 0 * Real.log (resCard K)) * ∑ j ∈ Finset.range χ.conductor, term χ j x := by
    have tx : t x = 0 := by
      rw [t, localTime_norm, mem_unitFiltration_zero.mp hx]; simp
    rw [testF, tx, mul_left_comm, expansion χ hx, mul_assoc]
  rw [kernel_eq ms, setIntegral_congr_fun ms e, integral_const_mul,
    integral_finsetSum _ (fun j _ => (term_int χ j).restrict),
    Finset.sum_congr rfl (fun j hj => term_eq χ (Finset.mem_range.mp hj))]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

private def val (x : Kˣ) : ℤ := ordInt x.val

section
omit [MeasurableSpace K] [BorelSpace K]

private lemma cl (s : Set ℤ) : IsClopen ((val : Kˣ → ℤ) ⁻¹' s) :=
  (isClopen_discrete _).preimage (show Continuous (val : Kˣ → ℤ) from
    continuous_toAdd.comp (ordHom K).continuous)

private lemma val_inv (x : Kˣ) : val x⁻¹ = - val x :=
  congrArg Multiplicative.toAdd (map_inv (ordHom K) x)

private lemma val_zero (x : Kˣ) :
    x ∈ unitFiltration K 0 ↔ val x = 0 := by
  rw [mem_unitFiltration_zero, ← mem_localUnit, mem_localUnit_na]; rfl

private lemma weight_pos {x : Kˣ} (hx : 0 < val x) :
    (localWeight K x : ℝ) = Real.log (resCard K) * Real.exp (-t x / 2) := by
  have small : ‖(x : K)‖ < 1 := by
    rw [← ord_pos, ← coe_ordInt x.ne_zero]
    exact_mod_cast hx
  have d : modulus K (1-x) = 1 := by
    have h : ‖(1 : K)‖ ≠ ‖-(x : K)‖ := by simpa using small.ne'
    ext
    rw [coe_modulus, sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h,
      norm_neg, norm_one, max_eq_left small.le]
    simp
  have e : (NNReal.sqrt (modulus K x) : ℝ) = Real.exp (-t x / 2) := by
    rw [Real.coe_sqrt, ← exp_neg_localTime, Real.sqrt_eq_rpow, ← Real.exp_mul, t]
    ring_nf
  rw [localWeight, d, div_one, NNReal.coe_mul, localStep_nonarch, e]

end

private def shell (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    (n : ℕ+) : Set Kˣ := val ⁻¹' {((n : ℕ) : ℤ)}

private lemma shell_ms (n : ℕ+) : MeasurableSet (shell K n) := (cl _).1.measurableSet

private lemma shell_avg (n : ℕ+) :
    ∫ x in shell K n, (χ x : ℂ) ∂mulHaar K = (χ.roots.map (· ^ (n : ℕ))).sum := by
  by_cases h : χ.Unramified
  · have e (x : Kˣ) (hx : x ∈ shell K n) :
        (χ x : ℂ) = (χ (uniformizer K) : ℂ)^(n : ℕ) := by
      rw [h.apply_eq, show ordInt x.val = (n : ℕ) from hx, zpow_natCast, Units.val_pow_eq_pow_val]
    have one : mulHaar K (shell K n) = 1 := mulHaar_shell K _
    rw [setIntegral_congr_fun (shell_ms n) e, setIntegral_const, Measure.real, one, h.roots_eq]
    simp
  · have pos : 0 < χ.conductor := Nat.pos_of_ne_zero ((χ.conductor_eq_zero).not.mpr h)
    have hs (u : Kˣ) (hu : u ∈ unitFiltration K 0) (x : Kˣ) :
        u * x ∈ shell K n ↔ x ∈ shell K n := by
      have e : val (u*x) = val u + val x := ordInt_mul u.ne_zero x.ne_zero
      simp [shell, e, (val_zero u).mp hu]
    rw [vanish χ pos hs, roots_eq_zero h]
    simp

private lemma shell_eq (h : ℝ → ℂ) (n : ℕ+) :
    ∫ x in shell K n, h (t x) * χ x ∂localKernel K = χ.primePiece h n := by
  let l := Real.log (resCard K)
  let r : ℝ := (n : ℕ) * l
  have eq (x : Kˣ) (hx : x ∈ shell K n) :
      ((localWeight K x : ℝ) : ℂ) * (h (t x) * χ x) =
        (↑(l * Real.exp (-r/2)) * h r) * χ x := by
    have e : val x = (n : ℕ) := hx
    have tx : t x = r := by
      rw [t, localTime_na, show ordInt x.val = (n : ℕ) from e, Int.cast_natCast]
    rw [weight_pos (by rw [e]; exact_mod_cast n.pos), tx, ← mul_assoc]
  rw [kernel_eq (shell_ms n), setIntegral_congr_fun (shell_ms n) eq, integral_const_mul,
    shell_avg]
  exact mul_right_comm ..

variable {h : ℝ → ℂ}

private lemma plus (ch : Continuous h) (kh : HasCompactSupport h) :
    Damping.Costs ((localKernel K).restrict (val ⁻¹' Ioi 0))
      (fun x => h (t x) * χ x) (∑' n, χ.primePiece h n) := by
  let s : Set Kˣ := val ⁻¹' Ioi 0
  have cs : IsClopen s := cl _
  have ev : sᶜ ∈ nhds 1 := cs.isClosed.isOpen_compl.mem_nhds (by simp [s, val])
  let a := s.indicator (fun x => (χ x : ℂ))
  have ia : Integrable (fun x => h (t x) * a x) (localKernel K) :=
    integrable_gap ch kh (cs.continuous_indicator (cc χ))
      (mem_of_superset ev fun _ hx => indicator_of_notMem hx _)
  have hi : IntegrableOn (fun x => h (t x) * (χ x : ℂ)) (val ⁻¹' Ioi 0) (localKernel K) :=
    ia.restrict.congr (by
      filter_upwards [ae_restrict_mem cs.isClosed.measurableSet] with x hx
      simp [a, show x ∈ s from hx])
  refine ⟨hi, ?_⟩
  have u : val ⁻¹' Ioi 0 = ⋃ n, shell K n := by
    ext x
    rw [mem_iUnion]
    change 0 < val x ↔ ∃ n : ℕ+, val x = (n : ℕ)
    constructor
    · intro hx
      exact ⟨⟨(val x).toNat, by omega⟩, (Int.toNat_of_nonneg hx.le).symm⟩
    · rintro ⟨n, hn⟩
      rw [hn]; exact_mod_cast n.pos
  have d : Pairwise (Function.onFun Disjoint (shell K)) := by
    intro i j ne
    refine disjoint_left.mpr fun x hx hy => ne ?_
    exact_mod_cast ((show val x = (i : ℕ) from hx).symm.trans
      (show val x = (j : ℕ) from hy))
  rw [u] at hi ⊢
  rw [integral_iUnion shell_ms d hi]
  exact tsum_congr (shell_eq χ h)

private lemma plus_sub (ch : Continuous h) (kh : HasCompactSupport h) :
    ∫ x in val ⁻¹' Ioi 0, testF h χ x ∂localKernel K =
      (∑' n, χ.primePiece h n) - ∑' n, (1 : LocalChar K).primePiece h n := by
  have e := ((plus χ ch kh).sub (plus 1 ch kh)).2
  rw [← e]
  congr 1
  ext x
  simp [testF, mul_sub]

private lemma minus (hχ : χ.IsUnitary) (h : ℝ → ℂ) :
    ∫ x in val ⁻¹' Iio 0, testF h χ x ∂localKernel K =
      conj (∫ x in val ⁻¹' Ioi 0, testF (flipH h) χ x ∂localKernel K) := by
  rw [← (inv_preserving_localKernel K).setIntegral_preimage_emb
    (MeasurableEquiv.inv Kˣ).measurableEmbedding, ← integral_conj,
    show Inv.inv ⁻¹' (val ⁻¹' Iio 0) = val ⁻¹' Ioi 0 from by ext; simp [val_inv]]
  congr 1
  ext x
  rw [testF, testF, map_mul, map_sub, map_one, flipH, starRingEnd_self_apply,
    ← hχ.inv_eq_conj, map_inv]
  rw [show χ⁻¹ x = (χ x)⁻¹ from rfl]
  simp [t]

private lemma main (hχ : χ.IsUnitary) (ch : Continuous h) (kh : HasCompactSupport h) :
    Damping.Costs (localKernel K) (testF h χ)
      (herm χ.halfFinite h - herm (1 : LocalChar K).halfFinite h) := by
  have hi : Integrable (testF h χ) (localKernel K) := by
    apply integrable_gap ch kh ((cc χ).sub continuous_const)
    filter_upwards [χ.eventually_eq 1] with x hx
    simp [hx]
  refine ⟨hi, ?_⟩
  have c : Continuous (flipH h) := by unfold flipH; fun_prop
  have k : HasCompactSupport (flipH h) :=
    (kh.comp_homeomorph (Homeomorph.neg _)).comp_left (map_zero conj)
  have u : univ = (val ⁻¹' Ioi 0 ∪ val ⁻¹' Iio 0) ∪ (unitFiltration K 0 : Set Kˣ) := by
    ext x; simp [val_zero]; omega
  have d : Disjoint (val ⁻¹' Ioi 0 ∪ val ⁻¹' Iio 0) (unitFiltration K 0 : Set Kˣ) := by
    simp only [disjoint_left, mem_union, mem_preimage, mem_Iio, mem_Ioi, SetLike.mem_coe, val_zero]
    intros; omega
  have d' : Disjoint ((val : Kˣ → ℤ) ⁻¹' Ioi 0) (val ⁻¹' Iio 0) :=
    disjoint_left.mpr fun x h k => lt_asymm (show 0 < val x from h) k
  rw [← setIntegral_univ, u,
    setIntegral_union d (isOpen_unitFiltration K _).measurableSet hi.restrict hi.restrict,
    setIntegral_union d' (cl _).1.measurableSet hi.restrict hi.restrict, unit_eq,
    minus χ hχ, plus_sub χ ch kh, plus_sub χ c k]
  have e : conj (flipH h 0) = h 0 := by simp [flipH]
  simp only [herm, halfFinite, conductor_one, map_sub, map_mul, map_div₀, map_ofNat,
    Complex.conj_ofReal, e]
  simp only [Complex.ofReal_mul, Complex.ofReal_natCast, Nat.cast_zero, Complex.ofReal_zero]
  ring

lemma finite_rule : KernelRule K 1 halfFinite := by
  intro h ch kh
  apply Damping.Symbol.one
  intro η
  rw [show PontryaginDual.toUnits (1 : Kˣ →ₜ* Circle) = 1 from PontryaginDual.toUnits_one]
  have H := main _ (PontryaginDual.isUnitary_toUnits η) ch.continuous kh
  refine H.congr (Filter.Eventually.of_forall fun x => ?_)
  rfl

end LocalChar
end OAI.NumberTheory.Langlands
