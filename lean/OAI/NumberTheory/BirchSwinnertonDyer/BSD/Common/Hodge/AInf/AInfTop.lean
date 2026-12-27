module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Frequency
public import Mathlib.RingTheory.WittVector.TeichmullerSeries
public import Mathlib.RingTheory.AdicCompletion.Topology

/-!
# The weak topology on A_inf

This is the (p,z)-adic topology, equivalently the Witt coefficient topology.
In particular A_inf is complete both in this topology and in the p-adic topology.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.AInf

open Topology Filter

variable {p : Nat.Primes}

abbrev coeff (x : AInf p) := (toWitt x).coeff

instance : UniformSpace (AInf p) := .comap coeff inferInstance

theorem coeff_bijective : Function.Bijective (coeff (p := p)) := by
  constructor
  · intro x y h
    exact toWitt.injective (WittVector.ext (congrFun h))
  · intro f
    refine ⟨toWitt.symm (WittVector.mk p f), ?_⟩
    rw [coeff, RingEquiv.apply_symm_apply]
    rfl

theorem coeff_uniform : IsUniformEmbedding (coeff (p := p)) :=
  ⟨⟨rfl⟩, coeff_bijective.injective⟩

theorem coeff_continuous (n : ℕ) : Continuous fun x : AInf p => coeff x n :=
  (continuous_apply n).comp coeff_uniform.uniformContinuous.continuous

instance : T2Space (AInf p) := coeff_uniform.isEmbedding.t2Space

instance : CompleteSpace (AInf p) := by
  have := (isClosed_le (continuous_norm (E := Tilt p)) (continuous_const (y := 1)))
  have : CompleteSpace (TiltInt p) := this.completeSpace_coe
  refine coeff_uniform.completeSpace ?_
  rw [Set.range_eq_univ.mpr coeff_bijective.surjective]
  exact isClosed_univ.isComplete

theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → AInf p} :
    Continuous f ↔ ∀ n, Continuous (fun x => coeff (f x) n) :=
  coeff_uniform.isInducing.continuous_iff.trans continuous_pi_iff

private theorem uc_mul :
    UniformContinuous (fun x : TiltInt p × TiltInt p => x.1 * x.2) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y => ?_).uniformContinuous
  rw [NNReal.coe_one, one_mul, Prod.dist_eq, dist_eq_norm, dist_eq_norm, dist_eq_norm,
      show x.1 * x.2 - y.1 * y.2 = (x.1-y.1) * x.2 + y.1 * (x.2-y.2) by
        rw [sub_mul, mul_sub, sub_add_sub_cancel]]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max
    ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) x.2.property))
    ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) y.1.property)))

private theorem uc_peval (f : MvPolynomial (Fin 2 × ℕ) ℤ) :
    UniformContinuous fun x : AInf p × AInf p =>
      WittVector.peval f ![coeff x.1, coeff x.2] := by
  unfold WittVector.peval
  induction f using MvPolynomial.induction_on with
  | C => simp only [MvPolynomial.aeval_C]; exact uniformContinuous_const
  | add _ _ hf hg => simp only [map_add]; exact hf.add hg
  | mul_X _ i hf =>
    simp only [map_mul, MvPolynomial.aeval_X]
    refine uc_mul.comp (hf.prodMk ?_)
    rcases i with ⟨i,n⟩
    have u := uniformContinuous_pi.mp (coeff_uniform (p := p)).uniformContinuous n
    fin_cases i
    · exact u.comp uniformContinuous_fst
    · exact u.comp uniformContinuous_snd

instance : IsUniformAddGroup (AInf p) where
  uniformContinuous_sub := by
    rw [coeff_uniform.uniformContinuous_iff, uniformContinuous_pi]
    intro n
    simp only [Function.comp_apply, coeff, map_sub, WittVector.sub_coeff]
    exact uc_peval _

theorem uniformContinuous_mul :
    UniformContinuous (fun x : AInf p × AInf p => x.1 * x.2) := by
  rw [coeff_uniform.uniformContinuous_iff, uniformContinuous_pi]
  intro n
  simp only [Function.comp_apply, coeff, map_mul, WittVector.mul_coeff]
  exact uc_peval _

instance : IsTopologicalRing (AInf p) where
  continuous_mul := uniformContinuous_mul.continuous

theorem continuous_teich : Continuous (teich (p := p)) := by
  rw [continuous_iff]
  intro n
  simp only [coeff, toWitt_teich]
  cases n with
  | zero => simp only [WittVector.teichmuller_coeff_zero]; exact continuous_id
  | succ n =>
    simp only [WittVector.teichmuller_coeff_pos _ _ _ (Nat.succ_pos n)]
    exact continuous_const

theorem continuous_red : Continuous (red (p := p)) := by
  have : ⇑(red (p := p)) = (fun x => coeff x 0) :=
    funext fun x => (constantCoeff_toWitt x).symm
  rw [this]
  exact coeff_continuous _

theorem coeff_phi (x : AInf p) (n : ℕ) : coeff (phi x) n = TiltInt.phi (coeff x n) := by
  rw [coeff, toWitt_phi, WittVector.frobeniusEquiv_apply, WittVector.coeff_frobenius_charP]
  rfl

theorem continuous_phi : Continuous (phi (p := p)) := by
  rw [continuous_iff]
  simp only [coeff_phi, TiltInt.phi_apply]
  exact fun n => (coeff_continuous n).pow _

theorem continuous_root : Continuous (TiltInt.phi (p := p)).symm := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε ^ (p : ℕ), pow_pos hε _, fun y hy => ?_⟩
  by_contra! hh
  have hp := pow_le_pow_left₀ hε.le hh (p : ℕ)
  rw [dist_eq_norm, ← norm_pow, ← map_sub, ← TiltInt.phi_apply,
      RingEquiv.apply_symm_apply, ← dist_eq_norm] at hp
  exact hy.not_ge hp

theorem continuous_phi_symm : Continuous (phi (p := p)).symm := by
  rw [continuous_iff]
  have (x : AInf p) (n : ℕ) : coeff (phi.symm x) n = TiltInt.phi.symm (coeff x n) := by
    apply TiltInt.phi.injective
    rw [RingEquiv.apply_symm_apply, ← coeff_phi, RingEquiv.apply_symm_apply]
  simp only [this]
  exact fun n => continuous_root.comp (coeff_continuous n)

theorem continuous_phi_zpow (i : ℤ) : Continuous (phi (p := p) ^ i : AInf p ≃+* AInf p) := by
  cases i with
  | ofNat n =>
    change Continuous (phi (p := p) ^ (n : ℤ) : AInf p ≃+* AInf p)
    rw [zpow_natCast, RingAut.coe_pow]
    exact continuous_phi.iterate _
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow, RingAut.coe_pow]
    exact continuous_phi_symm.iterate _

section adic

theorem tendsto_p_pow :
    Tendsto (fun n : ℕ => (p : AInf p)^n) atTop (𝓝 0) := by
  rw [coeff_uniform.isInducing.tendsto_nhds_iff, tendsto_pi_nhds]
  intro i
  refine tendsto_nhds_of_eventually_eq ?_
  filter_upwards [eventually_gt_atTop i] with n hn
  simp only [Function.comp_apply, coeff, map_pow, map_natCast, map_zero, WittVector.zero_coeff]
  exact WittVector.coeff_p_pow_eq_zero _ _ hn.ne

theorem tendsto_z_pow :
    Tendsto (fun n : ℕ => z p ^ n) atTop (𝓝 0) := by
  have h : ‖pFlat p‖ < 1 := (valp_pos p).mp ((v_pFlat p).symm ▸ zero_lt_one)
  have := (continuous_teich.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h)
  simpa only [Function.comp_def, z, map_pow, map_zero] using this

private theorem mul_mem_aux {R : Type*} [MulZeroClass R] [UniformSpace R]
    (hu : UniformContinuous (fun a : R × R => a.1 * a.2)) {U : Set R} (hU : U ∈ 𝓝 0) :
    ∀ᶠ x in 𝓝 0, ∀ y, x * y ∈ U := by
  have h := hu (mem_nhds_uniformity_iff_right.mp hU)
  rw [uniformity_prod_eq_prod, mem_map] at h
  obtain ⟨s, hs, t, ht, h⟩ := mem_prod_iff.mp h
  filter_upwards [mem_nhds_left 0 hs] with x hx
  intro y
  have hp : ((0,x),(y,y)) ∈ s ×ˢ t := ⟨hx, refl_mem_uniformity ht⟩
  exact h hp (zero_mul y)

theorem eventually_mul_mem {U : Set (AInf p)} (hU : U ∈ 𝓝 0) :
    ∀ᶠ x in 𝓝 0, ∀ y, x * y ∈ U :=
  mul_mem_aux uniformContinuous_mul hU

theorem exists_pow_span_subset {x : AInf p} (hx : Tendsto (fun n : ℕ => x ^ n) atTop (𝓝 0))
    {U : Set (AInf p)} (hU : U ∈ 𝓝 0) :
    ∃ n : ℕ, (↑(Ideal.span {x} ^ n) : Set (AInf p)) ⊆ U := by
  obtain ⟨n,hn⟩ := (hx.eventually (eventually_mul_mem hU)).exists
  refine ⟨n, fun y hy => ?_⟩
  change y ∈ Ideal.span {x} ^ n at hy
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hy
  obtain ⟨z,rfl⟩ := hy
  exact hn z

theorem exists_pz_pow_subset {U : Set (AInf p)} (hU : U ∈ 𝓝 0) :
    ∃ k : ℕ, (↑(Ideal.span {(p : AInf p), z p} ^ k) : Set (AInf p)) ⊆ U := by
  obtain ⟨V,hVo,hV,hVV⟩ := exists_open_nhds_zero_add_subset hU
  obtain ⟨n, hn⟩ := exists_pow_span_subset tendsto_p_pow (hVo.mem_nhds hV)
  obtain ⟨m, hm⟩ := exists_pow_span_subset tendsto_z_pow (hVo.mem_nhds hV)
  rw [Ideal.span_insert]
  refine ⟨n+m, fun x hx => ?_⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (Ideal.sup_pow_add_le_pow_sup_pow hx)
  exact hVV ⟨a, hn ha, b, hm hb, rfl⟩

/-- The i-th Teichmüller digit. -/
def digit (x : AInf p) (i : ℕ) : TiltInt p :=
  (TiltInt.phi.symm ^ i) (coeff x i)

theorem digit_continuous (i : ℕ) : Continuous (fun x : AInf p => digit x i) := by
  simp only [digit, RingAut.coe_pow]
  exact (continuous_root.iterate i).comp (coeff_continuous i)

@[simp] theorem digit_zero (i : ℕ) : digit (0 : AInf p) i = 0 := by simp [digit, coeff]

theorem digit_sum (x : AInf p) (n : ℕ) :
    (p : AInf p)^(n+1) ∣ x - ∑ i ∈ Finset.Iic n, teich (digit x i) * (p : AInf p)^i := by
  rw [← map_dvd_iff toWitt]
  simp only [map_pow, map_natCast, map_sub, map_sum, map_mul, toWitt_teich]
  exact WittVector.dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff _ _

theorem eventually_dvd {b : TiltInt p} (hb : b ≠ 0) : ∀ᶠ x in 𝓝 0, b ∣ x := by
  have hb' : b.val ≠ 0 := fun e => hb (Subtype.ext e)
  filter_upwards [Metric.ball_mem_nhds (0 : TiltInt p) (norm_pos_iff.mpr hb)] with x hx
  rw [Metric.mem_ball, dist_zero_right] at hx
  refine ⟨⟨x.val / b.val, ?_⟩, Subtype.ext (mul_div_cancel₀ _ hb').symm⟩
  change ‖x.val / b.val‖ ≤ 1
  rw [norm_div, div_le_one (norm_pos_iff.mpr hb')]
  exact hx.le

theorem isOpen_of_teich_mem (I : Ideal (AInf p)) {b : TiltInt p} (hb : b ≠ 0)
    (ht : teich b ∈ I) {n : ℕ} (hp : (p : AInf p)^n ∈ I) : IsOpen (I : Set (AInf p)) := by
  apply I.toAddSubgroup.isOpen_of_mem_nhds (g := 0)
  have hd (i : ℕ) : Tendsto (fun x : AInf p => digit x i) (𝓝 0) (𝓝 0) := by
    simpa only [digit_zero] using (digit_continuous i).tendsto (0 : AInf p)
  have : ∀ᶠ x in 𝓝 (0 : AInf p), ∀ i ∈ Finset.Iic n, b ∣ digit x i :=
    (eventually_all_finite (Finset.finite_toSet _)).mpr
      (fun i _ => (hd i).eventually (eventually_dvd hb))
  filter_upwards [this] with x hx
  have hsum : ∑ i ∈ Finset.Iic n, teich (digit x i) * (p : AInf p)^i ∈ I :=
    I.sum_mem fun i hi => I.mul_mem_right _ (I.mem_of_dvd (map_dvd teich (hx i hi)) ht)
  exact (I.sub_mem_iff_left hsum).mp (I.mem_of_dvd (digit_sum x n)
    (I.mem_of_dvd (pow_dvd_pow _ (Nat.le_succ _)) hp))

theorem isOpen_of_red (I : Ideal (AInf p)) {a : AInf p} (ha : red a ≠ 0)
    (haI : a ∈ I) {n : ℕ} (hp : (p : AInf p)^n ∈ I) : IsOpen (I : Set (AInf p)) := by
  refine isOpen_of_teich_mem I (pow_ne_zero n ha) ?_ hp
  let q := Ideal.Quotient.mk I
  have hd : (p : AInf p) ∣ teich (red a) - a := by
    rw [← red_eq_zero, map_sub, red_teich, sub_self]
  have hq : q (p : AInf p) ∣ q (teich (red a)) := by
    have hz : q a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr haI
    simpa only [map_sub, hz, sub_zero] using map_dvd q hd
  have hz : q (p : AInf p) ^ n = 0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_pow, map_pow]
  exact zero_dvd_iff.mp ((dvd_of_eq hz.symm).trans (pow_dvd_pow_of_dvd hq _))

private theorem red_z_ne : red (z p) ≠ 0 := by
  rw [red_z]
  intro h
  have hs := sharp_pFlat p
  rw [h, map_zero] at hs
  exact (Nat.cast_ne_zero.mpr p.2.ne_zero) hs.symm

theorem isAdic (p : Nat.Primes) : IsAdic (Ideal.span {(p : AInf p), z p}) := by
  rw [isAdic_iff]
  refine ⟨fun n => isOpen_of_red _ (a := z p ^ n) ?_ (Ideal.pow_mem_pow ?_ n)
    (Ideal.pow_mem_pow ?_ n), fun U => exists_pz_pow_subset⟩
  · rw [map_pow]
    exact pow_ne_zero _ red_z_ne
  · exact Ideal.subset_span (by simp)
  · exact Ideal.subset_span (by simp)

instance : IsAdicComplete (Ideal.span {(p : AInf p), z p}) (AInf p) :=
  (isAdic p).isAdicComplete_iff.mpr ⟨inferInstance,inferInstance⟩

private theorem prime_p : Prime (p : AInf p) := by
  refine ⟨Nat.cast_ne_zero.mpr p.2.ne_zero, fun hu => ?_, fun a b => ?_⟩
  · exact (hu.map red).ne_zero ((red_eq_zero _).mpr dvd_rfl)
  · simp only [← red_eq_zero, map_mul]
    exact mul_eq_zero.mp

private theorem dvd_of_approx {a x : AInf p} (h : red a ≠ 0)
    (hx : ∀ n : ℕ, ∃ c : AInf p, (p : AInf p)^n ∣ x - a*c) :
    a ∣ x := by
  choose c hc using hx
  have hcc {m n : ℕ} (hmn : m ≤ n) : (p : AInf p)^m ∣ c m - c n := by
    refine prime_p.pow_dvd_of_dvd_mul_left m (mt (red_eq_zero _).mpr h) ?_
    rw [mul_sub, ← sub_sub_sub_cancel_left (c := x)]
    exact dvd_sub ((pow_dvd_pow _ hmn).trans (hc n)) (hc m)
  obtain ⟨b,hb⟩ : ∃ b, ∀ n : ℕ, (p : AInf p)^n ∣ c n - b := by
    simpa only [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton] using
      (IsPrecomplete.prec' (I := Ideal.span {(p : AInf p)}) c
        (by simpa only [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem,
          Ideal.span_singleton_pow, Ideal.mem_span_singleton] using @hcc))
  refine ⟨b, sub_eq_zero.mp (IsHausdorff.haus' (I := Ideal.span {(p : AInf p)}) _ fun n => ?_)⟩
  rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
  rw [← sub_add_sub_cancel x (a * c n), ← mul_sub]
  exact dvd_add (hc n) (dvd_mul_of_dvd_right (hb n) a)

theorem isClosed_span {a : AInf p} (h : red a ≠ 0) :
    IsClosed (Ideal.span {a} : Set (AInf p)) := by
  rw [← closure_subset_iff_isClosed]
  intro x hx
  apply Ideal.mem_span_singleton.mpr
  refine dvd_of_approx h fun n => ?_
  let I := Ideal.span {a} ⊔ Ideal.span {(p : AInf p)^n}
  have hI : IsClosed (I : Set (AInf p)) := by
    apply I.toAddSubgroup.isClosed_of_isOpen
    exact isOpen_of_red I h
      ((show Ideal.span {a} ≤ I from le_sup_left) (Ideal.mem_span_singleton_self a))
      ((show _ ≤ I from le_sup_right) (Ideal.mem_span_singleton_self _))
  have hxI : x ∈ I := closure_minimal (show Ideal.span {a} ≤ I from le_sup_left) hI hx
  obtain ⟨b,hb,e,he,hx'⟩ := Submodule.mem_sup.mp hxI
  obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton.mp hb
  exact ⟨c, (show x - a*c = e by rw [← hx', add_sub_cancel_left]) ▸
    Ideal.mem_span_singleton.mp he⟩

private theorem complete_of_le {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] {I J : Ideal R} [IsAdicComplete I R]
    (hI : IsAdic I) (hle : J ≤ I) (hc : ∀ n : ℕ, IsClosed (↑(J^n) : Set R)) :
    IsAdicComplete J R where
  haus' x hx := IsHausdorff.haus' (I := I) x fun n => by
    have := hx n
    rw [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem] at this ⊢
    exact Ideal.pow_right_mono hle n this
  prec' f hf := by
    obtain ⟨x,hx⟩ := IsPrecomplete.prec' (I := I) f (fun {m n} hmn => by
      have := hf hmn
      rw [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem] at this ⊢
      exact Ideal.pow_right_mono hle m this)
    simp only [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem] at hx hf ⊢
    have ht : Tendsto (fun n => f n - x) atTop (𝓝 0) := by
      rw [hI.hasBasis_nhds_zero.tendsto_right_iff]
      intro m _
      filter_upwards [eventually_ge_atTop m] with n hn
      exact Ideal.pow_le_pow_right hn (hx n)
    have ht' : Tendsto f atTop (𝓝 x) := by simpa using ht.add_const x
    refine ⟨x, fun m => (hc m).mem_of_tendsto (ht'.const_sub (f m)) ?_⟩
    filter_upwards [eventually_ge_atTop m] with n hn
    exact hf hn

instance : IsAdicComplete (Ideal.span {z p}) (AInf p) := by
  refine complete_of_le (isAdic p) (Ideal.span_mono (by simp)) fun n => ?_
  rw [Ideal.span_singleton_pow]
  exact isClosed_span (by rw [map_pow]; exact pow_ne_zero _ red_z_ne)

end adic

instance [SecondCountableTopology (TiltInt p)] : SecondCountableTopology (AInf p) :=
  coeff_uniform.isInducing.secondCountableTopology

instance [ContinuousSMul (Gp p) (TiltInt p)] : ContinuousSMul (Gp p) (AInf p) where
  continuous_smul := by
    rw [continuous_iff]
    intro n
    simp only [coeff, toWitt_smul, WittVector.map_coeff]
    exact continuous_fst.smul ((coeff_continuous n).comp continuous_snd)

theorem countable_quotient [SecondCountableTopology (TiltInt p)]
    {I : Ideal (AInf p)} (h : IsOpen (I : Set (AInf p))) : Countable (AInf p ⧸ I) := by
  change Countable (AInf p ⧸ I.toAddSubgroup)
  have : DiscreteTopology (AInf p ⧸ I.toAddSubgroup) := QuotientAddGroup.discreteTopology h
  exact countable_of_Lindelof_of_discrete

instance : ContinuousSMul ℤ_[p] (AInf p) where
  continuous_smul := by
    have hc : Continuous (algebraMap ℤ_[p] (AInf p)) := by
      apply continuous_of_continuousAt_zero
      rw [ContinuousAt, map_zero, (isAdic p).hasBasis_nhds_zero.tendsto_right_iff]
      intro n _
      have hp : 0 < ((p : ℕ) : ℝ) := Nat.cast_pos.mpr p.2.pos
      filter_upwards [Metric.closedBall_mem_nhds (0 : ℤ_[p]) (zpow_pos hp (-(n : ℤ)))] with x hx
      rw [Metric.mem_closedBall, dist_zero_right, PadicInt.norm_le_pow_iff_mem_span_pow,
          Ideal.mem_span_singleton] at hx
      have hd := map_dvd (algebraMap ℤ_[p] (AInf p)) hx
      rw [map_pow, map_natCast] at hd
      exact Ideal.mem_of_dvd _ hd (Ideal.pow_mem_pow (Ideal.subset_span (by simp)) n)
    simp only [Algebra.smul_def]
    exact (hc.comp continuous_fst).mul continuous_snd

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.AInf
