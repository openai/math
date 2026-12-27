module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Vapor

/-! # The phase jet range calculation -/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Vapor.Impl

open Common Common.Hodge P3 _root_.MeasureTheory MeasureTheory Disk Filter
open scoped Topology

variable {p : Nat.Primes} {τ : ℕ} {a b : ℝ}

private lemma legJ_zero (i : ℤ) (x : AInf p) :
    legJ p τ i x = 0 ↔ AInf.xi p i ^ τ ∣ x := by
  rw [legJ_apply, legPlus_apply, ← IsScalarTower.algebraMap_apply,
    Jet.ainf_eq_zero,
    ← map_dvd_iff (AInf.phi ^ (-i)) (a := AInf.xi p i ^ τ),
    map_pow, AInf.phi_zpow_xi, add_neg_cancel]

private lemma prod_dvd (s : Finset ℤ) (x : AInf p)
    (h : ∀ i ∈ s, legJ p τ i x = 0) :
    (∏ i ∈ s, AInf.xi p i) ^ τ ∣ x := by
  induction s using Finset.induction_on generalizing x with
  | empty => simp
  | @insert i s hi ih =>
    obtain ⟨y,rfl⟩ := (legJ_zero ..).mp (h i (Finset.mem_insert_self ..))
    rw [Finset.prod_insert hi, mul_pow]
    refine mul_dvd_mul_left _ (ih y fun j hj => ?_)
    have hu := (legPlus_xi_unit p (show j ≠ i by rintro rfl; exact hi hj)).map
      (algebraMap _ (Jet p τ))
    apply (show IsUnit (legJ p τ j (AInf.xi p i)) from hu).pow τ |>.mul_left_cancel
    rw [mul_zero, ← map_pow, ← map_mul, h j (Finset.mem_insert_of_mem hj)]

private lemma div {x z : Brume p} (h : ∀ q, Brume.eval q z ∣ Brume.eval q x)
    (hz : ∀ q, IsUnit (Mer.of p (Brume.eval q z))) : z ∣ x := by
  choose f hf using h
  have hw : Wispy f := by
    intro n
    have he (q) : Brume.red p n x q = Brume.red p n z q * WInt.map p n (f q) := by
      rw [Brume.red_apply, Brume.red_apply, hf, map_mul]
    obtain ⟨g,hg⟩ := SimpleFunc.pointwise_choice₂ (fun a b c => a = b * c)
      (Brume.red p n x) (Brume.red p n z) (fun q => ⟨_,he q⟩)
    refine ⟨g, fun q => WLoc.ι_injective ?_⟩
    have hu : IsUnit (WLoc.ι (Brume.red p n z q)) := by
      rw [Brume.red_apply, WLoc.ι_map, ← Mer.toWLoc_of]
      exact (hz q).map _
    apply hu.mul_left_cancel
    rw [← map_mul, ← map_mul, ← hg, ← he]
  exact ⟨Brume.mk f hw, Brume.ext fun q => by rw [map_mul, Brume.eval_mk, hf]⟩

lemma xi_pow_dvd {x : Brume p}
    (h : ∀ q i hi, eval q i hi (of p a b τ x) = 0) :
    Brume.xi p a b ^ τ ∣ x := by
  apply div
  · intro q
    rw [map_pow, Brume.eval_xi]
    exact prod_dvd _ _ fun i hi => by rw [← eval_of _ i (a := a) (b := b) hi, h]
  · intro q
    rw [map_pow, Brume.eval_xi, map_pow, ← Mer.val_xiProdUnit]
    exact (Units.isUnit _).pow _

section LiftBall

variable (i : ℤ)

private lemma range_one (x : Jet p τ) (hx : ‖x‖ ≤ 1) :
    ∃ y, legJ p τ i y = x := by
  obtain ⟨y,hy⟩ := (Jet.unitBall x).mp hx
  exact ⟨(AInf.phi ^ i) y, by rw [legJ_apply, legPlus_phi, sub_self, legPlus_zero,
    ← IsScalarTower.algebraMap_apply, hy]⟩

private lemma range_pow (n : ℕ) (x : Jet p τ) (hx : ‖x‖ ≤ ‖(p : ℚ_[p])^n‖) :
    ∃ y, legJ p τ i (p^n * y) = x := by
  have hn : (p : ℚ_[p])^n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr p.prop.ne_zero)
  obtain ⟨y,hy⟩ := range_one i (((p : ℚ_[p])^n)⁻¹ • x) (by
    rw [norm_smul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr hn), mul_one]
    exact hx)
  exact ⟨y, by rw [map_mul, map_pow, map_natCast, hy, ← map_natCast
    (algebraMap ℚ_[p] (Jet p τ)), ← map_pow, ← Algebra.smul_def, smul_inv_smul₀ hn]⟩

private def digit (n : ℕ) (x : Jet p τ) : AInf p :=
  Classical.epsilon fun y => legJ p τ i (p^n * y) ∈ Metric.closedBall x ‖(p : ℚ_[p])^(n+1)‖

private lemma lc_digit (n : ℕ) :
    IsLocallyConstant (digit (p := p) (τ := τ) i n) := by
  refine (IsLocallyConstant.iff_exists_open _).mpr fun x =>
    ⟨Metric.closedBall x ‖(p : ℚ_[p])^(n+1)‖,
      IsUltrametricDist.isOpen_closedBall x (norm_ne_zero_iff.mpr
        (pow_ne_zero _ (Nat.cast_ne_zero.mpr p.prop.ne_zero))),
      Metric.mem_closedBall_self (norm_nonneg _), fun y hy => ?_⟩
  -- predicate eta expansion may differ; congrArg
  unfold digit
  rw [IsUltrametricDist.closedBall_eq_of_mem hy]

private lemma digit_ok (n : ℕ) (x : Jet p τ) (hx : ‖x‖ ≤ ‖(p : ℚ_[p])^n‖) :
    ‖x - legJ p τ i (p^n * digit i n x)‖ ≤ ‖(p : ℚ_[p])^(n+1)‖ := by
  rw [← dist_eq_norm, dist_comm, ← Metric.mem_closedBall]
  obtain ⟨y,hy⟩ := range_pow i n x hx
  unfold digit
  exact Classical.epsilon_spec
    (p := fun y => legJ p τ i (p^n * y) ∈ Metric.closedBall x ‖(p : ℚ_[p])^(n+1)‖)
    ⟨y,by rw [hy]; exact Metric.mem_closedBall_self (norm_nonneg _)⟩

private def part : ℕ → Jet p τ → AInf p
  | 0 => fun _ => 0
  | n+1 => fun x => part n x + p^n * digit i n (x - legJ p τ i (part n x))

private lemma lc_part (n : ℕ) :
    IsLocallyConstant (part (p := p) (τ := τ) i n) := by
  induction n with
  | zero => exact IsLocallyConstant.const _
  | succ n ih =>
    exact ih.add (((lc_digit i n).comp_continuous
      (continuous_id.sub (ih.comp (legJ p τ i)).continuous)).comp (p^n * ·))

private lemma part_dist (x : Jet p τ) (hx : ‖x‖ ≤ 1) (n : ℕ) :
    ‖x - legJ p τ i (part i n x)‖ ≤ ‖(p : ℚ_[p])^n‖ := by
  induction n with
  | zero => simpa [part]
  | succ n ih =>
    rw [part, map_add, ← sub_sub]
    exact digit_ok i n _ ih

private lemma exists_lim (x : Jet p τ) :
    ∃ y, ∀ n : ℕ, (p : AInf p)^n ∣ part i n x - y := by
  have h {m n : ℕ} (hmn : m ≤ n) : (p : AInf p)^m ∣ part i m x - part i n x := by
    induction n,hmn using Nat.le_induction with
    | base => simp
    | succ n hm ih =>
      rw [part, ← sub_sub]
      exact dvd_sub ih (dvd_mul_of_dvd_left (pow_dvd_pow _ hm) _)
  simpa only [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton] using
    (IsPrecomplete.prec' (I := Ideal.span {(p : AInf p)}) (fun n => part i n x)
      (by simpa only [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem,
        Ideal.span_singleton_pow, Ideal.mem_span_singleton] using @h))

private def total (x : Jet p τ) : AInf p := (exists_lim i x).choose

private lemma lc_total (n : ℕ) :
    IsLocallyConstant (fun x : Jet p τ => WInt.map p n (total i x)) := by
  have eq (x : Jet p τ) :
      WInt.map p n (total i x) = WInt.map p n (part i n x) := by
    symm; rw [← sub_eq_zero, ← map_sub, WInt.map_eq_zero]
    exact (exists_lim i x).choose_spec n
  simp_rw [eq]
  exact (lc_part i n).comp _

private lemma total_eval (x : Jet p τ) (hx : ‖x‖ ≤ 1) :
    legJ p τ i (total i x) = x := by
  symm
  apply dist_le_zero.mp
  have ht : Tendsto (fun n : ℕ => ‖(p : ℚ_[p])^n‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
        (x := (p : ℚ_[p])) Padic.norm_p_lt_one).norm
  refine ge_of_tendsto' ht fun n =>
    (IsUltrametricDist.dist_triangle_max x (legJ p τ i (part i n x)) _).trans
      (max_le ?_ ?_)
  · rw [dist_eq_norm]; exact part_dist i x hx n
  · obtain ⟨y,hy⟩ := (exists_lim i x).choose_spec n
    change part i n x - total i x = _ at hy
    rw [dist_eq_norm, ← map_sub, hy, map_mul, map_pow, map_natCast,
      ← map_natCast (algebraMap ℚ_[p] (Jet p τ)), ← map_pow,
      ← Algebra.smul_def, norm_smul, legJ_apply, legPlus_apply,
      ← IsScalarTower.algebraMap_apply]
    exact mul_le_of_le_one_right (norm_nonneg _) (Jet.norm_ainf_le τ _)

private lemma total_wispy (f : GalAbs ℚ → Jet p τ) (hf : Continuous f) :
    Wispy (fun q : Phase p => total i (f q.rep.g)) := by
  intro n
  let g (s) := WInt.map p n (total i (f s))
  have hg : IsLocallyConstant g := (lc_total i n).comp_continuous hf
  refine ⟨⟨fun q => g q.rep.g, fun z => ?_, ?_⟩, fun q => rfl⟩
  · exact ((hg {z}).preimage P2.TimeType.continuous_g).measurableSet.preimage
      Phase.measurable_rep
  · exact hg.range_finite.subset (by rintro _ ⟨q,rfl⟩; exact ⟨_,rfl⟩)

end LiftBall

private def allFreqs (p : Nat.Primes) (a b : ℝ) : Finset ℤ :=
  (freqs p a b).finite_range.toFinset.biUnion id

private lemma freq_mem (q : Phase p) {i} (hi : i ∈ freqs p a b q) :
    i ∈ allFreqs p a b :=
  Finset.mem_biUnion.mpr ⟨freqs p a b q, by simp,hi⟩

private def isolator (p : Nat.Primes) (τ : ℕ) (s : Finset ℤ) (i : ℤ) : AInf p :=
  (∏ j ∈ s.erase i, AInf.xi p j)^τ

variable {s : Finset ℤ} {i j : ℤ}

private lemma isolator_zero (hi : i ∈ s) (h : i ≠ j) :
    legJ p τ i (isolator p τ s j) = 0 :=
  (legJ_zero _ _).mpr (pow_dvd_pow_of_dvd
    (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨h,hi⟩)) _)

private lemma isolator_unit :
    IsUnit (legJ p τ i (isolator p τ s i)) := by
  rw [isolator, map_pow, map_prod]
  apply IsUnit.pow; rw [IsUnit.prod_iff]
  intro j hj
  rw [legJ_apply]
  exact (legPlus_xi_unit p (Finset.mem_erase.mp hj).1.symm).map _

private def denom (p : Nat.Primes) (τ : ℕ) (s : Finset ℤ) (i : ℤ) : Jet p τ :=
  ((isolator_unit (p := p) (τ := τ) (s := s) (i := i)).unit⁻¹).val

private def pulse (s : Finset ℤ) (i : ℤ) (x : Jet p τ) :=
  isolator p τ s i * total i (denom p τ s i * x)

private lemma sum_pulse (x : ℤ → Jet p τ) (hi : i ∈ s) (h : ‖denom p τ s i * x i‖ ≤ 1) :
    legJ p τ i (∑ j ∈ s, pulse s j (x j)) = x i := by
  rw [map_sum, Finset.sum_eq_single_of_mem i hi]
  · have eq : legJ p τ i (isolator p τ s i) * denom p τ s i = 1 :=
      (isolator_unit (p := p) (τ := τ) (s := s) (i := i)).unit.mul_inv
    rw [pulse, map_mul, total_eval i _ h, ← mul_assoc, eq, one_mul]
  · intro j _ hj
    rw [pulse, map_mul, isolator_zero hi hj.symm, zero_mul]

private lemma pulse_brume (s : Finset ℤ) (i : ℤ) (x : GJet p τ) :
    ∃ y : Brume p, ∀ q, Brume.eval q y = pulse s i (x q.rep.g) := by
  obtain ⟨z,hz⟩ := Brume.exists_eval _ (total_wispy i _
    (continuous_const.mul x.continuous (f := fun _ => denom p τ s i)))
  refine ⟨Brume.ofMist p (.const _ (isolator p τ s i)) * z, fun q => ?_⟩
  rw [map_mul, hz, Brume.eval_ofMist]; rfl

lemma small_realizeG (p : Nat.Primes) (a b : ℝ) (τ : ℕ) :
    ∀ᶠ x in 𝓝 (0 : GJet p τ), ∃ y : Brume p, ∀ q i hi,
      eval q i hi (of p a b τ y) = x q.rep.g := by
  let s := allFreqs p a b
  have hs : ∀ᶠ x in 𝓝 (0 : GJet p τ), ∀ i ∈ s,
      ‖ContinuousMap.const _ (denom p τ s i) * x‖ < 1 := by
    rw [eventually_all_finset]
    intro i _
    exact ((continuous_const.mul continuous_id').norm.tendsto _).eventually
      (gt_mem_nhds (by simp))
  filter_upwards [hs] with x hx
  choose y hy using fun i => pulse_brume s i x
  refine ⟨∑ i ∈ s, y i, fun q i hi => ?_⟩
  have hi' := freq_mem q hi
  rw [eval_of, map_sum]
  simp_rw [hy]
  exact sum_pulse (fun _ => x q.rep.g) hi'
    ((ContinuousMap.norm_coe_le_norm _ q.rep.g).trans (hx i hi').le)

private lemma decay : Tendsto (fun n : ℕ => (p : ℚ_[p])^n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one

private lemma p_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr p.prop.ne_zero

lemma realizeG (a b : ℝ) (f : GJet p τ) :
    ∃ x : Vapor p a b τ, ∀ q i hi, eval q i hi x = f q.rep.g := by
  have ht : Tendsto (fun n : ℕ => (p : ℚ_[p])^n • f) atTop (𝓝 0) := by
    rw [← zero_smul ℚ_[p] f]
    exact decay.smul_const f
  obtain ⟨n,y,hy⟩ := (ht.eventually (small_realizeG p a b τ)).exists
  refine ⟨((p : ℚ_[p])^n)⁻¹ • of p a b τ y, fun q i hi => ?_⟩
  rw [map_smul, hy, ContinuousMap.smul_apply, inv_smul_smul₀ (pow_ne_zero n p_ne)]

lemma realize (a b : ℝ) (f : ℤ → SimpleFunc (Phase p) (Jet p τ)) :
    ∃ x : Vapor p a b τ, HasMist x ∧ ∀ q i hi, eval q i hi x = f i q := by
  let s := allFreqs p a b
  have hu : ∀ᶠ n : ℕ in atTop, ∀ i ∈ s, ∀ q,
      ‖denom p τ s i * ((p : ℚ_[p])^n • f i q)‖ < 1 := by
    rw [eventually_all_finset]
    intro i _
    apply SimpleFunc.eventually_pointwise (f i)
      (P := fun x n => ‖denom p τ s i * ((p : ℚ_[p])^n • x)‖ < 1)
    exact fun q => ((decay.smul_const (f i q)).const_mul (denom p τ s i)).norm.eventually
      (gt_mem_nhds (by simp))
  obtain ⟨n,hn⟩ := hu.exists
  let y : Mist p := ∑ i ∈ s, (f i).map fun x => pulse s i ((p : ℚ_[p])^n • x)
  refine ⟨((p : ℚ_[p])^n)⁻¹ • ofMist p a b τ y, ?_, fun q i hi => ?_⟩
  · filter_upwards [eventually_ge_atTop n] with m hm
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
    refine ⟨p^k * y, ?_⟩
    rw [map_mul, map_pow, map_natCast, add_comm, pow_add, mul_assoc,
      ← map_natCast (algebraMap ℚ_[p] (Vapor p a b τ)), ← map_pow, ← map_pow,
      ← Algebra.smul_def ((p : ℚ_[p])^n), smul_inv_smul₀ (pow_ne_zero n p_ne)]
  · have hi' := freq_mem q hi
    have eq : legJ p τ i (y q) = (p : ℚ_[p])^n • f i q := by
      change legJ p τ i (SimpleFunc.evalRingHom q y) = _
      unfold y
      rw [map_sum]
      exact sum_pulse (fun j => (p : ℚ_[p])^n • f j q) hi' (hn i hi' q).le
    rw [map_smul, eval_ofMist, eq, inv_smul_smul₀ (pow_ne_zero n p_ne)]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Vapor.Impl
