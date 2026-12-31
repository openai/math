module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.PacketAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierUltraSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetInterpolation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Effective spectra

Fourier description and spectral rules in `PacketAPI`, implementing the contract
in full (V.D1.1). In particular:

* A soft sequence and a regular packet are the same data.
* A regular packet is tiny iff there are no effective frequencies.
* Frequency addition rule and identification of spatial spectrum with
  the union of spectra of slices.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra Micro
open scoped FastInstances FastInstances.Normed

variable {n : ℕ} {ι : Type}
  {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-! ## Fourier description -/

section

variable [Freq]

theorem TReg.rPer {f : Hy (V n → E)} (h : TReg f) : RPer poly.Bound f 1 :=
  .of_jet h.per (fun k x => h.mod x k)

theorem TReg.nicePer {f : Hy (V n → E)} (h : TReg f) : NicePer f :=
  ⟨h.per, h.cd⟩

theorem TReg.of_rPer [FiniteDimensional ℝ E] {f : Hy (V n → E)}
    (h : RPer poly.Bound f 1) : TReg f :=
  ⟨h.nice.per, fun x k => h.jet k x⟩

variable {u : Hy (Arr (Λ n))}

theorem Soft.rArr (h : Soft u) : RArr poly.Bound u 1 :=
  rArr_iff_coord.mpr h

theorem Soft.nice (h : Soft u) : NiceArr u := h.rArr.nice

theorem Soft.tiny (h : Soft u) (ht : ∀ k : Hy (Λ n), Tiny ‖u k‖) :
    RArr poly.Little u 1 := by
  refine rArr_iff_coord.mpr fun s k => tiny_iff_little.mp ?_
  have h' := h (s + s) k
  simp only [sob_add, Wt.mul_apply] at h'
  fgrow [h', ht k]

theorem Soft.freq_poly (h : Soft u) {k : Hy (Λ n)} (ht : ¬ Tiny ‖u k‖) :
    ‖freq k‖ ≲[poly] 1 := by
  suffices H : brk (freq k) ≲[poly] 1 from
    .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_le_brk _))) H
  have h' := h 1 k
  simp only [sob_apply, Real.rpow_one] at h'
  fgrow [ht, h']

theorem VSoft.rSeq [Fintype ι] {v : Hy (FSeq n ι)} (h : VSoft v) :
    RSeq poly.Bound v 1 :=
  fun s => rBall_fiber_iff.mpr fun i => (h i).rArr s

end

namespace PacketProof

section

variable [Freq] {u : Hy (Arr (Λ n))} {f : Hy (V n → ℂ)}

theorem dust_iff (h : Soft u) :
    Dust u ↔ ∀ k : Hy (Λ n), Tiny ‖u k‖ := by
  refine ⟨fun h k => tiny_iff_little.mpr (by simpa using h.coord k), fun ht => ?_⟩
  have h' := h.tiny ht 0
  rw [sob_zero] at h'
  exact h'

theorem soft (h : TReg f) : Soft (analyze f) :=
  rArr_iff_coord.mp h.rPer.analyze

theorem reg_synth (h : Soft u) : TReg (synth u) :=
  .of_rPer h.rArr.synth

theorem dust_iff_v [Fintype ι] {v : Hy (FSeq n ι)} (h : VSoft v) :
    Dust v ↔ ∀ (k : Hy (Λ n)) (i : ι), Tiny ‖v (k, i)‖ :=
  ⟨fun h k i => tiny_iff_little.mpr (by simpa using h.coord (k, i)), fun ht =>
    (rBall_fiber_iff (w := 1)).mpr fun i => (dust_iff (h i)).mpr fun k => ht k i⟩

end

/-! ## Elementary spectral rules -/

theorem analyze_split (L : ℂ →L[ℝ] ℂ) :
    ∃ a b : ℂ, ∀ (n : ℕ) (f : V n → ℂ),
      analyze (L ∘ f) = a • analyze f + b • flipConj (analyze f) := by
  let d := L 1 / 2
  let e := L Complex.I / (2 * Complex.I)
  refine ⟨d + e, d - e, fun n f => ?_⟩
  rw [flipConj_analyze, ← map_smul, ← map_smul, ← map_add]
  refine congrArg _ (funext fun x => ?_)
  change L (f x) = (d + e) * f x + (d - e) * (starRingEnd ℂ) (f x)
  conv_lhs =>
    rw [show f x = (f x).re • (1 : ℂ) + (f x).im • Complex.I by simp]
  rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul,
    Complex.re_eq_add_conj, Complex.im_eq_sub_conj]
  dsimp [d, e]
  ring

section

variable [Freq] {f : Hy (V n → E)} {k : Hy (Λ n)}

theorem neg_freq (h : Spect f k) : Spect f (-k) := by
  obtain ⟨L, h⟩ := h
  refine ⟨Complex.conjCLE.toContinuousLinearMap.comp L, fun ht => h (ht.of_eq (.of_forall ?_))⟩
  intro
  change ‖analyze (star (L ∘ f)) (-k)‖ = _
  rw [← flipConj_analyze, flipConj_apply, neg_neg, Complex.norm_conj]

theorem spect_complex {f : Hy (V n → ℂ)} :
    Spect f k ↔ ¬ Tiny ‖analyze f k‖ ∨ ¬ Tiny ‖analyze f (-k)‖ := by
  constructor
  · rintro ⟨L, h⟩
    by_contra! ht
    obtain ⟨a, b, he⟩ := analyze_split L
    refine h (((ht.1.mul_left (.const ‖a‖)).add
      (ht.2.mul_left (.const ‖b‖))).of_bound
      (.of_le (.of_forall (norm_nonneg _)) (.of_forall ?_)))
    intro
    rw [he, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, flipConj_apply]
    exact (norm_add_le ..).trans (by rw [norm_smul, norm_smul, Complex.norm_conj])
  · rintro (h | h)
    · exact ⟨.id .., h⟩
    · simpa only [neg_neg] using neg_freq (show Spect f (-k) from ⟨.id .., h⟩)

theorem freq_poly (h : Spect f k) (hf : TReg f) :
    ‖freq k‖ ≲[poly] 1 :=
  let ⟨L, h⟩ := h
  (soft (hf.map L)).freq_poly h

omit [Freq] in
theorem analyze_shift {g : V n → ℂ} (hp : TPer g) (hc : Continuous g)
    (a : V n) (l : Λ n) :
    analyze (fun x => g (a + x)) l = osc l a * analyze g l := by
  simp_rw [add_comm a]
  exact hp.analyze_comp_add (integrable_tvol hc) a l

theorem of_shift {a : Hy (V n)} (h : Spect (fun x => f (a + x)) k) (hf : TReg f) :
    Spect f k := by
  obtain ⟨L, h⟩ := h
  refine ⟨L, fun ht => h (ht.of_eq ?_)⟩
  filter_upwards [(hf.map L).per, (hf.map L).cont] with _ hp hc
  exact (congrArg norm (analyze_shift hp hc a k) |>.trans (by simp [Function.comp_def])).symm

theorem of_pd {i : Fin n} (h : Spect (pd i f) k) (hf : TReg f) :
    Spect f k := by
  have hi : ‖freq k i‖ ≲[poly] 1 :=
    .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_le_pi_norm _ i)))
      (freq_poly h (hf.pd i))
  obtain ⟨L, h⟩ := h
  refine ⟨L, fun ht => h ((ht.mul_left hi).of_eq ?_)⟩
  filter_upwards [(hf.map L).nicePer.analyze_pd i, hf.cd 1] with _ hd hc
  rw [show L ∘ pd i f = pd i (fun x => L (f x)) from
    funext fun x => (pd_clm_comp L (hc.differentiable (by simp) x)).symm]
  rw [hd, diffOp_apply, norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, one_mul]
  rfl

end

end PacketProof

/-! ## Smallness and the empty spectrum -/

section

variable {b : Budget} {R : Hy ℝ → Hy ℝ → Prop} [rel : GRel R b] {A : Hy ℝ}
include rel

theorem rBall_analyze {f : Hy (V n → ℂ)} (hc : Ev (Continuous f))
    (h : ∀ x : Hy (V n), R ‖f x‖ A) :
    RBall R 1 (analyze f) A :=
  let ⟨C, hC, _, he⟩ := uniform_norm f A h
  ⟨C, (hc.and he).mono (fun h => ball_analyze h.1 h.2), hC⟩

theorem norm_analyze {f : Hy (V n → ℂ)} (hc : Ev (Continuous f))
    (h : ∀ x : Hy (V n), R ‖f x‖ A) (k : Hy (Λ n)) :
    R ‖analyze f k‖ A := by
  simpa using (rBall_analyze hc h).coord k

theorem of_complex_probes [FiniteDimensional ℝ E] {x : Hy E}
    (h : ∀ L : E →L[ℝ] ℂ, R ‖L x‖ A) :
    R ‖x‖ A := by
  classical
  let e := Module.finBasis ℝ E
  have h' (i) : R ‖e.repr x i‖ A := by
    have h := h (Complex.ofRealCLM.comp (e.coord i).toContinuousLinearMap)
    change R ‖((e.repr x i : ℝ) : ℂ)‖ A at h
    simpa only [Complex.norm_real] using h
  have S (s : Finset _) : R (∑ i ∈ s, ‖e.repr x i • e i‖) A := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact GRel.zero
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      refine GRel.add ?_ ih
      simp only [norm_smul]
      exact GRel.pre (.mul_right .rfl (.const _)) (h' i)
  refine GRel.pre (.of_le (.of_forall (norm_nonneg _)) (.of_forall ?_)) (S Finset.univ)
  intro
  exact le_trans (congrArg norm (e.sum_repr x)).ge (norm_sum_le ..)

end

section

variable [Freq]

theorem tiny_analyze {f : Hy (V n → ℂ)} (hc : Ev (Continuous f))
    (h : ∀ x : Hy (V n), Tiny ‖f x‖) (k : Hy (Λ n)) :
    Tiny ‖analyze f k‖ :=
  tiny_iff_little.mpr (norm_analyze hc (fun x => tiny_iff_little.mp (h x)) k)

theorem Soft.synth_tiny {u : Hy (Arr (Λ n))} (hu : Soft u)
    (h : ∀ k : Hy (Λ n), Tiny ‖u k‖) (x : Hy (V n)) :
    Tiny ‖synth u x‖ :=
  tiny_iff_little.mpr (by simpa only [jnorm_zero] using (hu.tiny h).synth.jnorm 0 x)

theorem of_tiny_analyze {f : Hy (V n → ℂ)} (hf : TReg f)
    (h : ∀ k : Hy (Λ n), Tiny ‖analyze f k‖) (x : Hy (V n)) :
    Tiny ‖f x‖ :=
  ((PacketProof.soft hf).synth_tiny h x).of_eq
    (hf.nicePer.synth_analyze.mono fun he => congrArg norm (congrFun he x))

theorem Soft.sum_tiny {u : Hy (Arr (Λ n))} (hu : Soft u)
    (h : ∀ k : Hy (Λ n), Tiny ‖u k‖) :
    Tiny ‖freqSum u‖ :=
  (hu.synth_tiny h 0).of_eq (.of_forall (by intro; rw [synth_def]; simp))

end

namespace PacketProof

section

variable [Freq]

theorem fuzz_iff [FiniteDimensional ℝ E] {f : Hy (V n → E)} (hf : TReg f) :
    f ≋ 0 ↔ ∀ k : Hy (Λ n), ¬ Spect f k := by
  rw [Fuzz.zero_iff]
  constructor
  · exact fun h k => not_spect_iff.mpr fun L =>
      tiny_analyze (hf.map L).cont (fun x => (h x).of_bound (.trans
        (.of_le (.of_forall (norm_nonneg _)) (.of_forall (L.le_opNorm _)))
        (.mul_left (.const _) .rfl))) k
  · exact fun h x => tiny_iff_little.mpr (of_complex_probes fun L =>
      tiny_iff_little.mp (of_tiny_analyze (hf.map L)
        (fun k => not_spect_iff.mp (h k) L) x))

/-! ## Frequency addition -/

variable {k : Hy (Λ n)}

theorem of_analyze_mul {f g : Hy (V n → ℂ)}
    (h : ¬ Tiny ‖analyze (f * g) k‖) (hf : TReg f) (hg : TReg g) :
    ∃ j : Hy (Λ n), Spect f j ∧ Spect g (k - j) := by
  let u : Hy (Arr (Λ n)) := fun j => analyze g (k - j) * analyze f j
  have hu : Soft u := (soft hf).of_le fun j => by
    simp only [u, norm_mul]
    exact .mul_left ((soft hg).point _) .rfl
  have he : Ev (‖freqSum u‖ = ‖analyze (f * g) k‖) := by
    filter_upwards [hf.cont, hg.cont] with _ hf hg
    rw [mul_comm]
    exact congrArg norm (freqSum_eq_of_hasSum
      (hasSum_analyze_mul (memLp_tvol hg _) (memLp_tvol hf _) _))
  by_contra! h'
  refine h ((hu.sum_tiny (fun j => ?_)).of_eq he)
  simp only [u, norm_mul]
  by_cases ht : Spect f j
  · exact (not_spect_iff.mp (h' j ht) (.id ..)).mul_right ((soft hf).point j)
  · exact (not_spect_iff.mp ht (.id ..)).mul_left ((soft hg).point _)

theorem of_mul {f g : Hy (V n → ℂ)}
    (h : Spect (f * g) k) (hf : TReg f) (hg : TReg g) :
    ∃ j : Hy (Λ n), Spect f j ∧ Spect g (k - j) := by
  rcases spect_complex.mp h with h | h
  · exact of_analyze_mul h hf hg
  · obtain ⟨j, h1, h2⟩ := of_analyze_mul h hf hg
    exact ⟨-j, neg_freq h1, (neg_freq h2).congr_freq (.of_forall (by intro; simp [add_comm]))⟩

theorem bilinear [FiniteDimensional ℝ E] {f : Hy (V n → E)} {g : Hy (V n → F)}
    (L : E →L[ℝ] F →L[ℝ] G)
    (h : Spect (fun x => L (f x) (g x)) k) (hf : TReg f) (hg : TReg g) :
    ∃ j : Hy (Λ n), Spect f j ∧ Spect g (k - j) := by
  obtain ⟨M, h⟩ := h
  let e := Module.finBasis ℝ E
  let r i := Complex.ofRealCLM.comp (e.coord i).toContinuousLinearMap
  let s i := M.comp (L (e i))
  have he : Ev ((fun x => M (L (f x) (g x))) =
      ∑ i, (r i ∘ f) * (s i ∘ g)) := .of_forall (by
    intro
    funext x
    rw [Finset.sum_apply]
    conv_lhs => rw [← e.sum_repr (f x)]
    rw [map_sum, sum_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_apply, map_smul, Complex.real_smul]
    rfl)
  obtain ⟨i, _, hi⟩ := (Spect.congr ⟨.id .., h⟩ he).sum
  obtain ⟨j, h1, h2⟩ := of_mul hi (hf.map _) (hg.map _)
  exact ⟨j, h1.map (r i), h2.map (s i)⟩

end

end PacketProof

/-! ## Projection of spectrum to slices -/

theorem norm_projOp_apply (s : Set ι) (u : Arr ι) (i : ι) :
    ‖projOp s u i‖ ≤ ‖u i‖ := by
  by_cases h : i ∈ s
  · rw [projOp_mem _ h]
  · rw [projOp_notMem _ h, norm_zero]; exact norm_nonneg _

theorem Soft.proj [Freq] {u : Hy (Arr (Λ n))} (hu : Soft u) (s : Hy (Set (Λ n))) :
    Soft (projOp s u) :=
  hu.of_le fun _ => .of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_projOp_apply ..))

theorem osc_tx (j : Λ (n + 1)) (t : ℝ) (x : V n) :
    osc j (tx t x) = osc (Fin.tail j) x * cis (freq j 0 * t) := by
  rw [mul_comm, osc, dotProduct, Fin.sum_univ_succ, cis_add]
  simp only [tx_succ]; rfl

open MeasureTheory in
/-- Spatial Fourier projection is a spacetime Fourier multiplier. -/
theorem analyze_slice_mode {u : Arr (Λ (n + 1))} (hu : Summable u)
    (t : ℝ) (x : V n) (k : Λ n) :
    osc k x * analyze (fun y => synth u (tx t y)) k =
      synth (projOp {j | Fin.tail j = k} u) (tx t x) := by
  have hc : Continuous (fun y => synth u (tx t y)) :=
    (continuous_synth hu).comp ((txCLE n).continuous.comp (continuous_const.prodMk continuous_id))
  have hp : Summable (projOp {j | Fin.tail j = k} u) :=
    hu.norm.of_norm_bounded (norm_projOp_apply _ _)
  have hi (j : Λ (n + 1)) :=
    integrable_tvol ((continuous_osc (Fin.tail j)).mul_const (cis (freq j 0 * t) * u j))
  rw [analyze_eq (integrable_tvol hc), synth_eq hp]
  simp only [synth_eq hu, osc_tx, mul_assoc, ← tsum_mul_left]
  rw [← integral_tsum_of_summable_integral_norm (fun j => integrable_osc_mul (hi j) (-k))]
  · rw [← tsum_mul_left]
    refine tsum_congr fun j => ?_
    rw [← analyze_eq (hi j), analyze_osc_mul, analyze_const, unit_apply]
    classical
    by_cases h : Fin.tail j = k
    · simp [projOp_apply, h]
    · simp [projOp_apply, h, sub_eq_zero, Ne.symm h]
  · simpa using hu.norm

namespace PacketProof

section

variable [Freq] {k : Hy (Λ n)}

theorem tiny_slice {f : Hy (V (n + 1) → ℂ)} (hf : TReg f) :
    (∀ t : Hy ℝ, Tiny ‖analyze (fun y => f (tx t y)) k‖) ↔
    (∀ m : Hy ℤ, Tiny ‖analyze f (Fin.cons m k)‖) := by
  let u : Hy (Arr (Λ (n + 1))) := projOp {j | Fin.tail j = k} (analyze f)
  have hu : Soft u := (soft hf).proj _
  have he (t : Hy ℝ) (x : Hy (V n)) :
      Ev (‖analyze (fun y => f (tx t y)) k‖ = ‖synth u (tx t x)‖) := by
    filter_upwards [hf.nicePer.analyze.summable, hf.nicePer.synth_analyze] with _ hs he
    simpa [he] using congrArg norm (analyze_slice_mode hs t x k)
  constructor
  · intro ht m
    have ht' (y : Hy (V (n + 1))) : Tiny ‖synth u y‖ := by
      simpa using (ht _).of_eq (he (y 0) (sp y))
    refine (tiny_analyze hu.nice.synth.continuous ht' (Fin.cons m k)).of_eq ?_
    filter_upwards [hu.nice.analyze_synth] with _ he
    rw [he]
    exact congrArg norm (projOp_mem _ (Fin.tail_cons ..))
  · intro ht t
    refine (hu.synth_tiny (fun j => ?_) (tx t 0)).of_eq ((he t 0).mono Eq.symm)
    by_cases hj : Ev (Fin.tail j = k)
    · refine (ht (j 0)).of_eq (hj.mono fun h => ?_)
      have h' : u j = analyze f j := projOp_mem _ h
      rw [h', ← h, Fin.cons_self_tail]
    · exact Tiny.of_zero ((ev_not.mpr hj).mono fun h =>
        norm_eq_zero.mpr (projOp_notMem _ h))

theorem slice_iff {f : Hy (V (n + 1) → E)} (hf : TReg f) :
    (∃ t : Hy ℝ, Spect (fun x => f (tx t x)) k) ↔
    ∃ m : Hy ℤ, Spect f (Fin.cons m k) := by
  rw [← not_iff_not]
  simp only [not_exists, not_spect_iff]
  exact ⟨fun h m L => (tiny_slice (hf.map L)).mp (fun t => h t L) m,
    fun h t L => (tiny_slice (hf.map L)).mpr (fun m => h m L) t⟩

end

/-! ## Absolute cost of physical multipliers -/

variable {b : Budget} {A B : Hy ℝ}

theorem analyze_rclm {f : Hy (V n → ℂ)} (h : OBall b 1 (analyze f) A)
    (L : ℂ →L[ℝ] ℂ) :
    OBall b 1 (analyze (L ∘ f)) A := by
  have h' : OBall b 1 (flipConj (analyze f)) A :=
    h.mapBall (.of_forall fun _ h => h.flip_of_even (fun _ => rfl))
  obtain ⟨a, c, he⟩ := analyze_split L
  simp only [he]
  simpa only [one_mul] using (h.smul (a := a) (.const _)).add (h'.smul (a := c) (.const _))

theorem vanalyze_oball_iff [Fintype ι] {f : Hy (V n → ι → ℂ)} :
    OBall b 1 (vanalyze f) A ↔
      ∀ L : (ι → ℂ) →L[ℝ] ℂ, OBall b 1 (analyze (L ∘ f)) A := by
  classical
  have hf : OBall b 1 (vanalyze f) A ↔
      ∀ j : ι, OBall b 1 (analyze (fun x => f x j)) A :=
    rBall_fiber_iff (w := 1)
  rw [hf]
  constructor
  · intro h L
    let r j := L.comp (.single ℝ (fun _ => ℂ) j)
    refine (RBall.sum (t := Finset.univ) (fun j _ => analyze_rclm (h j) (r j))).congr
      (.of_forall ?_)
    intro
    rw [← map_sum]
    refine congrArg _ (funext fun x => ?_)
    rw [Finset.sum_apply, Function.comp_apply]
    conv_rhs => rw [← Finset.univ_sum_single (f x), map_sum]
    rfl
  · exact fun h j => h (.proj (φ := fun _ => ℂ) j)

end PacketProof

section

variable [Freq] {b : Budget} {A B : Hy ℝ}
  {I X : Hy Type} {t : Tariff b I}

namespace Tariff

theorem cost_fiber [Fintype ι] {f : Family (I → Arr (X × ι))} :
    t.Cost f A ↔ Ev (A ≠ 0) ∧ ∀ j : ι, t.Cost (fun i => pr j (f i)) A := by
  constructor
  · exact fun h => ⟨h.nz, fun j => h.map₁ (oBd_pr 1 j)⟩
  · rintro ⟨hA, h⟩
    refine (Cost.sum (s := Finset.univ) hA (fun j _ => (h j).map₁ (oBd_inj 1 j))).congr
      (.of_forall ?_)
    intro
    funext i
    rw [Finset.sum_apply, sum_inj_pr]

theorem Cost.congr_point [Testable I] {f g : Family (I → Arr X)}
    (h : t.Cost f A) (he : ∀ i : Family I, Ev (f i = g i)) :
    t.Cost g A :=
  h.congr ((Testable.ev_all he).mono fun e => funext e)

end Tariff

namespace PacketProof

variable {κ : Type} {f : Family (I → V n → ι → ℂ)}

theorem fieldCost_iff [Fintype ι] :
    t.FieldCost f A ↔ Ev (A ≠ 0) ∧
      ∀ j : ι, t.Cost (fun i => analyze (fun x => f i x j)) A :=
  Tariff.cost_fiber (f := fun i => vanalyze (f i))

theorem fieldCost_twist :
    t.twist.FieldCost f A ↔ t.FieldCost (star f) A := by
  unfold Tariff.FieldCost
  rw [Tariff.cost_twist]
  let r : Λ n × ι → Λ n × ι := fun k => (-k.1, k.2)
  have hi : Function.Involutive r := fun k => by simp [r]
  have hr : OBd b 1 1 (reindexOp r) 1 := oBd_reindex 1 (.of_forall (fun h => hi.injective h))
  constructor
  · intro h
    refine (h.map₁ hr).congr (.of_forall ?_)
    intro
    exact funext fun i => vflipConj_vanalyze (f i)
  · intro h
    refine (h.map₁ hr).congr (.of_forall ?_)
    intro
    funext i
    change reindexOp r (vanalyze (star (f i))) = _
    rw [← vflipConj_vanalyze]
    exact funext fun k => congrArg (fun j => star (vanalyze (f i) j)) (hi k)

variable [Fintype ι] [Testable I]

theorem vmul [Fintype κ] {m : Hy (V n → Matrix κ ι ℂ)}
    (hf : t.FieldCost f A) (hB : Ev (B ≠ 0))
    (hc : ∀ i : Family I, Ev (Continuous (f i)))
    (hmc : Ev (Continuous m)) (hm : ∀ (x : Hy (V n)) (j : κ) (l : ι), ‖m x j l‖ ≲[b] B) :
    t.FieldCost (fun i x => (m x).mulVec (f i x)) (B * A) := by
  have bd : OBd b 1 1 (vmulOp m) B := by
    refine (rBd_fiber_iff (w := 1) (z := 1)).mpr fun j l => ?_
    simp only [entry_vmulOp]
    exact rBd_mulOp_sup (hmc.mono fun h => h.matrix_elem j l) (fun x => hm x j l)
  refine (hf.cost.map bd hB).congr_point fun i => ?_
  filter_upwards [hmc, hc i] with _ hm hf
  exact vmulOp_vanalyze (matLp hm _) (memLp_tvol hf _)

theorem shift (hf : t.FieldCost f A)
    (hc : ∀ i : Family I, TReg (f i)) (a : Hy (V n)) :
    t.FieldCost (fun i x => f i (a + x)) A := by
  have bd : OBd b 1 1 (diagOp (fun k => osc k a)) 1 :=
    rBd_diagOp fun k => by simp; exact .rfl
  refine fieldCost_iff.mpr ⟨hf.nz, fun j =>
    (((fieldCost_iff.mp hf).2 j).map₁ bd).congr_point fun i => ?_⟩
  have h := (hc i).apply j
  exact (h.per.and h.cont).mono fun h => funext fun k => (analyze_shift h.1 h.2 a k).symm

end PacketProof

end

/-! ## Decay at a given scale -/

namespace PacketProof

variable {b : Budget} {p A : Hy ℝ}

theorem pi_toll {x : Hy (V n)} {W : Hy ℝ}
    (hp : Ev (p ≠ 0)) (h : W ≲[b] A) (hd : ∀ i : Fin n, ‖x i‖ * W ≲[b] A * p) :
    (1 + ‖x‖ / |p|) * W ≲[b] A := by
  have hn : Ev (‖x‖ ≤ ∑ i, ‖x i‖) := .of_forall
    ((pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)).mpr
      fun i => Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ i))
  have hs : (∑ i, ‖x i‖) * W ≲[b] A * p := by
    simp only [Finset.sum_mul]
    exact sum_bound (fun i _ => hd i)
  fgrow [hp, h, hn, hs]

theorem decay {f : Hy (V n → ℂ)} (hf : Nice b p A f)
    (hp : Ev (p ≠ 0)) (hper : Ev (TPer f)) (m : ℕ) (k : Hy (Λ n)) :
    (1 + ‖freq k‖ / |p|) ^ m * ‖analyze f k‖ ≲[b] A := by
  induction m generalizing f A with
  | zero =>
    simp only [pow_zero, one_mul]
    exact norm_analyze ((hf.cd hp 0).mono fun c => c.continuous) hf.val k
  | succ m ih =>
    simp only [pow_succ', mul_assoc]
    refine pi_toll hp (ih hf hper) fun i => ?_
    refine .trans (.of_ev_eq ?_) (ih (hf.pd hp i) (hper.mono fun h => h.pd i))
    filter_upwards [hper, hf.cd hp 1] with _ hp hc
    rw [analyze_pd hp (by simpa), diffOp_apply, norm_mul, norm_mul, Complex.norm_real,
      Complex.norm_I, one_mul]
    exact mul_left_comm ..

theorem low [Freq] {f : Hy (V n → E)}
    (hf : Speed p f) (hp : Scale p) (hper : Ev (TPer f)) :
    Low p f := by
  refine ⟨⟨hper, hf.moderate hp.tame⟩, fun k hk => ?_⟩
  obtain ⟨L, hk⟩ := hk
  obtain ⟨_, hA, h⟩ := hf.map L
  by_contra hn
  have hs : 1 ≺ₛ (1 + ‖freq k‖ / |p|) := by fgrow [hn, hp.tame.nz]
  exact hk (tiny_of_growth hs hA.1 fun m =>
    decay h hp.tame.nz (hper.mono fun h => h.map L) m k)

end PacketProof

/-! ## Common spectral widths -/

section

variable [Freq]
local notation "N" => Freq.N

theorem subpow_uniform_visible {J : Hy (Type*)} [Testable J]
    (ok : Family (J → Prop)) (test x y : Family (J → ℝ))
    (h : ∀ i : Family J, Ev (ok i) → ¬ Tiny (test i) → x i ≲ₛ y i) :
    ∃ R : Hy ℝ, Ev (1 ≤ R) ∧ R ≲ₛ 1 ∧
      ∀ i : Family J, Ev (ok i) → ¬ Tiny (test i) → Ev (|x i| ≤ R * |y i|) := by
  obtain ⟨m, hm, he⟩ := overspill
    (fun l => ∀ i, ok i → ¬ N ^ l * |test i| < 1 →
      |x i| ≤ N ^ ((l : ℝ) + 1)⁻¹ * |y i|)
    (fun l => Testable.ev_all fun i => ev_imp.mpr fun hi => ev_imp.mpr fun ht =>
      bound_subpow_iff.mp (h i hi (fun ht' => ev_not.mp ht (tiny_iff.mp ht' l))) l)
  let R : Hy ℝ := N ^ ((m : ℝ) + 1)⁻¹
  have hr : Ev (1 ≤ R) := Freq.huge.one_lt.mono fun hn =>
    Real.one_le_rpow hn.le (by positivity)
  refine ⟨R, hr, bound_subpow_iff.mpr (fun l => ?_), fun i hi ht =>
    ev_imp.mp (ev_imp.mp (he.all i) hi) (ev_not.mpr (fun hbad => ht (tiny_iff.mpr ?_)))⟩
  · filter_upwards [Freq.huge.one_lt, hr, near_atTop.mp hm l] with _ hn hr hm
    rw [abs_of_pos (zero_lt_one.trans_le hr), abs_one, mul_one]
    exact Real.rpow_le_rpow_of_exponent_le hn.le
      (by gcongr)
  · intro l
    filter_upwards [Freq.huge.one_lt, near_atTop.mp hm l, hbad] with _ hn hm hbad
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hn.le hm) (abs_nonneg _)) hbad

theorem subpow_uniform_spect [FiniteDimensional ℝ E] {I : Hy (Type*)} [Testable I]
    (f : Family (I → V n → E)) (x y : Family (I → Λ n → ℝ))
    (h : ∀ (i : Family I) (k : Hy (Λ n)), Spect (f i) k → x i k ≲ₛ y i k) :
    ∃ R : Hy ℝ, Ev (1 ≤ R) ∧ R ≲ₛ 1 ∧
      ∀ (i : Family I) (k : Hy (Λ n)), Spect (f i) k → Ev (|x i k| ≤ R * |y i k|) := by
  obtain ⟨R, hr, hr', he⟩ := subpow_uniform_visible
    (J := I × Λ n × (E →L[ℝ] ℂ)) (fun z => ‖z.2.2‖ ≤ N)
    (fun z => ‖analyze (z.2.2 ∘ f z.1) z.2.1‖)
    (fun z => x z.1 z.2.1) (fun z => y z.1 z.2.1)
    (fun z hz ht => h _ _ (Spect.of_probe (L := z.2.2) ht
      (.trans (.of_le (.of_forall (norm_nonneg _)) hz) Freq.tame.1)))
  refine ⟨R, hr, hr', fun i k ⟨L, h⟩ => ?_⟩
  exact he (i, k, L) ((Freq.huge.const_lt ‖L‖).mono fun h => h.le) h

end

namespace PacketProof

variable [Freq] [FiniteDimensional ℝ E] {p : Hy ℝ}
  {I : Hy Type} [Testable I] {f : Family (I → V n → E)}

theorem width_low (hp : Scale p) (hf : ∀ i : Family I, Low p (f i)) :
    ∃ R : Hy ℝ, Ev (1 ≤ R) ∧ R ≲ₛ 1 ∧
      ∀ (i : Family I) (k : Hy (Λ n)), Spect (f i) k → Ev (‖freq k‖ ≤ p * R) := by
  obtain ⟨R, hr, hr', he⟩ := subpow_uniform_spect f
    (fun _ k => ‖freq k‖) (fun _ _ => p)
    (fun i _ h => (hf i).spect h)
  refine ⟨R, hr, hr', fun i k hk => ?_⟩
  filter_upwards [he i k hk, hp.pos] with _ h hp
  simpa [abs_of_pos hp, mul_comm] using h

theorem width_packet (hp : Scale p) (hf : ∀ i : Family I, Packet p (f i)) :
    ∃ R : Hy ℝ, Ev (1 ≤ R) ∧ R ≲ₛ 1 ∧
      ∀ (i : Family I) (k : Hy (Λ n)), Spect (f i) k →
        Ev (p / R ≤ ‖freq k‖ ∧ ‖freq k‖ ≤ p * R) := by
  obtain ⟨R, hr, hr', he⟩ := width_low (f := f) hp
    (fun i => ⟨(hf i).reg, fun _ h => ((hf i).spect h).1⟩)
  obtain ⟨S, hs, hs', hd⟩ := subpow_uniform_spect f
    (fun _ _ => p) (fun _ k => ‖freq k‖)
    (fun i _ h => ((hf i).spect h).2)
  refine ⟨R + S, (hr.and hs).mono (fun h => h.1.trans
    (le_add_of_nonneg_right (zero_le_one.trans h.2))), hr'.add hs', fun i k hk => ?_⟩
  filter_upwards [he i k hk, hd i k hk, hp.pos, hr, hs] with _ h d hp hr hs
  have hr' := zero_lt_one.trans_le hr
  have hs' := zero_lt_one.trans_le hs
  rw [div_le_iff₀ (add_pos hr' hs'), mul_comm _ (R + S)]
  rw [abs_of_pos hp, abs_norm] at d
  exact ⟨d.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hr'.le) (norm_nonneg _)),
    h.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hs'.le) hp.le)⟩

end PacketProof

/-! ## Bernstein -/

theorem Soft.tail [Freq] {u : Hy (Arr (Λ n))} (hu : Soft u)
    {S : Hy (Set (Λ n))} (h : ∀ k : Hy (Λ n), ¬ Tiny ‖u k‖ → Ev (k ∈ S)) :
    RArr poly.Little (projOp Sᶜ u) 1 := by
  refine (hu.proj _).tiny fun k => ?_
  by_cases ht : Tiny ‖u k‖
  · exact ht.of_bound (.of_le (.of_forall (norm_nonneg _))
      (.of_forall (norm_projOp_apply ..)))
  · exact Tiny.of_zero ((h k ht).mono fun hk =>
      norm_eq_zero.mpr (projOp_notMem _ (not_not.mpr hk)))

namespace PacketProof

theorem bern_cut {u : Arr (Λ n)} {R A : ℝ} (hu : Ball 1 u A)
    (hR : 1 ≤ R) (l : List (Fin n)) (x : V n) :
    ‖synth (diffsOp l (projOp {k | ‖freq k‖ ≤ R} u)) x‖ ≤
      (2 * R) ^ ((n : ℝ) / 2) * (R ^ l.length * A) := by
  let S := {k : Λ n | ‖freq k‖ ≤ R}
  have h0 (k) (hk : k ∉ S) : diffsOp l (projOp S u) k = 0 := by
    rw [diffsOp_apply, projOp_notMem _ hk, mul_zero]
  have hpow := pow_nonneg (zero_le_one.trans hR) l.length
  refine Ball.synth_band (hu.dom_mul hpow fun k => ?_) hR
    (fun k h => show k ∈ S from by_contra fun hk => h (h0 k hk)) x
  change 1 * ‖diffsOp l (projOp S u) k‖ ≤ _ * (1 * _)
  simp only [one_mul]
  by_cases hk : k ∈ S
  · rw [diffsOp_apply, norm_mul, projOp_mem _ hk]
    exact mul_le_mul_of_nonneg_right ((norm_diffWord ..).trans
      (pow_le_pow_left₀ (norm_nonneg _) hk _)) (norm_nonneg _)
  · rw [h0 k hk, norm_zero]; exact mul_nonneg hpow (norm_nonneg _)

variable [Freq] {p A : Hy ℝ}

theorem bern_synth {u : Hy (Arr (Λ n))} (hu : Soft u)
    (hp : Scale p) (hA : Tame A) (h : OBall subpow 1 u A)
    {R : Hy ℝ} (hR : Ev (1 ≤ R)) (hr : R ≲ₛ p)
    (hs : ∀ k : Hy (Λ n), ¬ Tiny ‖u k‖ → Ev (‖freq k‖ ≤ R))
    (l : List (Fin n)) (x : Hy (V n)) :
    ‖synth (diffsOp l u) x‖ ≲ₛ p ^ ((n : ℝ) / 2) * A * p ^ l.length := by
  let S : Hy (Set (Λ n)) := {k | ‖freq k‖ ≤ R}
  refine .trans (.of_le (.of_forall (norm_nonneg _))
    (show Ev (‖synth (diffsOp l u) x‖ ≤
      ‖synth (diffsOp l (projOp S u)) x‖ + ‖synth (diffsOp l (projOp Sᶜ u)) x‖) from
    .of_forall ?_)) (.add ?_ ?_)
  · intro
    conv_lhs => rw [← projOp_add_compl S u, map_add, map_add, Pi.add_apply]
    exact norm_add_le ..
  · obtain ⟨B, he, hb⟩ := h
    refine .trans (.of_le (.of_forall (norm_nonneg _))
      ((he.and hR).mono fun h => bern_cut h.1 h.2 l x)) ?_
    have hp' : (2 * R) ^ ((n : ℝ) / 2) ≲ₛ p ^ ((n : ℝ) / 2) :=
      (Budget.Bound.mul_left (.const _) hr).rpow (Budget.subpow_powers ..)
        (.const _) (.of_forall (by intro; positivity)) (hp.pos.mono fun h => h.le)
    fgrow [hp', hr.pow l.length, hb]
  · have ht := ((hu.tail (S := S) hs).diffs l).synth.jnorm 0 x
    simp only [jnorm_zero] at ht
    exact (tiny_iff_little.mpr ht).small
      (((hp.tame.rpow_posBase hp.pos _).mul hA).mul (hp.tame.pow _))

variable [FiniteDimensional ℝ E] {f : Hy (V n → E)}

theorem bern_nice (hf : Low p f) (hp : Scale p) (hA : Tame A)
    (h : ∀ L : E →L[ℝ] ℂ, OBall subpow 1 (analyze (L ∘ f)) A) :
    Nice subpow p (p ^ ((n : ℝ) / 2) * A) f := by
  obtain ⟨r, hr, hr', hs⟩ := width_low (I := Unit) (f := fun _ => f) hp fun _ => hf
  let R : Hy ℝ := 1 + p * r
  have hR : Ev (1 ≤ R) := (hp.pos.and hr).mono fun h =>
    le_add_of_nonneg_right (mul_nonneg h.1.le (zero_le_one.trans h.2))
  have hR' : R ≲ₛ p := hp.lower.add (.mul_right .rfl hr')
  refine fun x => NiceAt.of_pds hp.tame.nz (fun k =>
    (hf.reg.cd k).mono fun c => c.contDiffAt) (fun l => of_complex_probes fun L => ?_)
  have hg := hf.reg.map L
  have ht := bern_synth (soft hg) hp hA (h L) hR hR' (fun k hk =>
    (hs () k ⟨L, hk⟩).mono fun h => h.trans (le_add_of_nonneg_left zero_le_one)) l x
  refine .trans (.of_ev_eq ?_) ht
  filter_upwards [hf.reg.cd l.length, hg.nicePer.synth_analyze,
    hg.nicePer.analyze.pds_synth l] with _ hc he hd
  rw [← hd, he, pds_clm_comp L hc.contDiffAt]

theorem bernstein (hf : Low p f) (hp : Scale p) (hA : Tame A)
    (h : ∀ L : E →L[ℝ] ℂ, OBall subpow 1 (analyze (L ∘ f)) A)
    (x : Hy (V n)) :
    ‖f x‖ ≲ₛ p ^ ((n : ℝ) / 2) * A :=
  (bern_nice hf hp hA h).val x

end PacketProof

/-! ## Interpolation -/

namespace PacketProof

variable [Freq] {p r A B : Hy ℝ} {f : Hy (E → F)} {x : Hy E}

theorem interpolate_base (hA : A ≲[poly] B)
    (hf : ∀ y : Hy E, ‖y - x‖ ≺ₛ 1 → AllJetAt subpow A f y)
    (hv : ∀ y : Hy E, ‖y - x‖ ≺ₛ 1 → ‖f y‖ ≲ₛ B) :
    AllJetAt subpow B f x := by
  have hc := hf x (by simp only [sub_self, norm_zero]; fgrow [])
  by_cases hn : Ev (B = 0)
  · have ha : Ev (A = 0) := by fgrow [hA, hn]
    exact hc.mono (.of_ev_eq ((ha.and hn).mono fun h => h.1.trans h.2.symm))
  refine allJet_of_iter (fun k => (hc k).cd) fun j =>
    Budget.Bound.of_tiny_mul_pow (.const j) fun d hd _ => ?_
  obtain ⟨k, hk⟩ := pow_damp hd hA (ev_not.mpr hn)
  refine iteratedFDeriv_interp (.const (k+j)) hv (fun y hy => hf y hy (k+j))
    hd.bound ?_ (.of_forall (Nat.le_add_left _ _))
  have hj := hd.bound.pow j
  simp only [one_pow] at hj
  simp only [pow_add]
  fgrow [hk, hj]

theorem interpolate_niceAt (hA : A ≲[poly] B)
    (hf : ∀ y : Hy E, ‖y - x‖ * p ≺ₛ 1 → NiceAt subpow p A f y)
    (hv : ∀ y : Hy E, ‖y - x‖ * p ≺ₛ 1 → ‖f y‖ ≲ₛ B) :
    NiceAt subpow p B f x := by
  have hs (y : Hy E) (hy : ‖y - 0‖ ≺ₛ 1) : ‖(x + p⁻¹ • y) - x‖ * p ≺ₛ 1 := by
    simp only [sub_zero] at hy
    simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    fgrow [hy]
  refine interpolate_base hA (fun y hy => NiceAt.one_iff.mp ?_)
    (fun y hy => hv _ (hs y hy))
  simpa only [NiceAt, inv_one, one_smul, smul_add, add_assoc] using hf _ (hs y hy)

theorem interpolate_tiny (hr : Tame r)
    (hf : ∀ y : Hy E, ‖y - x‖ ≺ₛ r → AllJetAt poly 1 f y)
    (hv : ∀ y : Hy E, ‖y - x‖ ≺ₛ r → Tiny ‖f y‖)
    (k : ℕ) :
    Tiny ‖iteratedFDeriv ℝ k f x‖ := by
  let d : Hy ℝ := |r / Freq.N|
  have hd : Tame d := (hr.div Freq.tame).abs
  have hpos : Ev (0 < d) := hd.nz.mono fun h => (abs_nonneg _).lt_of_ne h.symm
  have hc : InterpCone poly (fun y => Ev (y ∈ Metric.ball x d)) x 1 :=
    (InterpCone.of_ball (hpos.mono Metric.mem_ball_self)).scale hd.2
  have hs (y : Hy E) (hy : Ev (y ∈ Metric.ball x d)) : ‖y - x‖ ≺ₛ r := by
    have he : Ev (‖y - x‖ < |r / Freq.N|) := hy.mono mem_ball_iff_norm.mp
    fgrow [he, Freq.large, hr.nz]
  exact (tiny_iff_little.mpr (hc.jnorm_little (.const (k+1))
    (fun y hy => tiny_iff_little.mp (hv y (hs y hy)))
    (fun y hy => hf y (hs y hy) (k+1))
    (.of_forall (Nat.lt_succ_self k)))).of_bound
    (.of_le (.of_forall (norm_nonneg _)) (.of_forall (iteratedFDeriv_le_jnorm le_rfl)))

theorem nice [FiniteDimensional ℝ E] {f : Hy (V n → E)}
    (hf : Low p f) (hp : Scale p) (hA : Tame A) (h : ∀ x : Hy (V n), ‖f x‖ ≲ₛ A) :
    Nice subpow p A f := by
  have hc := bern_nice hf hp hA fun L =>
    rBall_analyze (hf.reg.map L).cont fun x =>
      .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (L.le_opNorm _)))
        (.mul_left (.const _) (h x))
  exact fun x => interpolate_niceAt
    (.mul_left (hp.tame.rpow_posBase hp.pos _).1 .rfl)
    (fun y _ => hc y) (fun y _ => h y)

end PacketProof

/-! ## Provider -/

theorem makePacketAPI : PacketAPI where
  sob_bound := fun h => h.rArr
  dust_iff := PacketProof.dust_iff
  soft := PacketProof.soft
  synth_analyze := fun h => h.nicePer.synth_analyze
  reg_synth := PacketProof.reg_synth
  analyze_synth := fun h => h.nice.analyze_synth
  vsob_bound := fun h => h.rSeq
  dust_iff_v := PacketProof.dust_iff_v
  spect_complex := PacketProof.spect_complex
  neg_freq := PacketProof.neg_freq
  freq_poly := PacketProof.freq_poly
  fuzz_iff := PacketProof.fuzz_iff
  of_shift := PacketProof.of_shift
  of_pd := PacketProof.of_pd
  bilinear := PacketProof.bilinear
  slice_iff := PacketProof.slice_iff
  decay := PacketProof.decay
  low := PacketProof.low
  nice := PacketProof.nice
  bernstein := PacketProof.bernstein
  width_low := PacketProof.width_low
  width_packet := PacketProof.width_packet
  interpolate_niceAt := fun _ => PacketProof.interpolate_niceAt
  interpolate_tiny := PacketProof.interpolate_tiny
  vmul := PacketProof.vmul
  shift := PacketProof.shift
  vanalyze_oball_iff := PacketProof.vanalyze_oball_iff
  fieldCost_iff := PacketProof.fieldCost_iff
  fieldCost_twist := PacketProof.fieldCost_twist

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stat.makePacketAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat
