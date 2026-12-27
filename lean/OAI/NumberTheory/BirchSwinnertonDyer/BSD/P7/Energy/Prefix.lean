module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Energy.Session

/-!
# The common-prefix upper bound

In a Gaussian apartment each observation from the law picks out a
union of time blocks; the encoding can change even per output, if
all time prefixes stay in common. Add a sum of all prefix scores to
each observed score to get two flags that can be recovered from those
prefixes, thus the same in every encoding. This gives a degree inequality
through the output-block map. Aggregate it, cancel the prefix sum, then
test with the mean itself.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Energy

open Obs P2 SharedCat MeasureTheory
open scoped BigOperators

/-! ## Energy control from common offsets -/

section
variable {L : Type*} [CompleteLattice L] [MetricSpace L] [LengthLattice L] [CompleteSpace L]
  {I : Type*} [Fintype I] [Nonempty I] {h c : ℝ} (E : Ensemble L I h)

theorem Ensemble.energy_bound (htr : -c ≤ E.d ⊤) (T : Score L) (hT : T.L2) (ht : T.trace = 0)
    (hd : ∀ U, E.d U ≤ -T.deg U + 2 * c) :
    E.energy ≤ T.inner T + 10 * h * c := by
  have h₁ := neg_le_self E.nonneg
  have lo := E.mean_box.lo
  have hi := E.mean_box.hi
  have k : E.mean.inner E.mean + T.inner E.mean ≤ h * c + (h - -h) * (2 * c) := by
    have i₁ := E.mean_l2.intervalIntegrable_deg h₁ lo hi
    have i₂ := hT.intervalIntegrable_deg h₁ lo hi
    rw [Score.inner_interval E.mean_l2 h₁ lo hi, Score.inner_interval hT h₁ lo hi,
      ht, mul_zero, zero_add, ← E.d_top, add_assoc, ← intervalIntegral.integral_add i₁ i₂]
    apply add_le_add
    · rw [neg_mul, ← mul_neg]
      exact mul_le_mul_of_nonneg_left (neg_le.mpr htr) E.nonneg
    · rw [← smul_eq_mul, ← intervalIntegral.integral_const]
      apply intervalIntegral.integral_mono h₁ (i₁.add i₂) intervalIntegrable_const
      intro t
      simp only [← E.d_mean]
      linarith only [hd (E.mean.level t)]
  rw [E.energy_sq]
  have b := (neg_le_abs _).trans (Score.abs_inner hT E.mean_l2)
  have y := sq_nonneg (T.d₂ 0 - E.mean.d₂ 0)
  rw [sub_sq, Score.d₂_zero_sq, Score.d₂_zero_sq] at y
  linarith only [k, b, y]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

omit [Nonempty I] [IsFiniteMeasure μ] in
private lemma integral_avg (f : I → Ω → ℝ) (hi : ∀ i, Integrable (f i) μ) :
    (∫ x, 𝔼 i, f i x ∂μ) = 𝔼 i, ∫ x, f i x ∂μ := by
  simp_rw [Finset.expect_eq_sum_div_card]
  rw [integral_div, integral_finsetSum _ (fun i _ => hi i)]

/-- If degrees are controlled via a common offset r applied to centered
signals, energy is bounded by squared norm of the mean signal (here
expanded as mean pairing), plus error. -/
theorem via_offset (htr : -c ≤ E.d ⊤) (S : Studio L μ)
    (r : Ω → ℝ) (hr : Measurable r) (hr₂ : MemLp r 2 μ)
    (f : I → Ω → ℝ) (hf : ∀ i, Measurable (f i)) (hf₂ : ∀ i, MemLp (f i) 2 μ)
    (hm : ∀ i, (∫ x, f i x ∂μ) = 0)
    (hd : ∀ i U, (S.flag r).deg U + (E.f i).deg U ≤ (S.flag (r + f i)).deg U + 2 * c) :
    E.energy ≤ (𝔼 i, 𝔼 j, ∫ x, f i x * f j x ∂μ) + 10 * h * c := by
  let y x := 𝔼 i, f i x
  have hy : Measurable y := by
    simp_rw [y, Finset.expect_eq_sum_div_card]; fun_prop
  have hy₂ : MemLp y 2 μ := by
    simp_rw [y, Finset.expect_eq_sum_div_card, div_eq_inv_mul]
    exact (memLp_finsetSum _ (fun i _ => hf₂ i)).const_mul _
  have hT := (S.l2_iff hy.neg).mpr hy₂.neg
  have ht : (S.flag (-y)).trace = 0 := by
    rw [S.trace hy.neg, integral_neg', integral_avg f (fun i => (hf₂ i).integrable (by simp))]
    simp [hm]
  have bound U : E.d U ≤ -(S.flag (-y)).deg U + 2 * c := by
    have h₁ : (S.flag r).deg U + E.d U ≤ (S.flag (r + y)).deg U + 2 * c := by
      have e : r + y = fun x => 𝔼 i, (r + f i) x := by
        ext; simp [y, Finset.expect_add_distrib]
      rw [e]
      apply le_trans _ (add_le_add (S.deg_expect (fun i => hr.add (hf i))
        (fun i => (S.l2_iff (hr.add (hf i))).mpr (hr₂.add (hf₂ i))) U) le_rfl)
      simpa [Ensemble.d, Finset.expect_add_distrib] using
        Finset.expect_le_expect (s := Finset.univ) fun i _ => hd i U
    have h₂ := Score.deg_add ((S.l2_iff (hr.add hy)).mpr (hr₂.add hy₂)).l1 hT.l1 U
    rw [← S.flag_add (hr.add hy) hy.neg, show (fun x => (r + y) x + (-y) x) = r by
      ext; simp] at h₂
    linarith only [h₁, h₂]
  apply (E.energy_bound htr _ hT ht bound).trans_eq
  congr 1
  rw [S.inner hy.neg hy.neg]
  simp only [Pi.neg_apply, neg_mul_neg]
  have e x : y x * y x = 𝔼 i, f i x * y x := Finset.expect_mul ..
  simp_rw [e]
  rw [integral_avg _ (fun i => by exact (hf₂ i).integrable_mul hy₂)]
  refine Finset.expect_congr rfl fun i _ => ?_
  rw [← integral_avg _ (fun j => by exact (hf₂ i).integrable_mul (hf₂ j))]
  simp_rw [← Finset.mul_expect]
  rfl

end

/-! ## Common prefixes -/

variable {ι : Type} [Fintype ι] (time : ι → ℕ)

namespace Prefix

open Finset

def before (t) := ({i | time i < t} : Finset ι)

/-- Sum of completed-prefix scores (the empty prefix contributes zero). -/
def comb : (ι → ℝ) → ℝ :=
  (∑ t ∈ univ.image time, part (before time t)) + part univ

@[fun_prop] theorem comb_meas : Measurable (comb time) := by unfold comb; fun_prop

theorem comb_mem {v : ℝ} : MemLp (comb time) 2 (iid ι v) := by
  exact (memLp_finsetSum' _ (fun _ _ => part_mem _)).add (part_mem _)

theorem positive_span (P : ((ι → ℝ) → ℝ) → Prop) (zero : P 0)
    (add : ∀ x y, P x → P y → P (x + y)) (hp : ∀ t, P (part (before time t)))
    (s : Finset ι) (hs : ∀ i j, time i = time j → i ∈ s → j ∈ s) :
    P (comb time) ∧ P (comb time + part s) := by
  classical
  have last : P (part univ) := by
    rw [show univ = before time (univ.sup time + 1) by
      ext i; simpa [before, Nat.lt_succ_iff] using le_sup (f := time) (mem_univ i)]
    exact hp _
  refine ⟨add _ _ (sum_induction _ P add zero (fun t _ => hp t)) last, ?_⟩
  rw [comb, add_right_comm]
  apply add _ _ _ last
  let f t := if t ∈ s.image time then t + 1 else t
  suffices h : (∑ t ∈ univ.image time, part (before time t)) + part s =
      ∑ t ∈ univ.image time, part (before time (f t)) by
    rw [h]; exact sum_induction _ P add zero (fun _ _ => hp _)
  ext x
  have e u : part u x = ∑ i, if i ∈ u then x i else 0 := by simp [part]
  simp only [Pi.add_apply, Finset.sum_apply, e, before, mem_filter, mem_univ, true_and]
  rw [sum_comm, ← sum_add_distrib]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [show (if i ∈ s then x i else 0) = ∑ t ∈ univ.image time,
    if time i = t then (if i ∈ s then x i else 0) else 0 by simp, ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  by_cases he : time i = t
  · subst t
    have : time i ∈ s.image time ↔ i ∈ s := by
      rw [mem_image]
      exact ⟨by rintro ⟨j, hj, h⟩; exact hs j i h hj, fun h => ⟨i, h, rfl⟩⟩
    by_cases hi : i ∈ s <;> simp [-mem_image, f, this, hi]
  have : time i < f t ↔ time i < t := by unfold f; split <;> omega
  simp [this, he]

end Prefix

variable {time}

/-- Clipped mask signal. -/
def signal (h : ℝ) (s : Finset ι) (x : ι → ℝ) := Gaussian.clip h (part s x)

omit [Fintype ι] in
@[fun_prop] lemma signal_meas (h : ℝ) (s : Finset ι) : Measurable (signal h s) := by
  unfold signal; fun_prop

lemma signal_mem {h v : ℝ} (hh : 0 ≤ h) (s : Finset ι) : MemLp (signal h s) 2 (iid ι v) :=
  MemLp.of_bound (signal_meas h s).aestronglyMeasurable h
    (.of_forall fun _ => Gaussian.clip_abs hh _)

def prefixError (V δ h : ℝ) := tail V h + 10 * h ^ 2 * δ

namespace Session
open Prefix

variable {X : Type*} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
    {α β : Type} {q : ℕ} {n V h δ : ℝ}
variable (R : Session X α β q n V)
variable {base : DigitCode α ι q} {s : Finset ι}

lemma signal_digit (h) (base : DigitCode α ι q) (s) :
    (R.flat base).flag (signal h s) = clip h (R.digit (ofCode base s).fst) := by
  rw [← R.flat_part]; exact Studio.flag_clip _ (part_meas _) h

/-- Add the common comb to the *clipped* mask. Reconstruct the
result from common prefixes by clamping comb plus the original mask. -/
lemma recover {o : Obs α} (ho : DigitEncoded base time o s) (h) :
    (R.flat base).flag (comb time) + clip h (R.digit o.fst) =
      (R.flat base).flag (comb time + signal h s) := by
  obtain ⟨e, rfl, he⟩ := ho.exists_eq_ofCode
  let P f := Measurable f ∧ (R.flat base).flag f = (R.flat e).flag f
  have pre (t) : P (part (before time t)) := by
    have same : ofCode e (before time t) = ofCode base (before time t) := by
      ext; simp [before, he]
    exact ⟨part_meas _, by rw [R.flat_part, R.flat_part, same]⟩
  have zero : P 0 := ⟨measurable_const, by simp [Pi.zero_def]⟩
  have add : ∀ f g, P f → P g → P (f + g) := by
    intro f g hf hg
    refine ⟨hf.1.add hg.1, ?_⟩
    simp [Pi.add_def, Studio.flag_add _ hf.1 hg.1, hf.2, hg.2]
  obtain ⟨comb_common, both⟩ := positive_span time P zero add pre s ho.1
  have clamp (c : DigitCode α ι q) :
      (R.flat c).flag (comb time + signal h s) =
        ((R.flat c).flag (comb time) + Score.const (-h)) ⊔
        (((R.flat c).flag (comb time) + Score.const h) ⊓
          (R.flat c).flag (comb time + part s)) := by
    have aux : comb time + signal h s = fun x =>
        max (comb time x + -h) (min (comb time x + h) ((comb time + part s) x)) := by
      ext; simp [signal, Gaussian.clip, add_max, add_min]
    rw [aux, Studio.flag_max _ (by fun_prop) (by fun_prop),
      Studio.flag_min _ (by fun_prop) both.1]
    simp_rw [Studio.flag_add _ (comb_meas _) measurable_const, Studio.flag_const]
  rw [← R.signal_digit, comb_common.2, ← Studio.flag_add _ (comb_meas _) (signal_meas _ _)]
  change (R.flat e).flag (comb time + signal h s) = _
  rw [clamp, clamp, comb_common.2, both.2]

def high (base : DigitCode α ι q) : Studio R.Z (iid ι (1 / n)) :=
  (R.flat base).across R.cylY R.toPlane.cylY_size

lemma high_flag {f : (ι → ℝ) → ℝ} (hf : Measurable f) :
    (R.high base).flag f = raise R.toPlane ((R.flat base).flag f) := by
  ext; exact Studio.level_across _ _ _ hf _

/-- Reading with given mask. -/
def Emits (base : DigitCode α ι q) (time : ι → ℕ) (δ h : ℝ)
    (s : Finset ι) (F : Score R.Z) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (K : J → X) (o : J → Obs α),
    deficit K ≤ δ ∧
    (∀ j, DigitEncoded base time (o j) s) ∧
    F = R.read h K (fun j => (o j).fst)

omit [Fintype ι] in
lemma emits_trace (hh : 0 ≤ h) {F} (he : R.Emits base time δ h s F) :
    -(h * δ) ≤ F.trace := by
  obtain ⟨J, _, K, o, hd, _, rfl⟩ := he
  exact (abs_le.mp ((R.trace hh K _).trans (mul_le_mul_of_nonneg_left hd hh))).1

lemma emits_deg (hh : 0 ≤ h) {F} (he : R.Emits base time δ h s F) (U) :
    ((R.high base).flag (comb time)).deg U + F.deg U ≤
      ((R.high base).flag (comb time + signal h s)).deg U + 2 * (h * δ) := by
  obtain ⟨J, _, K, o, hd, ho, rfl⟩ := he
  have m := (comb_meas time).add (signal_meas h s)
  rw [R.high_flag (comb_meas _), R.high_flag m, ← mul_assoc]
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd (by positivity)))
  have flag_eq : (R.flat base).flag (comb time + signal h s) =
      (R.flat base).flag (comb time) + clip h (R.digit (ofCode base s).fst) := by
    rw [← R.signal_digit, ← Studio.flag_add _ (comb_meas time) (signal_meas _ _)]
    rfl
  refine R.mosaic.conserve hh K
    ((Studio.l2_iff _ (comb_meas time)).mpr (comb_mem _))
    ((Studio.l2_iff _ m).mpr ((comb_mem _).add (signal_mem hh _)))
    ?_ ?_ (fun _ => clip_box _ hh) (fun i => R.recover (ho i) _) U
  · rw [← Score.add_const, flag_eq]; exact Score.add_mono le_rfl (clip_box _ hh).lo
  · rw [← Score.add_const, flag_eq]; exact Score.add_mono le_rfl (clip_box _ hh).hi

variable [DecidableEq ι]

include R in
lemma signal_pair (base : DigitCode α ι q) (hh : 0 < h) (s t : Finset ι) :
    (∫ x, signal h s x * signal h t x ∂iid ι (1 / n)) ≤
      (s ∩ t).card / n + tail V h := by
  rw [← (R.flat base).inner (signal_meas _ _) (signal_meas _ _), R.signal_digit,
    R.signal_digit, ← R.overlap base]
  exact le_add_of_sub_left_le ((le_abs_self _).trans (R.clip_pair hh _ _))

/-- Upper bound by expected overlap for a law on readings using common
prefixes (output map of small defect). -/
theorem prefix_bound {I : Type*} [Fintype I] [Nonempty I]
    (hh : 0 < h) (E : Ensemble R.Z I h) (s : I → Finset ι)
    (hs : ∀ i, R.Emits base time δ h (s i) (E.f i)) :
    E.energy ≤ (𝔼 i, 𝔼 j, (s i ∩ s j).card / n) + prefixError V δ h := by
  have tr : -(h * δ) ≤ E.d ⊤ := by
    refine Finset.le_expect Finset.univ_nonempty fun i _ => ?_
    rw [Score.deg_top]
    exact R.emits_trace hh.le (hs i)
  have ht (i) : ∫ x, signal h (s i) x ∂iid ι (1 / n) = 0 := by
    rw [← (R.flat base).trace (signal_meas _ _), R.signal_digit, R.clip_trace hh.le]
  apply (via_offset E tr (R.high base) _ (comb_meas _) (comb_mem _) _
    (fun _ => signal_meas _ _) (fun _ => signal_mem hh.le _) ht
    (fun i => R.emits_deg hh.le (hs i))).trans
  apply (add_le_add (Finset.expect_le_expect fun _ _ => Finset.expect_le_expect fun _ _ =>
    R.signal_pair base hh _ _) le_rfl).trans_eq
  simp_rw [Finset.expect_add_distrib, Fintype.expect_const]
  unfold prefixError
  ring

end Session

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Energy
