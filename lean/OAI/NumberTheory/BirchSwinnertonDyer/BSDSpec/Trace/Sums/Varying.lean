module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Packet
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Packing
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums

open Set Real MeasureTheory
open scoped ContDiff

open Filter

namespace Dyadic

abbrev Idx (n : ℕ) := Option (Fin n ⊕ Fin n)

variable {n : ℕ}

def y : Idx n → ℝ
| none => 1
| some (.inl i) => 2^i.val
| some (.inr i) => 2^i.val

def left (Y : ℝ) := Icc (-2*Y) (-Y)
def right (Y : ℝ) := Icc Y (2*Y)
def ball (Y : ℝ) := Icc (-Y) Y

def zone : Idx n → Set ℝ
| none => ball 1
| some (.inl i) => left (2^i.val)
| some (.inr i) => right (2^i.val)

lemma zone_ok (i : Idx n) : Zone (y i) (zone i) := by
  rcases i with _|(_|_)
  · exact .inr (.inr ⟨rfl,rfl⟩)
  · exact .inr (.inl rfl)
  · exact .inl rfl

lemma y_ok (i : Idx n) : 1 ≤ y i := by
  rcases i with _|(_|_)
  · exact le_rfl
  · exact one_le_pow₀ (by norm_num)
  · exact one_le_pow₀ (by norm_num)

lemma total (n : ℕ) (f : ℝ → Set ℝ → ℝ) :
    ∑ i : Idx n, f (y i) (zone i) =
      f 1 (ball 1) + ∑ j ∈ Finset.range n,
        (f (2^j) (left (2^j)) + f (2^j) (right (2^j))) := by
  rw [Fintype.sum_option, Fintype.sum_sum_type, ← Finset.sum_add_distrib,
      ← Fin.sum_univ_eq_sum_range]
  rfl

lemma sum_int (n : ℕ) {f : ℝ → ℝ} (hf : Integrable f) :
    ∑ i : Idx n, ∫ x in zone i, f x = ∫ x in ball (2^n), f x := by
  let c := fun Y => ∫ x in ball Y, f x
  rw [total n (fun _ I => ∫ x in I, f x)]
  have e (Y : ℝ) (hY : 0 ≤ Y) :
      (∫ x in left Y, f x) + ∫ x in right Y, f x = c (2*Y) - c Y := by
    have hi (a b : ℝ) : IntervalIntegrable f volume a b := ⟨hf.integrableOn,hf.integrableOn⟩
    unfold left right c ball
    rw [neg_mul]
    simp only [integral_Icc_eq_integral_Ioc]
    iterate 4 rw [← intervalIntegral.integral_of_le (by linarith)]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-(2*Y)) Y) (hi _ (2*Y)),
        ← intervalIntegral.integral_add_adjacent_intervals (hi (-(2*Y)) (-Y)) (hi _ Y)]
    ring
  simp (disch := positivity) only [e, ← pow_succ',
    Finset.sum_range_sub (fun j => c (2^j)), pow_zero]
  exact add_sub_cancel (c 1) (c (2^n))

lemma integral_le {f : ℝ → ℝ} (hf : Integrable f) {D : ℝ}
    (h : ∀ n : ℕ, ∫ x in ball (2^n), f x ≤ D) : ∫ x, f x ≤ D := by
  have hm : Monotone (fun n : ℕ => ball (2^n)) := by
    intro i j hij
    have h' : (2:ℝ)^i ≤ 2^j := pow_le_pow_right₀ (by norm_num) hij
    exact Icc_subset_Icc (neg_le_neg h') h'
  have hu : ⋃ n : ℕ, ball (2^n) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt |x| (show (1:ℝ) < 2 by norm_num)
    exact mem_iUnion.mpr ⟨n, abs_le.mp hn.le⟩
  have e := tendsto_setIntegral_of_monotone (fun _ => measurableSet_Icc) hm hf.integrableOn
  unfold ball at hu
  rw [hu, setIntegral_univ] at e
  exact le_of_tendsto' e h

def cost (X b Y : ℝ) := min (Y^b) (max (√X) (√Y))
def rev (ψ : ℝ → ℂ) (ξ : ℝ) := hat ψ (-ξ)
def piece (ψ : ℝ → ℂ) (I : Set ℝ) := l2 (rev ψ) (volume.restrict I)

variable {X b W D : ℝ} {ψ : ℝ → ℂ} {w : WindowSum}

lemma rev_mem (hψ : Short ψ) : MemLp (rev ψ) 2 volume :=
  hψ.hat_mem.comp_measurePreserving (Measure.measurePreserving_neg volume)

lemma rev_int (hψ : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ) :
    Integrable (rev ψ) := (hat_integrable hψ hs).comp_neg

lemma rev_l2 (ψ : ℝ → ℂ) : l2 (rev ψ) = l2 (hat ψ) :=
  congrArg _ (integral_neg_eq_self (fun t => ‖hat ψ t‖^2) volume)

def LowHigh (w : WindowSum) (X b W : ℝ) : Prop :=
  ∀ Y : ℝ, 1 ≤ Y → ∀ I, Zone Y I →
    l2 w.FT (volume.restrict I) ≤ W * cost X b Y

lemma estimate (hw : LowHigh w X b W) (hW : 0 ≤ W)
    (hψ : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ)
    (hd : ∀ n, ∑ i : Idx n, cost X b (y i) * piece ψ (zone i) ≤ D) :
    ‖w.run ψ‖ ≤ W * D := by
  have he : (↑(2*π) : ℂ) * w.run ψ = ∫ ξ, rev ψ ξ * w.FT ξ := by
    rw [← w.run_hat (rev_int hψ hs)]
    unfold WindowSum.run
    rw [mul_sub, Finset.mul_sum, ← integral_const_mul]
    unfold rev
    simp_rw [hat_inverse hψ hs, mul_left_comm (↑(2*π) : ℂ)]
  have hm := rev_mem (Short.of_cont hψ.continuous hs)
  calc ‖w.run ψ‖
      _ ≤ ‖(↑(2*π) : ℂ) * w.run ψ‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact le_mul_of_one_le_left (by positivity) (le_abs.mpr (.inl (by linarith [two_le_pi])))
      _ ≤ ∫ ξ, ‖rev ψ ξ * w.FT ξ‖ := by rw [he]; exact norm_integral_le_integral_norm _
      _ ≤ W * D := by
        have hi := (w.integrable_FT (rev_int hψ hs)).norm
        refine integral_le hi (fun n => ?_)
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (hd n) hW)
        rw [← sum_int n hi, Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i _
        rw [← mul_assoc, mul_comm _ (piece ..)]
        simp only [norm_mul]
        exact (l2_cs (hm.restrict _) (continuous_mem2 w.FT_cont (zone_ok i).compact)).trans
          (mul_le_mul_of_nonneg_left (hw _ (y_ok i) _ (zone_ok i)) l2_nonneg)

lemma pieces (hψ : Short ψ) (n : ℕ) :
    ∑ i : Idx n, piece ψ (zone i) ^ 2 ≤ (3 * l2 ψ)^2 := by
  unfold piece
  simp_rw [l2_sq]
  rw [sum_int n (l2_integrable (rev_mem hψ)), ← l2_sq]
  exact pow_le_pow_left₀ l2_nonneg ((l2_set_le (rev_mem hψ) _).trans
    (by rw [rev_l2]; exact hψ.hat_l2_le)) _

def wt (k : ℕ) (T Y : ℝ) := max (1:ℝ) ((Y/T)^k)

variable {Y T R : ℝ} {k : ℕ}

lemma wt_pos : 0 < wt k T Y := lt_of_lt_of_le zero_lt_one (le_max_left ..)

lemma wt_piece (hψ : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ)
    (hY : 1 ≤ Y) (hT : 1 ≤ T) (k : ℕ) {I : Set ℝ} (hI : Zone Y I) :
    (wt k T Y * piece ψ I)^2 ≤ piece ψ I ^ 2 + (piece (iteratedDeriv k ψ) I / T^k)^2 := by
  have hY0 : 0 < Y := by positivity
  by_cases H : (Y/T)^k ≤ 1
  · unfold wt; rw [max_eq_left H, one_mul]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hξ (ξ) (hx : ξ ∈ I) : Y ≤ |ξ| := by
    rcases hI with rfl|rfl|⟨rfl,-⟩
    · exact hx.1.trans (le_abs_self _)
    · exact (le_neg.mpr hx.2).trans (neg_le_abs _)
    · exact (H (pow_le_one₀ (by positivity) ((div_le_one (by positivity)).mpr hT))).elim
  unfold piece
  refine le_add_of_nonneg_of_le (sq_nonneg _) (pow_le_pow_left₀
    (mul_nonneg wt_pos.le l2_nonneg) ?_ 2)
  unfold wt
  rw [max_eq_right (le_of_not_ge H), div_pow, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hn : ‖(↑(Y^k) : ℂ)‖ = Y^k := Complex.norm_of_nonneg (by positivity)
  rw [← hn, ← l2_const_mul]
  apply l2_mono ((rev_mem (iter_short hψ hs k)).restrict _)
  filter_upwards [ae_restrict_mem hI.meas] with ξ hx
  unfold rev
  rw [hat_iteratedDeriv hψ hs, norm_mul, hn, norm_mul, norm_pow, norm_mul,
      Complex.norm_I, one_mul, Complex.norm_real, norm_neg, Real.norm_eq_abs]
  gcongr
  exact hξ ξ hx

lemma wt_pieces (hψ : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ)
    (hT : 1 ≤ T) (hlo : l2 ψ ≤ R) (hhi : l2 (iteratedDeriv k ψ) ≤ T^k * R)
    (n : ℕ) :
    ∑ i : Idx n, (wt k T (y i) * piece ψ (zone i))^2 ≤ (6*R)^2 := by
  refine (Finset.sum_le_sum (fun i _ => wt_piece hψ hs (y_ok i) hT k (zone_ok i))).trans ?_
  simp only [div_pow, Finset.sum_add_distrib, ← Finset.sum_div]
  calc
    _ ≤ (3*R)^2 + (3*(T^k*R))^2 / (T^k)^2 := by
      refine add_le_add ?_ (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
      · apply (pieces (.of_cont hψ.continuous hs) n).trans
        exact pow_le_pow_left₀ (mul_nonneg (by norm_num) l2_nonneg) (by gcongr) _
      · apply (pieces (iter_short hψ hs k) n).trans
        exact pow_le_pow_left₀ (mul_nonneg (by norm_num) l2_nonneg) (by gcongr) _
    _ = 18 * R^2 := by field_simp; ring
    _ ≤ (6*R)^2 := by nlinarith

lemma wt_ge (hY : 0 < Y) (hT : 0 < T) (hb : 0 ≤ b) (hk : b ≤ k) :
    (Y/T)^b ≤ wt k T Y := by
  rcases le_total (Y/T) 1 with h|h
  · exact (rpow_le_one (by positivity) h hb).trans (le_max_left ..)
  · apply le_max_of_le_right
    simpa using rpow_le_rpow_of_exponent_le h hk

lemma cost_nn (X b : ℝ) (hY : 0 < Y) : 0 ≤ cost X b Y := by unfold cost; positivity

lemma half_log (hX : 2 ≤ X) : 1/2 ≤ log X := by
  exact le_trans (by norm_num : (1:ℝ)/2 ≤ 1-(2:ℝ)⁻¹)
    ((one_sub_inv_le_log_of_pos (by norm_num)).trans (log_le_log (by norm_num) hX))

lemma ratio (X : ℝ) (hY : 0 < Y) (hT : 0 < T) (hb : 0 ≤ b) (hk : b ≤ k) :
    (cost X b Y / wt k T Y)^2 ≤ (T^b)^2 := by
  have e := wt_ge hY hT hb hk
  rw [div_rpow hY.le hT.le, div_le_iff₀ (by positivity), mul_comm] at e
  exact pow_le_pow_left₀ (div_nonneg (cost_nn X b hY) wt_pos.le)
    ((div_le_iff₀ wt_pos).mpr ((min_le_left ..).trans e)) _

def tail (T Y : ℝ) := 8*Y / (T+Y)

lemma tail_mono (hY : 0 < Y) (hT : 0 < T) : tail T Y ≤ tail T (2*Y) := by
  unfold tail
  field_simp
  nlinarith

lemma high_step (hY : 0 < Y) (hT : 1 ≤ T) (hb : 1/2 ≤ b) (hk : b ≤ k)
    (hs : cost X b Y ≤ √Y) :
    (cost X b Y / wt k T Y)^2 ≤ (tail T (2*Y) - tail T Y) * (T^b)^2 := by
  have hk1 : 1 ≤ (k:ℝ) := by
    have hk0 : 0 < k := by exact_mod_cast (show (0:ℝ) < k by linarith)
    exact_mod_cast Nat.one_le_of_lt hk0
  have e := wt_ge hY (show 0 < T by positivity) zero_le_one hk1
  rw [rpow_one, div_le_iff₀ (by positivity)] at e
  have h : (T+Y)/(2*T) ≤ wt k T Y := by
    rw [div_le_iff₀ (by positivity)]
    have h' : 1 ≤ wt k T Y := le_max_left ..
    nlinarith
  calc
    _ ≤ (√Y / ((T+Y)/(2*T)))^2 := by
      have h' := cost_nn X b hY
      have hp : 0 < wt k T Y := wt_pos
      gcongr
    _ ≤ (tail T (2*Y) - tail T Y) * T := by
      rw [div_pow, sq_sqrt hY.le]; unfold tail
      field_simp
      nlinarith
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (tail_mono hY (by positivity)))
      calc T = √T ^ 2 := (sq_sqrt (by positivity)).symm
           _ ≤ (T^b)^2 := by rw [sqrt_eq_rpow]; gcongr

def cap (X b : ℝ) := if b = 1/2 then 1 else 2*X

lemma cap_ge (hX : 2 ≤ X) : 1 ≤ cap X b := by unfold cap; split <;> linarith

def pot (X b T Y : ℝ) := 2 * min (log Y) (log (cap X b)) + tail T Y

lemma step_bound (hY : 0 < Y) (hT : 1 ≤ T) (hb : 1/2 ≤ b) (hk : b ≤ k) :
    (cost X b Y / wt k T Y)^2 ≤ (pot X b T (2*Y) - pot X b T Y) * (T^b)^2 := by
  have h2 : Y ≤ 2*Y := by linarith
  by_cases hs : cost X b Y ≤ √Y
  · apply (high_step hY hT hb hk hs).trans
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    unfold pot
    linarith [min_le_min (log_le_log hY h2) (le_refl (log (cap X b)))]
  have he : b ≠ 1/2 := by
    rintro rfl
    rw [sqrt_eq_rpow] at hs
    exact hs (min_le_left ..)
  have hYX : Y ≤ X := by
    by_contra! h
    exact hs ((min_le_right ..).trans (max_le (sqrt_le_sqrt h.le) le_rfl))
  have hcap : 2*Y ≤ cap X b := by unfold cap; rw [_root_.ite_eq_right he]; linarith
  apply (ratio X hY (by positivity) (by linarith) hk).trans
  apply le_mul_of_one_le_left (sq_nonneg _)
  unfold pot
  rw [min_eq_left (log_le_log (by positivity) hcap),
      min_eq_left (log_le_log hY (h2.trans hcap)), log_mul (by norm_num) hY.ne']
  linarith [half_log le_rfl, tail_mono hY (show 0 < T by positivity)]

def loss (X b : ℝ) := √(17 + 4 * log (cap X b))

lemma ratios (hX : 2 ≤ X) (hT : 1 ≤ T) (hb : 1/2 ≤ b) (hk : b ≤ k) (n : ℕ) :
    ∑ i : Idx n, (cost X b (y i) / wt k T (y i))^2 ≤ (loss X b * T^b)^2 := by
  rw [total n (fun Y _ => (cost X b Y / wt k T Y)^2), Finset.sum_add_distrib]
  have hc := log_nonneg (cap_ge (b := b) hX)
  have s : ∑ j ∈ Finset.range n, (cost X b (2^j) / wt k T (2^j))^2 ≤
      (2 * log (cap X b) + 8) * (T^b)^2 := by
    refine (Finset.sum_le_sum (fun j _ => step_bound (X := X) (by positivity) hT hb hk)).trans ?_
    rw [← Finset.sum_mul]
    simp_rw [← pow_succ', Finset.sum_range_sub (fun j => pot X b T (2^j)), pow_zero]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply sub_le_self _ _ |>.trans
    · unfold pot; refine add_le_add (by gcongr; exact min_le_right ..) ?_
      unfold tail; rw [div_le_iff₀ (by positivity)]; linarith
    · unfold pot tail; rw [log_one]; positivity
  refine (add_le_add (ratio X zero_lt_one (by positivity) (by linarith) hk) (add_le_add s s)).trans ?_
  unfold loss
  rw [mul_pow, sq_sqrt (by positivity)]
  exact le_of_eq (by ring)

lemma piece_estimate (hψ : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ)
    (hX : 2 ≤ X) (hT : 1 ≤ T) (hb : 1/2 ≤ b) (hk : b ≤ k)
    (hlo : l2 ψ ≤ R) (hhi : l2 (iteratedDeriv k ψ) ≤ T^k * R)
    (n : ℕ) :
    ∑ i : Idx n, cost X b (y i) * piece ψ (zone i) ≤ loss X b * T^b * (6*R) := by
  have hl : 0 ≤ loss X b := sqrt_nonneg _
  have hr : 0 ≤ R := l2_nonneg.trans hlo
  calc
    _ = ∑ i : Idx n, cost X b (y i) / wt k T (y i) * (wt k T (y i) * piece ψ (zone i)) :=
      Finset.sum_congr rfl fun i _ => by rw [← mul_assoc, div_mul_cancel₀ _ wt_pos.ne']
    _ ≤ _ := (sum_mul_le_sqrt_mul_sqrt ..).trans
      (mul_le_mul (sqrt_le_iff.mpr ⟨by positivity, ratios hX hT hb hk n⟩)
        (sqrt_le_iff.mpr ⟨by positivity, wt_pieces hψ hs hT hlo hhi n⟩)
        (sqrt_nonneg _) (by positivity))

lemma loss_le (b : ℝ) (hX : 2 ≤ X) : loss X b ≤ 20 * log X := by
  have hx := half_log hX
  have hc : log (cap X b) ≤ 2 * log X := by
    unfold cap
    split
    · rw [log_one]; linarith
    · rw [log_mul (by norm_num) (by positivity)]
      linarith [log_le_log (by norm_num) hX]
  exact sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩

lemma sampling_scale (hX : 0 < X) (A a : ℝ) (hA : 0 ≤ A) :
    A * X^a * √(1+Y/X) ≤ 2*A * X^(a-1/2) * max (√X) (√Y) := by
  let Y' := max X Y
  have hY' : Y ≤ Y' := le_max_right ..
  refine le_trans ?_ ((high_scale A a hA hX (le_max_left X Y)).trans ?_)
  · gcongr
  · rw [sqrt_monotone.map_max]

end Dyadic

variable {d : ℕ → ℂ} {α r Z β : ℝ} {M : ℂ} {K : Set ℝ}
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Dyadic

private lemma bump (hK : IsCompact K) :
    ∃ f : ℝ → ℂ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ ∀ t ∈ K, f t = 1 := by
  obtain ⟨r,hr⟩ := hK.isBounded.subset_closedBall 0
  let g : ContDiffBump (0:ℝ) := ⟨max r 1, max r 1 + 1, by positivity, by linarith⟩
  exact ⟨fun t => (g t : ℂ), Complex.ofRealCLM.contDiff.comp g.contDiff,
    g.hasCompactSupport.comp_left (g := Complex.ofReal) Complex.ofReal_zero,
    fun t ht => by dsimp only; rw [g.one_of_mem_closedBall
      (Metric.closedBall_subset_closedBall (le_max_left r 1) (hr ht)), Complex.ofReal_one]⟩

/-- Equation dyadic: pair zone by zone after localizing to a fixed window. -/
lemma Band.dyadic (h : Band d α r M Z β)
    (hle : r ≤ α) (hg : Growth d α)
    {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ X : ℝ, 2 ≤ X →
      ∀ ψ : ℝ → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∀ D : ℝ, (∀ n, ∑ i : Idx n, cost X (B Z) (y i) * piece ψ (zone i) ≤ D) →
      ‖L d r M X (fun t => f t * ψ t)‖ ≤ C * X^(α-1/2+ε) * D := by
  obtain ⟨p,_,hg⟩ := hg.witness
  obtain ⟨A,hA,ha⟩ := F_l2 p M hle hf.continuous hs hε
  obtain ⟨C,hC,hc⟩ := h ε hε f hf hs
  refine ⟨C + 2*A, by positivity, fun X hX ψ hψ hψs D hd => ?_⟩
  have hx : 0 < X := by positivity
  obtain ⟨w,hw⟩ := exists_represents d r M hx hf.continuous hs
  rw [hw]
  refine estimate ?_ (by positivity) hψ hψs hd
  intro Y hY I hI
  unfold cost
  rcases le_total (Y ^ B Z) (max (√X) (√Y)) with h'|h'
  · rw [min_eq_left h', ← l2_indicator hI.meas]
    have pk := hc X hX Y hY I hI
    rw [hw.ft] at pk
    refine (pk.l2_le (.of_cont_indicator w.FT_cont hI.compact)
      (by unfold H; positivity)).trans ?_
    gcongr; linarith
  · rw [min_eq_right h', ← hw.ft]
    apply (ha d hg X hX Y hY I hI).trans
    apply (sampling_scale hx A _ hA.le).trans
    rw [show α+ε-1/2 = α-1/2+ε by ring]
    gcongr; linarith

theorem Band.varying (h : Band d α r M Z β)
    (hle : r ≤ α) (hz : 0 ≤ Z) (hg : Growth d α) :
    Varies d α r M Z := by
  intro K hK ε hε
  obtain ⟨f,hf,hf',h1⟩ := bump hK
  obtain ⟨C,hC,h⟩ := h.dyadic hle hg hf hf' (half_pos hε)
  refine ⟨120*C / (ε/2), by positivity, fun X hX T hT ψ hψ hs R hR hr => ?_⟩
  have e : (fun t => f t * ψ t) = ψ := by
    ext1 t
    by_cases ht : ψ t = 0
    · rw [ht,mul_zero]
    · rw [h1 t (hs ht), one_mul]
  have hs' := HasCompactSupport.of_support_subset_isCompact hK hs
  rw [← e]
  apply (h X hX ψ hψ hs' _ (piece_estimate hψ hs'
    hX hT (by unfold B; linarith) (Nat.le_ceil _)
    (by simpa using hr 0 (Nat.zero_le _)) (hr _ le_rfl))).trans
  calc
    _ ≤ C * X^(α-1/2+ε/2) * (20 * log X * T^(B Z) * (6*R)) := by gcongr; exact loss_le _ hX
    _ = (120*C * X^(α-1/2+ε/2) * log X) * T^(B Z) * R := by ring
    _ ≤ _ := by
      gcongr ?_ * _ * _
      have a := absorb_log (α := α-1/2+ε/2) (C := 120*C)
        (show 0 < X by positivity) (by positivity) (half_pos hε)
      rwa [show α-1/2+ε/2+ε/2 = α-1/2+ε by ring] at a

/-! ### Converse -/

/-- Like `Varies`, but constants can depend on a and the order can be arbitrary. -/
def FixedTests (d : ℕ → ℂ) (α r : ℝ) (M : ℂ) (Z : ℝ) : Prop :=
  ∀ K : Set ℝ, IsCompact K → ∀ ε : ℝ, 0 < ε → ∀ a ∈ Icc (0:ℝ) 1,
  ∃ k : ℕ, ∃ C > (0 : ℝ), ∀ X : ℝ, 2 ≤ X →
    ∀ ψ : ℝ → ℂ, ContDiff ℝ ∞ ψ → Function.support ψ ⊆ K →
      ∀ R : ℝ, 0 ≤ R → (∀ j ≤ k, l2 (iteratedDeriv j ψ) ≤ (X^a)^j * R) →
        ‖L d r M X ψ‖ ≤ C * X^(α - 1/2 + ε) * (X^a)^(B Z) * R

theorem Varies.fixed (h : Varies d α r M Z) : FixedTests d α r M Z := by
  intro K hK ε hε a ha
  obtain ⟨C,hC,h⟩ := h K hK ε hε
  exact ⟨_,C,hC,fun X hX => h X hX _ (one_le_rpow (by linarith) ha.1)⟩

variable {f : ℝ → ℂ} {ε : ℝ}

private lemma to_packet (h : FixedTests d α r M Z)
    (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f)
    (hε : 0 < ε) {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) :
    ∃ C > (0:ℝ), ∀ X : ℝ, 2 ≤ X → ∀ Y : ℝ, 1 ≤ Y → Y ≤ X^a → ∀ I, Zone Y I →
    l2 (F d r M X f) (volume.restrict I) ≤ C * X^(α-1/2+ε) * (X^a)^(B Z) := by
  obtain ⟨k,C,hC,h⟩ := h _ hs _ hε a ha
  obtain ⟨D,hD,p⟩ := packet_bounds hf hs k
  refine ⟨C*D, by positivity, fun X hX Y hY hy I hI =>
    l2_dual (by positivity) (F_continuous _ _ _ (by positivity) hf.continuous hs) ?_⟩
  intro g hg
  rw [← L_packet _ _ _ (by positivity) hf.continuous hs hI.compact hg]
  have hr : 0 ≤ l2 g (volume.restrict I) := l2_nonneg
  apply (h X hX _ (packet_contDiff hf hI.compact hg)
    (packet_support.trans (subset_tsupport f)) (D * l2 g (volume.restrict I)) (by positivity)
    (fun j hj => ?_)).trans (by exact le_of_eq (by ring))
  rw [← mul_assoc, mul_comm _ D]
  exact (p Y hY I hI g hg j hj).1.trans (by gcongr)

private lemma mesh (h : FixedTests d α r M Z)
    (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) (hε : 0 < ε) (hZ : 0 ≤ Z) :
    ∃ C > (0:ℝ), ∀ X : ℝ, 2 ≤ X → ∀ Y : ℝ, 1 ≤ Y → Y ≤ X → ∀ I, Zone Y I →
    l2 (F d r M X f) (volume.restrict I) ≤ C * X^(α-1/2+ε) * Y^(B Z) := by
  have hb : 0 < B Z := by unfold B; positivity
  let t := ε/2 / B Z
  have ht : 0 < t := by unfold t; positivity
  suffices aux : ∀ n : ℕ, ∀ a : ℝ, a ≤ 1 → a < n * t →
      ∃ C > (0:ℝ), ∀ X : ℝ, 2 ≤ X → ∀ Y : ℝ, 1 ≤ Y → Y ≤ X^a → ∀ I, Zone Y I →
      l2 (F d r M X f) (volume.restrict I) ≤ C * X^(α-1/2+ε) * Y^(B Z) by
    obtain ⟨n,hn⟩ := exists_nat_gt (1/t)
    simpa using aux n _ le_rfl ((div_lt_iff₀ ht).mp hn)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a ha han
    by_cases ha0 : a < 0
    · refine ⟨1,by norm_num, fun X hX Y hY hy => ?_⟩
      exact (not_lt_of_ge (hY.trans hy) (rpow_lt_one_of_one_lt_of_neg (by linarith) ha0)).elim
    rcases n with _|n
    · simp at han; contradiction
    obtain ⟨C,hC,hc⟩ := ih n (by omega) (a-t) (by linarith)
      (by push_cast at han; linarith)
    obtain ⟨D,hD,p⟩ := to_packet h hf hs (half_pos hε) (a := a) ⟨by linarith, ha⟩
    refine ⟨max C D, by positivity, fun X hX Y hY hy I hI => ?_⟩
    rcases le_total Y (X^(a-t)) with hy'|hy'
    · apply (hc X hX Y hY hy' I hI).trans
      gcongr; exact le_max_left ..
    have hx : 0 < X := by positivity
    have h0 : X^a = X^t * X^(a-t) := by rw [← rpow_add hx, add_sub_cancel]
    apply (p X hX Y hY hy I hI).trans
    rw [h0, mul_rpow (by positivity) (by positivity), ← rpow_mul hx.le,
        ← mul_assoc, mul_assoc D, ← rpow_add hx,
        show α-1/2+ε/2+t*B Z = α-1/2+ε by unfold t; rw [div_mul_cancel₀ _ hb.ne']; ring]
    gcongr; exact le_max_right ..

theorem FixedTests.band (h : FixedTests d α r M Z)
    (hle : r ≤ α) (hz : 0 ≤ Z) (hg : Growth d α) : Band d α r M Z 0 := by
  intro ε hε f hf hs
  obtain ⟨p,_,hg⟩ := hg.witness
  obtain ⟨A,hA,ha⟩ := F_l2_high p M hle hf.continuous hs hε
  obtain ⟨C,hC,hc⟩ := mesh h hf hs hε hz
  refine ⟨10 * √(1+2) * max C A, by positivity, fun X hX Y hY I hI => ?_⟩
  simp only [H, sub_zero, rpow_one]
  apply (Packs.of_zone (F_continuous _ _ _ (by positivity) hf.continuous hs) hI
    (by positivity) (by positivity)).mono
  have hy : 0 < Y := by positivity
  rw [mul_div_cancel_right₀ _ hy.ne']
  simp only [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← mul_assoc]
  rcases le_total Y X with hxy|hxy
  · apply (hc X hX Y hY hxy I hI).trans
    gcongr; exact le_max_left ..
  · apply (ha d hg X hX Y hxy I hI).trans
    rw [sqrt_eq_rpow]
    gcongr
    · exact le_max_right ..
    · unfold B; linarith

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums
