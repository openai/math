module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Recognition.Recognition
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Scan.Parts
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Many samples
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Scan

open Sums MeasureTheory Filter
open scoped Topology ComplexConjugate
open Recognition Set Real

variable {ι : Type} {q : ι → ℕ} {c : ι → ℂ} {p : Set ι} {z : ℂ}
variable {γ η x y Z : ℝ} {I : Set ℝ}
/-- ≍ length / log x places in short windows. -/
structure Wide (q : ι → ℕ) (p : Set ι) (γ : ℝ) : Prop where
  pos : 0 < γ
  good : GoodQ q
  size (η : ℝ) : 0 < η → η < γ →
    ∃ a > (0:ℝ), ∃ b > (0:ℝ), ∀ᶠ x in atTop, ∀ y I, Window η x y I →
      a * (y / log x) ≤ (sample q p I).ncard ∧
      ((sample q p I).ncard : ℝ) ≤ b * (y / log x)

lemma sample_finite (g : GoodQ q) (h : BddAbove I) : (sample q p I).Finite := by
  obtain ⟨b,hb⟩ := h
  exact (q_finite g b).subset (fun _ hv => hb hv.2)

lemma sample_move {J : Set ℝ}
    (h : ∀ v, log (q v) ∈ J ↔ (q v : ℝ) ∈ I) (c : ι → ℂ) :
    ∑ᶠ v ∈ {v | log (q v) ∈ J}, p.indicator c v =
      ∑ᶠ v ∈ sample q p I, c v := by
  exact finsum_move (fun v hv => (h v).mpr hv.2)
    (fun v hv hn => indicator_of_notMem (fun hp => hn ⟨hp,(h v).mp hv⟩) _)
    (fun _ hv => indicator_of_mem hv.1 _)

lemma closedWindow (l : x ^ (1-η) ≤ y) (r : y ≤ x) : Window η x y (Icc x (x+y)) :=
  ⟨l,r,Ioo_subset_Icc_self,Subset.rfl⟩

lemma doubleWindow (hx : 1 ≤ x) (hη : 0 < η) : Window η x x (Icc x (x+x)) :=
  closedWindow ((Real.rpow_le_rpow_of_exponent_le hx (show 1-η ≤ 1 by linarith)).trans
    (Real.rpow_one x).le) le_rfl

lemma boundWindow (w : Window η x y I) : I ⊆ Icc x (2*x) :=
  w.2.2.2.trans (Icc_subset_Icc_right (by linarith [w.2.1]))

lemma bddWindow (w : Window η x y I) : BddAbove I :=
  bddAbove_Icc.mono (boundWindow w)

lemma lengthWindow (w : Window η x y I) (hx : 0 < x) : 0 < y :=
  (Real.rpow_pos_of_pos hx _).trans_le w.1

lemma clipWindow (w : Window η x y I) (hx : 0 < x) :
    Clip (exp ⁻¹' I) (log x) (log (2*x)) where
  ord := by
    refine ⟨fun a ha b hb t ht => ?_⟩
    rcases ht.1.eq_or_lt with rfl | l
    · exact ha
    rcases ht.2.eq_or_lt with rfl | r
    · exact hb
    exact w.2.2.1 ⟨(w.2.2.2 ha).1.trans_lt (exp_lt_exp.mpr l),
      (exp_lt_exp.mpr r).trans_le (w.2.2.2 hb).2⟩
  sub t ht :=
    ⟨(log_le_iff_le_exp hx).mpr (boundWindow w ht).1,
      (le_log_iff_exp_le (by positivity)).mpr (boundWindow w ht).2⟩

private lemma massWindow (w : Window η x y I) (hx : 0 < x) :
    (∫ t in exp ⁻¹' I, exp t) = y := by
  have h := lengthWindow w hx
  have hk : 0 < x+y := add_pos hx h
  have eq : exp ⁻¹' I =ᵐ[volume] Icc (log x) (log (x+y)) := by
    filter_upwards [Ioo_ae_eq_Icc (a := log x) (b := log (x+y)) (μ := volume)] with t ht
    change (exp t ∈ I) = (t ∈ Icc (log x) (log (x+y)))
    change (t ∈ Ioo (log x) (log (x+y))) = (t ∈ Icc (log x) (log (x+y))) at ht
    refine propext ⟨fun h => ⟨(log_le_iff_le_exp hx).mpr (w.2.2.2 h).1,
      (le_log_iff_exp_le hk).mpr (w.2.2.2 h).2⟩, ?_⟩
    rw [← ht]
    exact fun h => w.2.2.1 ⟨(log_lt_iff_lt_exp hx).mp h.1, (lt_log_iff_exp_lt hk).mp h.2⟩
  rw [setIntegral_congr_set eq, mass_icc (log_le_log hx (by linarith)), exp_log hx, exp_log hk]
  ring

lemma fee_exp (hx : 0 < x) (r : ℝ) : exp (r * log (2*x)) = 2 ^ r * x ^ r := by
  rw [mul_comm, ← Real.rpow_def_of_pos (by positivity),
    Real.mul_rpow (by norm_num) hx.le]

private lemma size_bound (g : GoodQ q) {r : ℝ} (w : Window η x y I) (hx : 2 ≤ x)
    (bd : ‖disc q (p.indicator 1) r (exp ⁻¹' I) 1‖ ≤ r/2 * y) (hr : 0 < r) :
    (r/4) * (y / log x) ≤ (sample q p I).ncard ∧
      ((sample q p I).ncard : ℝ) ≤ (2*r) * (y / log x) := by
  have px : 0 < x := by linarith
  have lx := log_pos (show 1 < x by linarith)
  have fin := sample_finite (p := p) g (bddWindow w)
  let S := fin.toFinset
  have show_disc : disc q (p.indicator 1) r (exp ⁻¹' I) 1 =
      ((∑ v ∈ S, log (q v) : ℝ) - r*y : ℝ) := by
    simp only [disc, Pi.one_apply, mul_one, integral_complex_ofReal, massWindow w px,
      Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_mul]
    congr 1
    rw [← finsum_mem_eq_finite_toFinset_sum _ fin,
      ← sample_move (J := exp ⁻¹' I) (fun v => by rw [mem_preimage, exp_log (q_pos g v)])]
    exact finsum_mem_congr rfl (fun v _ => by by_cases hv : v ∈ p <;> simp [hv])
  rw [show_disc, Complex.norm_real, Real.norm_eq_abs, abs_le] at bd
  rw [ncard_eq_toFinset_card _ fin, ← mul_div_assoc, ← mul_div_assoc,
    div_le_iff₀ lx, le_div_iff₀ lx]
  have l : ∑ _v ∈ S, log x ≤ ∑ v ∈ S, log (q v) :=
    Finset.sum_le_sum (fun v hv => log_le_log px (boundWindow w (fin.mem_toFinset.mp hv).2).1)
  have L : log (2*x) ≤ 2 * log x := by
    rw [Real.log_mul (by norm_num) px.ne']
    linarith [log_le_log (by norm_num) hx]
  have u : ∑ v ∈ S, log (q v) ≤ ∑ _v ∈ S, 2 * log x :=
    Finset.sum_le_sum (fun v hv => (log_le_log (q_pos g v)
      (boundWindow w (fin.mem_toFinset.mp hv).2).2).trans L)
  rw [Finset.sum_const, nsmul_eq_mul] at l u
  have := mul_pos hr (lengthWindow w px)
  constructor
  · linarith only [bd.1,u]
  · linarith only [bd.2,l,this]

lemma fades (c : ℝ) {r : ℝ} (h : r < 0) :
    Tendsto (fun t : ℝ => c * t ^ r) atTop (𝓝 0) := by
  simpa using (tendsto_rpow_neg_atTop (neg_pos.mpr h)).const_mul c

lemma wide (g : GoodQ q) {r : ℝ} (hr : 0 < r)
    (h : Rate (aggregate q (p.indicator 1)) 0 0 r Z) :
    Wide q p (saving Z) where
  pos := saving_pos h.Z_nonneg
  good := g
  size η _ he := by
    refine ⟨r/4,by positivity,2*r,by positivity,?_⟩
    obtain ⟨δ,hδ,d⟩ := exists_between he
    obtain ⟨C,_,bd⟩ := intervals_raw g h d
    filter_upwards [eventually_ge_atTop 2,
      (fades (C * 2 ^ (1-δ)) (sub_neg.mpr hδ)).eventually
        (ge_mem_nhds (show 0 < r/2 by positivity))] with x hx hfee y I w
    have px : 0 < x := by linarith
    apply size_bound g w hx _ hr
    have k := clipWindow w px
    refine (bd _ _ ⟨k.ord,k.sub.trans
      (Icc_subset_Icc_left (log_le_log (by norm_num) hx))⟩).trans ?_
    rw [fee_exp px, ← mul_assoc,
      show x ^ (1-δ) = x ^ (η-δ) * x ^ (1-η) by rw [← Real.rpow_add px]; ring_nf,
      ← mul_assoc]
    exact mul_le_mul hfee w.1 (by positivity) (by positivity)

lemma Wide.many (h : Wide q p γ) {r : ℝ} (hr : r < 1) :
    ∀ᶠ x in atTop, x ^ r ≤ ((sample q p (Iic x)).ncard : ℝ) := by
  obtain ⟨η,hη,d⟩ := exists_between h.pos
  obtain ⟨a,ha,b,_,e⟩ := h.size η hη d
  have half : Tendsto (fun x : ℝ => x/2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  filter_upwards [eventually_gt_atTop 2, half.eventually e,
    (isLittleO_log_rpow_atTop (sub_pos.mpr hr)).bound (show 0 < a/2 by positivity)]
    with x hx hv ho
  have px : 0 < x := by linarith
  have py : 1 < x/2 := by linarith
  have lx := log_pos (show 1 < x by linarith)
  simp only [Real.norm_of_nonneg lx.le, Real.norm_of_nonneg (Real.rpow_nonneg px.le _)] at ho
  have hw := (hv _ _ (doubleWindow py.le hη)).1
  calc
    x ^ r ≤ a * (x/2 / log (x/2)) := by
      rw [← mul_div_assoc, le_div_iff₀ (log_pos py)]
      calc
        _ ≤ x ^ r * (a/2 * x ^ (1-r)) := mul_le_mul_of_nonneg_left
          ((log_le_log (by positivity) (by linarith : x/2 ≤ x)).trans ho) (by positivity)
        _ = _ := by
          rw [mul_left_comm, ← Real.rpow_add px, add_sub_cancel, Real.rpow_one]; ring
    _ ≤ ((sample q p (Iic x)).ncard : ℝ) := hw.trans (Nat.cast_le.mpr (ncard_le_ncard
      (fun _ hv => ⟨hv.1, hv.2.2.trans (by linarith)⟩)
      (sample_finite h.good bddAbove_Iic)))

lemma Wide.grows (h : Wide q p γ) :
    Tendsto (fun x => ((sample q p (Iic x)).ncard : ℝ)) atTop atTop :=
  tendsto_atTop_mono' _ (h.many (show (1:ℝ)/2 < 1 by norm_num)) (tendsto_rpow_atTop (by norm_num))

lemma Wide.present (h : Wide q p γ) :
    ∀ᶠ x in atTop, 0 < (sample q p (Iic x)).ncard := by
  filter_upwards [h.grows.eventually (eventually_gt_atTop 0)] with _ hx
  exact Nat.cast_pos.mp hx

lemma Wide.present_short (h : Wide q p γ) (hη : 0 < η) (d : η < γ) :
    ∀ᶠ x in atTop, ∀ y I, Window η x y I → 0 < (sample q p I).ncard := by
  obtain ⟨a,ha,b,_,e⟩ := h.size η hη d
  filter_upwards [eventually_gt_atTop 1, e] with x hx he y I w
  exact Nat.cast_pos.mp (lt_of_lt_of_le (mul_pos ha
    (div_pos (lengthWindow w (by linarith)) (log_pos hx))) (he y I w).1)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Scan
