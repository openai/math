module

public import OAI.NumberTheory.Langlands.Fr.FramedAPI
import OAI.NumberTheory.Langlands.Fr.Deep
import OAI.NumberTheory.Langlands.Fr.Short
import OAI.NumberTheory.Langlands.Fr.Valuation
import OAI.NumberTheory.Langlands.Fr.Height
import OAI.NumberTheory.Langlands.TeichMul
import OAI.NumberTheory.Langlands.Witt.BracketTheory
import OAI.ArithmeticGeometry.Langlands.DirectedLengthGap

/-!
Extend colength to arbitrary depths by slicing from the top at rational
depths (allowing the final short interval to have arbitrary depth).
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Fr

open ArithmeticGeometry.Langlands
open Matrix Digit _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime] {d : ℝ} {q : ℚ}
local notation "A" => AinfC p
local notation "R" => FrameC p
local notation "K" => Tilt p (Cp p)
local notation "L" => Laurent p (unitBall K)

private lemma norm_box (hq : 0 ≤ q) : ‖(boxTilt p q).val‖ = pRad p q := by
  rw [boxTilt_val p hq, Tilt.norm_scale]

private lemma dvd_box {b : A} (hq : 0 ≤ q) (h : b ∈ Witt.bracket p K q) :
    boxBracket p q ∣ b := by
  have e := norm_box (p := p) hq
  rw [boxBracket_eq]
  rw [mem_bracket_iff_dvd_of_scaled (boxTilt p q) e] at h
  · exact h
  · have hn : (boxTilt p q).val ≠ 0 := norm_pos_iff.mp (by rw [e]; exact pRad_pos _ _)
    exact ⟨_, mul_inv_cancel₀ hn, by rw [Depth, norm_inv, e, pRad_neg]⟩

private lemma int_repr {x : R} {y : L}
    (h : x - Frame.of y ∈ ideal p d) :
    IsInt d x ↔ ∀ i < 0, Deep p (y.digit i) (d / logP p) := by
  have e : IsInt d x ↔ IsInt d (Frame.of y) := by
    constructor
    · intro hx
      simpa only [sub_sub_cancel] using hx.sub (isInt_of_mem h)
    · intro hy
      simpa only [sub_add_cancel] using (isInt_of_mem h).add hy
  rw [e, IsInt]
  simp_rw [Frame.algebraMap_eq, ← map_sub, ideal, Frame.of_mem_ideal]
  exact Laurent.exists_integral_mod _ _

private lemma int_smul (x : R) (hq : 0 ≤ q) :
    IsInt (q * logP p + d) (boxBracket p q • x) ↔ IsInt d x := by
  let r := d / logP p
  obtain ⟨y, hy⟩ := Frame.approx x r
  have e : (↑q * logP p + d) / logP p = q + r := by
    rw [add_div, mul_div_cancel_right₀ _ (logP_pos p).ne']
  let a : L := Laurent.of (boxBracket p q)
  have h : boxBracket p q • x - Frame.of (a*y) ∈ ideal p (q * logP p + d) := by
    rw [Algebra.smul_def, map_mul]
    unfold a
    rw [← Frame.algebraMap_eq, ← mul_sub, ideal, e]
    exact Frame.mul_mem_ideal (Frame.algebraMap_mem_ideal.mpr (mem_bracket_box hq)) hy
  rw [int_repr h, int_repr (d := d) hy, e]
  apply forall_congr'
  intro i
  rw [show a = Laurent.teich p (boxTilt p q) by unfold a; rw [boxBracket_eq]; rfl,
    Laurent.digit_teich_mul]
  apply forall_congr'
  intro _
  change ‖(boxTilt p q).val * (y.digit i).val‖ ≤ _ ↔ _
  rw [norm_mul, norm_box hq, pRad_add, mul_le_mul_iff_right₀ (pRad_pos ..)]
  rfl

variable {ι : Type} [Fintype ι] [DecidableEq ι] {x y : Fr p ι}

private def scale (q : ℚ) : (ι → R) →ₗ[A] (ι → R) :=
  boxBracket p q • LinearMap.id

private lemma comap_scale (hq : 0 ≤ q) :
    (span (q * logP p + d) x).comap (scale q) = span d x := by
  ext v
  change boxBracket p q • v ∈ span _ _ ↔ _
  simp only [mem_span, mulVec_smul, Pi.smul_apply, int_smul _ hq]

private lemma scale_piece (hq : 0 ≤ q) (hd : 0 ≤ d) :
    deep p ι (q * logP p + d) ⊔ (span d y).map (scale q) =
      deep p ι (q * logP p) ⊓ span (q * logP p + d) y := by
  have he := mul_div_cancel_right₀ (q : ℝ) (logP_pos p).ne'
  have hl := deep_anti (p := p) (ι := ι)
    (show q * logP p ≤ q * logP p + d from le_add_of_nonneg_right hd)
  apply le_antisymm
  · refine sup_le (le_inf hl deep_le_span) (le_inf ?_ ?_)
    · rintro _ ⟨v, -, rfl⟩
      apply mem_deep.mpr
      intro i
      change boxBracket p q • v i ∈ _
      rw [Algebra.smul_def, ideal, he]
      exact Ideal.mul_mem_right _ _
        (Frame.algebraMap_mem_ideal.mpr (mem_bracket_box hq))
    · rw [Submodule.map_le_iff_le_comap, comap_scale hq]
  · rintro v ⟨hv, hv'⟩
    rcases Submodule.mem_sup.mp hv' with ⟨_, ⟨a, rfl⟩, z, hz, rfl⟩
    have ha : cols y.val a ∈ deep p ι (q * logP p) :=
      (Submodule.add_mem_iff_left _ (hl hz)).mp hv
    rw [cols_deep, he] at ha
    choose b hb using fun i => dvd_box hq (ha i)
    have ha : a = boxBracket p q • b := funext hb
    rw [ha, map_smul]
    exact add_mem (Submodule.mem_sup_right
      ⟨cols y.val b, Submodule.mem_sup_left ⟨_, rfl⟩, rfl⟩)
      (Submodule.mem_sup_left hz)

private lemma box_split (hq : 0 ≤ q) (hd : 0 ≤ d)
    (h : SubAt (q * logP p + d) x y) :
    boxOut p (span (q * logP p + d) y) (span (q * logP p + d) x) =
      boxOut p (span (q * logP p) y) (span (q * logP p) x) +
      boxOut p (span d y) (span d x) := by
  let a := (q : ℝ) * logP p
  have ha : a ≤ a + d := le_add_of_nonneg_right hd
  have hb : deep p ι (a+d) ≤ span (a+d) x := deep_le_span
  have clip (v : Fr p ι) : span (a+d) v ⊔ deep p ι a = span a v := by
    rw [span, sup_assoc, sup_eq_right.mpr (deep_anti ha)]
    rfl
  have e : span (a+d) x ⊔ (span d y).map (scale q) = span (a+d) y ⊓ span a x := by
    rw [inf_comm, ← clip x, sup_inf_assoc_of_le _ h.span]
    have he := scale_piece (y := y) hq hd
    change _ = deep p ι a ⊓ span (a+d) y at he
    rw [← he, ← sup_assoc, sup_eq_left.mpr hb]
  have hxy : span a x ≤ span a y := (h.mono ha).span
  have hsup : span (a+d) y ⊔ span a x = span a y := by
    apply le_antisymm (sup_le (span_anti ha) hxy)
    rw [← clip y]
    exact sup_le_sup le_rfl deep_le_span
  have hmap : (span d y).map (scale q) ≤ span (q * logP p + d) y := by
    rw [Submodule.map_le_iff_le_comap, comap_scale hq]
  rw [boxOut_split hmap, boxOut_map, comap_scale hq]
  congr 1
  change boxOut p (span (a+d) y) (_ ⊔ span (a+d) x) = _
  rw [sup_comm, e, boxOut_inf_right, ← boxOut_sup_left, hsup]

attribute [local instance] degreeAPI

open Filter
open scoped Topology

public theorem spanAPI (p : ℕ) [Fact p.Prime] : SpanAPI p where
  boxOut_span {ι} _ _ {d} {x y} hd h := by
    obtain ⟨e, he, he'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (short_span x y)
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (div_pos he (logP_pos p))
    let a := (q : ℝ) * logP p
    have ha : 0 < a := mul_pos hq (logP_pos p)
    have hae : a ≤ e := ((lt_div_iff₀ (logP_pos p)).mp hq').le
    have hz (x : Fr p ι) : span 0 x = ⊤ := by
      apply top_unique
      apply le_trans _ deep_le_span
      intro v _
      rw [mem_deep]
      intro i
      rw [ideal, zero_div]
      have h1 := Frame.algebraMap_mem_ideal.mpr (mem_bracket_box (p := p) (q := 0) le_rfl)
      rw [Rat.cast_zero, boxBracket_zero, map_one] at h1
      simpa only [mul_one] using Ideal.mul_mem_left _ (v i) h1
    rcases hd.eq_or_lt with hd0 | hd0
    · simp [← hd0, hz]
    obtain ⟨n, hn⟩ := exists_nat_gt (d / a)
    rw [div_lt_iff₀ ha] at hn
    clear hd
    induction n generalizing d with
    | zero => simp only [Nat.cast_zero, zero_mul] at hn; exact (hn.not_ge hd0.le).elim
    | succ n ih =>
      rcases le_or_gt d a with hle | hlt
      · exact he' ⟨hd0, hle.trans hae⟩ h
      have htail := h.mono (sub_le_self d ha.le)
      have hfront := h.mono hlt.le
      have hn' : d - a < (n : ℝ)*a := by
        rwa [sub_lt_iff_lt_add, ← add_one_mul, ← Nat.cast_succ]
      rw [← add_sub_cancel a d,
        box_split (Rat.cast_nonneg.mp hq.le) (sub_nonneg.mpr hlt.le) (by rwa [add_sub_cancel]),
        he' ⟨ha, hae⟩ hfront, ih htail (sub_pos.mpr hlt) hn',
        ← ENNReal.ofReal_add (hfront.deg_mul_nonneg ha.le)
          (htail.deg_mul_nonneg (sub_nonneg.mpr hlt.le)),
        ← add_mul]

end OAI.NumberTheory.Langlands.Fr
