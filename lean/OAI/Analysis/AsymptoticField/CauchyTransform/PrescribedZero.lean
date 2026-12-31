module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.Analysis.AsymptoticField.CauchyTransform.BoundaryValue
import OAI.Analysis.AsymptoticField.CauchyTransform.DensityInterpolation.JetInterpolation
import OAI.Analysis.AsymptoticField.Param
import OAI.Analysis.AsymptoticField.CIWidth


open OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

noncomputable section

namespace CauchyTransform.DensityInterpolation.Avoid

open scoped FastCol
open Set

variable [Scale]

section Integration
variable {f : 𝓡 → 𝓡} {a b l r M : 𝓡}

private theorem witness (hab : a ≤ b) (h : intervalIntegral a b f ≠ 0) : ∃ x ∈ Icc a b, f x ≠ 0 := by
  by_contra! hn
  apply h
  have he : EqOn f (fun _ => 0) (uIcc a b) := by rw [uIcc_of_le hab]; exact fun _ => hn _
  rw [intervalIntegral_congr he, intervalIntegral_const, smul_zero]

private theorem narrow (hf : NearlyInternal f) (hab : a ≤ b)
    (hM : 0 ≤ M) (h : ∀ y ∈ Icc a b, f y ≤ M) {d : 𝓡} (hd : 0 ≤ d)
    (hw : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, f x ≠ 0 → f y ≠ 0 → x - y < d) :
    intervalIntegral a b f ≤ (2 * d) * M := by
  by_cases hn : intervalIntegral a b f = 0
  · rw [hn]
    exact mul_nonneg (by positivity) hM
  obtain ⟨x, hx, hx'⟩ := witness hab hn
  let l := max a (x - d)
  let r := min b (x + d)
  have hl : a ≤ l := le_max_left _ _
  have hr : r ≤ b := min_le_left _ _
  have hl' : l ≤ x := max_le hx.1 (sub_le_self _ hd)
  have hr' : x ≤ r := le_min hx.2 (le_add_of_nonneg_right hd)
  have hLR : l ≤ r := hl'.trans hr'
  have support y (hy : y ∈ Icc a b) (hny : f y ≠ 0) : y ∈ Icc l r :=
    ⟨max_le hy.1 (sub_le_comm.mp (hw x hx y hy hx' hny).le),
      le_min hy.2 (sub_le_iff_le_add'.mp (hw y hy x hx hny hx').le)⟩
  have hlb : l ∈ Icc a b := ⟨hl, hLR.trans hr⟩
  have hrb : r ∈ Icc a b := ⟨hl.trans hLR, hr⟩
  rw [hf.onSet.intervalIntegral_eq_of_support ordConnected_Icc (left_mem_Icc.mpr hab)
      (right_mem_Icc.mpr hab) hlb hrb (fun y hy hn => ⟨hy, support y hy hn⟩)]
  refine (hf.onSet.intervalIntegral_upper hLR (fun y hy => h y (Icc_subset_Icc hl hr hy))).trans ?_
  apply mul_le_mul_of_nonneg_right _ hM
  exact (sub_le_sub (min_le_right _ _) (le_max_right _ _)).trans (by linear_combination)

private theorem wide (hf : NearlyInternal f) (hp : ∀ x, 0 ≤ f x) {x ρ : 𝓡}
    (hx : |x| ≤ 1) (hp' : 0 ≤ ρ) (hr : ρ ≤ 1)
    (h : ∀ y, |y| ≤ 1 → |y - x| ≤ ρ → 1 ≤ f y) : ρ ≤ intervalIntegral (-1) 1 f := by
  obtain ⟨hx1, hx2⟩ := abs_le.mp hx
  let z := min x (1 - ρ)
  have hz : -1 ≤ z :=
    le_min hx1 ((neg_nonpos.mpr zero_le_one).trans (sub_nonneg.mpr hr))
  have hz' : z + ρ ≤ 1 := le_sub_iff_add_le.mp (min_le_right _ _)
  have lo : z ≤ x := min_le_left _ _
  have hi : x ≤ z + ρ := sub_le_iff_le_add.mp
    (le_min (sub_le_self _ hp') (sub_le_sub hx2 le_rfl))
  have := hf.onSet.intervalIntegral_rect (fun t _ => hp t) hz (lo.trans hi) hz' (fun y hy =>
    h y (abs_le.mpr (Icc_subset_Icc hz hz' hy))
      (abs_le.mpr ⟨by linear_combination hy.1 + hi, by linear_combination hy.2 + lo⟩))
  simpa using this

end Integration

local notation "u" => (-(1 / 2) : 𝓡)
local notation "v" => (1 / 2 : 𝓡)

private theorem fewer {d : 𝓡} (hd : 0 < d) (hd' : 16 * d ^ 2 ≤ 1)
    (F : 𝓡 → 𝓡 → 𝓡 → 𝓡)
    (hn : NearlyInternal (fun p : 𝓡 × 𝓡 × 𝓡 => F p.1 p.2.1 p.2.2))
    (hp : ∀ x a b, 0 ≤ F x a b) (hh : ∀ x a b, F x a b ≤ 1)
    (hdiam : ∀ x, |x| ≤ 1 → ∀ a b a' b', a ∈ Icc u v → b ∈ Icc u v →
      F x a b ≠ 0 → F x a' b' ≠ 0 → a - a' < d ∧ b - b' < d)
    (hw : ∀ a ∈ Icc u v, ∀ b ∈ Icc u v,
      ∃ x, |x| ≤ 1 ∧ ∀ y, |y| ≤ 1 → |y - x| ≤ 16 * d ^ 2 → 1 ≤ F y a b) : False := by
  let G x a := intervalIntegral u v (F x a)
  have hab : u ≤ v := by norm_num
  have hx : (-1 : 𝓡) ≤ 1 := by norm_num
  have hG : NearlyInternal (fun p : 𝓡 × 𝓡 => G p.1 p.2) :=
    NearlyInternalOn.intervalIntegral_const (hn.after
      (NearlyInternalOn.id.fst.fst.prod (NearlyInternalOn.id.fst.snd.prod NearlyInternalOn.id.snd)))
  let vol := intervalIntegral (-1) 1 (fun x => intervalIntegral u v (G x))
  have upper : vol ≤ 8 * d ^ 2 := by
    rw [show 8 * d ^ 2 = (1 - -1) * (2 * d * (2 * d * 1)) by ring]
    refine NearlyInternalOn.intervalIntegral_upper
      (.intervalIntegral_const hG.onSet) hx fun x hx' => ?_
    have hxa := hdiam x (abs_le.mpr hx')
    refine narrow (hG.after ((NearlyInternalOn.const _).prod .id)) hab (by positivity)
      (fun a ha => ?_) hd.le (fun a ha a' _ h h' => ?_)
    · exact narrow
        (hn.after ((NearlyInternalOn.const _).prod ((NearlyInternalOn.const _).prod .id)))
        hab zero_le_one (fun b _ => hh x a b) hd.le
        (fun b hb b' _ h h' => (hxa _ _ _ _ ha hb h h').2)
    obtain ⟨_, hb, h⟩ := witness hab h
    obtain ⟨_, _, h'⟩ := witness hab h'
    exact (hxa _ _ _ _ ha hb h h').1
  have lower : 16 * d ^ 2 ≤ vol := by
    unfold vol
    rw [intervalIntegral_swap hG.onSet, show 16 * d ^ 2 = (v - u) * ((v - u) * (16 * d ^ 2)) by ring]
    apply NearlyInternalOn.intervalIntegral_lower _ hab
    · intro a ha
      have hF : NearlyInternal (fun p : 𝓡 × 𝓡 => F p.1 a p.2) :=
        hn.after (NearlyInternalOn.id.fst.prod
          ((NearlyInternalOn.const _).prod NearlyInternalOn.id.snd))
      unfold G
      rw [intervalIntegral_swap (F := fun x => F x a) hF.onSet]
      apply NearlyInternalOn.intervalIntegral_lower _ hab
      · intro b hb
        obtain ⟨x, hx, h⟩ := hw a ha b hb
        exact wide (hF.after (NearlyInternalOn.id.prod (.const _)))
          (fun y => hp y a b) hx (by positivity) hd' h
      exact NearlyInternalOn.intervalIntegral_const
        (hF.after (NearlyInternalOn.id.snd.prod NearlyInternalOn.id.fst))
    exact NearlyInternalOn.intervalIntegral_const
      (hG.after (NearlyInternalOn.id.snd.prod NearlyInternalOn.id.fst))
  exact (show 8 * d ^ 2 < 16 * d ^ 2 by gcongr; norm_num).not_ge (lower.trans upper)

private def pair (a b : 𝓡) : 𝓒 := a + b * cI

private theorem pair_bound {a b} (ha : a ∈ Icc u v) (hb : b ∈ Icc u v) : cabs (pair a b) ≤ 1 := by
  apply le_trans (cabs_add_le _ _)
  rw [cabs_mul, cabs_ofReal, cabs_ofReal, cabs_cI, mul_one]
  exact (add_le_add (abs_le.mpr ha) (abs_le.mpr hb)).trans (add_halves _).le

private theorem pair_re (a b) : cre (pair a b) = a := by
  simp only [pair, map_add, cre_ofReal, ← Algebra.smul_def, map_smul, cre_cI, smul_zero, add_zero]

private theorem pair_im (a b) : cim (pair a b) = b := by
  simp only [pair, map_add, cim_ofReal, ← Algebra.smul_def,
    map_smul, cim_cI, smul_eq_mul, mul_one, zero_add]

private def tent (r : 𝓡) (z : 𝓒) : 𝓡 := ccut (2 * r) (cabs z)

private theorem tent_ne {r : 𝓡} {z} (hr : 0 < r) (h : tent r z ≠ 0) : cabs z < 2 * r := by
  by_contra! h'
  exact h (ccut_eq_zero (mul_pos zero_lt_two hr) (h'.trans (le_abs_self _)))

private theorem tent_high {r : 𝓡} {z} (hr : 0 < r) (h : cabs z ≤ r) : 1 ≤ tent r z := by
  apply (ccut_eq_one (mul_pos zero_lt_two hr) _).ge
  rwa [mul_div_cancel_left₀ _ two_ne_zero, abs_of_nonneg (cabs_nonneg _)]

variable {M V : 𝓡 → 𝓒}

private theorem gap (hM : NearlyInternal M) (hV : NearlyInternal V)
    (h : ∀ x, |x| ≤ 1 → max ‖M x‖ ‖V x‖ = 1) :
    ∃ δ, PosU δ ∧ ∀ x, |x| ≤ 1 → 8 * δ ≤ max (cabs (M x)) (cabs (V x)) := by
  obtain ⟨x, hx, hx'⟩ := kSet_Icc.exists_isMinOn (nonempty_Icc.mpr (by norm_num : (-1 : 𝓡) ≤ 1))
    ((ni_cabs.after hM).max (ni_cabs.after hV)).onSet
  have aux {z : 𝓒} (hz : ‖z‖ = 1) : PosU (cabs z) :=
    ⟨cabs_pos.mpr (norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)), by simpa⟩
  specialize h x (abs_le.mpr hx)
  obtain ⟨t, ht, ht'⟩ : ∃ t, PosU t ∧ t ≤ max (cabs (M x)) (cabs (V x)) := by
    rcases le_total ‖V x‖ ‖M x‖ with hl | hl
    · exact ⟨_, aux ((max_eq_left hl).symm.trans h), le_max_left _ _⟩
    · exact ⟨_, aux ((max_eq_right hl).symm.trans h), le_max_right _ _⟩
  refine ⟨_, ht.div (.ofNat 8), fun y hy => ?_⟩
  rw [mul_div_cancel₀ _ (by norm_num)]
  exact ht'.trans (hx' (abs_le.mp hy))

private theorem diam {m w c c' : 𝓒} {d δ : 𝓡}
    (hd : 0 < d) (hd' : d ≤ 1) (hδ : 0 < δ) (hg : 8 * δ ≤ max (cabs m) (cabs w))
    (hc : cabs c ≤ 1) (h : tent (δ * d) (m + c * w) ≠ 0) (h' : tent (δ * d) (m + c' * w) ≠ 0) :
    cabs (c - c') < d := by
  have h1 := tent_ne (mul_pos hδ hd) h
  have h2 := tent_ne (mul_pos hδ hd) h'
  have hw : 4 * δ ≤ cabs w := by
    rcases le_max_iff.mp hg with hl | hl
    · have h3 := cabs_sub_le (m + c * w) (c * w)
      rw [add_sub_cancel_right, cabs_mul] at h3
      linear_combination hl + h3 + h1.le + 2 * mul_le_of_le_one_right hδ.le hd' +
        mul_le_of_le_one_left (cabs_nonneg w) hc + 2 * hδ.le
    linear_combination hl + 4 * hδ.le
  apply lt_of_mul_lt_mul_right _ (cabs_nonneg w)
  have h3 := cabs_sub_le (m + c * w) (m + c' * w)
  rw [add_sub_add_left_eq_sub, ← sub_mul, cabs_mul] at h3
  linear_combination h3 + h1 + h2 + mul_le_mul_of_nonneg_left hw hd.le

private theorem lip {C D : 𝓡}
    {c m w m' w' : 𝓒} {r : 𝓡}
    (hc : cabs c ≤ 1) (hm : cabs (m' - m) ≤ C * r) (hw : cabs (w' - w) ≤ D * r) :
    cabs (m' + c * w') ≤ (C + D) * r + cabs (m + c * w) := by
  rw [show m' + c * w' = ((m' - m) + c * (w' - w)) + (m + c * w) by ring]
  apply le_trans (cabs_add_le _ _)
  gcongr
  apply le_trans (cabs_add_le _ _)
  rw [cabs_mul, add_mul]
  exact add_le_add hm ((mul_le_of_le_one_left (cabs_nonneg _) hc).trans hw)

/-- One-parameter transversality on a curve. -/
theorem tweak (hM : Regular M) (hV : Regular V)
    (jM : ∀ x, JetBound (cap 1) M x 1) (jV : ∀ x, JetBound (cap 1) V x 1)
    (h : ∀ x, |x| ≤ 1 → max ‖M x‖ ‖V x‖ = 1) :
    ∃ c, cabs c ≤ 1 ∧ ∀ x, |x| ≤ 1 → 1 ≤ ‖M x + c * V x‖ := by
  by_contra! hn
  obtain ⟨δ, hδ, hg⟩ := gap hM.ni hV.ni h
  obtain ⟨C, hC, hCM⟩ := exists_lip hM jM 1
  obtain ⟨D, hD, hDV⟩ := exists_lip hV jV 1
  let d := min (1 / 4) (δ / (32 * (C + D)))
  have hE := (PosU.ofNat 32).mul (hC.add hD)
  have hd : PosU d := (PosU.one.div (.ofNat 4)).min (hδ.div hE)
  have hd4 : d ≤ 1 / 4 := min_le_left _ _
  have hd' : 16 * d ^ 2 ≤ 1 := by
    linear_combination 16 * pow_le_pow_left₀ hd.pos.le hd4 2
  have hsmall : (C + D) * (16 * d ^ 2) ≤ δ * d / 2 := by
    have h0 : d * (32 * (C + D)) ≤ δ := (le_div_iff₀ hE.pos).mp (min_le_right _ _)
    linear_combination (mul_le_mul_of_nonneg_right h0 hd.pos.le) / 2
  have hr := hδ.mul hd
  refine fewer hd.pos hd' (fun x a b => tent (δ * d) (M x + pair a b * V x))
    ?_ (fun _ _ _ => cstep_nonneg _)
    (fun _ _ _ => cstep_le_one _) ?_ ?_
  · have hl : NearlyInternal (fun p : 𝓡 × 𝓡 × 𝓡 => M p.1 + pair p.2.1 p.2.2 * V p.1) :=
      (hM.ni.after NearlyInternalOn.id.fst).add
        ((NearlyInternalOn.id.snd.fst.ofReal.add
          (NearlyInternalOn.id.snd.snd.ofReal.mul (.const _))).mul
          (hV.ni.after NearlyInternalOn.id.fst))
    exact (regular_ccut _).ni.after (ni_cabs.after hl)
  · intro x hx a b a' b' ha hb h1 h2
    have hl := diam hd.pos (hd4.trans (by norm_num)) hδ.pos (hg x hx) (pair_bound ha hb) h1 h2
    have hr := ((le_abs_self _).trans (abs_cre_le_cabs _)).trans_lt hl
    have hi := ((le_abs_self _).trans (abs_cim_le_cabs _)).trans_lt hl
    rw [map_sub, pair_re, pair_re] at hr
    rw [map_sub, pair_im, pair_im] at hi
    exact ⟨hr, hi⟩
  · intro a ha b hb
    obtain ⟨x, hx, hx'⟩ := hn _ (pair_bound ha hb)
    have hl : cabs (M x + pair a b * V x) < δ * d / 2 := hr.half.lt (by simpa)
    refine ⟨x, hx, fun y hy hxy => tent_high hr.pos ?_⟩
    apply le_trans (lip (pair_bound ha hb) (hCM y hy x hx) (hDV y hy x hx))
    exact (add_le_add ((mul_le_mul_of_nonneg_left hxy (hC.add hD).pos.le).trans hsmall)
      hl.le).trans (add_halves _).le

end CauchyTransform.DensityInterpolation.Avoid

namespace CauchyTransform.DensityInterpolation
open scoped FastCol
open Set Filter Topology

section
variable [Scale] {n : ℕ} {M V : 𝓡 → 𝓒}

private structure Vanish (n : ℕ) (M : 𝓡 → 𝓒) : Prop where
  reg : Regular M
  jetNorm (x) : JetBound (cap 1) M x 1
  zero (k) : k < n → dn k M 0 = 0

/-- Taylor division by a power, with bounds. -/
private theorem Vanish.divide (h : Vanish n M) :
    ∃ q, Regular q ∧ (∀ x, JetBound (cap 1) q x 1) ∧
      (∀ x, M x = x ^ n • q x) ∧ dn n M 0 = (n.factorial : 𝓒) * q 0 := by
  induction n generalizing M with
  | zero => exact ⟨_, h.reg, h.jetNorm, fun _ => by simp, by simp [dn, cds_nil]⟩
  | succ n ih =>
    -- Factor out one X via FTC.
    have hd := regular_D h.reg
    let g x := intervalIntegral 0 1 (fun t => D M (0 + t * x))
    have hI : RegularOn (fun p : 𝓡 × 𝓡 => D M (0 + p.2 * p.1)) (univ ×ˢ uIcc 0 1) :=
      hd.after ((RegularOn.const _).add (RegularOn.id.snd.mul RegularOn.id.fst))
    have hg : Regular g := hI.intervalIntegral_const_open isOpen_univ
    have he : Xmul g = M := by
      funext x
      have e := intervalIntegral_dirDerivWithin h.reg 0 x 1
      rw [intervalIntegral_unit hd.ni.onSet, show M 0 = 0 from h.zero 0 (Nat.zero_lt_succ _),
        sub_zero, sub_zero, one_smul] at e
      exact e
    have hv : Vanish n g := by
      refine ⟨hg, fun x => ?_, fun k hk => ?_⟩
      · refine (JetBound.ci (A := 1) hI isOpen_univ trivial ?_).mono (by simp)
        intro t ht
        rw [uIcc_of_le zero_le_one] at ht
        have ht' : ‖t‖ ≤ 1 := by simpa using norm_mono ht.1 ht.2
        refine JetBound.comp_affine_one (g := D M) 0 t ((h.jetNorm _).cd norm_one.le) ?_
        intro v hv
        show ‖t * v‖ ≤ 1
        rw [norm_mul]
        exact ProductBound.le_one ht' (norm_nonneg _) hv
      · have e := h.zero (k + 1) (Nat.succ_lt_succ hk)
        rw [← he, dn_Xmul hg] at e
        exact (mul_eq_zero.mp e).resolve_left (Nat.cast_ne_zero.mpr (by omega))
    obtain ⟨q, hq, hj, hq', h0⟩ := ih hv
    rw [← he]
    refine ⟨_, hq, hj, fun x => ?_, ?_⟩
    · rw [Xmul, hq', pow_succ', mul_smul]
    · rw [dn_Xmul hg, h0, Nat.factorial_succ, Nat.cast_mul, mul_assoc]

private theorem norm_fact_mul (n : ℕ) (z : 𝓒) : ‖(n.factorial : 𝓒) * z‖ = ‖z‖ := by
  rw [norm_mul, norm_natCast_col (Nat.factorial_ne_zero _), one_mul]

private theorem Vanish.active (h : Vanish n M) (hl : ‖dn n M 0‖ = 1) :
    ∃ δ, PosU δ ∧ ∀ x, |x| ≤ δ → ‖x‖ = 1 → 1 ≤ ‖M x‖ := by
  obtain ⟨q, hq, hj, he, h0⟩ := h.divide
  rw [h0, norm_fact_mul] at hl
  have hp : PosU (cabs (q 0)) :=
    ⟨cabs_pos.mpr (norm_ne_zero_iff.mp (by rw [hl]; exact one_ne_zero)), by simpa⟩
  obtain ⟨δ, hd, _, hb⟩ := small_diff_zero hq hj hp.half
  refine ⟨δ, hd, fun x hx hx' => ?_⟩
  rw [he, norm_smul, norm_pow, hx', one_pow, one_mul]
  suffices cabs (q 0) / 2 ≤ cabs (q x) by
    simpa using hp.half.norm.ge.trans (norm_mono hp.half.pos.le this)
  linear_combination (abs_le.mp ((abs_cabs_sub_cabs_le _ _).trans (hb x hx))).1

/-- Transversality after dividing out the forced power. -/
private theorem tweak_at (hM : Vanish n M) (hV : Vanish n V)
    (hl : ‖dn n M 0‖ = 1)
    (h : ∀ x, |x| ≤ 1 → ‖x‖ = 1 → 1 ≤ max ‖M x‖ ‖V x‖) :
    ∃ c, cabs c ≤ 1 ∧ ∀ x, |x| ≤ 1 → ‖x‖ = 1 → 1 ≤ ‖M x + c * V x‖ := by
  obtain ⟨q, hq, hj, he, h0⟩ := hM.divide
  obtain ⟨v, hv, hvj, he', _⟩ := hV.divide
  have ha (x) (hx : |x| ≤ 1) : max ‖q x‖ ‖v x‖ = 1 := by
    apply le_antisymm (max_le (hj x).norm (hvj x).norm)
    rcases (PosU.one.norm_le hx).eq_or_lt with hx' | hx'
    · simpa [he x, he' x, norm_smul, hx'] using h x hx hx'
    apply le_max_of_le_left
    rw [h0, norm_fact_mul] at hl
    have h1 := norm_diff_zero hq hj x
    have h2 : q 0 = q x - (q x - q 0) := by simp
    rw [h2] at hl
    trop [hl, h1, hx']
  obtain ⟨c, hc, ht⟩ := Avoid.tweak hq hv hj hvj ha
  refine ⟨c, hc, fun x hx hx' => ?_⟩
  rw [he, he', mul_smul_comm, ← smul_add, norm_smul, norm_pow, hx', one_pow, one_mul]
  exact ht x hx

/-! ## Assemble the profile -/

private theorem vanish_of_target {d : 𝓒} {f : 𝓡 → 𝓡}
    (hf : Small f 1) (hn : 0 < n)
    (hj : ∀ i : Fin (n + 1), J i f = TargetResponse n d i) :
    Vanish n (fun x => 1 + densityResponse f x) ∧
      dn n (fun x => 1 + densityResponse f x) 0 = (n.factorial : 𝓒) * d := by
  have h := target_jetNorm hf hn hj
  exact ⟨⟨(RegularOn.const _).add (regular_densityResponse hf.rtest),
    fun x => ((JetBound.const _).add (hf.jetNorm_densityResponse x)).mono (by simp),
    fun k hk => (h _ hk.le).trans (ite_eq_right hk.ne)⟩, (h _ le_rfl).trans (ite_eq_left rfl)⟩

public theorem _root_.OAI.Analysis.AsymptoticField.CauchyTransform.PrescribedResponse.divide
    {d : 𝓒} {F : (Fin (n + 1) → 𝓒) → 𝓡 → 𝓡}
    (hf : PrescribedResponse F d) (hn : 0 < n) (hd : ‖d‖ = 1) :
    ∃ q, Regular q ∧ (∀ x, JetBound (cap 1) q x 1) ∧
      (∀ x, 1 + densityResponse (F (TargetResponse n d)) x = x ^ n • q x) ∧ q 0 = d := by
  have h := TargetResponse_le n hd
  obtain ⟨hv, ht⟩ := vanish_of_target (hf.small h) hn (hf.response h)
  obtain ⟨_, hq, hj, he, h0⟩ := hv.divide
  exact ⟨_, hq, hj, he,
    mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) (h0.symm.trans ht)⟩

private theorem first_fit {d : 𝓒} (hd : ‖d‖ = 1)
    {f : 𝓡 → 𝓡} (hf : Start f) {δ : 𝓡} (hδ : PosU δ) :
    ∃ g, Quiet g δ ∧ ∀ i : Fin (n + 1), J i (f + g) = TargetResponse n d i := by
  obtain ⟨p, hp, he⟩ := fit n hδ
  let P (i : Fin (n + 1)) := TargetResponse n d i - J i f
  have h0 : P 0 = 0 := by
    change -1 - densityResponse f 0 = 0
    rw [hf.zero, sub_self]
  have hl : ‖P‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun i => ?_)
    have hi := (norm_le_pi_norm _ i).trans (TargetResponse_le n hd)
    unfold P
    trop [hi, hf.toSmall.norm_J i]
  have hq := hp.quiet hl h0
  refine ⟨_, hq, fun i => ?_⟩
  rw [hf.toSmall.J_add hq.toSmall, he _ hl]
  exact add_sub_cancel _ _

/-- Fit arbitrary bounded jets of the Cauchy response, with isolation
estimates at a distinguished prescription. -/
public theorem exists_pinned (hn : 0 < n) {d : 𝓒} (hd : ‖d‖ = 1) :
    ∃ F : (Fin (n + 1) → 𝓒) → _, PrescribedResponse F d := by
  obtain ⟨f, hf⟩ := start
  obtain ⟨ε, he, _, hs⟩ := hf.stable
  -- Choose a direction to preserve the prescribed jet while varying the
  -- higher-order Taylor remainder.
  obtain ⟨p, hp⟩ := probe (n + 1) he.half .one
  have ha := hp.adjust cabs_one.le
  have hav : Vanish (n + 1) (densityResponse (p 1)) :=
    ⟨regular_densityResponse ha.change_.toSmall.rtest,
      ha.change_.toSmall.jetNorm_densityResponse, fun _ hk => ha.below hk⟩
  have hl : ‖dn (n + 1) (densityResponse (p 1)) 0‖ =
    1 := by rw [show dn _ _ _ = 1 from ha.at_probe, norm_one]
  obtain ⟨δ, hδ, hactive⟩ := hav.active hl
  -- Make a first correction confined even in its response to the
  -- region where the direction is effective.
  obtain ⟨g, hg, hj⟩ := first_fit (n := n) hd hf (he.half.min hδ)
  have hfg := hf.toSmall.add hg.toSmall
  obtain ⟨hv, hvl⟩ := vanish_of_target hfg hn hj
  have hdir : Vanish n (densityResponse (p 1)) :=
    ⟨hav.reg, hav.jetNorm, fun _ hk => hav.zero _ (by omega)⟩
  have hr (x : 𝓡) (_ : |x| ≤ 1) (hx : ‖x‖ = 1) :
      1 ≤ max ‖1 + densityResponse (f + g) x‖ ‖densityResponse (p 1) x‖ := by
    rcases le_or_gt |x| δ with h | h
    · exact le_max_of_le_right (hactive _ h hx)
    rw [densityResponse_add hf.toSmall.rtest hg.toSmall.rtest, Pi.add_apply,
      hg.densityResponse_outside ((min_le_right _ _).trans_lt h), add_zero]
    exact le_max_of_le_left (hf.off hx.ge)
  -- Resolve any remaining collisions by transversality.
  obtain ⟨c, hc, ht⟩ := tweak_at hv hdir (by rw [hvl, norm_fact_mul, hd]) hr
  have hpc := (hp.adjust hc).quiet (by omega)
  have hlocal (x : 𝓡) (hx : |x| ≤ 1) (hx' : ‖x‖ = 1) :
      1 ≤ ‖1 + densityResponse (f + (g + p c)) x‖ := by
    rw [← add_assoc, densityResponse_add hfg.rtest hpc.toSmall.rtest,
      Pi.add_apply, hp.linear, ← add_assoc]
    exact ht x hx hx'
  obtain ⟨hvalid, hbounds⟩ := hs _ ((hg.mono (min_le_left _ _)).add hpc) hlocal
  refine pin hvalid hbounds (fun i => ?_)
  rw [← add_assoc, hfg.J_add hpc.toSmall, hj, (hp.adjust hc).below i.isLt, add_zero]

end

end CauchyTransform.DensityInterpolation

end

end OAI.Analysis.AsymptoticField
