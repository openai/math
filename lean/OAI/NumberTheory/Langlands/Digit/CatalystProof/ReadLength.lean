module

public import OAI.NumberTheory.Langlands.Converter
import OAI.ArithmeticGeometry.Langlands.RectangleRegularity
import OAI.NumberTheory.Langlands.ValuationFraction

/-!
# Rank bound for readings

Use the layer filtration inside a single DepthRing, and bound the gap
locally over a depth interval of width less than log p. Indeed start at r
and end at s; the layer at r lies in the image of A via multiplication by
a bracket of rational depth a bit below r (or depth zero). Modulo the layer
at s, this map kills the rectangle for p and a rational depth slightly
larger than s-r. Letting it approach s-r gives the local upper bound.
Add up the estimates, then pull back along the reading.

For a reading hitting a unit, we also get the lower estimate. Consider
the gap of the r-shift of the standard lattice modulo the reading lattice
at depth s ≥ r ≥ 0. If smaller than s-r, the short-gap inclusion puts a
shift at some rational depth less than s into the reading lattice.
Impossible, testing the element mapping to a unit.

This proves the length identities we need even at arbitrary real depths
and without needing an explicit identification of the quotient module.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Digit.CatalystProof

open ArithmeticGeometry.Langlands

open Real Set Function

variable (p : ℕ) [Fact p.Prime]

open scoped ENNReal

variable (t : ℝ)

def layer (s : ℝ) : Submodule (AinfC p) (DepthRing p t) :=
  LinearMap.ker
    ({ toFun := depthMap p (min_le_right s t)
       map_add' := map_add _
       map_smul' := depthMap_smul _ _ } : DepthRing p t →ₗ[AinfC p] DepthRing p (min s t))

variable {p} {r s : ℝ}

lemma mk_mem (x : unitBall (Cp p)) :
    depthMk p t x ∈ layer p t s ↔ ‖x‖ ≤ exp (-min s t) := depthMk_eq_zero p (t := min s t) (x := x)

lemma layer_cover (p : ℕ) [Fact p.Prime] (q : ℚ) (hq : 0 ≤ q) (hr : q * logP p ≤ r ∨ q = 0) :
    ∀ y ∈ layer p t r, ∃ b : AinfC p,
      algebraMap (AinfC p) (DepthRing p t) (boxBracket p q * b) = y := by
  intro y hy
  rcases hr with hr|rfl
  swap
  · simp_rw [boxBracket_zero, one_mul]
    exact alg_surj p t y
  obtain ⟨x, rfl⟩ := depthMk_surjective p t y
  rw [mk_mem] at hy
  rcases le_total t r with h|h
  · exact ⟨0, by rw [mul_zero, map_zero]; exact ((depthMk_eq_zero p).mpr
      (by rwa [min_eq_right h] at hy)).symm⟩
  rw [min_eq_left h] at hy
  have hd : Ainf.theta p (Cp p) (boxBracket p q) ∣ x := by
    rw [unitBall.dvd_iff_norm_le, theta_norm p hq]
    exact hy.trans (exp_le_exp.mpr (neg_le_neg hr))
  obtain ⟨b, rfl⟩ := hd
  obtain ⟨b', hb⟩ := alg_surj p t (depthMk p t b)
  exact ⟨b', by rw [map_mul, hb, depthRing_algebraMap, map_mul]⟩

lemma norm_p (p : ℕ) [Fact p.Prime] :
    ‖(p : unitBall (Cp p))‖ = exp (-logP p) := by
  change ‖(unitBall (Cp p)).subtype _‖ = _
  rw [map_natCast, ← map_natCast (algebraMap ℚ_[p] (Cp p)), norm_algebraMap,
    norm_one, mul_one, Padic.norm_p, exp_neg, exp_logP]

lemma local_bound (p : ℕ) [Fact p.Prime]
    (q b : ℚ) (hq : 0 ≤ q) (hr : q * logP p ≤ r ∨ q = 0)
    (hb : 0 ≤ b) (hb' : b * logP p ≤ logP p)
    (hs : s ≤ q * logP p + b * logP p) :
    boxOut p (layer p t r) (layer p t s) ≤ ENNReal.ofReal (b * logP p) := by
  let f := Algebra.linearMap (AinfC p) (DepthRing p t) ∘ₗ
    LinearMap.mulLeft _ (boxBracket p q)
  have hit : layer p t r ≤ (⊤ : Submodule _ _).map f := by
    intro y hy
    obtain ⟨x, rfl⟩ := layer_cover t p q hq hr y hy
    exact ⟨x, trivial, rfl⟩
  have mem (x : AinfC p) (hx : ‖Ainf.theta p (Cp p) x‖ ≤ exp (-(b * logP p))) :
      x ∈ (layer p t s).comap f := by
    change depthMk p t (Ainf.theta p (Cp p) (_ * x)) ∈ layer p t s
    rw [mk_mem, map_mul]
    refine (norm_mul_le ..).trans ((mul_le_mul_of_nonneg_left hx (norm_nonneg _)).trans ?_)
    rw [theta_norm p hq, ← exp_add, ← neg_add, exp_le_exp, neg_le_neg_iff]
    exact (min_le_left ..).trans hs
  have kernel : boxRect p 1 b ≤ (layer p t s).comap f := by
    rw [boxRect, pow_one, boxPair_le]
    exact ⟨mem _ (by rw [map_natCast, norm_p]; exact exp_le_exp.mpr (neg_le_neg hb')),
      mem _ (theta_norm p hb).le⟩
  calc
    _ ≤ boxOut p (Submodule.map f ⊤) (layer p t s) := boxOut_mono hit le_rfl
    _ = _ := boxOut_map ..
    _ ≤ boxOut p ⊤ (boxRect p 1 b) := boxOut_mono le_rfl kernel
    _ = _ := by rw [boxOut_rect, Nat.cast_one, one_mul]

lemma short_bound (p : ℕ) [Fact p.Prime]
    (hrs : r ≤ s) (hs : s-r < logP p) :
    boxOut p (layer p t r) (layer p t s) ≤ ENNReal.ofReal (s-r) := by
  -- Approach the interval from outside by rational depths.
  have any (c : ℝ) (hc : s-r < c) :
      boxOut p (layer p t r) (layer p t s) ≤ ENNReal.ofReal c := by
    obtain ⟨b, hb, hb'⟩ := exists_depth_between p (lt_min hc hs)
    obtain ⟨q, hq, hq'⟩ := exists_depth_between p (sub_lt_comm.mp hb)
    have hb₀ := Rat.cast_nonneg.mp (nonneg_of_mul_nonneg_left
      ((sub_nonneg.mpr hrs).trans hb.le) (logP_pos p))
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal (hb'.le.trans (min_le_left ..)))
    refine local_bound t p (max q 0) b (le_max_right ..) ?_ hb₀
      (hb'.le.trans (min_le_right ..)) ?_
    · rcases le_total q 0 with h|h
      · exact Or.inr (max_eq_right h)
      · rw [max_eq_left h]; exact Or.inl hq'.le
    · exact sub_le_iff_le_add.mp (hq.le.trans (mul_le_mul_of_nonneg_right
        (Rat.cast_le.mpr (le_max_left ..)) (logP_pos p).le))
  have fin := (any _ hs).trans_lt ENNReal.ofReal_lt_top
  rw [← ENNReal.ofReal_toReal fin.ne]
  apply ENNReal.ofReal_le_ofReal
  refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
  simpa only [ENNReal.toReal_ofReal ((sub_nonneg.mpr hrs).trans hc.le)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top (any c hc)

lemma layer_bound (p : ℕ) [Fact p.Prime] (hrs : r ≤ s) :
    boxOut p (layer p t r) (layer p t s) ≤ ENNReal.ofReal (s-r) := by
  have hp := logP_pos p
  let h := logP p / 2
  have h₀ : 0 < h := half_pos hp
  have h₁ : h < logP p := half_lt_self hp
  obtain ⟨n, hn⟩ : ∃ n : ℕ, s-r < n * h :=
    ⟨_, (div_lt_iff₀ h₀).mp (exists_nat_gt ((s-r)/h)).choose_spec⟩
  induction n generalizing r with
  | zero => rw [Nat.cast_zero, zero_mul] at hn; exact False.elim ((sub_nonneg.mpr hrs).not_gt hn)
  | succ n ih =>
    rcases le_or_gt (s-r) h with hsr|hsr
    · exact short_bound t p hrs (hsr.trans_lt h₁)
    have a : r ≤ r+h := le_add_of_nonneg_right h₀.le
    have b : r+h ≤ s := by linarith only [hsr]
    rw [Nat.cast_succ, add_mul, one_mul] at hn
    calc
      _ ≤ _ := boxOut_triangle _ (layer p t (r+h)) _
      _ ≤ ENNReal.ofReal (r+h-r) + ENNReal.ofReal (s-(r+h)) :=
        add_le_add (short_bound t p a (by rw [add_sub_cancel_left]; exact h₁))
          (ih b (by linarith only [hn]))
      _ = _ := by rw [← ENNReal.ofReal_add (sub_nonneg.mpr a) (sub_nonneg.mpr b),
        add_comm, sub_add_sub_cancel]

variable {D : Type} [AddCommGroup D] [Finite D] [PPower p D] {t}

lemma read_eq (d : D →+ DepthRing p t) (r : ℝ) :
    readLat d r = ((layer p t r).comap (DA.extend p d)).map (inc p _) := by
  apply le_antisymm
  · intro y hy
    obtain ⟨x, rfl⟩ := readLat_le_std d r hy
    exact ⟨x, (inc_mem_readLat ..).mp hy, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (inc_mem_readLat ..).mpr hx

lemma read_gap_bound (d : D →+ DepthRing p t) (hrs : r ≤ s) :
    boxGap p (readLat d r) (readLat d s) ≤ s-r := by
  rw [boxGap, read_eq d r, read_eq d s]
  have h := (boxOut_map_le (inc p _) _ _).trans
    ((boxOut_comap_le (DA.extend p d) _ _).trans (layer_bound t p hrs))
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
    (ENNReal.toReal_ofReal (sub_nonneg.mpr hrs))

lemma read_rank (d : D →+ DepthRing p t) (r s : ℝ) :
    (fiber p _).rank (readLat d r) (readLat d s) ≤ |r-s| := by
  have z (r s : ℝ) (h : r ≤ s) : boxGap p (readLat d s) (readLat d r) = 0 := by
    rw [boxGap, boxOut_zero (readLat_anti d h), ENNReal.toReal_zero]
  change boxGap p _ _ + boxGap p _ _ ≤ _
  rcases le_total r s with h|h
  · rw [z _ _ h, add_zero, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    exact read_gap_bound d h
  · rw [z _ _ h, zero_add, abs_of_nonneg (sub_nonneg.mpr h)]
    exact read_gap_bound d h

variable {d : D →+ DepthRing p t}

lemma saturated (hd : ∃ x, IsUnit (d x)) (hst : s ≤ t) (q : ℚ) (hq : 0 ≤ q)
    (h : qshift q (std p _) ≤ readLat d s) : s ≤ q * logP p := by
  obtain ⟨x, hx⟩ := hd
  have hy := h ((DA.inc_mem_qshift p hq _).mpr ⟨DA.ι p x, rfl⟩)
  rw [inc_mem_readLat, map_smul, DA.extend_ι, depthMap_smul, Algebra.smul_def] at hy
  have hz : algebraMap (AinfC p) (DepthRing p (min s t)) (boxBracket p q) = 0 :=
    (hx.map (depthMap p (min_le_right s t))).mul_right_cancel
      (hy.trans (zero_mul _).symm)
  rwa [depthRing_algebraMap, depthMk_eq_zero, min_eq_left hst, theta_norm p hq,
    exp_le_exp, neg_le_neg_iff] at hz

variable [API]

lemma read_gap (hd : ∃ x, IsUnit (d x)) (hs : 0 ≤ s) (hst : s ≤ t) (hr : 0 ≤ r) :
    boxGap p (shift r (std p _)) (readLat d s) = max (s-r) 0 := by
  rcases le_total s r with h|h
  · rw [max_eq_right (sub_nonpos.mpr h), boxGap,
      boxOut_zero ((shift_anti h).trans (between d hs).1), ENNReal.toReal_zero]
  rw [max_eq_left (sub_nonneg.mpr h)]
  have u := (isLat_std p (DA p D)).shift r
  have v := isLat d s
  refine le_antisymm (le_trans ((fiber p _).gap_le_left
    u (isLat d r) v ((fiber p _).gap_of_le u (isLat d r) (between d hr).1))
    (read_gap_bound d h)) ?_
  by_contra! bad
  obtain ⟨z, hz, hz'⟩ := exists_between bad
  have small := FiberFacts.shift_le_of_gap_lt u v hz
  obtain ⟨q, hq, hq'⟩ := exists_depth_between p (lt_sub_iff_add_lt.mp hz')
  have hz₀ : 0 ≤ z := le_trans ENNReal.toReal_nonneg hz.le
  have hq₀ := Rat.cast_nonneg.mp (nonneg_of_mul_nonneg_left
    ((add_nonneg hz₀ hr).trans hq.le) (logP_pos p))
  exact hq'.not_ge (saturated hd hst q hq₀ (by
    rw [← shift_q]
    exact (le_shift_shift hq).trans small))

theorem readFacts : ReadFacts p D where
  conversion := conversion
  between_readLat d h := between d h
  fg_readLat := fg
  shell_readLat := read_shell
  rank_readLat := read_rank
  gap_readLat hd hs hst _ hr := read_gap hd hs hst hr

end OAI.NumberTheory.Langlands.Digit.CatalystProof
