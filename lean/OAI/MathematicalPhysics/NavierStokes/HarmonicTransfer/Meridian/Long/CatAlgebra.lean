module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Long.Pillow
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Plane
public import OAI.Analysis.AsymptoticField.StandardScale.ArchBase
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Long.Lattice
import OAI.Analysis.AsymptoticField.ISum
import OAI.Analysis.AsymptoticField.StandardScale.Elem

/-!
# Cat algebra

The two eigen-coordinates on the auxiliary torus's cover. Core lemmas
`uv_split`, `u_cat`, `v_cat`. Identification with matrix C: `cat_one`.
One-parameter group at logarithmic times. No transfer of a matrix-power
definition needed: we can verify lattice properties by stepping in
hyperinteger time (see `cat_center`).
-/

open OAI.Analysis.AsymptoticField.StandardScale
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public section

namespace HarmonicTransfer.Meridian.Long

open Analysis.AsymptoticField
open scoped FastCol

section
variable [Scale] (x y : Plane) (a b : 𝓡) {s t : 𝓡}

lemma tilt_eq : tilt ^ 2 + 10 * tilt = 1 := by
  unfold tilt
  linear_combination sq_csqrt (a := 26) (by norm_num)

lemma tilt_pos : 0 < tilt := by
  rw [tilt, sub_pos]
  exact lt_of_not_ge (by rw [csqrt_le_left (by norm_num)]; norm_num)

lemma base_lb : 101 < base := lt_add_of_pos_right _ (mul_pos (by norm_num) tilt_pos)

lemma base_ub : base < 102 := by
  have : tilt ^ 2 > 0 := pow_pos tilt_pos _
  unfold base
  linarith [tilt_eq]

lemma base_pos : 0 < base := LT.lt.trans (by norm_num) base_lb

lemma base_inv : base⁻¹ = 1 - 10 * tilt := by
  rw [inv_eq_one_div, div_eq_iff base_pos.ne']
  unfold base
  linear_combination 100 * tilt_eq

@[simp] lemma rsq_eu : rsq eu = 1 := by
  have h : 0 < 1 + tilt ^ 2 := by positivity
  rw [eu, rsq_smul, inv_pow, sq_csqrt h.le, rsq, one_pow, inv_mul_cancel₀ h.ne']

@[simp] lemma rad_eu : rad eu = 1 := by simp [rad]

@[simp] lemma rsq_ev : rsq ev = 1 := by simp [ev]

@[simp] lemma rad_ev : rad ev = 1 := by simp [rad]

@[simp] lemma wedge_eu_ev : wedge eu ev = 1 := by simp [ev, wedge_perp]

lemma u_eq_dot : u x = dot eu x := rfl

lemma v_eq_dot : v x = dot ev x := rfl

lemma v_eq_wedge : v x = wedge eu x := by
  rw [v_eq_dot, ev, dot_comm, dot_perp, wedge_comm, neg_neg]

@[simp] lemma u_eu : u eu = 1 := by simp [u_eq_dot]

@[simp] lemma v_ev : v ev = 1 := by simp [v_eq_dot]

@[simp] lemma u_ev : u ev = 0 := by simp [u_eq_dot, ev, dot_perp]

@[simp] lemma v_eu : v eu = 0 := by simp [v_eq_wedge]

lemma uv_split : u x • eu + v x • ev = x := by
  rw [u_eq_dot, v_eq_wedge, ev, dot_wedge_split, rsq_eu, one_smul]

lemma uv_ext {x y : Plane} (hu : u x = u y) (hv : v x = v y) : x = y := by
  rw [← uv_split x, hu, hv, uv_split]

lemma uv_sq : u x ^ 2 + v x ^ 2 = rsq x := by
  rw [u_eq_dot, v_eq_wedge, dot_wedge_sq, rsq_eu, one_mul]

lemma abs_u : |u x| ≤ rad x := by simpa [u_eq_dot] using abs_dot_le eu x

lemma abs_v : |v x| ≤ rad x := by simpa [v_eq_dot] using abs_dot_le ev x

lemma wedge_uv : wedge x y = u x * v y - v x * u y := by
  conv_lhs => rw [← uv_split x, ← uv_split y]
  simp [wedge_comm ev eu]
  ring

lemma stretch_apply :
    stretch a b x = (a * u x) • eu + (b * v x) • ev := by
  simp [stretch, smul_smul]

@[simp] lemma u_stretch : u (stretch a b x) = a * u x := by simp [stretch_apply]

@[simp] lemma v_stretch : v (stretch a b x) = b * v x := by simp [stretch_apply]

@[simp] lemma u_cat (t) : u (cat t x) = advance t * u x := by simp [cat]

@[simp] lemma v_cat (t) : v (cat t x) = (advance t)⁻¹ * v x := by simp [cat]

private lemma coords (a b : 𝓡) :
    u (a, b) = (csqrt (1 + tilt ^ 2))⁻¹ * (a + tilt * b) ∧
    v (a, b) = (csqrt (1 + tilt ^ 2))⁻¹ * (b - tilt * a) := by
  rw [u_eq_dot, v_eq_wedge, eu]
  rw [dot_smul_left, wedge_smul_left]
  simp [dot, wedge]

@[simp] lemma advance_zero : advance 0 = 1 := by simp [advance]

@[simp] lemma advance_one : advance 1 = base := by
  rw [advance, mul_one, cexp_clog base_pos]

lemma cat_one :
    cat 1 x = (101 * x.1 + 10 * x.2, 10 * x.1 + x.2) := by
  rcases x with ⟨x, y⟩
  apply uv_ext
  · rw [u_cat, advance_one, base, (coords ..).1, (coords ..).1]
    dsimp
    linear_combination (csqrt (1 + tilt ^ 2))⁻¹ * y * 10 * tilt_eq
  · rw [v_cat, advance_one, base_inv, (coords ..).2, (coords ..).2]
    dsimp
    linear_combination (csqrt (1 + tilt ^ 2))⁻¹ * x * 10 * tilt_eq

lemma log_base_lb : 1 / 2 ≤ clog base := by
  have hb : base⁻¹ ≤ 1 / 2 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (le_trans (by norm_num) base_lb.le)
  have := clog_le_sub_one_of_pos (inv_pos.mpr base_pos)
  rw [clog_inv] at this
  rw [← neg_le_neg_iff]
  exact this.trans ((sub_le_sub_right hb 1).trans (by norm_num))

lemma log_base_pos : 0 < clog base := lt_of_lt_of_le (by norm_num) log_base_lb

lemma log_base_lim : clog base ≼ₐ 1 := by
  have h : clog base < 102 := ((clog_le_sub_one_of_pos base_pos).trans <|
    sub_le_self _ zero_le_one).trans_lt base_ub
  ctrop [log_base_pos, h]

lemma advance_ok (ht : t ≼ₐ clogN) : ExpOK (clog base * t) :=
  exp_ok_of_arch (by ctrop [ht, log_base_lim])

private lemma neg_ok (ht : t ≼ₐ clogN) : ExpOK (-(clog base * t)) :=
  exp_ok_of_arch (by ctrop [ht, log_base_lim])

lemma advance_pos (ht : t ≼ₐ clogN) : 0 < advance t :=
  cexp_pos (advance_ok ht) (neg_ok ht)

lemma clog_advance (ht : t ≼ₐ clogN) : clog (advance t) = clog base * t :=
  clog_cexp (advance_ok ht) (neg_ok ht)

lemma advance_add (hs : s ≼ₐ clogN) (ht : t ≼ₐ clogN) :
    advance (s + t) = advance s * advance t := by
  rw [advance, mul_add]
  exact cexp_add (advance_ok hs) (advance_ok ht)

lemma advance_neg (ht : t ≼ₐ clogN) : advance (-t) = (advance t)⁻¹ := by
  rw [advance, mul_neg]
  exact cexp_neg (advance_ok ht) (neg_ok ht)

lemma advance_sub (hs : s ≼ₐ clogN) (ht : t ≼ₐ clogN) :
    advance (s - t) = advance s / advance t := by
  rw [sub_eq_add_neg, advance_add hs (by ctrop [ht]), advance_neg ht, div_eq_mul_inv]

lemma advance_mono (ht : t ≼ₐ clogN) (hst : s ≤ t) : advance s ≤ advance t :=
  cexp_le_cexp (advance_ok ht) (mul_le_mul_of_nonneg_left hst log_base_pos.le)

@[simp] lemma cat_zero : cat 0 x = x := by apply uv_ext <;> simp

lemma cat_add (hs : s ≼ₐ clogN) (ht : t ≼ₐ clogN) :
    cat (s + t) x = cat s (cat t x) := by
  apply uv_ext
  · simp [advance_add hs ht, mul_assoc]
  · simp only [v_cat, advance_add hs ht, mul_inv, mul_assoc]

lemma cat_neg_cat (ht : t ≼ₐ clogN) : cat (-t) (cat t x) = x := by
  rw [← cat_add _ (by ctrop [ht]) ht, neg_add_cancel, cat_zero]

lemma cat_cat_neg (ht : t ≼ₐ clogN) : cat t (cat (-t) x) = x := by
  rw [← cat_add _ ht (by ctrop [ht]), add_neg_cancel, cat_zero]

lemma cat_bij (ht : t ≼ₐ clogN) : Function.Bijective (cat t) :=
  ⟨Function.LeftInverse.injective (fun x => cat_neg_cat x ht),
    fun x => ⟨_, cat_cat_neg x ht⟩⟩

lemma jac_stretch : jac (stretch a b) x = a * b := by
  simpa [stretch_apply, mul_comm] using (wedge_fderiv (stretch a b) x eu ev).symm

lemma jac_cat (ht : t ≼ₐ clogN) : jac (cat t) x = 1 := by
  rw [cat, jac_stretch, mul_inv_cancel₀ (advance_pos ht).ne']

lemma cat_neg_one :
    cat (-1) x = (x.1 - 10 * x.2, 101 * x.2 - 10 * x.1) := by
  have h : 1 ≼ₐ clogN := by ctrop
  apply (cat_bij h).1
  rw [cat_cat_neg _ h, cat_one]
  ext <;> dsimp <;> ring

lemma rad_stretch {a b m : 𝓡} (ha : |a| ≤ m) (hb : |b| ≤ m) :
    rad (stretch a b x) ≤ m * rad x := by
  refine le_of_sq_le_sq ?_ (mul_nonneg ((abs_nonneg _).trans ha) (rad_nonneg _))
  rw [mul_pow, sq_rad, sq_rad, ← uv_sq, ← uv_sq, mul_add,
    u_stretch, v_stretch, mul_pow, mul_pow]
  have mono {t} (h : |t| ≤ m) (s) : t ^ 2 * s ^ 2 ≤ m ^ 2 * s ^ 2 :=
    mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2) (sq_nonneg _)
  exact add_le_add (mono ha _) (mono hb _)

lemma rad_cat (ht : t ≼ₐ clogN) :
    rad (cat t x) ≤ advance |t| * rad x := by
  refine rad_stretch _ ?_ ?_
  · rw [abs_of_pos (advance_pos ht)]
    exact advance_mono (by ctrop [ht]) (le_abs_self _)
  · rw [abs_of_pos (inv_pos.mpr (advance_pos ht)), ← advance_neg ht]
    exact advance_mono (by ctrop [ht]) (neg_le_abs _)

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  {S : Set X} {f : X → Plane} {g : X → 𝓡}

lemma ni_advance (hg : NearlyInternalOn g S) (hb : ∀ x ∈ S, g x ≼ₐ clogN) :
    NearlyInternalOn (fun x => advance (g x)) S := by
  unfold advance
  exact NearlyInternalOn.cexp (by fun_prop) (fun x h => advance_ok (hb x h))

lemma ni_cat (hg : NearlyInternalOn g S) (hb : ∀ x ∈ S, g x ≼ₐ clogN) (hf : NearlyInternalOn f S) :
    NearlyInternalOn (fun x => cat (g x) (f x)) S := by
  simp only [cat, stretch_apply]
  have ha := ni_advance hg hb
  exact ((ha.mul (hf.clm _)).smul (by fun_prop)).add
    (((ha.inv (fun x h => (advance_pos (hb x h)).ne')).mul (hf.clm _)).smul (by fun_prop))

end

/-!
## Deck and centers under cat powers

The interpolated cat respects the lattice at all hyperinteger times within
the range of exponential control. Reduce to the explicit 1-step computation
by discounting the defect (distance to a given center modulo lattice)
with exponential weights; see `gap_iter`.
-/

variable [Scale]

private lemma one_step {x} (hx : Center x) (s : 𝓡) (hs : |s| = 1) :
    Deck (cat s x - x) := by
  have m : (5 : 𝓡) ∈ cInt := ofNat_mem cInt _
  have n : (50 : 𝓡) ∈ cInt := ofNat_mem cInt _
  have hx1 : x.1 + x.1 ∈ cInt := hx.1
  have hx2 : x.2 + x.2 ∈ cInt := hx.2
  rcases (abs_eq (by norm_num : (0 : 𝓡) ≤ 1)).mp hs with rfl | rfl
  · rw [cat_one, show _ - x = (50 * (x.1 + x.1) + 5 * (x.2 + x.2), 5 * (x.1 + x.1)) by
      ext <;> dsimp <;> ring]
    exact ⟨cInt.add_mem (cInt.mul_mem n hx1) (cInt.mul_mem m hx2), cInt.mul_mem m hx1⟩
  · rw [cat_neg_one,
      show _ - x = (-(5 * (x.2 + x.2)), 50 * (x.2 + x.2) - 5 * (x.1 + x.1)) by ext <;> dsimp <;> ring]
    exact ⟨cInt.neg_mem (cInt.mul_mem m hx2),
      cInt.sub_mem (cInt.mul_mem n hx2) (cInt.mul_mem m hx1)⟩

private lemma gap_step (s : 𝓡) (hs : |s| = 1) (i : Corner) (z : Plane) :
    gap i (cat s z) ≤ base * gap i z := by
  let c := z - off i z
  have hd : Deck (cat s c - post i) := by
    rw [← sub_add_sub_cancel (cat s c) c]
    exact (one_step (off_site i z).center s hs).add (off_deck i z)
  apply (gap_le hd _).trans
  rw [← map_sub, show z - c = off i z from sub_sub_cancel _ _]
  simpa only [hs, advance_one, gap] using! rad_cat (off i z) (t := s) (by ctrop [hs])

private lemma gap_iter (s : 𝓡) (hs : |s| = 1) {i : Corner} {x : Plane}
    (hx : gap i x = 0) {t : 𝓡} (ht : t ≼ₐ clogN) (ht0 : 0 ≤ t) (htz : t ∈ cInt) :
    gap i (cat (s * t) x) = 0 := by
  have hb j (hj : j ∈ irange 0 t) : j ≼ₐ clogN := by ctrop [ht, hj.2]
  have hs' : s ≼ₐ clogN := by ctrop [hs]
  have hb' j (hj : j ∈ irange 0 t) : s * j ≼ₐ clogN := by ctrop [hs, hb j hj]
  let f j := gap i (cat (s * j) x) / advance j
  have ni : NearlyInternalOn f (irange 0 t) :=
    ((gap_ni i).after (ni_cat (by fun_prop) hb' (by fun_prop))).div
      (ni_advance (by fun_prop) hb) (fun j hj => (advance_pos (hb j hj)).ne')
  have mono : f t ≤ f 0 := by
    refine irange_decrease (zero_mem _) htz ht0 ni fun j hj => ?_
    have h := hb j (irange_here hj)
    unfold f
    rw [mul_add, mul_one, add_comm _ s, cat_add x hs' (hb' _ (irange_here hj)),
      advance_add h (by ctrop), advance_one]
    rw [mul_comm _ base]
    apply le_trans (div_le_div_of_nonneg_right (gap_step s hs i _)
      (mul_pos base_pos (advance_pos h)).le)
    rw [mul_div_mul_left _ _ base_pos.ne']
  apply le_antisymm _ (gap_nonneg ..)
  simpa [f, hx] using (div_le_iff₀ (advance_pos ht)).mp mono

private lemma deck_of_gap {i : Corner} {x} (hx : gap i x = 0) :
    Deck (x - post i) := by
  simpa only [rad_eq_zero.mp hx, sub_zero] using off_deck i x

variable {t : 𝓡}

/-- Each of the four branch centers is preserved modulo the lattice. -/
lemma cat_center (ht : t ≼ₐ clogN) (htz : t ∈ cInt) {x} (hx : Center x) :
    Deck (cat t x - x) := by
  obtain ⟨i, hi⟩ := gap_center hx
  have hz : gap i (cat t x) = 0 := by
    rcases le_total 0 t with h | h
    · simpa using gap_iter 1 (by simp) hi ht h htz
    · simpa using gap_iter (-1) (by simp) hi (by ctrop [ht])
        (neg_nonneg.mpr h) (cInt.neg_mem htz)
  simpa using (deck_of_gap hz).sub (deck_of_gap hi)

lemma cat_deck (ht : t ≼ₐ clogN) (htz : t ∈ cInt) {x} (hx : Deck x) :
    Deck (cat t x) := by
  simpa using (cat_center ht htz hx.center).add hx

lemma cat_deck_iff (ht : t ≼ₐ clogN) (htz : t ∈ cInt) (x) :
    Deck (cat t x) ↔ Deck x := by
  refine ⟨fun h => ?_, cat_deck ht htz⟩
  simpa [cat_neg_cat _ ht] using cat_deck (by ctrop [ht]) (cInt.neg_mem htz) h

lemma cat_center_iff (ht : t ≼ₐ clogN) (htz : t ∈ cInt) (x) :
    Center (cat t x) ↔ Center x := by
  rw [Center, ← map_add, cat_deck_iff ht htz, Center]

lemma exists_advance {x : 𝓡} (hx : 0 < x) :
    ∃ t, t ≼ₐ clogN ∧ t ∈ cInt ∧ advance t ≤ x ∧ x ≤ advance t * base := by
  let r := clog x / clog base
  let t := cfloor r
  have hr : r ≼ₐ clogN := by ctrop [av_clog_arch x, log_base_lb]
  have ht : t ≼ₐ clogN := by
    have hlo : 0 ≤ r - t := sub_nonneg.mpr (cfloor_le _)
    have hup : r - t < 1 := by unfold t; linarith only [lt_cfloor_add_one r]
    ctrop [hlo, hup, hr]
  have e : advance r = x := by
    rw [advance, show clog base * r = clog x from
      mul_div_cancel₀ _ log_base_pos.ne', cexp_clog hx]
  refine ⟨t, ht, cfloor_mem _, (advance_mono hr (cfloor_le _)).trans_eq e, ?_⟩
  have h := advance_mono (t := t + 1) (by ctrop [ht]) (lt_cfloor_add_one r).le
  rwa [e, advance_add ht (by ctrop), advance_one] at h

lemma exists_norm_advance {H : ℝ} (hH : 0 < H) :
    ∃ t, t ≼ₐ clogN ∧ t ∈ cInt ∧ ‖advance t‖ = H := by
  obtain ⟨t, ht, hi, h, h'⟩ := exists_advance (cpowN_pos (Real.log H))
  have hlo := norm_mono (advance_pos ht).le h
  have hup := norm_mono (cpowN_pos _).le h'
  have hb : ‖base‖ ≤ 1 := by ctrop (mode := fine) [base_pos, base_ub]
  rw [norm_cpowN, Real.exp_log hH] at hlo hup
  rw [norm_mul] at hup
  exact ⟨t, ht, hi, le_antisymm hlo (hup.trans (mul_le_of_le_one_right (norm_nonneg _) hb))⟩

/-- Elongated boxes (stable/unstable axes, reciprocal width budgets) cover
the torus, with constant-factor losses invisible at the level of norms. -/
lemma cat_approx {H : ℝ} (hH : 0 < H) (x : Plane) :
    ∃ a b : 𝓡, ‖a‖ ≤ H⁻¹ ∧ ‖b‖ ≤ H ∧ Deck (x - a • eu - b • ev) := by
  obtain ⟨t, ht, hi, e⟩ := exists_norm_advance hH
  obtain ⟨k, hk, hz⟩ := deck_reduce (cat t x)
  let z := cat t x - k
  let d := cat (-t) z
  have hz : rad z ≤ 1 := (rad_le_cmag z).trans (by
    calc 2 * cmag z ≤ 2 * (1 / 2) := mul_le_mul_of_nonneg_left hz zero_le_two
         _ = _ := by norm_num)
  have hu : ‖u z‖ ≤ 1 := by ctrop (mode := fine) [abs_u z, hz]
  have hv : ‖v z‖ ≤ 1 := by ctrop (mode := fine) [abs_v z, hz]
  refine ⟨u d, v d, ?_, ?_, ?_⟩
  · unfold d
    rw [u_cat, norm_mul, advance_neg ht, norm_inv, e]
    exact mul_le_of_le_one_right (by positivity) hu
  · unfold d
    rw [v_cat, norm_mul, advance_neg ht, inv_inv, e]
    exact mul_le_of_le_one_right hH.le hv
  · rw [sub_sub, uv_split, ← cat_deck_iff ht hi, map_sub]
    unfold d
    rwa [cat_cat_neg _ ht, show cat t x - z = k from sub_sub_cancel _ _]

end HarmonicTransfer.Meridian.Long

end

end OAI.MathematicalPhysics.NavierStokes
