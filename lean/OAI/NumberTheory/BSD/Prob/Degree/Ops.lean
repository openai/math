module

public import OAI.NumberTheory.BSD.Prob.Degree.Law
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Scalar operations on degrees: shifts and dilations
-/

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Degree
open HeckeWeil.AR Set

variable {L : Type*} [RankLat L] (D : Degree L)
  {a b x : L} {c k s : ℝ}

/-! ## Shifts -/

@[simp] lemma shift_zero : D.shift 0 = D :=
  Degree.ext _ _ (fun _ => Iff.rfl) fun _ hx => by rw [D.d_shift hx, zero_mul, add_zero]

lemma shift_shift (s t : ℝ) : (D.shift s).shift t = D.shift (s+t) :=
  Degree.ext _ _ (fun _ => Iff.rfl) fun _ hx => by
    rw [(D.shift s).d_shift hx, D.d_shift hx, D.d_shift hx, add_mul, add_assoc]

@[simp] lemma shift_neg_shift (s : ℝ) : (D.shift s).shift (-s) = D := by simp [shift_shift]

set_option backward.isDefEq.respectTransparency false in
lemma shift_interval [Fact (a ≤ b)] (ha : D.reg a) (hb : D.reg b) (s : ℝ) :
    (D.interval ha hb).shift s = (D.shift s).interval ha hb :=
  Degree.ext _ _ (fun _ => Iff.rfl) fun x hx => by
    rw [(D.interval ha hb).d_shift hx]
    change D.reg x.val at hx
    rw [D.d_interval hx, (D.shift s).d_interval (x := x) hx, D.d_shift hx, D.d_shift ha,
      ShaFiniteness.len_Icc]
    ring

lemma callBetween_shift (ha : D.reg a) (hab : a ≤ b) (c s : ℝ) :
    (D.shift c).callBetween a b s = D.callBetween a b (s-c) := by
  apply le_antisymm
  · refine (D.shift c).callBetween_le ha hab fun y hy hya hyb => ?_
    rw [D.d_shift hy, D.d_shift ha]
    cash only [D.le_callBetween hy hya hyb (s-c)]
  · refine D.callBetween_le ha hab fun y hy hya hyb => ?_
    have h := (D.shift c).le_callBetween hy hya hyb s
    rw [D.d_shift hy, D.d_shift ha] at h
    cash only [h]

lemma putBetween_shift (ha : D.reg a) (hab : a ≤ b) (hb : D.reg b) (c s : ℝ) :
    (D.shift c).putBetween a b s = D.putBetween a b (s-c) := by
  rw [putBetween, putBetween, D.callBetween_shift ha hab, D.d_shift hb, D.d_shift ha]
  ring

lemma optBetween_shift (ha : D.reg a) (hab : a ≤ b) :
    (D.shift c).OptBetween a b s x ↔ D.OptBetween a b (s-c) x := by
  constructor
  · rintro ⟨hx,lo,hi,e⟩
    refine ⟨hx, lo, hi, ?_⟩
    rw [D.d_shift hx, D.d_shift ha, D.callBetween_shift ha hab] at e
    cash only [e]
  · rintro ⟨hx,lo,hi,e⟩
    refine ⟨hx, lo, hi, ?_⟩
    rw [D.d_shift hx, D.d_shift ha, D.callBetween_shift ha hab]
    cash only [e]

lemma RegularUSC.lawBetween_shift {D : Degree L} (h : D.RegularUSC)
    (ha : D.reg a) (hab : a ≤ b) (hb : D.reg b) (c : ℝ) :
    (D.shift c).lawBetween a b = (D.lawBetween a b).shift c :=
  lawBetween_eq_of_call <| funext fun s => by
    rw [Law.call_shift, h.call_lawBetween ha hab hb, D.callBetween_shift ha hab]

lemma strictBetween_shift (ha : D.reg a) (hab : a ≤ b) (c s : ℝ) :
    (D.shift c).strictBetween a b s = D.strictBetween a b (s-c) := by
  simp only [strictBetween, D.optBetween_shift ha hab]

lemma weakBetween_shift (ha : D.reg a) (hab : a ≤ b) (c s : ℝ) :
    (D.shift c).weakBetween a b s = D.weakBetween a b (s-c) := by
  simp only [weakBetween, D.optBetween_shift ha hab]

lemma callOn_shift (b : L) (c s : ℝ) :
    (D.shift c).callOn b s = D.callOn b (s-c) :=
  D.callBetween_shift D.reg_bot bot_le c s

lemma putOn_shift (hb : D.reg b) (c s : ℝ) :
    (D.shift c).putOn b s = D.putOn b (s-c) :=
  D.putBetween_shift D.reg_bot bot_le hb c s

lemma optOn_shift :
    (D.shift c).OptOn b s x ↔ D.OptOn b (s-c) x :=
  D.optBetween_shift D.reg_bot bot_le

lemma strictOn_shift (b : L) (c s : ℝ) :
    (D.shift c).strictOn b s = D.strictOn b (s-c) :=
  D.strictBetween_shift D.reg_bot bot_le c s

lemma weakOn_shift (b : L) (c s : ℝ) :
    (D.shift c).weakOn b s = D.weakOn b (s-c) :=
  D.weakBetween_shift D.reg_bot bot_le c s

lemma call_shift (c s : ℝ) :
    (D.shift c).call s = D.call (s-c) :=
  D.callBetween_shift D.reg_bot bot_le c s

lemma put_shift (c s : ℝ) :
    (D.shift c).put s = D.put (s-c) :=
  D.putBetween_shift D.reg_bot bot_le D.reg_top c s

lemma opt_shift :
    (D.shift c).Opt s x ↔ D.Opt (s-c) x :=
  D.optBetween_shift D.reg_bot bot_le

lemma strict_shift (c s : ℝ) :
    (D.shift c).strict s = D.strict (s-c) :=
  D.strictBetween_shift D.reg_bot bot_le c s

lemma weak_shift (c s : ℝ) :
    (D.shift c).weak s = D.weak (s-c) :=
  D.weakBetween_shift D.reg_bot bot_le c s

namespace RegularUSC
variable {D} (h : D.RegularUSC)
include h

lemma lawOn_shift (hb : D.reg b) (c : ℝ) :
    (D.shift c).lawOn b = (D.lawOn b).shift c :=
  h.lawBetween_shift D.reg_bot bot_le hb c

lemma law_shift (c : ℝ) :
    (D.shift c).law = D.law.shift c :=
  h.lawBetween_shift D.reg_bot bot_le D.reg_top c

end RegularUSC

namespace Closed
variable {D} (h : D.Closed)
include h

lemma lawBetween_shift (ha : D.reg a) (hab : a ≤ b) (hb : D.reg b) (c : ℝ) :
    (D.shift c).lawBetween a b = (D.lawBetween a b).shift c :=
  h.regularUSC.lawBetween_shift ha hab hb c

lemma lawOn_shift (hb : D.reg b) (c : ℝ) :
    (D.shift c).lawOn b = (D.lawOn b).shift c :=
  h.regularUSC.lawBetween_shift D.reg_bot bot_le hb c

lemma law_shift (c : ℝ) :
    (D.shift c).law = D.law.shift c :=
  h.regularUSC.lawBetween_shift D.reg_bot bot_le D.reg_top c

end Closed

/-! ## Dilations -/

@[simp] lemma scale_one : D.scale 1 = D :=
  Degree.ext _ _ (fun _ => Iff.rfl) fun _ _ => by rw [D.d_scale zero_le_one, one_mul]

lemma scale_scale (hk : 0 ≤ k) (c : ℝ) :
    (D.scale c).scale k = D.scale (k*c) :=
  Degree.ext _ _ (fun _ => Iff.rfl) fun _ _ => by
    rw [d_scale _ hk, d_scale_eq, d_scale_eq, ← mul_assoc]
    congr 1
    cash only [hk]

lemma scale_inv_scale (hc : 0 < c) : (D.scale c).scale c⁻¹ = D := by
  rw [scale_scale _ (inv_nonneg.mpr hc.le), inv_mul_cancel₀ hc.ne', scale_one]

lemma scale_shift (s : ℝ) (hc : 0 ≤ c) :
    (D.shift s).scale c = (D.scale c).shift (c*s) :=
  Degree.ext _ _ (fun _ => Iff.rfl) fun _ hx => by
    rw [d_scale _ hc, D.d_shift hx, (D.scale c).d_shift hx, d_scale _ hc, mul_add, mul_assoc]

set_option backward.isDefEq.respectTransparency false in
lemma scale_interval [Fact (a ≤ b)] (ha : D.reg a) (hb : D.reg b) (c : ℝ) :
    (D.interval ha hb).scale c = (D.scale c).interval ha hb :=
  Degree.ext _ _ (fun _ => Iff.rfl) fun x hx => by
    change D.reg x.val at hx
    rw [d_scale_eq, D.d_interval hx, (D.scale c).d_interval (x := x) hx,
      d_scale_eq, d_scale_eq, mul_sub]

lemma callBetween_scale (ha : D.reg a) (hab : a ≤ b) (hc : 0 < c) (s : ℝ) :
    (D.scale c).callBetween a b s = c * D.callBetween a b (s/c) := by
  apply le_antisymm
  · refine (D.scale c).callBetween_le ha hab fun y hy hya hyb => ?_
    rw [D.d_scale hc.le, D.d_scale hc.le]
    cash only [D.le_callBetween hy hya hyb (s/c), hc]
  · rw [← le_div_iff₀' hc]
    refine D.callBetween_le ha hab fun y hy hya hyb => ?_
    have h := (D.scale c).le_callBetween hy hya hyb s
    rw [D.d_scale hc.le, D.d_scale hc.le] at h
    cash only [h, hc]

lemma putBetween_scale (ha : D.reg a) (hab : a ≤ b) (hc : 0 < c) (s : ℝ) :
    (D.scale c).putBetween a b s = c * D.putBetween a b (s/c) := by
  rw [putBetween, putBetween, D.callBetween_scale ha hab hc, D.d_scale hc.le, D.d_scale hc.le]
  cash only [hc]

lemma optBetween_scale (ha : D.reg a) (hab : a ≤ b) (hc : 0 < c) :
    (D.scale c).OptBetween a b s x ↔ D.OptBetween a b (s/c) x := by
  constructor
  · rintro ⟨hx,lo,hi,e⟩
    refine ⟨hx, lo, hi, ?_⟩
    rw [D.d_scale hc.le, D.d_scale hc.le, D.callBetween_scale ha hab hc] at e
    cash only [e, hc]
  · rintro ⟨hx,lo,hi,e⟩
    refine ⟨hx, lo, hi, ?_⟩
    rw [D.d_scale hc.le, D.d_scale hc.le, D.callBetween_scale ha hab hc]
    cash only [e, hc]

/-- If both endpoints optimize, the law is concentrated at that strike.
Doesn't require regular USC. -/
lemma callBetween_of_opts (ht : D.OptBetween a b s b) (hl : D.OptBetween a b s a) (t : ℝ) :
    D.callBetween a b t = (len b - len a) * max (s-t) 0 := by
  rcases le_total s t with h|h
  · rw [hl.callBetween_right_zero h, max_eq_right (sub_nonpos.mpr h), mul_zero]
  · cash only [h, (ht.left_of_le h).eqBetween, hl.eqBetween, ht.eqBetween]

lemma lawBetween_of_opts (ht : D.OptBetween a b s b) (hl : D.OptBetween a b s a) :
    D.lawBetween a b = (Law.dirac s).amp (len b - len a) :=
  lawBetween_eq_of_call <| funext fun t => by
    rw [Law.call_amp _ (sub_nonneg.mpr (len_mono ht.lo)), Law.call_dirac,
      D.callBetween_of_opts ht hl]

lemma callBetween_of_flat (ha : D.reg a) (hab : a ≤ b) (hb : D.reg b)
    (flat : ∀ x, D.d x = 0) (t : ℝ) :
    D.callBetween a b t = (len b - len a) * max (-t) 0 := by
  rw [← zero_sub]
  exact D.callBetween_of_opts (.of_max hb hab le_rfl (by simp [flat]))
    (.of_max ha le_rfl hab (by simp [flat])) t

lemma lawBetween_of_flat (ha : D.reg a) (hab : a ≤ b) (hb : D.reg b)
    (flat : ∀ x, D.d x = 0) :
    D.lawBetween a b = (1 : Law).amp (len b - len a) :=
  lawBetween_eq_of_call <| funext fun t => by
    rw [Law.call_amp _ (sub_nonneg.mpr (len_mono hab)), Law.call_one,
      D.callBetween_of_flat ha hab hb flat]

lemma callBetween_zero (hab : a ≤ b) (t : ℝ) :
    (0 : Degree L).callBetween a b t = (len b - len a) * max (-t) 0 :=
  callBetween_of_flat _ (reg_zero _) hab (reg_zero _) d_zero t

lemma lawBetween_zero (hab : a ≤ b) :
    (0 : Degree L).lawBetween a b = (1 : Law).amp (len b - len a) :=
  lawBetween_of_flat _ (reg_zero _) hab (reg_zero _) d_zero

lemma callOn_zero (b : L) (t : ℝ) : (0 : Degree L).callOn b t = len b * max (-t) 0 := by
  simpa using callBetween_zero (b := b) bot_le t

lemma lawOn_zero (b : L) : (0 : Degree L).lawOn b = (1 : Law).amp (len b) := by
  simpa using lawBetween_zero (b := b) bot_le

lemma call_zero (t : ℝ) : (0 : Degree L).call t = total L * max (-t) 0 :=
  callOn_zero _ t

lemma law_zero : (0 : Degree L).law = (1 : Law).amp (total L) :=
  lawOn_zero _

lemma RegularUSC.lawBetween_scale {D : Degree L} (h : D.RegularUSC)
    (ha : D.reg a) (hab : a ≤ b) (hb : D.reg b) (hc : 0 ≤ c) :
    (D.scale c).lawBetween a b = (D.lawBetween a b).scale c :=
  lawBetween_eq_of_call <| funext fun s => by
    rcases hc.eq_or_lt with he|hc
    · subst c
      rw [callBetween_of_flat (D.scale 0) ha hab hb (by simp [d_scale_eq]),
        ← h.mass_lawBetween ha hab hb, Law.scale, Law.call_of]
      simp [MeasureTheory.integral_const, Law.mass]
    · rw [Law.call_scale _ hc, h.call_lawBetween ha hab hb, D.callBetween_scale ha hab hc]

lemma strictBetween_scale (ha : D.reg a) (hab : a ≤ b) (hc : 0 < c) (s : ℝ) :
    (D.scale c).strictBetween a b s = D.strictBetween a b (s/c) := by
  simp only [strictBetween, D.optBetween_scale ha hab hc]

lemma weakBetween_scale (ha : D.reg a) (hab : a ≤ b) (hc : 0 < c) (s : ℝ) :
    (D.scale c).weakBetween a b s = D.weakBetween a b (s/c) := by
  simp only [weakBetween, D.optBetween_scale ha hab hc]

lemma callOn_scale (b : L) (hc : 0 < c) (s : ℝ) :
    (D.scale c).callOn b s = c * D.callOn b (s/c) :=
  D.callBetween_scale D.reg_bot bot_le hc s

lemma putOn_scale (b : L) (hc : 0 < c) (s : ℝ) :
    (D.scale c).putOn b s = c * D.putOn b (s/c) :=
  D.putBetween_scale D.reg_bot bot_le hc s

lemma optOn_scale (hc : 0 < c) :
    (D.scale c).OptOn b s x ↔ D.OptOn b (s/c) x :=
  D.optBetween_scale D.reg_bot bot_le hc

lemma strictOn_scale (b : L) (hc : 0 < c) (s : ℝ) :
    (D.scale c).strictOn b s = D.strictOn b (s/c) :=
  D.strictBetween_scale D.reg_bot bot_le hc s

lemma weakOn_scale (b : L) (hc : 0 < c) (s : ℝ) :
    (D.scale c).weakOn b s = D.weakOn b (s/c) :=
  D.weakBetween_scale D.reg_bot bot_le hc s

lemma call_scale (hc : 0 < c) (s : ℝ) :
    (D.scale c).call s = c * D.call (s/c) :=
  D.callBetween_scale D.reg_bot bot_le hc s

lemma put_scale (hc : 0 < c) (s : ℝ) :
    (D.scale c).put s = c * D.put (s/c) :=
  D.putBetween_scale D.reg_bot bot_le hc s

lemma opt_scale (hc : 0 < c) :
    (D.scale c).Opt s x ↔ D.Opt (s/c) x :=
  D.optBetween_scale D.reg_bot bot_le hc

lemma strict_scale (hc : 0 < c) (s : ℝ) :
    (D.scale c).strict s = D.strict (s/c) :=
  D.strictBetween_scale D.reg_bot bot_le hc s

lemma weak_scale (hc : 0 < c) (s : ℝ) :
    (D.scale c).weak s = D.weak (s/c) :=
  D.weakBetween_scale D.reg_bot bot_le hc s

namespace RegularUSC
variable {D} (h : D.RegularUSC)
include h

lemma lawOn_scale (hb : D.reg b) (hc : 0 ≤ c) :
    (D.scale c).lawOn b = (D.lawOn b).scale c :=
  h.lawBetween_scale D.reg_bot bot_le hb hc

lemma law_scale (hc : 0 ≤ c) :
    (D.scale c).law = D.law.scale c :=
  h.lawBetween_scale D.reg_bot bot_le D.reg_top hc

end RegularUSC

namespace Closed
variable {D} (h : D.Closed)
include h

lemma lawBetween_scale (ha : D.reg a) (hab : a ≤ b) (hb : D.reg b) (hc : 0 ≤ c) :
    (D.scale c).lawBetween a b = (D.lawBetween a b).scale c :=
  h.regularUSC.lawBetween_scale ha hab hb hc

lemma lawOn_scale (hb : D.reg b) (hc : 0 ≤ c) :
    (D.scale c).lawOn b = (D.lawOn b).scale c :=
  h.regularUSC.lawBetween_scale D.reg_bot bot_le hb hc

lemma law_scale (hc : 0 ≤ c) :
    (D.scale c).law = D.law.scale c :=
  h.regularUSC.lawBetween_scale D.reg_bot bot_le D.reg_top hc

end Closed

end OAI.NumberTheory.BSD.Degree
