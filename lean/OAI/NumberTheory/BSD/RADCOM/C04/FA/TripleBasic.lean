module
public import OAI.NumberTheory.BSD.RADCOM.C04.FA.Context
import OAI.NumberTheory.BSD.RADCOM.HMat.LDLDet
import OAI.NumberTheory.BSD.RADCOM.HMat.SpanBasic
import OAI.NumberTheory.BSD.RADCOM.HMat.SpanRat

/-!
# Residual widths, densities and scalar shifts

Basic computations with `FA.Triple`. Widths are formal even
after the residual mass vanishes. Density includes the tape
normalization; strictly positive residual mass is equivalent
to a live index.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.FA.Triple

variable {E : Curve} (p : Triple) {x y : TI}

@[simp] lemma axes_card : p.axes.card = p.g := Finset.card_range _

lemma axes_nonempty : p.axes.Nonempty :=
  Finset.card_pos.mp (by rw [axes_card]; exact p.gpos)

lemma A_on_of_wi (hx : WI.Legal p.axes x.1) : (p.A x).On p.axes :=
  ((HMat.on_diagId _).smul _).sub hx.wt_on

lemma A_on (hx : p.Index E x) : (p.A x).On p.axes :=
  p.A_on_of_wi hx.wi

lemma A_rat_of_wi (hx : WI.Legal p.axes x.1) : (p.A x).EntriesIn qRat := by
  refine ((HMat.entriesIn_diagId _ _).smul ?_).sub hx.wt_rat
  rw [show (↑(p.R : ℝ) : Quaternion ℝ) = p.R from map_natCast (algebraMap ℝ _) _]
  exact natCast_mem _ _

lemma A_rat (hx : p.Index E x) : (p.A x).EntriesIn qRat :=
  p.A_rat_of_wi hx.wi

@[simp] lemma A_zero : p.A 0 = (p.R : ℝ) • HMat.diagId p.axes := by simp [A]

@[simp] lemma w_zero : p.w 0 = p.W := by simp [w]

lemma A_congr (h : x.1 = y.1) : p.A x = p.A y := by rw [A, h]; rfl

lemma w_congr (h : x.2 = y.2) : p.w x = p.w y := by rw [w, h]; rfl

lemma span_congr (h : x.1 = y.1) : p.span x = p.span y := by
  funext v
  rw [span, p.A_congr h]
  rfl

lemma ρ_congr (h : x.1 = y.1) : p.ρ x = p.ρ y := by rw [ρ, p.A_congr h]; rfl

lemma A_anti : Antitone p.A :=
  fun _ _ h => sub_le_sub_left (WI.wt_mono h.1) _

lemma w_anti : Antitone p.w :=
  fun _ _ h => sub_le_sub_left (DI.wt_strictMono.monotone h.2) _

lemma ρ_anti : Antitone p.ρ :=
  fun _ _ h => mul_le_mul_of_nonneg_left
    (HMat.detP_mono (HMat.restr_mono _ (p.A_anti h))) p.scale_pos.le

lemma ρ_nonneg (x) : 0 ≤ p.ρ x :=
  mul_nonneg p.scale_pos.le (HMat.detP_nonneg _)

lemma ρ_pos_iff : 0 < p.ρ x ↔ (p.A x).PosDefOn p.axes := by
  rw [ρ, mul_pos_iff_of_pos_left p.scale_pos, HMat.detP_pos, HMat.posDef_restr_iff]

lemma ρ_eq_zero_iff : p.ρ x = 0 ↔ ¬ (p.A x).PosDefOn p.axes := by
  rw [← p.ρ_pos_iff, not_lt, le_antisymm_iff, and_iff_left (p.ρ_nonneg x)]

@[simp] lemma ρ_zero : p.ρ 0 = (p.W : ℝ)⁻¹ := by
  have hR : 0 < (p.R : ℝ) := Nat.cast_pos.mpr p.Rpos
  rw [ρ, scale, A_zero, HMat.smul_restr, HMat.restr_diagId, HMat.detP_smul hR.le,
    HMat.detP_one, Nat.card_eq_fintype_card, Fintype.card_coe, axes_card]
  rw [mul_one, mul_inv, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hR.ne'), mul_one]

lemma live_zero : p.Live E 0 :=
  ⟨.zero, by rw [← p.ρ_pos_iff, p.ρ_zero, inv_pos]; exact Nat.cast_pos.mpr p.Wpos,
    by rw [w_zero]; exact Nat.cast_pos.mpr p.Wpos⟩

lemma live_iff (hx : p.Index E x) :
    p.Live E x ↔ 0 < p.ρ x * max (p.w x) 0 := by
  rw [mul_pos_iff, or_iff_left_of_imp (fun h => ((p.ρ_nonneg x).not_gt h.1).elim), p.ρ_pos_iff]
  simp only [lt_sup_iff, lt_self_iff_false, or_false]
  exact ⟨fun h => ⟨h.pd, h.pos⟩, fun h => ⟨hx, h.1, h.2⟩⟩

lemma Live.ρ_pos {p} (h : Live p E x) : 0 < p.ρ x := p.ρ_pos_iff.mpr h.pd

lemma Live.mono {p} (hy : Live p E y) (hx : p.Index E x) (h : x ≤ y) : p.Live E x :=
  ⟨hx, hy.pd.of_le (p.A_anti h), hy.pos.trans_le (p.w_anti h)⟩

lemma Live.wall_only {p} (hx : Live p E x) : p.Live E (x.1, 0) :=
  hx.mono ⟨hx.index.wi, .zero⟩ ⟨le_rfl, hx.index.nonneg.2⟩

variable (x) (l : Nat.Primes) (v : QRow ℕ) (j : ℤ) (t : ℝ)

@[simp] lemma A_digit : p.A (x + TI.digit l t) = p.A x :=
  p.A_congr (by simp)

@[simp] lemma w_digit : p.w (x + TI.digit l t) = p.w x - t := by
  simp [w_add]

@[simp] lemma span_digit : p.span (x + TI.digit l t) = p.span x :=
  p.span_congr (by simp)

@[simp] lemma ρ_digit : p.ρ (x + TI.digit l t) = p.ρ x :=
  p.ρ_congr (by simp)

@[simp] lemma w_wall : p.w (x + TI.wall v j t) = p.w x :=
  p.w_congr (by simp)

@[simp] lemma w_wall' : p.w (x + TI.wall' v j t) = p.w x := by
  rw [TI.wall'_apply, w_wall]

@[simp] lemma A_wall : p.A (x + TI.wall v j t) = p.A x - t • v.sq := by
  simp [A_add]

@[simp] lemma A_wall' : p.A (x + TI.wall' v j t) = p.A x - t • v.sq := by
  rw [A_add, ← TI.wt_fst, TI.wt_wall']

variable {p x l t}

lemma Live.digit_iff (hx : p.Live E x) (hl : E.PGood l) (ht : 0 ≤ t) :
    p.Live E (x + TI.digit l t) ↔ t < p.w x := by
  constructor
  · intro h
    have := h.pos
    rwa [w_digit, sub_pos] at this
  · intro h
    exact ⟨hx.index.add (TI.legal_digit hl ht), by rw [A_digit]; exact hx.pd,
      by rwa [w_digit, sub_pos]⟩

end OAI.NumberTheory.BSD.RADCOM.C04.FA.Triple

namespace OAI.NumberTheory.BSD.RADCOM.QMat

variable {ι : Type} [LinearOrder ι] {v v' : QRow ι}

lemma norm_eq_of_smul (hv : v.EntriesIn qRat) (hv' : v'.EntriesIn qRat)
    (hne : v' ≠ 0) {r : ℝ} (he : r • v = v') :
    v.normRow = v'.normRow ∧ r * (v.normScale : ℝ) = (v'.normScale : ℝ) := by
  have hvn : v ≠ 0 := fun e => hne (by rw [← he, e, smul_zero])
  have u := hv.normed_normRow hvn
  have u' := hv'.normed_normRow hne
  have e : v.normRow = v'.normRow := by
    refine u.eq_of_smul u'
      (c := (v'.normScale : ℝ)⁻¹ * (r * (v.normScale : ℝ))) ?_
    rw [← smul_smul, ← smul_smul r, normScale_smul_normRow, he]
    exact (normRow_eq_smul _).symm
  refine ⟨e, smul_left_injective ℝ u.ne ?_⟩
  dsimp only
  rw [← smul_smul, normScale_smul_normRow, he, e, normScale_smul_normRow]

end OAI.NumberTheory.BSD.RADCOM.QMat

namespace OAI.NumberTheory.BSD.RADCOM.C04

lemma FA.Probe.neg {s} {v} (hv : FA.Probe s v) : FA.Probe s (-v) :=
  ⟨hv.toPrimitive.neg, QMat.cols_neg.mpr hv.cols⟩

namespace TI
variable {v v' : QRow ℕ} {r : ℝ}

lemma wall'_eq_of_smul (hv : v.EntriesIn qRat) (hv' : v'.EntriesIn qRat)
    (hne : v' ≠ 0) (he : r • v = v') (j) (t) :
    wall' v' j t = wall' v j (t * r^2) := by
  obtain ⟨h1, h2⟩ := QMat.norm_eq_of_smul hv hv' hne he
  rw [wall'_apply, wall'_apply, h1, ← h2, mul_pow, ← mul_assoc]

lemma wall'_smul (hv : v.EntriesIn qRat) (hne : v ≠ 0) (hr : RatReal r)
    (hr' : r ≠ 0) (j) (t) :
    wall' (r • v) j t = wall' v j (t * r^2) := by
  refine wall'_eq_of_smul hv (hv.smul ?_) (smul_ne_zero hr' hne) rfl j t
  obtain ⟨r, rfl⟩ := hr
  exact mem_qRat.mpr ⟨_, (qcoe_ratCast r).symm⟩

lemma wall'_neg (hv : v.EntriesIn qRat) (j) : wall' (-v) j = wall' v j := by
  by_cases h : v = 0
  · rw [h, neg_zero]
  ext t : 1
  simpa using wall'_smul hv h RatReal.one.neg (neg_ne_zero.mpr one_ne_zero) j t

lemma wall'_mono (v : QRow ℕ) (j) : Monotone (wall' v j) :=
  fun _ _ h => wall_mono _ _ (mul_le_mul_of_nonneg_right h (sq_nonneg _))

end TI
end OAI.NumberTheory.BSD.RADCOM.C04

namespace OAI.NumberTheory.BSD.RADCOM.C04.FA.Triple

variable {E : Curve} (p : Triple) {x : TI} {v : QRow ℕ}

lemma span_rat (hx : p.Index E x) (hv : v.EntriesIn qRat) : RatReal (p.span x v) :=
  (p.A_rat hx).ratReal_span hv _

@[simp] lemma span_neg (x) (v) : p.span x (-v) = p.span x v :=
  HMat.span_neg ..

namespace Live
variable {p} (hx : p.Live E x) {t : ℝ}
include hx

lemma span_pos' (hv : v.Cols p.axes) (hne : v ≠ 0) : 0 < p.span x v :=
  hx.pd.span_pos hv hne

lemma span_pos (hv : Probe p.axes v) : 0 < p.span x v :=
  hx.span_pos' hv.cols hv.ne

lemma span_iff (hv : v.Cols p.axes) (hne : v ≠ 0) :
    (p.A x - t • v.sq).PosDefOn p.axes ↔ t < p.span x v :=
  hx.pd.posDefOn_sub_iff hv hne

lemma ρ_wall' (v) (j) (t) :
    p.ρ (x + TI.wall' v j t) = p.ρ x * max (1 - t / p.span x v) 0 := by
  rw [ρ, A_wall', hx.pd.detP_restr_sub, ← mul_assoc]
  rfl

lemma ρ_wall (v) (j) (t) :
    p.ρ (x + TI.wall v j t) = p.ρ x * max (1 - t / p.span x v) 0 := by
  rw [ρ, A_wall, hx.pd.detP_restr_sub, ← mul_assoc]
  rfl

lemma wall'_iff (hv : v.EntriesIn qRat) (hne : v ≠ 0) (hc : v.Cols p.axes)
    (j) (ht : 0 ≤ t) (hr : RatReal t) :
    p.Live E (x + TI.wall' v j t) ↔ t < p.span x v := by
  rw [← hx.span_iff hc hne, ← p.A_wall' x v j t]
  exact ⟨pd, fun h => ⟨hx.index.add (TI.legal_wall' hv hne hc j ht hr), h,
    by rw [w_wall']; exact hx.pos⟩⟩

lemma wall_iff (hv : v.Normed) (hc : v.Cols p.axes)
    (j) (ht : 0 ≤ t) (hr : RatReal t) :
    p.Live E (x + TI.wall v j t) ↔ t < p.span x v := by
  rw [← TI.wall'_eq hv]
  exact hx.wall'_iff hv.rat hv.ne hc j ht hr

end Live
end OAI.NumberTheory.BSD.RADCOM.C04.FA.Triple
