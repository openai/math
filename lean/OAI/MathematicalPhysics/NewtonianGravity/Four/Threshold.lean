module

public import OAI.MathematicalPhysics.NewtonianGravity.EndLawDefs
import OAI.MathematicalPhysics.NewtonianGravity.Four.Flow
import OAI.MathematicalPhysics.NewtonianGravity.Four.Hierarchy
import OAI.MathematicalPhysics.NewtonianGravity.FlowBasic

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Four

open Set Filter
open scoped Topology ENNReal

/-! ## Times before the end -/

@[expose] public def Live (L : ℝ≥0∞) (t : ℝ) : Prop := 0 < t ∧ ENNReal.ofReal t < L

public lemma end_basis {L : ℝ≥0∞} (h : 0 < L) :
    (endFilter L).HasBasis (fun h : ℚ => Live L h) (fun h => {t | Live L t ∧ (h : ℝ) < t}) := by
  by_cases hf : L ≠ ⊤
  · have hp := ENNReal.toReal_pos h.ne' hf
    have gap (t : ℝ) : ENNReal.ofReal t < L ↔
        t < L.toReal := by
      rw [← ENNReal.ofReal_lt_ofReal_iff hp, ENNReal.ofReal_toReal hf]
    rw [endFilter, ite_eq_right hf]
    simp only [Live, gap]
    apply (nhdsLT_basis _).to_hasBasis
    · intro x hx
      obtain ⟨h, hs, hst⟩ := exists_rat_btwn (max_lt hp hx)
      obtain ⟨hp, hx'⟩ := max_lt_iff.mp hs
      exact ⟨h, ⟨hp, hst⟩, fun _ ht => ⟨hx'.trans ht.2, ht.1.2⟩⟩
    · exact fun h hs => ⟨_, hs.2, fun _ ht => ⟨⟨hs.1.trans ht.1, ht.2⟩, ht.1⟩⟩
  · rw [not_ne_iff.mp hf, endFilter_top]
    simp only [Live, ENNReal.ofReal_lt_top, and_true]
    apply atTop_basis_Ioi.to_hasBasis
    · intro x _
      obtain ⟨h, hs⟩ := exists_rat_gt (max 0 x)
      obtain ⟨hp, hx⟩ := max_lt_iff.mp hs
      exact ⟨h, hp, fun _ ht => hx.trans ht.2⟩
    · exact fun h hs => ⟨h, trivial, fun _ ht => ⟨hs.trans ht, ht⟩⟩

namespace Remainder

variable {N d : ℕ} (m : Mass (Fin N)) (s : Side) (k : Kind) (f : Bool)
  (z : Phase (Fin N) d)

abbrev live := Live ((m.vf d).life s z)

def deadline : ℝ≥0∞ :=
  match k with
  | .expl => (m.vf d).life s z
  | .super => 0

def propose (r : ℚ) (t D : ℝ) : ℝ :=
  match k with
  | .expl =>
    if 0 < r then t + Real.exp (-(Real.log (max 1 D) * (↑(r⁻¹) : ℝ))) else t
  | .super =>
    min (max 1 t)⁻¹ (Real.exp (r * Real.log (max 1 t)) - D)

def threshold (r : ℚ) (t : ℝ) := propose k r t (m.endDiam s z t)

/-! ### The tests -/

def highObs (r h a : ℚ) : Prop :=
  ∃ t, ∃ _ : live m s z t, (h : ℝ) < t ∧ threshold m s k z r t < a

def lowObs (r h a : ℚ) : Prop :=
  ∃ t, ∃ _ : live m s z t, (h : ℝ) < t ∧ (a : ℝ) < threshold m s k z r t

/-- Test that `q ≤ upper power`. -/
public def High (q : ℚ) : Prop :=
  ∀ r h : ℚ, r < q ∧ live m s z h →
    ∃ a, lower (deadline m s k z) a ∧ highObs m s k z r h a

/-- Ordinary upper bounds or, when focused, a second observation. -/
def after (r h a : ℚ) : Prop :=
  cond f (highObs m s k z r h a) (upper (deadline m s k z) a)

/-- Test that `lower power ≤ q`. Uses a second observation with focus flag `f` on. -/
public def Low (q : ℚ) : Prop :=
  ∀ r h p j : ℚ, q < r ∧ live m s z h ∧ live m s z j →
    ∃ a, after m s k f z p j a ∧ lowObs m s k z r h a

/-- Domain of correctness: explosions or complete ends. -/
@[expose] public def Proper : Prop :=
  match k with
  | .expl => m.Explosive s z
  | .super => (m.vf d).life s z = ⊤ ∧ ∀ᶠ t in atTop, 0 < m.endDiam s z t

variable {m s k z}

local notation "F" => VF.endFilter (Mass.vf m d) s z
local notation "T" => deadline m s k z

namespace Proper

variable (ok : Proper m s k z)
include ok

private lemma finite : T ≠ ⊤ := by
  cases k with
  | expl => exact ok.2.1
  | super => exact ENNReal.zero_ne_top

private lemma early_iff (a : ℚ) : lower T a ↔ (a : ℝ) < (T).toReal := by
  change _ < (T : EReal) ↔ _
  rw [← EReal.coe_ennreal_toReal ok.finite, EReal.coe_lt_coe_iff]

private lemma late_iff (a : ℚ) : upper T a ↔ (T).toReal < (a : ℝ) := by
  change (T : EReal) < _ ↔ _
  rw [← EReal.coe_ennreal_toReal ok.finite, EReal.coe_lt_coe_iff]

private lemma basis :
    (F).HasBasis (fun h : ℚ => live m s z h) (fun h => {t | live m s z t ∧ (h : ℝ) < t}) := by
  apply end_basis
  cases k
  · exact (m.vf d).life_pos s ok.1
  · rw [ok.1]; exact bot_lt_top

private lemma approach (r : ℚ) {a : ℝ} (ha : (T).toReal < a) :
    ∀ᶠ t in F, threshold m s k z r t < a := by
  cases k with
  | expl =>
    refine Tendsto.eventually ?_ (gt_mem_nhds ha)
    have ht : Tendsto id F (𝓝 ((m.vf d).life s z).toReal) := by
      rw [VF.endFilter, endFilter, ite_eq_right ok.2.1]
      exact tendsto_id.mono_right nhdsWithin_le_nhds
    unfold threshold
    by_cases hr : 0 < r <;> simp only [propose, deadline, hr, ↓reduceIte]
    · rw [← add_zero ((m.vf d).life s z).toReal]
      refine ht.add (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ?_))
      exact (Real.tendsto_log_atTop.comp
          (tendsto_atTop_mono (fun _ => le_max_right 1 _) ok.2.2)).atTop_mul_const
            (Rat.cast_pos.mpr (inv_pos.mpr hr))
    · exact ht
  | super =>
    rw [VF.endFilter, endFilter, ite_eq_left ok.1]
    have ht : Tendsto (fun t : ℝ => (max 1 t)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun t => le_max_right 1 t) tendsto_id)
    exact (ht.eventually (gt_mem_nhds ha)).mono fun _ h =>
      lt_of_le_of_lt (min_le_left ..) h

/-! ### Correctness -/

local notation "↑ₑ" q:arg => ((q : ℝ) : EReal)

/-- At late times the threshold detects strict comparisons with the power. -/
private lemma accurate (r : ℚ) :
    ∀ᶠ t in F,
      (threshold m s k z r t < (T).toReal ↔ ↑ₑ r < ↑ₑ (m.power s z t)) ∧
      ((T).toReal < threshold m s k z r t ↔ ↑ₑ (m.power s z t) < ↑ₑ r) := by
  cases k with
  | expl =>
    filter_upwards [(m.endScale_tendsto s z).eventually (eventually_gt_atTop 1),
      ok.2.2.eventually (eventually_gt_atTop 1)] with t ht hD
    change 1 < m.endDiam s z t at hD
    have hs := Real.log_pos ht
    have eq : ((m.vf d).life s z).toReal - t = (m.endScale s z t)⁻¹ := by
      rw [Mass.endScale, ite_eq_right ok.2.1, inv_inv]
    have hp := inv_pos.mpr (zero_lt_one.trans ht)
    simp only [EReal.coe_lt_coe_iff, threshold, propose, deadline,
      max_eq_right hD.le, Rat.cast_inv, ← div_eq_mul_inv]
    split
    · next hr =>
        have hr' : 0 < (r : ℝ) := Rat.cast_pos.mpr hr
        constructor
        · rw [← lt_sub_iff_add_lt', eq, ← Real.lt_log_iff_exp_lt hp, Real.log_inv,
            neg_lt_neg_iff, lt_div_iff₀' hr', Mass.power, lt_div_iff₀ hs]
        · rw [← sub_lt_iff_lt_add', eq, ← Real.log_lt_iff_lt_exp hp, Real.log_inv,
            neg_lt_neg_iff, div_lt_iff₀' hr', Mass.power, div_lt_iff₀ hs]
    · next hr =>
        have lt := sub_pos.mp (eq.symm ▸ hp)
        have gt : (r : ℝ) < m.power s z t :=
          (Rat.cast_nonpos.mpr (le_of_not_gt hr)).trans_lt (div_pos (Real.log_pos hD) hs)
        exact ⟨iff_of_true lt gt, iff_of_false lt.asymm gt.asymm⟩
  | super =>
    rw [VF.endFilter, endFilter, ite_eq_left ok.1]
    filter_upwards [eventually_gt_atTop 1, ok.2] with t ht hD
    have hs := Real.log_pos ht
    have hp := inv_pos.mpr (zero_lt_one.trans ht)
    simp only [threshold, propose, deadline, max_eq_right ht.le, ENNReal.toReal_zero,
      EReal.coe_lt_coe_iff, Mass.power, Mass.endScale, ite_eq_left ok.1]
    constructor
    · rw [min_lt_iff, or_iff_right hp.asymm, sub_neg, ← Real.lt_log_iff_exp_lt hD,
        lt_div_iff₀ hs]
    · rw [lt_min_iff, and_iff_right hp, sub_pos, ← Real.log_lt_iff_lt_exp hD,
        div_lt_iff₀ hs]

omit ok in
private lemma cast_lt {q r : ℚ} : ↑ₑ q < ↑ₑ r ↔ q < r :=
  EReal.coe_lt_coe_iff.trans Rat.cast_lt

private lemma highObs_of_lt {r h a : ℚ}
    (hh : live m s z h) (ha : (T).toReal < (a : ℝ)) :
    highObs m s k z r h a := by
  obtain ⟨t, ⟨hl, hht⟩, ht⟩ :=
    ok.basis.frequently_iff.mp (ok.approach r ha).frequently h hh
  exact ⟨t, hl, hht, ht⟩

/-- With finite advice above upper power, crossing the deadline
can be tested by a high observation. -/
private lemma highObs_iff {r : ℚ} (hi : m.upperPower s z < ↑ₑ r) :
    ∃ h : ℚ, live m s z h ∧
      ∀ a, highObs m s k z r h a ↔ (T).toReal < (a : ℝ) := by
  obtain ⟨h, hh, ht⟩ := ok.basis.eventually_iff.mp
    ((ok.accurate r).and (eventually_lt_of_limsup_lt hi))
  refine ⟨h, hh, fun a => ⟨?_, ok.highObs_of_lt hh⟩⟩
  rintro ⟨t, hl, hht, ha⟩
  obtain ⟨acc, ht'⟩ := ht (x := t) ⟨hl, hht⟩
  exact (acc.2.mpr ht').trans ha

public lemma high_iff {q : ℚ} : High m s k z q ↔ ↑ₑ q ≤ m.upperPower s z := by
  constructor
  · intro H
    refine le_of_not_gt fun gt => ?_
    obtain ⟨r, hi, hrq⟩ := EReal.exists_rat_btwn_of_lt gt
    obtain ⟨h, hh, hb⟩ := ok.highObs_iff hi
    obtain ⟨a, ha, hscan⟩ := H r h ⟨cast_lt.mp hrq, hh⟩
    exact lt_asymm ((hb a).mp hscan) ((ok.early_iff a).mp ha)
  · rintro hi r h ⟨hrq, hh⟩
    have lt := (cast_lt.mpr hrq).trans_le hi
    obtain ⟨t, ⟨hl, hht⟩, ht, acc⟩ := ok.basis.frequently_iff.mp
      ((frequently_lt_of_lt_limsup (h := lt)).and_eventually (ok.accurate r)) h hh
    obtain ⟨a, ha, ha'⟩ := exists_rat_btwn (acc.1.mpr ht)
    exact ⟨a, (ok.early_iff a).mpr ha', t, hl, hht, ha⟩

variable {f}

private lemma after_iff (hf : f = true → m.upperPower s z < ⊤) :
    ∃ r h : ℚ, live m s z h ∧
      ∀ a, after m s k f z r h a ↔ (T).toReal < (a : ℝ) := by
  cases f
  · obtain ⟨h, hh, -⟩ := ok.basis.eventually_iff.mp (eventually_true _)
    exact ⟨1, h, hh, ok.late_iff⟩
  · obtain ⟨r, hi, -⟩ := EReal.exists_rat_btwn_of_lt (hf rfl)
    exact ⟨r, ok.highObs_iff hi⟩

public lemma low_iff (hf : f = true → m.upperPower s z < ⊤) {q : ℚ} :
    Low m s k f z q ↔ m.lowerPower s z ≤ ↑ₑ q := by
  constructor
  · intro H
    refine le_of_not_gt fun gt => ?_
    obtain ⟨r, hr, hr'⟩ := EReal.exists_rat_btwn_of_lt gt
    obtain ⟨h, hh, ht⟩ := ok.basis.eventually_iff.mp
      ((ok.accurate r).and (eventually_lt_of_lt_liminf hr'))
    obtain ⟨p, j, hj, hb⟩ := ok.after_iff hf
    obtain ⟨a, ha, t, hl, hht, ht'⟩ := H r h p j ⟨cast_lt.mp hr, hh, hj⟩
    obtain ⟨acc, lt⟩ := ht (x := t) ⟨hl, hht⟩
    exact lt_asymm (acc.1.mpr lt) (((hb a).mp ha).trans ht')
  · rintro lo r h p j ⟨hr, hh, hj⟩
    have lt := lo.trans_lt (cast_lt.mpr hr)
    obtain ⟨t, ⟨hl, hht⟩, ht, acc⟩ := ok.basis.frequently_iff.mp
      ((frequently_lt_of_liminf_lt (h := lt)).and_eventually (ok.accurate r)) h hh
    obtain ⟨a, ha, ha'⟩ := exists_rat_btwn (acc.2.mpr ht)
    refine ⟨a, ?_, t, hl, hht, ha'⟩
    cases f
    · exact (ok.late_iff a).mpr ha
    · exact ok.highObs_of_lt hj ha

end Proper

/-! ### Complexity -/

variable {o : Oracle}

@[local effective] lemma comp_propose (k : Kind) : Comp o (propose k) := by
  unfold propose
  cases k <;> dsimp only <;> effective
  all_goals exact fun _ => (zero_lt_one.trans_le (le_max_left ..)).ne'

@[local effective] lemma comp_threshold {α : Type} [Rep α] (s : Side) (k : Kind)
    {z : α → Phase (Fin N) d} {r : α → ℚ} {t : α → ℝ}
    (hm : Comp o m) (hz : Comp o z) (hr : Comp o r) (ht : Comp o t)
    (hl : ∀ x, live m s (z x) (t x)) :
    Comp o (fun x => threshold m s k (z x) (r x) (t x)) := by
  dsimp only [threshold, Mass.endDiam]
  effective
  exact fun x => ((m.vf d).time_mem_times s (hl x).1.le).mpr (hl x).2

section

variable (s k) (hm : Comp o m)
include hm

@[local effective] lemma comp_live : Comp o (live (d := d) m s) := by
  unfold live Live
  effective

lemma comp_deadline :
    Comp o (fun z : Phase (Fin N) d => lower (deadline m s k z)) := by
  cases k <;> dsimp only [deadline] <;> effective

@[local effective] lemma comp_highObs : Comp o (highObs (d := d) m s k) := by
  unfold highObs
  effective
  exact fun x => x.2

@[local effective] lemma comp_lowObs : Comp o (lowObs (d := d) m s k) := by
  unfold lowObs
  effective
  exact fun x => x.2

variable {α : Type} [Rep α] [Based α] [EffReg α]
  {z : α → Phase (Fin N) d} {q : α → ℚ} (hz : Comp o z) (hq : Comp o q)

include hz hq

public lemma high :
    EffP o 1 (fun x => High m s k (z x) (q x)) := by
  have := comp_deadline (d := d) s k hm
  unfold High
  iterate 2 apply EffP.forall
  exact EffS.imp (EffS.of_comp (by effective)) (EffS.of_comp (by effective)).toP

lemma low_of_upper (n : ℕ)
    (hu : f = false → EffS o n (fun x : α × ℚ => upper (deadline m s k (z x.1)) x.2)) :
    EffP o (n+1) (fun x => Low m s k f (z x) (q x)) := by
  unfold Low
  iterate 4 apply EffP.forall
  refine EffS.imp (EffS.of_comp (by effective)) ?_
  apply EffS.toP
  apply EffS.exists
  refine EffS.and ?_ (EffS.of_comp (by effective))
  cases f
  · exact (hu rfl).comp (f := fun x : ((((α × ℚ) × ℚ) × ℚ) × ℚ) × ℚ =>
      (x.1.1.1.1.1, x.2)) (by effective)
  · exact EffS.of_comp (by dsimp only [after, cond]; effective)

/-- Cost for low cuts: κ unfocused; 1 focused. -/
@[expose] public def cost : ℕ := cond f 1 k.kappa

public lemma low :
    EffP o (cost k f) (fun x => Low m s k f (z x) (q x)) := by
  cases f
  · cases k with
    | super =>
      exact low_of_upper s .super false hm hz hq 0 fun _ => EffS.of_comp
        (by dsimp only [deadline]; effective)
    | expl =>
      have := comp_deadline (d := d) s .expl hm
      apply low_of_upper s .expl false hm hz hq 1
      intro _
      simp only [upper_iff_exists_not_lower]
      exact EffS.exists (EffS.and (EffS.of_comp (by effective))
        (EffS.of_comp (by effective)).not.toS)
  · exact low_of_upper s k true hm hz hq 0 fun e => nomatch e

end

/-! ### Pointwise results -/

/-- Finite upper power: lifetime is computable given the launch
and masses (with finite advice depending on the orbit). -/
public theorem _root_.OAI.MathematicalPhysics.NewtonianGravity.Four.Comp.life_of_finite_upper
    (hz : m.Explosive s z) (hv : m.upperPower s z < ⊤)
    (hm : Comp o m) (hc : Comp o z) :
    Comp o ((m.vf d).life s z) := by
  obtain ⟨r, hi, -⟩ := EReal.exists_rat_btwn_of_lt hv
  have ok : Proper m s .expl z := hz
  obtain ⟨h, -, hb⟩ := ok.highObs_iff hi
  have := comp_highObs (d := d) s .expl hm
  apply Comp.of_cuts' ((comp_deadline s .expl hm).app hc)
  exact Comp.of_iff (fun q => (ok.late_iff q).trans (hb q).symm) (by effective)

/-- If lifetime too is known, one jump suffices for both cuts. -/
public theorem _root_.OAI.MathematicalPhysics.NewtonianGravity.Four.Comp.cuts (hm : Comp o m) (hz :
    Comp o z)
    (ht : Comp o ((m.vf d).life s z)) (he : m.Explosive s z ∨ m.Super s z) :
    Comp (jump o) (lower (m.lowerPower s z)) ∧
      Comp (jump o) (upper (m.upperPower s z)) := by
  obtain ⟨k, ok⟩ : ∃ k, Proper m s k z := by
    rcases he with he | he
    · exact ⟨.expl, he⟩
    · refine ⟨.super, he.2.1, ?_⟩
      filter_upwards [he.2.2.eventually (eventually_ge_atTop 1), eventually_gt_atTop 0]
        with t hD hpos
      exact hpos.trans_le ((one_le_div₀ hpos).mp hD)
  have hd : Comp o (deadline m s k z) := by
    cases k
    · exact ht
    · exact show Comp o (0 : ℝ≥0∞) by effective
  have hl := low_of_upper s k false hm hz.const Comp.id 0
    (fun _ => EffS.of_comp (by effective))
  have hu := high s k hm hz.const Comp.id
  constructor
  · exact effS_disc.mp (hl.not.congr fun q =>
      (not_congr (ok.low_iff (by simp))).trans not_le)
  · exact effS_disc.mp (hu.not.congr fun q =>
      (not_congr ok.high_iff).trans not_le)

end Remainder
end OAI.MathematicalPhysics.NewtonianGravity.Four
