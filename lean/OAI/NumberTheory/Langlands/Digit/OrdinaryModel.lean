module

public import OAI.NumberTheory.Langlands.Digit.Scale.OrdinaryLimit

/-!
# Rounded shifts and models of ordinary digit lattices
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Digit


open Filter Set
open scoped Topology

lemma stepOn_floor {f : ℝ → ℝ} (hc : Continuous f) (hf : StrictAnti f) {a b : ℝ} (hab : a ≤ b) :
    StepOn (fun x => ⌊f x⌋) (Ioc a b) := by
  let ι := Icc ⌈f b⌉ ⌊f a⌋
  have hex (i : ι) : ∃ t, f t = (i.val : ℝ) := by
    obtain ⟨t, _, ht⟩ := intermediate_value_Icc' hab hc.continuousOn
      (show (i.val : ℝ) ∈ Icc (f b) (f a) from
        ⟨Int.ceil_le.mp i.property.1, Int.le_floor.mp i.property.2⟩)
    exact ⟨_, ht⟩
  choose t ht using hex
  have aux (x y : ℝ) (hx : x ∈ Ioc a b) (hy : y ∈ Ioc a b)
      (h : SameCell (range t) x y) : ⌊f x⌋ ≤ ⌊f y⌋ := by
    by_contra! he
    let i : ι := ⟨⌊f x⌋, Int.ceil_le.mpr
      ((hf.antitone hy.2).trans (Int.floor_lt.mp he).le),
      Int.floor_mono (hf.antitone hx.1.le)⟩
    specialize h (t i) (mem_range_self _)
    have e (z) : z ≤ t i ↔ f (t i) ≤ f z := hf.le_iff_ge.symm
    rw [e x, e y, ht] at h
    exact he.not_ge (Int.le_floor.mpr (h.mp (Int.floor_le _)))
  exact ⟨range t, finite_range _, fun x hx y hy h =>
    le_antisymm (aux x y hx hy h) (aux y x hy hx (fun _ h' => (h _ h').symm))⟩

section
variable (p : ℕ) [Fact p.Prime]

lemma stepOn_roundRadius (n : ℕ) : StepOn (roundRadius p n) (slit p) := by
  let f (u : ℝ) := (n + 1) * Real.exp (-u) / logP p
  have hp := logP_pos p
  have hf : StrictAnti f := by intro x y h; unfold f; gcongr
  have hs := stepOn_floor (by unfold f; fun_prop) hf (neg_nonpos.mpr hp.le)
  exact (hs.map (fun k => ((k : ℚ) + 1)/(n+1))).congr fun _ hu =>
    (roundRadius_eq p hu n).symm

lemma stepOn_roundDepth (n : ℕ) (t : ℝ) : StepOn (roundDepth p n t) (slit p) :=
  (stepOn_roundRadius p n).map (_ * ·)

lemma eventually_roundDepth {a t b : ℝ} (ha : a < t) (hb : t < b) :
    ∀ᶠ n : ℕ in atTop, ∀ u, roundDepth p n t u * logP p ∈
      Icc (n * a * Real.exp (-u)) (n * b * Real.exp (-u)) := by
  have ht := tendsto_roundTemp t
  let B (n : ℕ) := 1 + logP p / (n+1)
  have hB : Tendsto B atTop (𝓝 1) := by
    simpa only [B, mul_one_div, mul_zero, add_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (logP p)).const_add 1
  have ht' := ht.mul hB
  rw [mul_one] at ht'
  filter_upwards [ht.eventually (Icc_mem_nhds ha hb),
    ht'.eventually (Icc_mem_nhds ha hb)] with n hn hn' u
  let r := roundRadius p n u * logP p
  let e := Real.exp (-u)
  have he : 0 ≤ e := (Real.exp_pos _).le
  have h1 : e ≤ r := (roundRadius_bounds p n u).1.le
  have h2 : r ≤ B n * e := (roundRadius_bounds p n u).2.trans_eq (mul_comm ..)
  have h3 : (roundTemp n t : ℝ) * r ∈ Icc (a * e) (b * e) := by
    rcases le_total 0 (roundTemp n t : ℝ) with h|h
    · refine ⟨(mul_le_mul_of_nonneg_right hn.1 he).trans (mul_le_mul_of_nonneg_left h1 h),
        (mul_le_mul_of_nonneg_left h2 h).trans ?_⟩
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hn'.2 he
    · refine ⟨le_trans ?_ (mul_le_mul_of_nonpos_left h2 h),
        (mul_le_mul_of_nonpos_left h1 h).trans (mul_le_mul_of_nonneg_right hn.2 he)⟩
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hn'.1 he
  simp only [roundDepth, Rat.cast_mul, Rat.cast_natCast, mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_left h3.1 (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_left h3.2 (Nat.cast_nonneg n)⟩
end

namespace Scale

open Filter Set
open scoped Topology

variable {s : Scale} {p : ℕ} [Fact p.Prime]
variable {D : ℕ → Type} [∀ i, AddCommGroup (D i)]
variable {a b c d t : ℝ} {U V : OShell p D}

local notation "G" => s.geom p D
local notation "g" i:max => physical p (D i)

lemma rounded_add : s.rounded (a + b) U = s.rounded a (s.rounded b U) := by
  funext i u
  simp only [rounded, roundDepth_add, qshift_add]

lemma rounded_zero : s.rounded 0 U = U := by
  funext i u
  simp [rounded, roundDepth, qshift_zero]

variable (s)
lemma rounded_le_delta (ha : a < t) (U : OShell p D) :
    ∀ᶠ i in s.l, s.rounded t U i ≤ s.delta a U i := by
  filter_upwards [s.tends.eventually (eventually_roundDepth p ha (lt_add_one t))] with i hi u
  exact qshift_le_shift (hi u).1

lemma delta_le_rounded (hb : t < b) (U : OShell p D) :
    ∀ᶠ i in s.l, s.delta b U i ≤ s.rounded t U i := by
  filter_upwards [s.tends.eventually (eventually_roundDepth p (sub_one_lt t) hb)] with i hi u
  exact shift_le_qshift (hi u).2

lemma rounded_anti (h : a ≤ b) (U : OShell p D) :
    ∀ᶠ i in s.l, s.rounded b U i ≤ s.rounded a U i := by
  rcases h.eq_or_lt with rfl|h
  · exact Eventually.of_forall fun _ => le_rfl
  obtain ⟨_, ha, hb⟩ := exists_between h
  filter_upwards [s.rounded_le_delta hb U, s.delta_le_rounded ha U] with i hi ki
  exact hi.trans ki

variable {s}
/-- Literal bounds by rounded standard shifts. -/
def RoundBounds (s : Scale) (a b : ℝ) (U : OShell p D) : Prop :=
  ∀ᶠ i in s.l, ∀ u ∈ slit p,
    s.rounded b (s.geom p D).std i u ≤ U i u ∧ U i u ≤ s.rounded a (s.geom p D).std i u

lemma RoundBounds.mono (h : s.RoundBounds a b U) (ha : c ≤ a) (hb : b ≤ d) :
    s.RoundBounds c d U := by
  filter_upwards [h, s.rounded_anti ha (G).std, s.rounded_anti hb (G).std] with i hi h₁ h₂ u hu
  exact ⟨(h₂ u).trans (hi u hu).1, (hi u hu).2.trans (h₁ u)⟩

lemma Between.roundBounds (h : s.Between a b U) (ha : c < a) (hb : b < d) :
    s.RoundBounds c d U := by
  filter_upwards [h, s.delta_le_rounded ha (G).std, s.rounded_le_delta hb (G).std]
    with i hi h₁ h₂ u hu
  exact ⟨(h₂ u).trans (hi.2 hu).1, (hi.2 hu).2.trans (h₁ u)⟩

lemma Valid.roundBounds (h : s.Valid U) :
    ∃ a b, a ≤ b ∧ s.RoundBounds a b U := by
  obtain ⟨a, b, hab, h, _⟩ := h.pair h
  exact ⟨_, _, ((sub_one_lt a).le.trans hab).trans (lt_add_one b).le,
    h.roundBounds (sub_one_lt _) (lt_add_one _)⟩

lemma RoundBounds.between (h : s.RoundBounds a b U)
    (hU : ∀ᶠ i in s.l, ApproxOn (U i) (-logP p) 0)
    (ha : c < a) (hb : b < d) : s.Between c d U := by
  filter_upwards [h, hU, s.rounded_le_delta ha (G).std, s.delta_le_rounded hb (G).std]
    with i hi hu h₁ h₂
  have : BetweenOn (s.n i * c) (s.n i * d) (U i) (-logP p) 0 :=
    fun u hx => ⟨(h₂ u).trans (hi u hx).1, (hi u hx).2.trans (h₁ u)⟩
  exact ⟨⟨⟨_, _, this⟩, hu⟩, this⟩

lemma RoundBounds.valid (h : s.RoundBounds a b U)
    (hU : ∀ᶠ i in s.l, ApproxOn (U i) (-logP p) 0) : s.Valid U :=
  (h.between hU (sub_one_lt _) (lt_add_one _)).valid

lemma RoundBounds.rounded (h : s.RoundBounds a b U) (t : ℝ) :
    s.RoundBounds (t+a) (t+b) (s.rounded t U) := by
  filter_upwards [h] with i hi u hu
  rw [rounded_add, rounded_add]
  exact ⟨qshift_mono (hi u hu).1, qshift_mono (hi u hu).2⟩

/-- Model lattice (fg step). -/
structure Model (s : Scale) (U : OShell p D) : Prop where
  valid : s.Valid U
  fg : ∀ᶠ i in s.l, FGOn (U i) (-logP p) 0

variable [API]
variable [∀ i, Finite (D i)] [∀ i, PPower p (D i)]

lemma RoundBounds.model (h : s.RoundBounds a b U)
    (hU : ∀ᶠ i in s.l, FGOn (U i) (-logP p) 0) : s.Model U :=
  ⟨h.valid (hU.mono fun _ hi => hi.isShellOn.approx), hU⟩

lemma Valid.rounded (h : s.Valid U) (t : ℝ) : s.Valid (s.rounded t U) := by
  obtain ⟨_, _, _, hb⟩ := h.roundBounds
  apply (hb.rounded t).valid
  filter_upwards [h.eventually] with i hi
  let q := roundDepth p (s.n i) t
  have hq := stepOn_roundDepth p (s.n i) t
  obtain ⟨V, hs, hv, hae⟩ := hi.approx
  refine ⟨fun n u => qshift (q u) (V n u), fun n => hq.map₂ (hs n) _,
    fun n u hu => (hv n u hu).qshift _, ?_⟩
  filter_upwards [hae, MeasureTheory.ae_restrict_mem measurableSet_Ioc] with u ht hu
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  symm
  change (fiber p _).rank (qshift _ _) (qshift _ _) = _
  rw [← shift_q, ← shift_q]
  exact (fiber p _).rank_delta_delta _ (hv n u hu) (hi.isLat hu)

lemma Model.rounded (h : s.Model U) (t : ℝ) : s.Model (s.rounded t U) :=
  ⟨h.valid.rounded t, h.fg.mono fun _ hi => hi.qshift (stepOn_roundDepth ..)⟩

lemma model_std : s.Model (G).std := ⟨valid_std, Eventually.of_forall fun _ => fgOn_std⟩

lemma Model.sup (h : s.Model U) (k : s.Model V) : s.Model (U ⊔ V) :=
  ⟨h.valid.sup k.valid, (h.fg.and k.fg).mono fun _ hi => hi.1.sup hi.2⟩

lemma Model.inf (h : s.Model U) (k : s.Model V) : s.Model (U ⊓ V) :=
  ⟨h.valid.inf k.valid, (h.fg.and k.fg).mono fun _ hi => hi.1.inf hi.2⟩

variable [s.Rate D]

lemma rank_rounded (h : s.Valid U) (t : ℝ) :
    (G).rank (s.rounded t U) (s.delta t U) = 0 := by
  let V := s.rounded t U
  have k : s.Valid V := h.rounded t
  rw [(G).rank_eq_zero_iff k (h.delta _)]
  constructor
  · have hc : Continuous fun a => (G).gap V (s.delta a U) := by
      refine (((G).continuous_gap_delta k h).comp
        (continuous_const (y := 0) |>.sub continuous_id')).congr ?_
      intro a
      exact ((G).gap_shift k h 0 a).symm.trans (by rw [Geometry.delta_zero]; rfl)
    apply tendsto_nhds_unique_of_eventuallyEq
      (hc.continuousWithinAt (s := Iio t)) tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact gap_zero_of_le k (h.delta _)
      ((s.rounded_le_delta ha U).mono fun _ hi u _ => hi u)
  · apply tendsto_nhds_unique_of_eventuallyEq
      (((G).continuous_gap_delta h k).continuousWithinAt (s := Ioi t)) tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with b hb
    exact gap_zero_of_le (h.delta _) k
      ((s.delta_le_rounded hb U).mono fun _ hi u _ => hi u)

lemma gap_rounded (hU : s.Valid U) (hV : s.Valid V) (t : ℝ) :
    (G).gap (s.rounded t U) V = (G).gap (s.delta t U) V :=
  (G).gap_congr_left (hU.rounded _) (hU.delta _) hV (rank_rounded hU t)

lemma gap_rounded_right (hU : s.Valid U) (hV : s.Valid V) (t : ℝ) :
    (G).gap U (s.rounded t V) = (G).gap U (s.delta t V) :=
  (G).gap_congr_right hU (hV.rounded _) (hV.delta _) (rank_rounded hV t)

lemma dSq_eq_rounded (hU : s.Valid U) (hV : s.Valid V) :
    (G).dSq U V = 2 * ∫ t in Ioi 0,
      (G).gap (s.rounded t U) V + (G).gap (s.rounded t V) U := by
  simp_rw [gap_rounded hU hV, gap_rounded hV hU]
  rfl

lemma RoundBounds.window (h : s.RoundBounds a b U) (hU : s.Valid U) :
    (G).Window a b U := by
  refine ⟨hU, (gap_rounded_right hU valid_std a).symm.trans ?_,
    (gap_rounded valid_std hU b).symm.trans ?_⟩
  · exact gap_zero_of_le hU (valid_std.rounded _)
      (Eventually.mono h fun _ hi _ hu => (hi _ hu).2)
  · exact gap_zero_of_le (valid_std.rounded _) hU
      (Eventually.mono h fun _ hi _ hu => (hi _ hu).1)

lemma cost_formula (h : (G).Window a b U) :
    (G).cost U = (G).gap (s.rounded a (G).std) U + a * s.rate D := by
  rw [gap_rounded valid_std h.valid]
  change _ = (G).gap ((G).delta a _) _ + a * (G).mass
  rw [(G).gap_eq_cost_sub h.valid ((G).valid_delta _ (G).valid_std) h.lo,
    (G).cost_delta _ (G).valid_std, Geometry.cost_std, zero_add, sub_add_cancel]

lemma exists_model (h : (G).Window a b U) (hab : a ≤ b) :
    ∃ V, s.Model V ∧ s.RoundBounds a b V ∧ (G).rank V U = 0 := by
  let A := s.rounded a (G).std
  let B := s.rounded b (G).std
  let clip (W : OShell p D) := (W ⊔ B) ⊓ A
  have hU : s.Valid U := h.valid
  have hA : s.Model A := model_std.rounded a
  have hB : s.Model B := model_std.rounded b
  have hS := hU.sup hB.valid
  have hc : s.Valid (clip U) := hS.inf hA.valid
  have he : (G).rank (clip U) U = 0 := by
    have h1 : (G).rank (U ⊔ B) U = 0 := by
      rw [sup_comm, (G).rank_sup hB.valid hU]
      exact (gap_rounded valid_std hU _).trans h.hi
    apply (G).rank_zero_trans hc hS hU _ h1
    rw [(G).rank_comm, (G).rank_inf hS hA.valid, (G).gap_congr_left hS hU hA.valid h1]
    exact (gap_rounded_right hU valid_std _).trans h.lo
  let ε (i : ℕ) := 1 / (s.n i + 1 : ℝ)
  obtain ⟨W, hW⟩ : ∃ W : OShell p D, ∀ᶠ i in s.l,
      FGOn (W i) (-logP p) 0 ∧ (g i).rank (W i) (U i) < ε i * s.den i := by
    have aux i (hu : IsShell (U i)) (hd : 0 < s.den i) :
        ∃ X, FGOn X (-logP p) 0 ∧ (g i).rank X (U i) < ε i * s.den i := by
      obtain ⟨c, d, hb⟩ := bounded_iff_bDepth.mp hu.bounded
      obtain ⟨q, hq⟩ := exists_depth_lt p c
      obtain ⟨r, hr⟩ := exists_lt_depth p (max c d)
      have hqr : (q : ℝ) ≤ r :=
        (mul_le_mul_iff_left₀ (logP_pos p)).mp
          (hq.le.trans (le_trans (le_max_left ..) hr.le))
      obtain ⟨X, hx, _, h'⟩ := ShellFacts.approx_fg hu (Rat.cast_le.mp hqr)
        (hb.mono hq.le ((le_max_right ..).trans hr.le)) (ε i * s.den i)
        (mul_pos (by unfold ε; positivity) hd)
      exact ⟨X, hx, h'⟩
    choose! W hW using aux
    exact ⟨W, (hU.eventually.and s.pos_den).mono fun i hi => hW i hi.1 hi.2⟩
  have hb : s.RoundBounds a b (clip W) :=
    (s.rounded_anti hab (G).std).mono fun i hi u _ =>
      ⟨le_inf le_sup_right (hi u), inf_le_right⟩
  have hv : s.Model (clip W) := by
    apply hb.model
    filter_upwards [hA.fg, hB.fg, hW] with i ha hb hw
    exact (hw.1.sup hb).inf ha
  refine ⟨_, hv, hb, (G).rank_zero_trans hv.valid hc hU ?_ he⟩
  refine le_antisymm ?_ ((G).rank_nonneg hv.valid hc)
  have ht : Tendsto ε s.l (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp s.tends
  refine le_of_tendsto_of_tendsto (tendsto_rank hv.valid hc) ht ?_
  filter_upwards [hW, hU.eventually, hA.valid.eventually, hB.valid.eventually,
    s.pos_den] with i hw hu ha hb hd
  have hw' := hw.1.isShellOn
  exact (div_le_iff₀ hd).mpr (((g i).rank_inf_le (hw'.sup hb) (hu.sup hb) ha).trans
    (((g i).rank_sup_le hw' hu hb).trans hw.2.le))

lemma Valid.exists_model (h : s.Valid U) : ∃ V, s.Model V ∧ (G).rank V U = 0 := by
  obtain ⟨_, _, hab, h, _⟩ := h.pair h
  obtain ⟨_, h, _, e⟩ := Scale.exists_model h.window hab
  exact ⟨_, h, e⟩

end Scale
end OAI.NumberTheory.Langlands.Digit
