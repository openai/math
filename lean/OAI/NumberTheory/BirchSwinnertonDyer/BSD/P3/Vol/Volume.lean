module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Gain
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Impl.Volume


@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits Filter
open scoped ENNReal Topology

namespace BSD.P3.Vol
open Probe Probe.RAb

variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜]


variable {X : P.RAb} {U : P.C} {B : Gauge X} {A S : X.Part}

theorem FiniteVol.eFin (hA : FiniteVol A) : EFin (vol A) := hA

theorem FiniteVol.ne_bot (hA : FiniteVol A) : vol A ≠ ⊥ := hA.1
theorem FiniteVol.ne_top (hA : FiniteVol A) : vol A ≠ ⊤ := hA.2

variable [P.Saturated]

theorem Gauge.IsLC.isHaar (hB : B.IsLC) : IsHaar B vol := by
  exact Impl.isHaar hB

/-- Subtraction bound, or second padding inequality. -/
theorem LC.pad_sub (hX : LC X) (A S : X.Part) :
    (h A S : EReal) + vol S ≤ vol (A-S) := by
  exact Impl.pad_sub hX A S

/-- Intrinsic positivity criterion. -/
theorem LC.positive_iff (hX : LC X) : CostPositive S ↔ vol S ≠ ⊥ := by
  exact Impl.positive_iff hX

theorem LC.isHaar (hX : LC X) : IsHaar hX.gauge vol := hX.isLC.isHaar

theorem LC.normalized (hX : LC X) : vol (hX.gauge.ball 1) = 0 :=
  (vol_spec_of_exists hX ⟨_, hX.isHaar⟩).2

theorem CostPositive.ne_bot (hS : CostPositive S) : vol S ≠ ⊥ := by
  by_cases hX : LC X
  · exact hX.positive_iff.mp hS
  · simp [vol, hX]

@[gcongr] theorem vol_mono (h : A ≤ S) : vol A ≤ vol S := by
  by_cases hX : LC X
  · exact hX.isHaar.monotone h
  · simp [vol, hX]

theorem vol_ne_bot_mono (h : A ≤ S) (hA : vol A ≠ ⊥) : vol S ≠ ⊥ :=
  ne_bot_of_le_ne_bot hA (vol_mono h)

theorem vol_ne_top_mono (h : A ≤ S) (hS : vol S ≠ ⊤) : vol A ≠ ⊤ :=
  ne_top_of_le_ne_top hS (vol_mono h)

theorem vol_top_ne_bot : vol (⊤ : X.Part) ≠ ⊥ := CostPositive.top.ne_bot

theorem vol_bot_ne_top : vol (⊥ : X.Part) ≠ ⊤ := by
  by_cases hX : LC X
  · exact vol_ne_top_mono bot_le (hX.isHaar.ball _ zero_lt_one).2
  · simp [vol, hX]

theorem vol_inf_ne_bot : vol (A ⊓ S) ≠ ⊥ ↔ vol A ≠ ⊥ ∧ vol S ≠ ⊥ := by
  by_cases hX : LC X
  · simp only [← hX.positive_iff]
    exact ⟨fun h => ⟨h.mono inf_le_left, h.mono inf_le_right⟩,
      fun h => h.1.inf h.2⟩
  · simp [vol, hX]

theorem FiniteVol.inf_of_pos (hA : FiniteVol A) (hS : vol S ≠ ⊥) : FiniteVol (A ⊓ S) :=
  ⟨vol_inf_ne_bot.mpr ⟨hA.1,hS⟩, vol_ne_top_mono inf_le_left hA.2⟩

theorem FiniteVol.inf (hA : FiniteVol A) (hS : FiniteVol S) : FiniteVol (A ⊓ S) :=
  hA.inf_of_pos hS.1

theorem FiniteVol.mono (hA : FiniteVol A) (hS : FiniteVol S) (h : A ≤ S) :
    volR A ≤ volR S := by
  rw [← EReal.coe_le_coe_iff, hA.coe_volR, hS.coe_volR]; exact vol_mono h

theorem vol_iSup {ι : Sort*} [Nonempty ι] (A : ι → X.Part) :
    vol (⨆ i, A i) = ⨆ i, vol (A i) := by
  by_cases hX : LC X
  · exact hX.isHaar.iSup A
  · simp [vol, hX]

theorem vol_sup (A S : X.Part) : vol (A ⊔ S) = vol A ⊔ vol S := by
  simpa [iSup_bool_eq] using vol_iSup (cond · A S)

@[simp] theorem vol_neg (A : X.Part) : vol (-A) = vol A := by
  by_cases hX : LC X
  · exact hX.isHaar.neg A
  · simp [vol, hX]

/-- First padding inequality. -/
theorem vol_le (hS : vol S ≠ ⊥ ∨ h A S ≠ ⊤) :
    vol A ≤ (h A S : EReal) + vol S := by
  by_cases hX : LC X
  · exact hX.isHaar.pad hS
  · simp [vol, hX, EReal.coe_ennreal_nonneg]

theorem vol_ne_bot_of_h (hA : vol A ≠ ⊥) (hc : h A S ≠ ⊤) : vol S ≠ ⊥ :=
  (EReal.add_ne_bot_iff.mp (ne_bot_of_le_ne_bot hA (vol_le (.inr hc)))).2

theorem vol_ne_top_of_h (hS : vol S ≠ ⊤) (hc : h A S ≠ ⊤) : vol A ≠ ⊤ :=
  ne_top_of_le_ne_top (EReal.add_ne_top (by simpa using hc) hS) (vol_le (.inr hc))

theorem LC.h_ne_top (hX : LC X) (hS : vol S ≠ ⊥) (h : vol (A-S) ≠ ⊤) :
    Probe.h A S ≠ ⊤ := by
  intro e
  apply h
  refine top_unique (le_trans ?_ (hX.pad_sub _ _))
  rw [e, EReal.coe_ennreal_top, EReal.top_add_iff_ne_bot.mpr hS]

namespace Gauge.IsLC

theorem finiteVol (hB : B.IsLC) {r : ℝ} (hr : 0 < r) : FiniteVol (B.ball r) :=
  hB.isHaar.ball _ hr

theorem ball_ne_top (hB : B.IsLC) (r : ℝ) : vol (B.ball r) ≠ ⊤ :=
  vol_ne_top_mono (B.ball_mono (le_max_right 1 r))
    (hB.finiteVol (by positivity)).2

end Gauge.IsLC

theorem Gauge.vol_inf_ball (B : Gauge X) (A : X.Part) :
    vol A = ⨆ r : ℝ, vol (A ⊓ B.ball r) := by
  rw [← vol_iSup, ← inf_iSup_eq, B.exhaust, inf_top_eq]

theorem tendsto_vol_iSup {ι : Type*} [Preorder ι] [Nonempty ι] {A : ι → X.Part}
    (hA : Monotone A) :
    Tendsto (fun i => vol (A i)) atTop (𝓝 (vol (⨆ i, A i))) := by
  rw [vol_iSup]
  exact tendsto_atTop_iSup fun _ _ h => vol_mono (hA h)

theorem tendsto_vol_inf {ι : Type*} [Preorder ι] [Nonempty ι] (A : X.Part) {S : ι → X.Part}
    (hS : Monotone S) (hs : (⨆ i, S i) = ⊤) :
    Tendsto (fun i => vol (A ⊓ S i)) atTop (𝓝 (vol A)) := by
  simpa [← inf_iSup_eq, hs] using
    tendsto_vol_iSup (A := fun i => A ⊓ S i) (fun _ _ h => inf_le_inf le_rfl (hS h))

theorem Gauge.tendsto_vol_inf_ball (B : Gauge X) (A : X.Part) :
    Tendsto (fun r => vol (A ⊓ B.ball r)) atTop (𝓝 (vol A)) :=
  tendsto_vol_inf _ B.ball_mono B.exhaust

namespace Gauge.IsLC

theorem vol_eq_gain (hB : B.IsLC) (A : X.Part) :
    vol A = ⨆ U, ⨆ x : X U, ⨆ _ : A x, gain B x :=
  hB.isHaar.gain A ∅ Set.countable_empty

theorem gain_eq (hB : B.IsLC) (x : X U) {D : Set ℝ} (hD : D.Countable) :
    gain B x = gainOff B vol x D :=
  le_antisymm (hB.isHaar.gain_compare Set.countable_empty x hB _)
    (hB.isHaar.gain_compare hD x hB _)

theorem gain_indep (hB : B.IsLC) {C : Gauge X} (hC : C.IsLC) (x : X U) :
    gain B x = gain C x :=
  le_antisymm (hB.isHaar.gain_compare Set.countable_empty x hC _)
    (hC.isHaar.gain_compare Set.countable_empty x hB _)

theorem gain_restrict (hB : B.IsLC) {x : X U} (hc : A.cost x ≠ ⊤) :
    gain B x ≤ (A.cost x : EReal) + vol A :=
  hB.isHaar.gain_restrict Set.countable_empty hc

theorem gain_ne_top (hB : B.IsLC) (x : X U) : gain B x ≠ ⊤ :=
  ne_top_of_le_ne_top
    (EReal.add_ne_top (by simpa using hB.positive zero_lt_one x) (hB.ball_ne_top 1))
    (hB.gain_restrict (hB.positive zero_lt_one x))

theorem haar_iff (hB : B.IsLC) (v : X.Part → EReal) :
    IsHaar B v ↔ ∃ a, v = volAt a := by
  constructor
  · intro hv
    obtain ⟨a, ha⟩ := hB.isHaar.unique hv
    exact ⟨a, funext ha⟩
  · rintro ⟨a, rfl⟩; exact hB.isHaar.shift a

/-! ### Continuity at the origin -/

/-- For positive S, ball volumes are approximable from within by
intersection with S, at a suitable continuity ball. -/
theorem exists_ball (hB : B.IsLC) (hS : vol S ≠ ⊥) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ContinuousAt (vol ∘ B.ball) r ∧ vol (B.ball r) < vol (S ⊓ B.ball r) + ε := by
  rw [hB.vol_eq_gain] at hS
  simp [Ne, iSup_eq_bot] at hS
  obtain ⟨U, x, hx, hx'⟩ := hS
  have fin : EFin (gain B x) := ⟨hx', hB.gain_ne_top x⟩
  have h : gain B x < gain B x + ε :=
    not_le.mp fun he => hε.not_ge (by
      have : (ε : EReal) ≤ 0 := fin.add_le.mp (by simpa using he)
      exact_mod_cast this)
  conv_lhs at h => rw [hB.gain_eq x hB.isHaar.countable]
  simp only [gainOff, iInf_lt_iff, _root_.Set.mem_ofPred_eq, not_not] at h
  obtain ⟨r, hr, hc, he⟩ := h
  refine ⟨r, hr, hc, lt_of_not_ge fun hb => ?_⟩
  have hx' : (S ⊓ B.ball r).cost x ≠ ⊤ := by
    rw [Part.cost_inf hx]
    exact hB.positive hr x
  apply he.not_ge
  refine (add_le_add (hB.gain_restrict hx') le_rfl).trans ?_
  rw [Part.cost_inf hx, add_assoc]
  exact add_le_add le_rfl hb

theorem pad_ball (hB : B.IsLC) (S : X.Part) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    (h (B.ball r) S : EReal) + vol (S ⊓ B.ball t) ≤ vol (B.ball (r+t)) := by
  have h := h_anti_right (B.ball r) (inf_le_left (a := S) (b := B.ball t))
  refine (add_le_add (EReal.coe_ennreal_strictMono.monotone h) le_rfl).trans ?_
  refine (hB.lc.pad_sub _ _).trans (vol_mono ?_)
  exact (Part.sub_mono le_rfl inf_le_right).trans (by
    rw [sub_eq_add_neg, B.neg_ball]
    exact B.add_ball hr ht)

theorem tendsto_zero (hB : B.IsLC) (hS : vol S ≠ ⊥) :
    Tendsto (fun t => h (B.ball t) S) (𝓝[>] 0) (𝓝 0) := by
  rw [← EReal.tendsto_coe_ennreal, EReal.coe_ennreal_zero, tendsto_order]
  refine ⟨fun _ h => Eventually.of_forall fun _ =>
    h.trans_le (EReal.coe_ennreal_nonneg _), ?_⟩
  intro b hb
  obtain ⟨ε, hε, eb⟩ := EReal.exists_between_coe_real hb
  obtain ⟨r, hr, hc, he⟩ := hB.exists_ball hS (by exact_mod_cast hε)
  have e : Tendsto (· + r) (𝓝[>] 0) (𝓝 r) := by
    simpa using (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from
      tendsto_id.mono_left nhdsWithin_le_nhds).add_const r
  filter_upwards [self_mem_nhdsWithin, (hc.tendsto.comp e).eventually (gt_mem_nhds he)] with t ht h
  refine lt_trans (lt_of_not_ge fun hf => ?_) eb
  change 0 < t at ht
  change vol (B.ball (t+r)) < _ at h
  apply h.not_ge
  rw [add_comm]
  exact (add_le_add hf le_rfl).trans (hB.pad_ball _ ht.le hr.le)

theorem h_ball_pos (hB : B.IsLC) (hS : vol S ≠ ⊥) (t : ℝ) : h (B.ball t) S ≠ ⊤ := by
  have pos : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  obtain ⟨s, hs, he⟩ := (pos.and
    ((hB.tendsto_zero hS).eventually (gt_mem_nhds (by simp : (0:ℝ≥0∞) < ⊤)))).exists
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hB.h_ball t hs, ne_of_lt he⟩)
    (h_triangle ..)

/-! ### Exhaustion at infinity -/

/-- Arbitrarily large radii with small volume growth over a fixed step.
Otherwise the volume increments are bounded below and so add at
least linearly, contradicting sublinear capacity growth. -/
theorem flat_after (hB : B.IsLC) {r s ε : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hε : 0 < ε) :
    ∃ t ≥ s, vol (B.ball (t+r)) < vol (B.ball t) + ε := by
  by_contra! hh
  have grow (n : ℕ) : vol (B.ball s) + ((n * ε : ℝ): EReal) ≤ vol (B.ball (s+n*r)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul _ _ ε, one_mul, EReal.coe_add, ← add_assoc,
        add_mul, one_mul, ← add_assoc]
      exact (add_le_add ih le_rfl).trans (hh _ (le_add_of_nonneg_right (by positivity)))
  have ht : Tendsto (fun n : ℕ => n*r) atTop atTop := tendsto_natCast_atTop_atTop.atTop_mul_const hr
  have ht' : Tendsto (fun n : ℕ => s+n*r) atTop atTop :=
    tendsto_atTop_add_const_left _ _ ht
  obtain ⟨n, hn, h⟩ := ((ht.eventually (eventually_gt_atTop s)).and
    (ht'.eventually (hB _ hs (ε/(2*r)) (by positivity)))).exists
  have hb : (Probe.h (B.ball (s+n*r)) (B.ball s) : EReal) < (n * ε : ℝ) := by
    refine (EReal.coe_ennreal_strictMono.monotone h).trans_lt ?_
    rw [e_ofReal (by positivity), EReal.coe_lt_coe_iff, div_mul_eq_mul_div,
      div_lt_iff₀ (by positivity)]
    nlinarith [mul_lt_mul_of_pos_left hn hε]
  have hs' := hB.finiteVol hs
  apply hb.not_ge
  refine hs'.eFin.add_le.mp ((grow n).trans ?_)
  rw [add_comm (vol _)]
  exact vol_le (.inl hs'.1)

theorem flat (hB : B.IsLC) (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ t > 0, vol (B.ball (t+r)) < vol (B.ball t) + ε := by
  obtain ⟨t, ht, h⟩ := hB.flat_after (show 0 < max r 1 by positivity) zero_lt_one hε
  exact ⟨t, zero_lt_one.trans_le ht,
    (vol_mono (B.ball_mono (add_le_add le_rfl (le_max_left ..)))).trans_lt h⟩

theorem exhaustion (hB : B.IsLC) {ι : Type*} [Preorder ι] [Nonempty ι] {S : ι → X.Part}
    (hS : Monotone S) (hs : (⨆ i, S i) = ⊤) (r : ℝ) :
    Tendsto (fun i => h (B.ball r) (S i)) atTop (𝓝 0) := by
  rcases le_total r 0 with hr | hr
  · simp [B.ball_nonpos hr, tendsto_const_nhds]
  rw [← EReal.tendsto_coe_ennreal, EReal.coe_ennreal_zero, tendsto_order]
  refine ⟨fun _ h => Eventually.of_forall fun _ =>
    h.trans_le (EReal.coe_ennreal_nonneg _), ?_⟩
  intro b hb
  obtain ⟨ε, hε, eb⟩ := EReal.exists_between_coe_real hb
  obtain ⟨t, ht, he⟩ := hB.flat r (by exact_mod_cast hε)
  rw [add_comm t, add_comm (vol _)] at he
  filter_upwards [((EFin.coe ε).tendsto_add tendsto_const_nhds
    (tendsto_vol_inf (B.ball t) hS hs)).eventually (lt_mem_nhds he)] with i hi
  refine lt_trans (lt_of_not_ge fun hf => ?_) eb
  change vol (B.ball (r+t)) < _ at hi
  apply hi.not_ge
  rw [inf_comm]
  exact (add_le_add hf le_rfl).trans (hB.pad_ball _ hr ht.le)

end Gauge.IsLC

/-! ### Translated origins -/

theorem volAt_mono (a : ℝ) (h : A ≤ S) : volAt a A ≤ volAt a S :=
  add_le_add (vol_mono h) le_rfl

@[simp] theorem volAt_neg (a : ℝ) (A : X.Part) : volAt a (-A) = volAt a A := by
  simp [volAt]

theorem volAt_iSup (a : ℝ) {ι : Sort*} [Nonempty ι] (A : ι → X.Part) :
    volAt a (⨆ i, A i) = ⨆ i, volAt a (A i) := by
  simp [volAt, vol_iSup, iSup_add_real]

theorem volAt_le (a : ℝ) (hS : vol S ≠ ⊥ ∨ h A S ≠ ⊤) :
    volAt a A ≤ (h A S : EReal) + volAt a S := by
  rw [volAt, volAt, ← add_assoc]
  exact add_le_add (vol_le hS) le_rfl

theorem LC.pad_sub_volAt (hX : LC X) (a : ℝ) (A S : X.Part) :
    (h A S : EReal) + volAt a S ≤ volAt a (A-S) := by
  rw [volAt, volAt, ← add_assoc]
  exact add_le_add (hX.pad_sub A S) le_rfl

omit [P.Saturated] in
theorem zero_volAt (A : X.Part) (hA : FiniteVol A) :
    volAt (-volR A) A = 0 := by
  rw [hA.volAt_eq]; simp

omit [P.Saturated] in
theorem FiniteVol.volAt_inj (hA : FiniteVol A) {a b : ℝ} :
    volAt a A = volAt b A ↔ a = b := by
  rw [volAt, volAt, hA.eFin.add_eq, EReal.coe_eq_coe_iff]

theorem LC.volAt_inj (hX : LC X) {a b : ℝ} :
    (volAt a : X.Part → _) = volAt b ↔ a = b :=
  ⟨fun h => (hX.isLC.finiteVol zero_lt_one).volAt_inj.mp (congrFun h _), by rintro rfl; rfl⟩

theorem Gauge.IsLC.gain_volAt (hB : B.IsLC) (a : ℝ) (x : X U) {D : Set ℝ}
    (hD : D.Countable) :
    gainOff B (volAt a) x D = gain B x + a := by
  rw [hB.gain_eq x hD]
  exact gainOff_shift ..

end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
