module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyKmanBridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Motif.Arithmetic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKPolar
import Mathlib.Tactic.ScopedNS
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMerge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.WaveTrig

/-!
# Tapering and folding

Reflecting synthesis. Here we finish the grid laws, in particular
slow variation of the route parameter and the averaging facts.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Motif

set_option autoImplicit false

noncomputable section

section
open scoped ZoomCalc.ZMerge
open ZoomCalc Angle Arithmetic

namespace Folds

/-! ## Flat taper

Very small additive changes of input make very small **relative**
changes of the output; this is for keeping a site nearly frozen even
through the start of an excursion.
-/

section
variable [Zoom] {a s : K} {p : ℝ}

theorem exp_sub_one (h : High 0 s) (hp : Price p s) :
    Price p (s.exp - 1) := by
  have h₁ : s ≤ s.exp - 1 :=
    le_sub_iff_add_le.mpr (K.add_one_le_exp h.expOK)
  have h₂ : s.exp - 1 ≤ s/(1-s) := by
    apply (le_div_iff₀ (by zprice +sign [h])).mpr
    have hh := mul_le_mul_of_nonneg_left (K.add_one_le_exp h.neg.expOK)
      (K.exp_nonneg h.expOK)
    rw [← K.exp_add h.expOK h.neg.expOK, add_neg_cancel, K.exp_zero, neg_add_eq_sub] at hh
    rwa [sub_mul, one_mul, sub_le_iff_le_add, add_sub_cancel]
  zprice +sign [h₁, h₂, hp, h]

theorem glue_relative (a : K) (h : High 0 s) (hp : Price p s) :
    ∃ w, Price p w ∧ K.flatGlue (a+s) = a.flatGlue * (1+w) := by
  by_cases ha : High 0 a
  · refine ⟨0, Price.zero, ?_⟩
    rw [K.flatGlue_small ha, K.flatGlue_small (ha.add h), zero_mul]
  change Low 0 a at ha
  rcases lt_or_ge 0 a with ha' | ha'
  · have hb : 0 < a+s := by zprice +sign [h, ha, ha']
    let u := a⁻¹ - (a+s)⁻¹
    have hu : u = s/(a*(a+s)) := by
      unfold u
      rw [inv_sub_inv ha'.ne' hb.ne', add_sub_cancel_left]
    have hu' : High 0 u := by zprice [hu, h, ha]
    refine ⟨_, exp_sub_one hu' (by zprice [hu, h, hp, ha]), ?_⟩

    have ok : ExpOK (-a⁻¹) := .of_nonpos (neg_nonpos.mpr (inv_nonneg.mpr ha'.le))
    rw [add_sub_cancel, K.flatGlue_pos_case ha', K.flatGlue_pos_case hb,
      ← K.exp_add ok hu'.expOK]
    unfold u
    rw [← add_sub_assoc, neg_add_cancel, zero_sub]
  · have hb : a+s ≤ 0 := by zprice +sign [h, ha, ha']
    refine ⟨0, Price.zero, ?_⟩
    rw [K.flatGlue_zero ha', K.flatGlue_zero hb, zero_mul]

private theorem ratio {A B X Y u v : K}
    (hx : X = A*(1+u)) (hy : Y = B*(1+v)) (hn : A+B ≠ 0) (hm : X+Y ≠ 0) :
    X/(X+Y) = A/(A+B) * (1 + (u-v)*B/(X+Y)) := by
  rw [one_add_div hm, div_mul_div_comm, ← div_div]
  congr 1
  rw [eq_div_iff hn, hx, hy]
  ring

theorem relative (h : High 0 s) (hp : Price p s) :
    ∃ w, Price p w ∧ K.smoothTransition (a+s) = a.smoothTransition * (1+w) := by
  obtain ⟨u, hu, hx⟩ := glue_relative a h hp
  obtain ⟨v, hv, hy⟩ := glue_relative (1-a) h.neg hp.neg
  rw [← sub_eq_add_neg, sub_sub] at hy
  have hm := Low.glue_denom (a+s)
  refine ⟨_, ?_, ratio hx hy (Low.glue_denom a).ne_zero hm.ne_zero⟩
  zprice [hu, hv, Price.flatGlue (1-a), hm]

theorem taper_level (hp : 0 < p) :
    ∃ x, x ∈ Set.Icc 0 1 ∧ ExactPrice p (K.smoothTransition x) := by
  let x := (K.real p * K.logSize)⁻¹
  have h : 1 ≤ K.real p * K.logSize := by
    have hp' : 0 < K.real p := by simpa using K.real_strictMono hp
    apply (div_le_iff₀' hp').mp
    simpa only [map_div₀, map_one] using (K.real_lt_logSize (1/p)).le
  have pos : 0 < x := inv_pos.mpr (zero_lt_one.trans_le h)
  refine ⟨x, ⟨pos.le, inv_le_one_of_one_le₀ h⟩, ?_⟩
  have num : x.flatGlue = mon p := by
    rw [K.flatGlue_pos_case pos]
    unfold x
    rw [inv_inv, ← neg_mul, ← K.log_mon, K.exp_log (mon_pos _)]
  unfold K.smoothTransition
  zprice [num, Low.glue_denom x, Price.flatGlue x, Price.flatGlue (1-x)]

end

variable [Request] [Design] [Block]

/-! ## Playing the taper

When `t i` is active, the whole playing window stays in the sector.
We can measure the inset to a fixed end (using saturation of the taper).
Thus a single Arc of a flat taper works.

As the resulting values are also active, if `t i` is *not* active, it
follows that zero plays the window.
-/

section
open scoped ZoomCalc.KGrow
variable [Loom] [Script] [ScriptOK] {i : Site}

open Script ZoomCalc.K.smoothTransition

theorem t_zero : t 0 = 0 :=
  (ScriptOK.home 0 (.inl (mon_pos _).le)).2

theorem ordinary (h : t i ≠ 0) : i ≠ 0 := by
  rintro rfl
  exact h t_zero

theorem scale_gt (hi : i ≠ 0) : 1 < scale i := by
  zprice +sign [ScriptOK.scale_large i hi]

theorem scale_pos (hi : i ≠ 0) : 0 < scale i :=
  zero_lt_one.trans (scale_gt hi)

theorem off (hi : i ≠ 0) (h : inset i ≤ scale i) : t i = 0 :=
  zero_of_nonpos (sub_nonpos.mpr ((div_le_one (scale_pos hi)).mpr h))

theorem on (hi : i ≠ 0) (h : 2*scale i ≤ inset i) : t i = 1 :=
  one_of_one_le (le_sub_iff_add_le.mpr (one_add_one_eq_two (R := K) ▸
    (le_div_iff₀ (scale_pos hi)).mpr h))

theorem active_inset (ht : t i ≠ 0) : scale i < inset i :=
  not_le.mp fun h => ht (off (ordinary ht) h)

theorem active_window (ht : t i ≠ 0) {n : K} (hn : IntK n) (h : |n| ≤ scale i) :
    t (i.offset n) =
      K.smoothTransition (min (run i + n) (hi i - i - n) / scale i - 1) := by
  have hm := lt_min_iff.mp (active_inset ht)
  have hl : lo i ≤ i+n := by
    have hh : -n ≤ (i : K) - lo i := ((neg_le_abs _).trans h).trans hm.1.le
    exact neg_le_sub_iff_le_add.mp hh
  have hu : (i : K)+n ≤ hi i :=
    le_sub_iff_add_le'.mp (((le_abs_self _).trans h).trans hm.2.le)
  obtain ⟨hp, -, -, hN⟩ := ScriptOK.sector i (ordinary ht)
  have v : (i.offset n : K) = i+n :=
    val_pick (i.int.add hn) (hp.le.trans hl) (hu.trans hN)
  obtain ⟨h₁, h₂, h₃, -⟩ := ScriptOK.sector_fixed i (i.offset n) (ordinary ht)
    (hl.trans v.ge) (v.le.trans hu)
  rw [t, inset, run, h₁, h₂, h₃, v, ← sub_sub, add_sub_right_comm]
  rfl

omit [Loom] [Script] [ScriptOK] in
private theorem saturated {a b s : K} (hp : 0 < s) (h : 2*s ≤ b) :
    K.smoothTransition (min a b / s - 1) = K.smoothTransition (a / s - 1) := by
  rcases le_total a b with hab | hab
  · rw [min_eq_left hab]
  have one {x : K} (hx : 2*s ≤ x) : K.smoothTransition (x/s-1) = 1 := by
    apply one_of_one_le
    rwa [le_sub_iff_add_le, one_add_one_eq_two, le_div_iff₀ hp]
  rw [min_eq_right hab, one h, one (h.trans hab)]

theorem active_end (ht : t i ≠ 0) :
    ∃ d e, Price 0 (e : K) ∧ ∀ n, IntK n → High (-(0.94 * Jj)) n →
      t (i.offset n) = K.smoothTransition ((d + e*n) / scale i - 1) := by
  have ho := ordinary ht
  have small {n : K} (h : High (-(0.94 * Jj)) n) : |n| ≤ scale i := by
    zprice +sign [h, ScriptOK.scale_large i ho]
  have sum : 6 * scale i ≤ run i + (hi i - i) := by
    unfold run
    kgrow [scale_gt ho, ScriptOK.sector_length i ho]
  rcases le_total (run i) (hi i - i) with l | l
  · refine ⟨run i, 1, Price.one, fun n hn h => ?_⟩
    rw [active_window ht hn (small h), one_mul]
    exact saturated (scale_pos ho) (by kgrow [sum, l, small h])
  · refine ⟨hi i - i, -1, Price.one.neg, fun n hn h => ?_⟩
    rw [active_window ht hn (small h), neg_one_mul, ← sub_eq_add_neg, min_comm]
    exact saturated (scale_pos ho) (by kgrow [sum, l, small h])

private abbrev Played (i : Site) : Prop :=
  ∃ g, Arc g ∧ PlaySamples (0.94 * Jj) (fun n => t (i.offset n)) g ∧
    (∀ x, g x ∈ Set.Icc 0 1) ∧
    ∀ x ∈ delta, ∃ w : K, Price (0.009 * Jj) w ∧ g x = t i * (1+w)

section
variable [ElemTheory]

theorem played_active (ht : t i ≠ 0) : Played i := by
  obtain ⟨d,e,he,win⟩ := active_end ht
  let a := d / scale i - 1
  let b := e / mon (0.94*Jj) / scale i
  have base : t i = K.smoothTransition a := by simpa [a] using win 0 .zero .zero
  have hb : Price (0.009*Jj) b := by
    unfold b
    zprice +sign [he, ScriptOK.scale_large i (ordinary ht)]
  refine ⟨fun x => K.smoothTransition (a + b*x), ?_, ?_, fun _ => ⟨nonneg _, le_one _⟩, ?_⟩
  · refine Arc.smoothTransition (.add (.const _) (.mul (.const _) .id)) (fun x h => ?_)
    rw [mul_zero, add_zero, add_sub_cancel_left]
    zprice [h, hb]
  · intro n hn h
    beta_reduce
    rw [win n hn h, add_div, add_sub_right_comm]
    unfold b
    rw [div_mul_eq_mul_div, ← mul_assoc, div_mul_cancel₀ _ (mon_pos _).ne']
  · intro x h
    rw [base]
    exact relative (by zprice [h, hb]) (by zprice [h, hb])

theorem plays_t (i : Site) : Played i := by
  by_cases ht : t i = 0
  · refine ⟨fun _ => 0, .const _, ?_, fun _ => ⟨le_rfl, zero_le_one⟩,
      fun _ _ => ⟨_, Price.zero, by rw [ht, zero_mul]⟩⟩
    intro n hn h
    symm
    by_contra ha
    change t (i.offset n) ≠ 0 at ha
    have val : (i.offset n : K) = i+n := by
      have ho := ordinary ha
      unfold Site.offset Site.pick at ho ⊢
      split
      · rfl
      · exact (ho (dite_eq_right ‹_›)).elim
    have back : (i.offset n).offset (-n) = i := by
      rw [Site.offset, val, add_neg_cancel_right, Site.pick_val]
    obtain ⟨g, -, hw, -, rel⟩ := played_active ha
    obtain ⟨w, hp, he⟩ := rel (mon (0.94*Jj)*(-n)) (by zprice [h])
    rw [hw _ hn.neg h.neg] at he
    beta_reduce at he
    rw [back, ht] at he
    exact mul_ne_zero ha (by zprice [hp]) he.symm
  · exact played_active ht

end

/-! ## Slots and end buffers -/

theorem front {x : K} (hx : IntK x) (hp : 0 ≤ x) (hle : x ≤ leg) :
    ∃ i, t i = 0 ∧ (i : K) = 1+x := by
  have hm := zero_chanZ (e := a₁) (by price [])
  have h : x ∈ runZ.set :=
    Digit.mem ⟨runLength_int, hx, hp, hle.trans_lt
      (lt_mul_of_one_lt_left leg_pos (by norm_num))⟩
  obtain ⟨hr, -, hs, -, hroom, -⟩ := ScriptOK.slot .first _ _ _ _ zero_copyZ hm zero_pitchZ h
  refine ⟨_, off (selected_of_room hroom).ne_zero
    ((min_le_left ..).trans (hr.trans_le (hle.trans_eq hs.symm))), ?_⟩
  rw [slot_value _ zero_copyZ hm zero_pitchZ h]
  simp [slotLeft, roomCode]

theorem active_far (ht : t i ≠ 0) :
    mon (-Jj + c 69) ≤ (i : K) ∧ mon (-Jj + c 69) ≤ Loom.N - i := by
  have h : mon (-Jj + c 69) ≤ leg := by zprice +sign [leg_exact, leg_pos]
  refine ⟨h.trans (not_lt.mp ?_), h.trans (not_lt.mp ?_)⟩
  · intro hn
    have d := site_digit (ordinary ht)
    obtain ⟨j, hz, hj⟩ := front d.int d.nonneg ((sub_one_lt _).trans hn).le
    rw [add_sub_cancel] at hj
    exact ht ((Site.ext hj) ▸ hz)
  · intro hn
    obtain ⟨j, hz, hj⟩ := front (Loom.N_int.sub i.int) (sub_nonneg.mpr i.le_N) hn.le
    exact ht ((ScriptOK.palindrome i j
      (by rw [hj, add_left_comm, add_sub_cancel, add_comm])).2.trans hz)

theorem rise {e : ℝ} {c : Room} (h : Selected e c i) (hle : run i ≤ 4*leg) :
    t i = K.smoothTransition (run i / leg - 1) := by
  rw [t, h.inset_eq, min_eq_left, h.scale_eq]
  have h₁ := scale_gt h.ne_zero
  rw [h.scale_eq] at h₁
  kgrow [hle, h₁]

theorem plateau {e : ℝ} {c : Room} (h : Selected e c i)
    (hl : 2*leg ≤ run i) (hu : run i < 8*leg) :
    t i = 1 := by
  apply on h.ne_zero
  rw [h.inset_eq, h.scale_eq]
  refine le_min hl ?_
  kgrow [(run_intK i).add_one_le (.mul (intK_num _) leg_int) hu]

end

/-! ## Spin harmonics -/

section
variable [IntegrationTheory] {k : K}

theorem no_sine (hk : IntK k) (hn : k ≠ 0) (hlt : |k| < turnPeriod) (b : K) :
    (∫ᶻ a, K.sin (k * spin a + b) ∂spinZ) = 0 := by
  apply mul_left_cancel₀ turnPeriod_pos.ne'
  rw [spinGrid_mul, mul_zero]
  refine (integralZ_congr ?_).trans (grid_sin turnPeriod_int hk hn hlt b)
  intro a _
  beta_reduce
  rw [spin, div_mul_eq_mul_div, ← mul_div_assoc, ← mul_assoc, mul_comm k]

private theorem first_mode (b : K) :
    (∫ᶻ a, K.sin (spin a + b) ∂spinZ) = 0 := by
  simpa only [one_mul] using no_sine .one one_ne_zero
    (by zprice +sign [turnPeriod_exact, turnPeriod_pos]) b

private theorem second_mode (b : K) :
    (∫ᶻ a, K.sin (2 * spin a + b) ∂spinZ) = 0 :=
  no_sine (intK_num _) (by norm_num)
    (by zprice +sign [turnPeriod_exact, turnPeriod_pos]) b

private theorem second_cos :
    (∫ᶻ a, K.cos (2 * spin a) ∂spinZ) = 0 := by
  simpa only [K.sin_add_pi_div_two] using second_mode (K.pi/2)

theorem spin_sin : (∫ᶻ a, K.sin (spin a) ∂spinZ) = 0 := by
  simpa only [add_zero] using first_mode 0

theorem spin_cos : (∫ᶻ a, K.cos (spin a) ∂spinZ) = 0 := by
  simpa only [K.sin_add_pi_div_two] using first_mode (K.pi/2)

theorem spin_sin_sq : (∫ᶻ a, (K.sin (spin a))^2 ∂spinZ) = 1/2 := by
  rw [eq_div_iff two_ne_zero, mul_comm, eq_comm, ← sub_eq_zero, ← second_cos]
  zmerge spinZ with spinZ_mass
  intro a _
  rw [K.cos_two_mul']

theorem spin_cos_sq : (∫ᶻ a, (K.cos (spin a))^2 ∂spinZ) = 1/2 := by
  rw [← spin_sin_sq, ← sub_eq_zero, ← second_cos]
  zmerge spinZ
  intro a _
  rw [K.cos_two_mul]

theorem spin_sin_cos : (∫ᶻ a, K.sin (spin a) * K.cos (spin a) ∂spinZ) = 0 := by
  apply mul_left_cancel₀ two_ne_zero
  rw [mul_zero, ← second_mode 0]
  zmerge spinZ
  intro a _
  rw [add_zero, K.sin_two_mul, mul_assoc]

end

end Folds
namespace Folds
open scoped ZoomCalc.ZRead

/-! ## Rotations and spherical averages -/

attribute [local zread] Reads.ks3_inv Reads.ks2_rotate Reads.ks3_az ZMerge.reads_sum

public section
variable [Zoom]

theorem az_add (a b : K) : KS3.az (a+b) = KS3.az a * KS3.az b := by
  simp only [← KS3.exp_az, add_div, KS3.exp_add_smul]

theorem az_inv (a : K) : (KS3.az a)⁻¹ = KS3.az (-a) := by
  simp only [← KS3.exp_az, neg_div, neg_smul, KS3.exp_neg]

theorem rotate_mul (p q : KS3) (x : KS2) :
    KS2.rotate (p*q) x = KS2.rotate p (KS2.rotate q x) :=
  let hp := Reads.rep p
  let hq := Reads.rep q
  let hx := Reads.rep x
  ((hp.mul hq).ks2_rotate hx).eq (hp.ks2_rotate (hq.ks2_rotate hx))
    (.of_forall (S2.rotate_mul ..))

theorem rot_period (a : K) {z : K} (hz : IntK z) (x : KS2) :
    KS2.rotate (KS3.az (a+2*K.pi*z))⁻¹ x = KS2.rotate (KS3.az a)⁻¹ x := by
  rw [az_inv, az_inv, neg_add, mul_comm _ z, ← neg_mul]
  apply Subtype.ext
  simp only [KS2.rotate, KS3.az_matrix, K.cos_add_int_mul_two_pi _ hz.neg,
    K.sin_add_int_mul_two_pi _ hz.neg]

theorem kProb_rotate [KBridgeTheory] {f : KS2 → K} (hf : Lifts f) (q : KS3) :
    (∫ᶻ x, f (KS2.rotate q x) ∂kProb2) = integralZ kProb2 f := by
  rw [kProb_integral, kProb_integral hf, kArea2_rotate _ hf]
  zread [hf]

theorem price_avg {A R : Type} [GenericTheory] [Reps A R]
    {μ : MeasureZ A} [μ.Finite] (hm : μ.mass = 1)
    {p : ℝ} {f : A → K} (hf : LiftsOn f μ.set) (hp : ∀ x ∈ μ.set, Price p (f x)) :
    Price p (integralZ μ f) :=
  zero_add p ▸ price_integralZ_finite (hm ▸ Price.one) hf hp

end

theorem price_nc [Zoom] [KBridgeTheory] [GenericTheory] {f g : KS2 → K} {p : ℝ}
    (hf : Lifts f) (hg : Lifts g) (h : ∃ b : K, ∀ x, Price p (f x - g x - b)) :
    Price p (nc f - nc g) := by
  obtain ⟨b,hb⟩ := h
  rw [price_pi_iff]
  intro x
  rw [Pi.sub_apply, nc, nc]
  zmerge kProb2 with kProb_mass 2
  refine price_avg (kProb_mass 2) (by zread [hf, hg]) ?_
  intro y _
  rw [sub_sub_sub_comm, ← sub_sub_sub_cancel_right _ _ b]
  exact (hb x).sub (hb y)

/-! ## Folding -/

variable [Request] [Design] [Block] [IntegrationTheory]

section
variable {f : KS2 → K}

theorem unfold_axial (hf : KS2.Axial f) : fold f = f := by
  funext x
  rw [fold]
  zmerge spinZ with spinZ_mass
  intro a _
  rw [az_inv]
  exact hf _ _

variable [GenericTheory]

theorem lifts_fold (hf : Lifts f) : Lifts (fold f) := by
  unfold fold
  zread [hf, lifts_spin]

theorem price_fold {p : ℝ} (hf : Lifts f) (hp : Price p f) : Price p (fold f) :=
  price_pi_iff.mpr fun _ => price_avg spinZ_mass (by zread [hf, lifts_spin])
    (fun _ _ => price_pi_iff.mp hp _)

theorem fold_spin {a : K} (hf : Lifts f) (ha : IntK a) :
    fold (fun x => f (KS2.rotate (KS3.az (spin a))⁻¹ x)) = fold f := by
  funext x
  unfold fold
  refine (integralZ_congr ?_).trans (spin_shift ha (by zread [hf, lifts_spin]))
  intro b _
  beta_reduce
  obtain ⟨z,hz,he⟩ := spin_rem (a+b)
  rw [he, rot_period _ hz, add_comm, spin_add, az_add, mul_inv_rev, rotate_mul]

theorem fold_turn {n : K} (hf : Lifts f) (hn : IntK n) :
    fold (fun x => f (KS2.rotate (KS3.az (turnStep*n))⁻¹ x)) = fold f := by
  refine (congrArg fold ?_).trans (fold_spin hf (spin_digit (az_mem hn)).int)
  funext x
  obtain ⟨z,hz,he⟩ := spin_az n
  rw [he, rot_period _ hz]

theorem fold_nc [KBridgeTheory] (hf : Lifts f) : fold (nc f) = nc (fold f) := by
  funext x
  unfold nc fold
  rw [integralZ_swap_finite]
  · zmerge spinZ
    intro a _
    rw [kProb_rotate hf]
  · unfold Function.uncurry
    zread [hf, lifts_spin]

end

/-! ## Intra averages -/

section
variable [GenericTheory] [Loom] {f : Site → KS2 → K} {r : K}

theorem lifts_intra (hf : Lifts (fun p : Site × KS2 => f p.1 p.2)) :
    LiftsOn (fun p => intraAvg f p.1 p.2) (copyZ.set ×ˢ Set.univ) := by
  unfold intraAvg copyMean
  simp only [div_eq_mul_inv]
  zread [hf, lifts_cell]
  exact fun _ hp _ hj => ⟨hp.1, hj⟩

theorem fold_intra (hf : Lifts (fun p : Site × KS2 => f p.1 p.2))
    (hr : r ∈ copyZ.set) :
    fold (intraAvg f r) = intraAvg (fun i => fold (f i)) r := by
  funext x
  unfold intraAvg copyMean fold
  simp only [div_eq_mul_inv, integralZ_mul_const]
  rw [integralZ_swap_finite]
  unfold Function.uncurry
  zread [hf, lifts_cell, lifts_spin]
  exact fun _ h => ⟨hr, h.2⟩

theorem nc_intra [KBridgeTheory] (hf : Lifts (fun p : Site × KS2 => f p.1 p.2))
    (hr : r ∈ copyZ.set) :
    nc (intraAvg f r) = intraAvgNC f r := by
  funext x
  unfold intraAvgNC nc intraAvg copyMean
  simp only [div_eq_mul_inv, integralZ_mul_const, integralZ_sub, sub_mul]
  rw [integralZ_swap_finite]
  unfold Function.uncurry
  zread [hf, lifts_cell]
  exact fun _ h => ⟨hr, h.2⟩

end

end Folds

/-! ## Assembly -/

open Folds

public theorem gridLaw [Request] [Design] [Block] [Loom] [SiteTheory] [KBridgeTheory]
    [ElemTheory] [IntegrationTheory] [GenericTheory] : GridLaw where
  cell_val := cell_val
  cell_ne := cell_ne
  copy_cell := copy_cell
  local_cell := local_cell
  copy_mem := copy_mem
  local_mem := local_mem
  cell_local _ := cell_local _
  slot_intra c := slot_intra c
  lifts_copy := lifts_copy
  lifts_cell := lifts_cell
  lifts_slot := lifts_slot
  site_sum := site_sum
  slot_sum := slot_sum
  donor_node := donor_node
  donor_patch := donor_patch
  donor_mass := donor_mass
  az_mem := az_mem
  lifts_az := lifts_az
  spin_az _ := spin_az _
  spin_sin := spin_sin
  spin_cos := spin_cos
  spin_sin_sq := spin_sin_sq
  spin_cos_sq := spin_cos_sq
  spin_sin_cos := spin_sin_cos
  spin_sum := spin_sum
  relative := relative
  taper_level := taper_level
  active_far := active_far
  rise := rise
  plateau := plateau
  plays_t := plays_t
  lifts_fold := lifts_fold
  price_fold := price_fold
  unfold_axial := unfold_axial
  fold_spin := fold_spin
  fold_turn := fold_turn
  fold_nc := fold_nc
  lifts_intra := lifts_intra
  fold_intra := fold_intra
  nc_intra := nc_intra
  price_nc := price_nc

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Motif.gridLaw

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Motif
