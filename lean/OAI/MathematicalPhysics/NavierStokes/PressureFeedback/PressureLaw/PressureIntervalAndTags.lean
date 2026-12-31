module

public import OAI.Analysis.AsymptoticField.Integer
public import OAI.Analysis.AsymptoticField.Tropical.Trop.Attr
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Slot
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.Analysis.AsymptoticField.Representatives
import OAI.Analysis.AsymptoticField.Growth


open OAI.Analysis AsymptoticField.SeparatedParameters
open scoped NormEstimates

open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.PressureLaw
open AsymptoticField Set
open scoped FastCol

variable [Scale]

/-! ## Phase

q = floor(N/2)/N rather than a universal half: keeps copies
of tags in successive slots disjoint also for odd N. Indeed in the
coordinate (finish − t) / mesh a tag of our slot sits near an
integer plus q, while a tag of an ancestor slot (if appearing
in our window) sits near an integer. The rescaling to our slot multiplies
by a positive integral power of N², which turns q into an integer.
-/

def phaseSeq : RepresentativeSequence ℝ := fun i => ⌊scalePower Ex.N i / 2⌋₊ / scalePower Ex.N i

omit [Scale] in
theorem phase_band_raw (n : ℝ) (hn : 6 ≤ n) :
    (⌊n / 2⌋₊ : ℝ) / n ∈ Icc (1 / 3) (1 / 2) := by
  have hn' : 0 < n := (by norm_num : (0 : ℝ) < 6).trans_le hn
  refine ⟨(le_div_iff₀ hn').mpr ?_, (div_le_iff₀ hn').mpr ?_⟩
  · linarith only [hn, Nat.lt_floor_add_one (n / 2)]
  · linarith only [Nat.floor_le (half_pos hn').le]

private theorem phase_exists : ∃ z ∈ Icc (1 / 3 : 𝓡) (1 / 2), Represents phaseSeq z :=
  (Represents.one.div (Represents.ofNat 3) (by norm_num)).capture_Icc
    (Represents.one.div (Represents.ofNat 2) two_ne_zero) <|
    (holds_le_scalePower (by norm_num [Ex.N] : 0 < Ex.N) 6).mono fun _ => phase_band_raw _

@[no_expose] def phase := phase_exists.choose

theorem represents_phase : Represents phaseSeq phase := phase_exists.choose_spec.2

theorem phase_band : phase ∈ Icc (1 / 3) (1 / 2) := phase_exists.choose_spec.1

theorem phase_pos : 0 < phase :=
  lt_of_lt_of_le (by norm_num) phase_band.1

@[trop_rule] theorem norm_phase : ‖phase‖ = 1 := by
  trop [norm_mono (by norm_num) phase_band.1, norm_mono phase_pos.le phase_band.2]

theorem phase_mul_mem : HarmonicTransfer.Nscl * phase ∈ cInt :=
  ⟨fun i => ⌊scalePower Ex.N i / 2⌋₊, ((represents_cpowN Ex.N).mul represents_phase).congr
    (holds_of_all fun i => by
      rw [phaseSeq, mul_div_cancel₀ _ (scalePower_pos ..).ne']
      exact (Int.cast_natCast _).symm)⟩

/-! ## Grid -/

variable [p : Params]

open Real (exp)

abbrev cost (q : ℚ) : ℝ := exp (p.B q)
abbrev gap (q : ℚ) : 𝓡 := cpowN (-p.B q)

abbrev peak (x : ℝ) : ℝ := exp (p.B 690 * x)

abbrev margin : 𝓡 := cpowN (-p.S 208)

/-- Real mesh includes a harmless tuning factor in [1,2]. -/
def meshSeq : RepresentativeSequence ℝ := fun i =>
  scalePower (-p.B 610) i * (1 + min 1 (max 0 (Scale.bonus i)))

private theorem mesh_exists : ∃ z ∈ Icc (gap 610) (gap 610 * 2), Represents meshSeq z :=
  (represents_cpowN _).capture_Icc ((represents_cpowN _).mul (Represents.ofNat 2)) <|
    holds_of_all fun _ => ⟨le_mul_of_one_le_right (scalePower_pos ..).le
      (le_add_of_nonneg_right (le_min zero_le_one (le_max_left ..))),
      mul_le_mul_of_nonneg_left (add_le_of_le_sub_left
        ((min_le_left ..).trans (by norm_num))) (scalePower_pos ..).le⟩

/-- Time mesh spacing for the decisions. -/
@[no_expose] def mesh := mesh_exists.choose

theorem represents_mesh : Represents meshSeq mesh := mesh_exists.choose_spec.2
theorem mesh_pos : 0 < mesh := (cpowN_pos _).trans_le mesh_exists.choose_spec.1.1

@[trop_rule] theorem norm_mesh : ‖mesh‖ = exp (-p.B 610) := by
  have h : mesh ∈ Icc (gap 610) (gap 610 * 2) := mesh_exists.choose_spec.1
  trop [norm_mono (cpowN_pos _).le h.1, norm_mono mesh_pos.le h.2]

def hand (x : 𝓡) : 𝓡 := 0.30 + x * margin

def start : 𝓡 := hand (-8)

abbrev finish : 𝓡 := Slot.last

/-- Pressure interval. -/
def span : Set 𝓡 := Icc start finish

/-- Extended on left for sensor design. -/
def wide : Set 𝓡 := Icc (hand (-12)) finish

def center (i : 𝓡) : 𝓡 := finish - mesh * (i + phase)

/-- Within valuation radius r of some lattice point (even if not a decision). -/
def Tag (t : 𝓡) (r : ℝ) : Prop :=
  ∃ i ∈ cInt, 0 ≤ i ∧ ‖t - center i‖ ≤ r

/-- Active (tagged) time. -/
def Active (t : 𝓡) : Prop :=
  hand 8 ≤ t ∧ Tag t (peak (-0.991))

/-- A decision time. -/
def Decision (t : 𝓡) : Prop :=
  hand 20 ≤ t ∧ ∃ i ∈ cInt, 0 ≤ i ∧ t = center i

/-! ## Geometry of the pressure interval -/

lemma margin_pos : 0 < margin := cpowN_pos _

lemma margin_norm_lt : ‖margin‖ < 1 :=
  (norm_cpowN _).trans_lt (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (p.S_pos _)))

lemma hand_sub (x y : 𝓡) : hand x - hand y = (x - y) * margin :=
  (add_sub_add_left_eq_sub ..).trans (sub_mul ..).symm

lemma hand_next (z : 𝓡) : hand z + margin = hand (z + 1) := by
  rw [hand, hand, add_mul, one_mul, add_assoc]

lemma hand_strictMono : StrictMono hand :=
  fun _ _ h => add_lt_add_right (mul_lt_mul_of_pos_right h margin_pos) _

lemma hand_mono : Monotone hand := hand_strictMono.monotone

variable {x y t : 𝓡}

lemma hand_zero : hand 0 = 0.30 := by rw [hand, zero_mul, add_zero]

lemma hand_near (h : ‖x‖ ≤ 1) : ‖hand x - 0.30‖ ≤ ‖margin‖ := by
  rw [hand, add_sub_cancel_left, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) h

lemma hand_bounds (h : ‖x‖ ≤ 1) : 0.299 < hand x ∧ hand x < 0.301 := by
  have ha : |hand x - 0.30| < 1 / 1000 := by
    apply col_lt (by positivity)
    rw [norm_abs_eq_norm, norm_div, norm_one, norm_ofNat_col, div_one]
    exact (hand_near h).trans_lt margin_norm_lt
  rw [abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add] at ha
  exact ⟨lt_of_eq_of_lt (by norm_num) ha.1, ha.2.trans_eq (by norm_num)⟩

lemma hand_pos (h : ‖x‖ ≤ 1) : 0 < hand x :=
  (hand_bounds h).1.trans' (by positivity)

lemma hand_lt_one (h : ‖x‖ ≤ 1) : hand x < 1 :=
  (hand_bounds h).2.trans (by norm_num)

lemma hand_lt_finish (h : ‖x‖ ≤ 1) : hand x < finish :=
  (hand_lt_one h).trans Slot.one_lt_last

lemma start_pos : 0 < start := hand_pos (by rw [norm_neg, norm_ofNat_col])
lemma start_lt_finish : start < finish := hand_lt_finish (by rw [norm_neg, norm_ofNat_col])

lemma start_span : start ∈ span := left_mem_Icc.mpr start_lt_finish.le

lemma finish_span : finish ∈ span := right_mem_Icc.mpr start_lt_finish.le

lemma span_wide : span ⊆ wide :=
  Icc_subset_Icc_left (hand_mono (by norm_num))

lemma hand_wide (l : -12 ≤ x) (h : ‖x‖ ≤ 1) : hand x ∈ wide :=
  ⟨hand_mono l, (hand_lt_finish h).le⟩

lemma start_wide : start ∈ wide := span_wide start_span
lemma finish_wide : finish ∈ wide := span_wide finish_span

lemma wide_pos (h : t ∈ wide) : 0 < t :=
  lt_of_lt_of_le (hand_pos (by rw [norm_neg, norm_ofNat_col])) h.1

lemma wide_small (h : t ∈ wide) : ‖t‖ ≤ 1 :=
  (AsymptoticField.norm_mono (wide_pos h).le h.2).trans_eq Slot.norm_last

lemma span_small (h : t ∈ span) : ‖t‖ ≤ 1 := wide_small (span_wide h)

/-- Distinct standard ticks have a full margin separation. -/
lemma hand_separated (h : ‖x - y‖ = 1) : ‖hand x - hand y‖ = ‖margin‖ := by
  rw [hand_sub, norm_mul, h, one_mul]

end PressureFeedback.PressureLaw

end

end OAI.MathematicalPhysics.NavierStokes
