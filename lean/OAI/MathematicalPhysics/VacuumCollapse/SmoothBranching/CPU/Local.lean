module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.SoftDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetPow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.ShowStd
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Basic rules for local tests

On the calendars we frequently need

* comparison of two times within the duration of the log-time estimates,
* calculation of a frequency exponent,
* locality in the logical sense, to permit induction and other operations
  of `Ultra.Local`.

This file collects some practical rules and speed hints (for `show_local`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false

public section
noncomputable section

open scoped Ultra.Grow Ultra.LocalTactic

open Ultra Param

/-! ## Duration -/

namespace NearTime

variable [Scale] {t u v : Hy ℝ}

@[refl]
lemma refl (t : Hy ℝ) : NearTime t t := by
  simp only [NearTime, sub_self]
  ugrow []

lemma symm (h : NearTime t u) : NearTime u t := by
  unfold NearTime at *
  simpa only [neg_sub] using h.neg

lemma trans (h : NearTime t u) (g : NearTime u v) : NearTime t v := by
  unfold NearTime at *
  simpa only [sub_add_sub_cancel] using g.add h

lemma of_lim (ok : Scale.Ok) (h : Lim (u - t)) : NearTime t u :=
  h.trans ok.one_strict_L.bound

lemma of_mic {p : Hy ℝ} (ok : Scale.Ok) (h : Mic p t u) : NearTime t u := by
  have h := h.1.bound
  simp only [Real.norm_eq_abs] at h
  apply of_lim ok
  unfold Lim
  ugrow [h]

lemma bound (h : NearTime t u) (ok : Scale.Ok) : u - t ≲[sub] 1 :=
  (Budget.Bound.mono h level_le_sub).trans ok.L_sub.1

lemma moderate (h : NearTime t u) (ok : Scale.Ok) : u - t ≲[powb] 1 :=
  (h.bound ok).mono sub_le_powb

lemma alive [Clock] [ClockOK] (h : NearTime t u) (ht : Alive t) : Alive u :=
  ht.shift (h.moderate ht.ok)

end NearTime

/-! ## Frequency -/

namespace Freq

variable [Scale] {E : Type} [SeminormedAddCommGroup E]
  {r s : Hy ℝ} {k : Hy E}

lemma std (h : Freq k r) : Std YY r := h.1

lemma same (h : Freq k r) : ‖k‖ + 1 ≐[sub] hh ^ (-r) := h.2

lemma bound (h : Freq k r) : ‖k‖ ≲[sub] hh ^ (-r) := by
  ugrow [h.2.1]

lemma moderate (h : Freq k r) (ok : Scale.Ok) : ‖k‖ ≲[powb] 1 :=
  (h.bound.mono sub_le_powb).trans (ok.powb_rpow (h.std.map (-·))).1

lemma «exists» (ok : Scale.Ok) (h : ‖k‖ ≲[powb] 1) :
    ∃ r : Hy ℝ, Freq k r := by
  have hk : ‖k‖ + 1 ≐[powb] 1 := by ugrow [h]
  obtain ⟨a, ha, e⟩ := ok.exists_exponent hk
  exact ⟨-a, ha.map (-·), by simpa only [neg_neg]⟩

lemma le (h : Freq k r) (ok : Scale.Ok) (hs : Std YY s)
    (e : ‖k‖ + 1 ≲[sub] hh ^ (-s)) : Ev (r ≤ s) :=
  ((ok.rpow_le_rpow (h.std.map (-·)) (hs.map (-·))).mp
    (h.2.2.trans e)).mono neg_le_neg_iff.mp

lemma ge (h : Freq k r) (ok : Scale.Ok) (hs : Std YY s)
    (e : hh ^ (-s) ≲[sub] ‖k‖ + 1) : Ev (s ≤ r) :=
  ((ok.rpow_le_rpow (hs.map (-·)) (h.std.map (-·))).mp
    (e.trans h.2.1)).mono neg_le_neg_iff.mp

lemma nonneg (h : Freq k r) (ok : Scale.Ok) : Ev (0 ≤ r) := by
  apply h.ge ok (.const 0)
  simp only [neg_zero, Real.rpow_zero]
  ugrow []

lemma bound_iff (h : Freq k r) (ok : Scale.Ok) (hs : Std YY s)
    (hs0 : Ev (0 ≤ s)) :
    ‖k‖ ≲[sub] hh ^ (-s) ↔ Ev (r ≤ s) := by
  have e : 1 ≲[sub] hh ^ (-s) := by
    simpa only [Real.rpow_zero] using ok.rpow_le (hs0.mono neg_nonpos.mpr)
  exact ⟨fun g => h.le ok hs (g.add e), fun g =>
    h.bound.trans (ok.rpow_le (g.mono neg_le_neg))⟩

lemma unique (h : Freq k r) (ok : Scale.Ok) (g : Freq k s) :
    Ev (r = s) := by
  filter_upwards [h.le ok g.std g.2.1, g.le ok h.std h.2.1] with i a b using a.antisymm b

lemma same_norm (h : Freq k r) (ok : Scale.Ok) (hr : Ev (0 < r)) :
    ‖k‖ ≐[sub] hh ^ (-r) := by
  have e : 1 ≺[sub] hh ^ (-r) := by
    simpa only [Real.rpow_zero] using
      (ok.rpow_lt_rpow (.const 0) (h.std.map (-·))).mpr
        (hr.mono neg_lt_zero.mpr)
  ugrow [h.same, e]

lemma of_norm (ok : Scale.Ok) (hr : Std YY r) (hr0 : Ev (0 ≤ r))
    (e : ‖k‖ ≐[sub] hh ^ (-r)) : Freq k r := by
  have h : 1 ≲[sub] hh ^ (-r) := by
    simpa only [Real.rpow_zero] using ok.rpow_le (hr0.mono neg_nonpos.mpr)
  exact ⟨hr, by ugrow [e, h]⟩

lemma zero_iff : Freq k 0 ↔ ‖k‖ ≲[sub] 1 := by
  constructor
  · intro h
    simpa only [neg_zero, Real.rpow_zero] using h.bound
  · intro h
    refine ⟨.const 0, ?_⟩
    simp only [neg_zero, Real.rpow_zero]
    ugrow [h]

lemma neg (h : Freq k r) : Freq (-k) r := by
  simpa only [Freq, norm_neg]

variable {k' : Hy E}

omit [Scale] in
private lemma tri (x y : Hy E) :
    Ev (‖x‖ + 1 ≤ ‖y‖ + 1 + ‖x-y‖ ∧
        ‖y‖ + 1 ≤ ‖x‖ + 1 + ‖x-y‖) := by
  apply Ev.of_forall
  intro
  constructor <;> linarith only [abs_le.mp (abs_norm_sub_norm_le x y)]

lemma nearby (h : Freq k r) (e : ‖k'-k‖ ≲[sub] 1) : Freq k' r :=
  ⟨h.std, by ugrow [e, h.same, tri k' k]⟩

lemma perturb (h : Freq k r) (e : ‖k'-k‖ ≺[sub] hh ^ (-r)) : Freq k' r :=
  ⟨h.std, by ugrow [e, h.same, tri k' k]⟩

lemma perturb_of_bound (h : Freq k r) (ok : Scale.Ok)
    (hs : Std YY s) (e : Ev (s < r)) (b : ‖k'-k‖ ≲[sub] hh ^ (-s)) :
    Freq k' r :=
  h.perturb fun g => (ok.rpow_lt_rpow (hs.map (-·)) (h.std.map (-·))).mpr
    (e.mono neg_lt_neg) (g.trans b)

lemma congr (h : Freq k r) (g : Ev (r = s)) : Freq k s := by
  refine ⟨h.std.congr g, ?_⟩
  have e : Ev (hh ^ (-r) = hh ^ (-s)) := g.mono (congrArg fun z => hh ^ (-z))
  ugrow [h.same, e]

end Freq

/-! ## Locality rules for `show_local` -/

@[local_rule] lemma local_bound_level :
    Local YY (fun v : Hy (ℝ × ℝ) => v.1 ≲[Budget.level YY] v.2) := by
  show_local

@[local_rule] lemma local_bound_sub :
    Local YY (fun v : Hy (ℝ × ℝ × ℝ) =>
      v.2.1 ≲[@sub ⟨v.1⟩] v.2.2) := by
  show_local

@[local_rule] lemma local_bound_powb :
    Local YY (fun v : Hy (ℝ × ℝ × ℝ) =>
      v.2.1 ≲[@powb ⟨v.1⟩] v.2.2) := by
  show_local

@[local_rule] lemma local_ok :
    Local YY (fun v : Hy ℝ => @Scale.Ok ⟨v⟩) := by
  show_local

@[local_rule] lemma local_Freq {E : Type} [Norm E] :
    Local YY (fun v : Hy (ℝ × E × ℝ) =>
      letI : Scale := ⟨v.1⟩
      Freq v.2.1 v.2.2) := by
  show_local

section
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]

@[local_rule] lemma local_Mic :
    Local YY (fun v : Hy (ℝ × ℝ × E × E) =>
      letI : Scale := ⟨v.1⟩
      Mic v.2.1 v.2.2.1 v.2.2.2) := by
  show_local

@[local_rule] lemma local_Zone :
    Local YY (fun v : Hy (ℝ × ℝ × ℝ) =>
      letI : Scale := ⟨v.1⟩
      Zone v.2.1 v.2.2) := by
  show_local

@[local_rule] lemma local_RegularAt :
    Local YY (fun v : Hy (ℝ × ℝ × (ℝ → E)) =>
      letI : Scale := ⟨v.1⟩
      RegularAt v.2.1 v.2.2) := by
  show_local

@[local_rule] lemma local_Regular :
    Local YY (fun v : Hy (ℝ × (ℝ → E)) =>
      letI : Scale := ⟨v.1⟩
      Regular v.2) := by
  show_local

@[local_rule] lemma local_NearTime :
    Local YY (fun v : Hy (ℝ × ℝ × ℝ) =>
      letI : Scale := ⟨v.1⟩
      NearTime v.2.1 v.2.2) := by
  show_local

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

@[local_rule] lemma local_Jet :
    Local YY (fun v : Hy (ℝ × ℕ × ℝ × ℝ × (E → F) × E) =>
      letI : Scale := ⟨v.1⟩
      Jet v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2) := by
  show_local

@[local_rule] lemma local_Typed :
    Local YY (fun v : Hy (ℝ × ℝ × ℝ × (E → F) × E) =>
      letI : Scale := ⟨v.1⟩
      Typed v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2) := by
  show_local

end

section
variable [Clock] {E : Type} [NormedAddCommGroup E]

@[local_rule] lemma local_Late :
    Local YY (fun v : Hy ℝ =>
      Late v) := by
  show_local

@[local_rule] lemma local_Alive :
    Local YY (fun v : Hy (ℝ × ℝ) =>
      letI : Scale := ⟨v.1⟩
      Alive v.2) := by
  show_local

@[local_rule] lemma local_InCh :
    Local YY (fun v : Hy (ℝ × V 4) =>
      letI : Scale := ⟨v.1⟩
      InCh v.2) := by
  show_local

@[local_rule] lemma local_ChPath :
    Local YY (fun v : Hy (ℝ × ℝ × (ℝ → V 4 → E)) =>
      letI : Scale := ⟨v.1⟩
      ChPath v.2.1 v.2.2) := by
  show_local

variable [NormedSpace ℝ E]

@[local_rule] lemma local_Ch :
    Local YY (fun v : Hy (ℝ × ℝ × (V 4 → E)) =>
      Ch v.1 v.2.1 v.2.2) := by
  show_local

@[local_rule] lemma local_WindowJet :
    Local YY (fun v : Hy (ℝ × ℝ × ℕ × ℝ × ℝ × (V 4 → E)) =>
      letI : Scale := ⟨v.1⟩
      WindowJet v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2) := by
  show_local

@[local_rule] lemma local_DiskJet :
    Local YY (fun v : Hy (ℕ × ℝ × ℝ × (V 4 → E)) =>
      DiskJet v.1 v.2.1 v.2.2.1 v.2.2.2) := by
  show_local

@[local_rule] lemma local_Force :
    Local YY (fun v : Hy (ℝ × Fld) =>
      Force v.1 v.2) := by
  show_local

end

section
variable {n : ℕ} {E : Type} [NormedAddCommGroup E]

@[local_rule] lemma local_WFMask :
    Local YY (fun v : Hy (ℝ × ℝ × V n × (V n → ℂ)) =>
      letI : Scale := ⟨v.1⟩
      WFMask v.2.1 v.2.2.1 v.2.2.2) := by
  show_local

@[local_rule] lemma local_FoundK {𝕜 : Type} [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ]
    [NormedSpace 𝕜 E] :
    Local YY (fun v : Hy (ℝ × ℝ × (V n → E) × V n × V n × ℝ) =>
      letI : Scale := ⟨v.1⟩
      FoundK 𝕜 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2) := by
  show_local

@[local_rule] lemma local_Pays [NormedSpace ℝ E] :
    Local YY (fun v : Hy (ℝ × (V 4 → E) × V 4 × V 4 × ℝ) =>
      letI : Scale := ⟨v.1⟩
      Pays v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2) := by
  show_local

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
