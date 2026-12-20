module
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Cfg
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Signal

/-! Wave configurations applied to actual pulse queries. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Cfg
open scoped Quaternion

variable {G : QGroup} {ι κ : Type*}

def pulse (i : ι) (t : ℝ) : Cfg G ι → Pulse
  | .blank => 0
  | .H q => .make q t
  | .V q z => .make (q * (z i).s) (z i).t

@[simp] theorem pulse_blank (i : ι) (t : ℝ) : pulse (G := G) i t .blank = 0 := rfl

@[simp] theorem pulse_H (i : ι) (t : ℝ) (q) :
    pulse (G := G) i t (.H q) = .make q t := rfl

@[simp] theorem pulse_V (i : ι) (t : ℝ) (q) (z : ZSeq G ι) :
    pulse i t (.V q z) = .make (q * (z i).s) (z i).t := rfl

variable (x : Cfg G ι)

@[simp] theorem q_pulse (i : ι) (t : ℝ) : (x.pulse i t).q = x.actual i := by
  cases x <;> rfl

@[simp] theorem pulse_comp (f : κ → ι) (j : κ) (t : ℝ) :
    (x.comp f).pulse j t = x.pulse (f j) t := by
  cases x <;> rfl

theorem pulse_eq_of_isV (h : x.IsV) (i : ι) (t : ℝ) : x.pulse i t = x.pulse i 0 := by
  cases x with
  | blank | V => rfl
  | H => cases h

theorem pulse_eq_of_isH (U : Ultrafilter ι) (h : x.IsH) (i : ι) (t : ℝ) :
    x.pulse i t = .make (x.value U) t := by
  cases x with
  | blank => exact (Pulse.make_zero t).symm
  | H => rfl
  | V => cases h

theorem pulse_offset_bdd (a : ℝ) : ∃ b, ∀ i t, a ≤ t → b ≤ (x.pulse i t).offset := by
  have h (q : ℍ) (s c : ℝ) (hc : c ≤ s) : min 0 c ≤ (Pulse.make q s).offset := by
    by_cases hq : q = 0
    · rw [hq, Pulse.make_zero, Pulse.offset_zero]; exact min_le_left _ _
    · rw [Pulse.offset_make hq]
      exact (min_le_right _ _).trans hc
  cases x with
  | blank => exact ⟨0, fun _ _ _ => le_rfl⟩
  | H q => exact ⟨min 0 a, fun _ _ => h q _ _⟩
  | V q z =>
    obtain ⟨K, hK, hz⟩ := z.compact
    obtain ⟨c, hc⟩ := hK.bddBelow_image Z.continuous_t.continuousOn
    exact ⟨min 0 c, fun i _ _ => h _ _ _ (hc ⟨_, hz i, rfl⟩)⟩

end OAI.NumberTheory.BSD.RADCOM.C10.Cfg
