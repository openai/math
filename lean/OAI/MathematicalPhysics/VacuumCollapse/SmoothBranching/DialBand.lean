module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Script

/-!
# A band of calibrations

For the limiting readings, the calibration procedure gives latitude
even in the initial choice of the firmware (before scripting).
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

/-- The result holds throughout some *nondegenerate rational interval*
of the κ dial (other firmware parameters fixed; period at least two bits). -/
@[expose] def DialBand (p : Firmware → Prop) : Prop :=
  ∃ f : Firmware, ∃ k : ℚ,
    2 ≤ f.P ∧ f.κ < k ∧ ∀ κ ∈ Set.Icc f.κ k, p { f with κ }

lemma DialBand.exists_long {p} (h : DialBand p) : ∃ f, 2 ≤ f.P ∧ p f :=
  let ⟨f, _, long, lt, ok⟩ := h
  ⟨f, long, ok _ ⟨le_rfl, lt.le⟩⟩

lemma DialBand.exists_of {p} (h : DialBand p) : ∃ f, p f :=
  let ⟨f, _, hp⟩ := h.exists_long
  ⟨f, hp⟩

lemma DialBand.mono {p q} (h : DialBand p) (hq : ∀ f, p f → q f) : DialBand q :=
  let ⟨f, k, long, lt, ok⟩ := h
  ⟨f, k, long, lt, fun _ hm => hq _ (ok _ hm)⟩

/-- Select a *single* p-firmware that's critical for getting a band for q. -/
lemma DialBand.focused {p} (h : DialBand p) (q : Firmware → Prop) :
    ∃ f, p f ∧ (q f → DialBand q) := by
  by_cases ht : ∃ f, p f ∧ ¬ q f
  · obtain ⟨f, hp, hn⟩ := ht
    exact ⟨f, hp, fun hq => (hn hq).elim⟩
  · obtain ⟨f, hp⟩ := h.exists_of
    exact ⟨f, hp, fun _ => h.mono fun g hg =>
      Classical.byContradiction fun hn => ht ⟨g, hg, hn⟩⟩

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
