module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Script
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.CaptureAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Venue
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.ReserveAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.ExactAddAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.VerticalSystem.TestableAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Printer.PrintedState
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template.Reserve.Testable

/-!
# Vertical system via trials
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator Literal

variable [Engine]

section

variable {p : ℕ} [Fact p.Prime] {N M α : Type} [Finite M] [Nontrivial N]
variable {P : UpgradeProgram p M} {a : Apt N} (A : Printer P a)
variable {c : LocalScene p N} {R : Template.Reserve c.frame c.reader}

private lemma trial_testable (hR : Funded c R) (m) (b) (x : α → P.R → QpBar p) :
    R.Testable (Set.range (fun j i y => y = x i j)) (fun i => A.trial c m (x i) b) := by
  let z := A.atlas.page c m
  let cash : Probe c.D.data M := Probe.scalar (-z.offset : ℝ)
  have eqn (r) : A.trial c m r b =
      total c cash (z.K.add (full c.frame (0,0) (run z.x P.polynomial r) b)) .one :=
    by rw [Printer.trial,Ticket.price,Probe.shift_eq,mul_comm]; rfl
  simp_rw [eqn]
  exact hR.test cash (A.atlas.valid c m).good (A.atlas.valid c m).live P.polynomial b x

private lemma state_testable (hR : Funded c R) (b) (x : α → P.R → QpBar p)
    (h : ∃ C : ℝ, ∀ i j, ‖x i j‖ ≤ C) :
    R.Testable (Set.range (fun j i y => y = x i j)) (fun i => (A.state c 0 (x i) b).val) := by
  obtain ⟨C,h⟩ := h
  have hg (i j) : Grade (x i j) (-C) := by
    rw [Grade,neg_neg]
    linarith [Real.add_one_le_exp C,h i j]
  simp only [Printer.state_val,Scene.vert_zero]
  refine Template.Reserve.Testable.of_approx (fun ε he => ?_)
  obtain ⟨m,k⟩ := (A.uniform (-C) b he).exists
  exact ⟨_,trial_testable A hR m b x,
    fun i => (k c (x i) (hg i)).2,
    fun i => (k c (x i) (hg i)).1⟩

end

variable [CaptureAPI]

private def printing {p : ℕ} [Fact p.Prime] {N M : Type} [Finite M] [Nontrivial N]
    (P : UpgradeProgram p M) (a : Apt N) : Printer P a :=
  ⟨(CaptureAPI.capture p a P.bit P.compact).some⟩

private def printed : Script where
  upgrade c P a := (printing P a).state c

private local instance : VerticalSystem := printed.system
private lemma printed_law : @VerticalSystem.Law printed.system where
  record_le_upgrade c P a := (printing P a).record_le_state c
  vert_upgrade c P a := (printing P a).vert_state c
  blend_upgrade c P a := (printing P a).blend_state c
  detect_upgrade hU := fun h => (printing _ _).detect_state hU h
  gap_upgrade h hd := (printing _ _).gap_state h hd


private lemma printed_resident : @ResidentAPI printed.system where
  resident_upgrade c P a := (printing P a).resident_state c

private lemma printed_venue : @VenueAPI _ printed.system where
  allows_upgrade := (printing _ _).allows_state
  permit_upgrade := (printing _ _).permit_state

/-- Upgrade script with template compatibility. -/
public theorem exists_script [FundingAPI] :
    ∃ s : Script, @VerticalSystem.Law s.system ∧ @VerticalSystem.TestableAPI s.system ∧
      @ResidentAPI s.system ∧ @VenueAPI _ s.system := by
  refine ⟨printed,printed_law,⟨?_⟩,printed_resident,printed_venue⟩
  intro p _ N _ c
  obtain ⟨R,hR⟩ := FundingAPI.funded c
  exact ⟨R,hR.law,fun P a => state_testable (printing P a) hR⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
