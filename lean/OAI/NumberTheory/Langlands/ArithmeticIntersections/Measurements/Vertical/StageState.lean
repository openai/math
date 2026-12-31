module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Upgrade
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Probe.AsymLE
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.RawModel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.KitTransport
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.SupplyScalar

/-!
Bridge between state sequences and outer stages.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {N L L' : Type}


variable [Finite L]

/-- Stage over prescribed states (the setup in the upgrade theorem). -/
abbrev stateStage {U : Ultrafilter ℕ} (hU : U.toFilter ≤ atTop)
    (c : ℕ → LocalScene p N) (X : ∀ n, State (c n).D.data L) : Stage p N (.fixed L) :=
  ⟨U,id,tendsto_id.mono_left hU,c,fun n => (X n).val⟩

variable [Process] [Helpers]

theorem charge_empty_record {c : LocalScene p N} {X : State c.D.data L}
    {x : Book N} {e : Set L} {a : ℝ} :
    Charge c X.val Kit.empty {Offer.record x e} a ↔
      (c.D.record x (bitOf e)).val ≤ X.val.shift a := by
  rw [Charge.empty_iff,and_iff_right Kit.legal_record,
    total_add_record Kit.good_empty Stamp.legal_one,total_empty_one]
  constructor
  · intro h
    refine le_trans ?_ h
    exact State.val_mono (le_sup_left (b := X))
  · intro h
    simpa only [Probe.shift_mul,State.mul_self] using mul_le_mul_left h X.val

variable {U : Ultrafilter ℕ} (hU : U.toFilter ≤ atTop)
  (c : ℕ → LocalScene p N) (X : ∀ n, State (c n).D.data L)

/-- The bits held at the base world are exactly those held by the background
state sequence. -/
theorem stateStage_holds :
    (stateStage hU c X).rawData.Holds ⊥ = holds U c X := by
  ext x e
  change (∀ r : ℝ, 0 < r → ∀ᶠ n in U,
    Charge (c n) (X n).val Kit.empty {Offer.record x e} r) ↔ _
  simp only [charge_empty_record,holds,← Probe.weakLE_state]
  rfl

private theorem absurd_charge [Nonempty L] {c : LocalScene p N}
    {X : State c.D.data L} {x : Book N}
    (h : Charge c X.val Kit.empty {Offer.step c.frame x 1 2 1} 1) : False := by
  simp [Offer.step] at h
  let K : Kit c.s p N L := Kit.empty.add {⟨x,2,1⟩}
  have hg : K.Good := h.target
  have ha : Available c X.val K ⟨x,2,1⟩ := .of_mem hg (.inr rfl)
  have lo : X.val ≤ total c X.val K .one := total_empty_one.symm.le.trans total_add
  have hi : total c X.val K .one ≤ X.val.shift 1 := by
    simpa only [total_empty_one,EReal.coe_one] using h.local_bound Stamp.legal_one
  have absurd : X.val ≤ X.val.shift (-1) := by
    have drop := total_tray_loss (P := X.val) (x := x) (A := Tray.one) (d := -2)
      hg Stamp.legal_one (fun _ => by simpa using ha)
    rw [Tray.one_stamp,total_one_pair hg Stamp.legal_one] at drop
    refine lo.trans (drop.trans ((Probe.shift_mono hi le_rfl).trans ?_))
    rw [Probe.shift_shift, ← EReal.coe_one, ← EReal.coe_add, ← EReal.coe_neg]
    norm_num
  obtain ⟨l⟩ : Nonempty L := inferInstance
  exact (show (0:EReal) < 1 from zero_lt_one).not_ge (by simpa using Probe.point_mono absurd l)

theorem stateStage_proper [Nonempty L] :
    (stateStage hU c X).rawData.Proper ⊥ := by
  intro t ht
  obtain ⟨_,hr⟩ := ht 3
  obtain ⟨n,hn⟩ := (hr 2 (by norm_num) 1 1 zero_lt_one).exists
  exact absurd_charge (X := X n) hn

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
