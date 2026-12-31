module

public import OAI.NumberTheory.Langlands.ExplicitBasic

/-!
# Addition of explicit data
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ExplicitData

instance : Add ExplicitData :=
  ⟨fun D E ↦ ⟨D.coeff + E.coeff, D.logQ + E.logQ, D.pos + E.pos, D.neg + E.neg⟩⟩

instance : Zero ExplicitData := ⟨⟨0,0,0,0⟩⟩

variable (D E : ExplicitData)

@[simp] lemma add_coeff : (D+E).coeff = D.coeff + E.coeff := rfl
@[simp] lemma add_logQ : (D+E).logQ = D.logQ + E.logQ := rfl
@[simp] lemma add_pos : (D+E).pos = D.pos + E.pos := rfl
@[simp] lemma add_neg : (D+E).neg = D.neg + E.neg := rfl

@[simp] lemma zero_coeff : (0 : ExplicitData).coeff = 0 := rfl
@[simp] lemma zero_logQ : (0 : ExplicitData).logQ = 0 := rfl
@[simp] lemma zero_pos : (0 : ExplicitData).pos = 0 := rfl
@[simp] lemma zero_neg : (0 : ExplicitData).neg = 0 := rfl

instance : AddCommMonoid ExplicitData where
  add_assoc _ _ _ := by apply ExplicitData.ext <;> simp [add_assoc]
  add_comm _ _ := by apply ExplicitData.ext <;> simp [add_comm]
  zero_add _ := by apply ExplicitData.ext <;> simp
  add_zero _ := by apply ExplicitData.ext <;> simp
  nsmul := nsmulRec

@[simp] lemma add_shiftSum (f : ℂ → ℂ) :
    (D+E).shiftSum f = D.shiftSum f + E.shiftSum f := by
  simp [shiftSum]
  ring

@[simp] lemma zero_shiftSum (f : ℂ → ℂ) : (0 : ExplicitData).shiftSum f = 0 := by
  simp [shiftSum]

lemma add_half {f : ℝ → ℂ} (hf : HasCompactSupport f) :
    (D+E).half f = D.half f + E.half f := by
  have e : (D+E).primeTerm f = (fun m ↦ D.primeTerm f m + E.primeTerm f m) := by
    ext m; simp [primeTerm]; ring
  simp only [half, e, (D.summable_primeTerm hf).tsum_add (E.summable_primeTerm hf),
    add_shiftSum, add_logQ, Complex.ofReal_add]
  ring

@[simp] lemma zero_half (f : ℝ → ℂ) : (0 : ExplicitData).half f = 0 := by
  simp [half, primeTerm]

lemma add_trace {f : ℝ → ℂ} (hf : HasCompactSupport f) :
    (D+E).trace f = D.trace f + E.trace f := by
  rw [trace, trace, trace, add_half D E hf, add_half, map_add]
  · ring
  exact (hf.comp_homeomorph (Homeomorph.neg ℝ)).comp_left (map_zero _)

@[simp] lemma zero_trace (f : ℝ → ℂ) : (0 : ExplicitData).trace f = 0 := by simp [trace]

end OAI.NumberTheory.Langlands.ExplicitData
