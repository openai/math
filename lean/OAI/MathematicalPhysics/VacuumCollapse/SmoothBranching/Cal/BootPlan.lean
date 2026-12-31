module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteData
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cc.Pattern
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CalFocus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CodeCalendarParam
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CodeSchedule

/-!
# Boot: the optical request

The CPU design determines an optical plan before the firmware, station
or period are chosen (Cc3–5; Vb). In addition to the geometry conventions
in Hb, here we use:

* a single pattern at logic gates, except the *output normal* at
  a transfer gate is scaled by the year wavelength ratio: then
  dividing the phase by **next year** wavelength recovers the
  intended resonance;
* a choice of pattern at each write gate depending on which real TT
  component we are writing.

A fixed bank of patterns works across the ultrapower. The rest
of the plan (including the number of gates, etc.) varies. This assembles
into the hardware construction in `Cal`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra Code

class BootPlan where
  plan : Hy Plan
  bank : Cc.Bank

open BootPlan

class BootPlanOK [BootPlan] : Prop where
  std : Std Param.YY plan
  good : Ev (plan.design.Good plan.circuit Param.Λ)
  J : Ev (plan.design.J = Param.J)
  patterns : bank.Good
  reserve : Ev (∀ g ∈ plan.circuit.emitters, ∀ i,
    LinearIndependent ℝ (Function.update (fun j => plan.design.phase g (some j)) i
      (plan.design.phase g none)))

open CPU

def gateAxis [WriterMap] : Hy (Gate → Fin 2) :=
  fun g => (Function.invFun (writeGate g.bank) g).2.1

def gateKey [WriterMap] : Hy (Gate → Option (Fin 2)) :=
  fun g => if g.kind = .write then some (gateAxis g) else none

def gatePattern [BootPlan] [WriterMap] : Hy (Gate → Cc.Pattern) :=
  fun g => bank (gateKey g)

/-- Output wavelength ratio at a logic gate (also say 1 at a write gate). -/
def gateJump : Hy (Gate → ℝ) :=
  fun g => if g.kind = .transfer then ((2 : ℝ) ^ (Param.bY * 256))⁻¹ else 1

/-- Momentum scaling used only for output. -/
def phaseRatio : Hy (Gate → Option (Fin 4) → ℝ) :=
  fun g i => if i = none then gateJump g else 1

class BootSpecs [BootPlan] [Built] [WriterMap] : Prop where
  circuit : Ev (plan.circuit = CPU.circuit)
  phase : Ev (∀ g i,
    plan.design.phase g i = phaseRatio g i • (gatePattern g).phase i)
  gap : Ev (plan.design.gap = Param.ι ^ 2)
  rate : Ev (plan.design.rate = fun n =>
    (1 + Param.t - layout.gain Param.volts n - 2 * Param.ι) / Param.t)
  target : Ev (plan.design.target = fun e =>
    Focus.poly { D := Param.D, m := Param.apM (layout.lens e) })

lemma gateJump_pos [UIdx] (g : Gate) : 0 < gateJump g := by
  unfold gateJump
  split
  · exact inv_pos.mpr (pow_pos zero_lt_two _)
  · exact zero_lt_one

lemma phaseRatio_pos [UIdx] (g : Gate) (i) : 0 < phaseRatio g i := by
  unfold phaseRatio
  split
  · exact gateJump_pos g
  · exact zero_lt_one

lemma gateJump_eq [Device] [UIdx] (g : Gate) (y : ℕ) :
    gateJump g = Param.cal.h (g.nextY y) / Param.cal.h y := by
  unfold gateJump Gate.nextY
  split
  · rw [Calendar.h_add, mul_div_cancel_left₀ _ (Param.cal.h_pos y).ne']
    rw [Calendar.h, Calendar.H, Calendar.base_eq, Calendar.level, mul_one,
      Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
    rfl
  · exact (div_self (Param.cal.h_pos y).ne').symm

lemma std_gateJump : Std Param.YY gateJump := by
  unfold gateJump
  ustd [Param.std_bY.mono (by decide)]

lemma std_phaseRatio : Std Param.YY phaseRatio := by
  unfold phaseRatio
  ustd [std_gateJump]

section

variable [WriterMap]

lemma gateKey_of_write [UIdx] (g : Gate) (h : g.kind = .write) :
    gateKey g = some (gateAxis g) :=
  ite_eq_left h

lemma gateKey_of_emits [UIdx] (g : Gate) (h : g.Emits) :
    gateKey g = none :=
  ite_eq_right h

lemma gateKey_isSome [UIdx] (g : Gate) :
    (gateKey g).isSome = decide (g.kind = .write) := by
  by_cases h : g.kind = .write <;> simp [gateKey, h]

lemma gatePattern_good [BootPlan] [BootPlanOK] [UIdx] (g : Gate) :
    (gatePattern g).Good (decide (g.kind = .write)) := by
  rw [← gateKey_isSome]
  exact BootPlanOK.patterns _

variable [Built] [WriterOK]

lemma gateAxis_writeGate :
    Ev (∀ b w, gateAxis (writeGate b w) = w.2.1) := by
  filter_upwards [WriterOK.valid] with i h b w
  rw [gateAxis, h.bank, Function.leftInverse_invFun (h.inj b) w]

lemma gateKey_writeGate :
    Ev (∀ b w, gateKey (writeGate b w) = some w.2.1) := by
  filter_upwards [WriterOK.valid, gateAxis_writeGate] with i h k b w
  rw [gateKey_of_write _ (h.kind b w), k]

lemma std_gateAxis : Std Param.YY gateAxis := by
  unfold gateAxis
  ustd [WriterOK.std_write]

lemma std_gateKey : Std Param.YY gateKey := by
  unfold gateKey
  ustd [std_gateAxis]

lemma std_gatePattern [BootPlan] : Std Param.YY gatePattern := by
  unfold gatePattern
  ustd [std_gateKey]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal
