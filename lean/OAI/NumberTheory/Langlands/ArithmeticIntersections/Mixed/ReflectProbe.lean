module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.StageProbe
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Epoch.LiftWire
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.PortReflection

/-!
# Probe on a regular stage by countable reflection
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith

theorem probe_of_retract [Epoch.LiftWireAPI] (R : Arith)
    [R.IsDense] [R.Trimmed] [R.Ambient] [R.DiagRet]
    (reservoir : ∀ x : ℝ, 0 < x → ∃ A : R.Bundle, A.Neutral ∧ A.rank = x) :
    Probe R := by
  intro P K m v r Q Q' w h h' f
  obtain ⟨S,φ,_,_,_,_,ret,C,p,q,nc,one,s⟩ :=
    Epoch.LiftWireAPI.uplink reservoir v r h h'
  obtain ⟨D,p',q',nd,eq,k⟩ := reflect_matching_ports ret p q nc
    (fun n => Q.slot (f n)) (fun n => Q'.slot (f n)) (fun n => s (f n))
  exact ⟨D,p',q',nd,eq.trans one,k⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
