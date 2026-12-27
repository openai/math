module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.ReadMatrices
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Tray.FiTrace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Ward.WardJet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WardBeta
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Chamber.Moorage

/-!
# Positive column and row traces

Given a representative of the Vapor column or row,
the probe white operations give the tests of the column or row operation.
See `trace_colRear` and `trace_rowRear`.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open _root_.CategoryTheory CategoryTheory P2 SharedCat Log
open scoped ObjLinear

variable {C : Context} {W : WX C}
variable {ps : List (Cut W.T)} {x : W.I} {a b : ℝ} {τ : ℕ}

namespace Chamber

variable (h : W.Chamber ps x a b τ) (r : W.Rear) (V : Primary) (p : Nat.Primes)
variable (u : V.obj.ι → Brume p)

lemma trace_rowRear (l : Module.Dual ℚ_[p] (V.dR p)) (hu : Vapor.RepRow V a b τ b l u) :
    (h.toHolster.solid (r.voice_ok V x b h.toHolster.light)).TraceF (h.toHolster.solid r.valid)
      ((h.ward.jetRear r V p).row l)
      (fun i n => (probe% W p i n).sense.waft (.ins (.plus V) x b) (r.bg i) (by simp)
        (h.moored _) u) := by
  exact h.ward.waft h p r V l u hu

lemma trace_colRear (v : V.dR p) (hu : Vapor.RepCol V a b τ b v u) :
    (h.toHolster.solid r.valid).TraceF (h.toHolster.solid (r.voice_ok V x b h.toHolster.light))
      ((h.ward.jetRear r V p).col v)
      (fun i n => (probe% W p i n).sense.puff (.ins (.plus V) x b) (r.bg i) (by simp)
        (h.moored _) u) := by
  exact h.ward.puff h p r V v u hu

end Chamber
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
