module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Ward.NegativeAccessor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Chamber.MistAccessor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Step.FiStep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TxnG
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Chamber.WardTrace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WardNegative
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Chamber.WardMist

/-!
# More traces

`trace_col` and `trace_row` give the positive-letter formulas.
The negative-letter counterparts are `traceNeg_col` and `traceNeg_row`.
`step_neg` gives the negative-letter column step rule.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory P2 SharedCat Log Common Hodge
open scoped ObjLinear

variable {C : Context} {W : WX C}
variable {ps : List (Cut W.T)} {x : W.I} {a b : ℝ} {τ : ℕ}

namespace Chamber

variable (h : W.Chamber ps x a b τ) (V : Primary) (p : Nat.Primes)
local notation "pTip" => h.toHolster.solid W.one_ok
local notation "qTip" => h.toHolster.solid (W.voice_ok V x b h.toHolster.light)
local notation "nTip" => h.toHolster.solid (W.negVoice_ok V x b h.toHolster.light)

lemma trace_mist (z : GJet p τ) (u : Brume p)
    (r : Vapor.ofG p a b τ z = Vapor.of p a b τ u) :
    Tray.Solid.TraceF pTip pTip (h.mist p z).coeHom
      (fun i n => ((probe% W p i n).sense.brume 1 (h.moored _) u).coeHom) := by
  rw [mist_eq]; exact h.trace_drizzle p z u r

variable (u : V.obj.ι → Brume p)

lemma trace_col (v : V.dR p) (r : Vapor.RepCol V a b τ b v u) :
    Tray.Solid.TraceF pTip qTip
      ((h.ward.jet V p).col v)
      (fun i n => (probe% W p i n).sense.puff (.ins (.plus V) x b) none (by simp)
        (h.moored _) u) := by
  exact h.trace_colRear .solo V p u v r

lemma trace_row (v : Module.Dual ℚ_[p] (V.dR p)) (r : Vapor.RepRow V a b τ b v u) :
    Tray.Solid.TraceF qTip pTip
      ((h.ward.jet V p).row v)
      (fun i n => (probe% W p i n).sense.waft (.ins (.plus V) x b) none (by simp)
        (h.moored _) u) := by
  exact h.trace_rowRear .solo V p u v r

local notation "tipS " bg:arg => h.toHolster.solid (Rear.valid bg)
local notation "tipN " bg:arg => h.toHolster.solid (Rear.negVoice_ok bg V x b h.toHolster.light)

lemma traceNeg_colRear (bg : W.Rear) (v : Module.Dual ℚ_[p] (V.dR p))
    (r : Vapor.RepRow V a b τ b v u) :
    Tray.Solid.TraceF (tipS bg) (tipN bg)
      ((h.ward.jetNegRear bg V p).col v)
      (fun i n => (probe% W p i n).sense.puff (.ins (.minus V) x b) (bg.bg i) (by simp)
        (h.moored _) u) := by
  rw [Ward.jetNegRear_eq]; exact h.trace_puff p bg (h.ward.arc_col p bg V h v) u r

lemma traceNeg_rowRear (bg : W.Rear) (v : V.dR p)
    (r : Vapor.RepCol V a b τ b v u) :
    Tray.Solid.TraceF (tipN bg) (tipS bg)
      ((h.ward.jetNegRear bg V p).row (Module.Dual.eval ℚ_[p] _ v))
      (fun i n => (probe% W p i n).sense.waft (.ins (.minus V) x b) (bg.bg i) (by simp)
        (h.moored _) u) := by
  rw [Ward.jetNegRear_eq]; exact h.trace_waft p bg (h.ward.arc_row p bg V h v) u r

lemma traceNeg_col (v : Module.Dual ℚ_[p] (V.dR p)) (r : Vapor.RepRow V a b τ b v u) :
    Tray.Solid.TraceF pTip nTip
      ((h.ward.jetNeg V p).col v)
      (fun i n => (probe% W p i n).sense.puff (.ins (.minus V) x b) none (by simp)
        (h.moored _) u) := by
  exact h.traceNeg_colRear V p u .solo v r

lemma traceNeg_row (v : V.dR p) (r : Vapor.RepCol V a b τ b v u) :
    Tray.Solid.TraceF nTip pTip
      ((h.ward.jetNeg V p).row (Module.Dual.eval ℚ_[p] _ v))
      (fun i n => (probe% W p i n).sense.waft (.ins (.minus V) x b) none (by simp)
        (h.moored _) u) := by
  exact h.traceNeg_rowRear V p u .solo v r

end Chamber
namespace Ward

variable {c : ℝ} (h : W.Ward ps x c) (V : Primary) (p : Nat.Primes)

lemma step_neg (l : Module.Dual ℚ_[p] (V.dR p))
    {U : WX C} (s : W.Step U) {rs}
    (k : U.Ward rs (s.e x) c) (m : (ps.map s.tm.cut).Perm rs) :
    (s.slotTxnG (h.orderly.blank W.one_ok (.towerPlus _ p))
      (k.orderly.blank U.one_ok _) ⟨rfl, m⟩).NatRel
    (s.slotTxnG
      (h.orderly.blank (W.negVoice_ok V x c h.toHolster.light) _)
      (k.orderly.blank (U.negVoice_ok V (s.e x) c k.toHolster.light) _) ⟨rfl, m⟩)
    ((h.jetNeg V p).col l) ((k.jetNeg V p).col l) := by
  obtain ⟨a, τ, hc, kc⟩ := h.common k
  obtain ⟨n, u, d⟩ := (Vapor.eventually_repRow V a c τ c l).exists
  have tn : (p.val ^ n : ℕ) ≠ 0 := pow_ne_zero n p.2.ne_zero
  have th := hc.traceNeg_col V p _ _ d
  have tk := kc.traceNeg_col V p _ _ d
  rw [← Nat.cast_smul_eq_nsmul ℚ_[p], Columns.col_smul, Nat.cast_smul_eq_nsmul] at th tk
  refine s.of_traceF ⟨rfl, m⟩ ⟨rfl, m⟩ tn th tk (fun i r => ?_)
  let t := probe% U p i r
  have r₁ := hc.toHolster.solid W.one_ok
  have r₂ := kc.toHolster.solid U.one_ok
  have v₁ := hc.toHolster.solid (W.negVoice_ok V x c hc.toHolster.light)
  have v₂ := kc.toHolster.solid (U.negVoice_ok V (s.e x) c kc.toHolster.light)
  exact (s.probe t).sense.tints_grow s.e (s.probe_sub t) (r₁.regSense _)
    (s.descends_probe r₁ r₂ ⟨rfl, m⟩ t)
    (s.descends_probe v₁ v₂ ⟨rfl, m⟩ t)
    (r₂.regSense _) (v₁.regSense _) (v₂.regSense _) (hc.moored _) (kc.moored _)
    ((s.probe t).sense.tints_puff ..) (t.sense.tints_puff ..)

end Ward
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
