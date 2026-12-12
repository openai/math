module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.TubeLiftLog
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.Deck
import Mathlib.Algebra.Ring.Periodic

/-!
# Shift well-defined in marking
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate Analytic
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator

open Spec AG
variable {s : PureDomain} {V : PeriodQuotient s} {I : Type} [DecidableEq I] [Fintype I]

namespace TubeLift

variable (t : TubeLift V I)

def mode (d : s.D) (w : I → ℂ) : Mat s.n :=
  s.r (V.deck (t.f w) d) * shift t.N w

lemma mode_smul {g} (hg : g ∈ V.Γ) (d) (w) :
    t.mode (g • d) w = s.r g * t.mode d w := by
  rw [mode,V.deck_right hg,map_mul,mul_assoc,mode]

lemma mode_period (d) {v w} (hv : High 0 v) (hw : High 0 w) (e : qexp v = qexp w) :
    t.mode d v = t.mode d w := by
  classical
  let f z := if High 0 z then t.mode d z else 0
  have per (i : I) : Function.Periodic f (Pi.single i 1) := by
    intro z
    have iff : High 0 (z + Pi.single i 1) ↔ High 0 z := by
      rw [high_iff, qexp_step, high_iff]
    simp only [f,iff]
    split
    · rename_i hz
      have eq : shift t.N (Pi.single i 1 + z) = s.r (t.γ i) * shift t.N z := by
        rw [t.logs.shift_add, shift, pencil_single, one_smul, t.exp_log]
      rw [mode, t.step _ hz, V.deck_left (t.mem _), add_comm z, eq, ← mul_assoc,
        ← map_mul, inv_mul_cancel_right, mode]
    · rfl
  choose k hk using qexp_eq_iff.mp e
  let p (i : I) : I → ℂ := k i • Pi.single i 1
  have sum : Function.Periodic f (∑ i, p i) :=
    Finset.sum_induction p (Function.Periodic f)
      (fun _ _ => Function.Periodic.add_period) (by intro z; rw [add_zero])
      (fun i _ => (per i).zsmul _)
  have eq : v = w + ∑ i, p i := by
    funext i
    rw [hk, Pi.add_apply, Finset.sum_apply, Finset.sum_eq_single i]
    · simp [p]
    · intro j _ hj; simp [p,Ne.symm hj]
    · simp
  simpa [← eq,f,hv,hw] using sum w

lemma soft_shift {α : Type*} {l : Filter α} {b : α → ℝ} {w : α → I → ℂ}
    (hw : Soft l b w) :
    Soft l b (fun a => shift t.N (w a)) := by
  simp only [t.logs.shift_eq_sum]
  have hp := hw.clm (pencilL t.N)
  exact Soft.sum (fun k _ => (Soft.const _).smul (hp.pow k))

end TubeLift
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
