module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Printer.Limit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Script
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Printer.Test
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene.BlendBasic

/-!
# Limiting upgrade states
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {N M L : Type} [Finite L]

variable [Finite M] [Nontrivial N]
variable [RawLaw] [Assembly.Theorem]
variable {a : Apt N} {P : UpgradeProgram p M}
variable [Process] [Helpers]

namespace Printer

variable (A : Printer P a)
variable {b t : ℝ} {f : L → M} {D : Stage p N (.fixed L)} {u v w : World D}
variable {m : ℕ → ℕ} {hm : Tendsto m D.U atTop} {e : Perms ℕ}

variable [ExactAddAPI]

open MeasureTheory
open scoped ENNReal

lemma point_ne_top (c : LocalScene p N) (r : P.R → QpBar p) (b : ℝ) (l : M) :
    (A.limit c r b).point l ≠ ⊤ := by
  let U : Ultrafilter ℕ := .of atTop
  have hU : U.toFilter ≤ atTop := Ultrafilter.of_le _
  let f : Unit → M := fun _ => l
  have hf : State.Free U (fun _ => ⊥) (fun _ => c.D.record (0,0) f) :=
    .of_le (fun _ => (Subsingleton.elim ..).le)
  have h := A.upper hU (fun _ => c) (fun _ => ⊥) r hf
    (d := b) (by rw [World.value_subsingleton]; exact grade_zero) b
  have h' : (A.limit c r b).pull f ≤ 1 := by
    simpa [Scene.vert_zero] using h
  have k : (A.limit c r b).point l ≤ 0 := by simpa [Probe.point_pull,f] using Probe.point_mono h' ()
  exact (k.trans_lt (by simp)).ne

/-- Upgrade state for a program, obtained as the limit of printed trials
and moved to the requested vertical time. -/
def state (c : LocalScene p N) (t : ℝ) (r : P.R → QpBar p) (b : ℝ) :=
  c.D.vertState t
    (State.mk' _ (A.one_le_limit c r b) (A.limit_sq_le r c b) (point_ne_top A c r b))

section
variable (c : LocalScene p N)

lemma state_val (t r b) :
    (A.state c t r b).val = c.D.vert t (A.limit c r b) := rfl

lemma record_le_state (t r b) :
    c.D.record (0,t) id ≤ A.state c t r b := by
  unfold state
  have h : c.D.record (0,t) (id : M → M) = c.D.vertState t (c.D.record (0,0) id) := by
    rw [Scene.vert_record]; simp [higher]
  rw [h]
  exact (c.D.vertState t).monotone (A.record_le_limit ..)

lemma vert_state (t r b s) :
    c.D.vertState s (A.state c t r b) = A.state c (t + s) r b :=
  State.ext (Scene.vert_vert ..)

lemma blend_state {ι : Type} [Finite ι] (w : Weight ι) (t : ι → ℝ) (r) (b : ι → ℝ) :
    c.D.Blend w (A.state c (w.bary t) r (w.bary b)).val
      (fun i => (A.state c (t i) r (b i)).val) := by
  simp only [state_val]
  exact (A.blend_limit r c w b).vert rfl
end

variable [Nonempty L]
variable {U : Ultrafilter ℕ}
  {c : ℕ → LocalScene p N} {x : ∀ n, State (c n).D.data L}
  {r : P.R → QpBar p}

lemma detect_state (hU : U.toFilter ≤ atTop)
    (h : State.Free U x (fun n => (A.state (c n) t r b).pull f)) :
    Grade (P.output (stateSpectrum U hU c x) a t f r) b :=
  A.detect hU c x r (Probe.weakLE_state.mpr h)

lemma gap_state {hU : U.toFilter ≤ atTop}
    (hf : State.Free U x (fun n => (c n).D.record (0,t) f)) {d}
    (hd : Grade (P.output (stateSpectrum U hU c x) a t f r) d) (b) :
    State.gapLim U x (fun n => (A.state (c n) t r b).pull f) ≤
      ENNReal.ofReal (b - d) * Λ Plane P.target := by
  refine le_trans (b := ENNReal.ofReal (max (b - d) 0 * (Λ Plane).real P.target)) ?_ ?_
  · apply (Probe.weakLE_gapLim_le (by positivity)).mp
    exact A.upper hU c x r hf hd b
  · rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_max,ENNReal.ofReal_zero,max_eq_left zero_le]
    exact mul_le_mul' le_rfl ENNReal.ofReal_toReal_le

end Printer

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
