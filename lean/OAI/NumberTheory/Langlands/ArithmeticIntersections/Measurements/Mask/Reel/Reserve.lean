module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Run.Cover
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Reel.Packets

/-!
The safety valves come free.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask

namespace Reel

open Vertical Literal Oscillator OC Filter

variable {p : ℕ} [Fact p.Prime] {I J W N L : Type}
variable [Fintype I] [Fintype J] [Fintype W] [Finite L]
variable {r : Config I J W} {t : Tape I L (QpBar p)} {a : Apt N}
variable {rte : Wind.Route} {D : Stage p N (.fixed L)}
variable {X : Reel r t a rte D.c} {w : World D} {B : ℝ}

open World

def base (D : Stage p N (.fixed L)) (X : Reel r t a rte D.c) : World D where
  k k := (X.x k).base
  good := .of_forall fun k => (X.x k).base_good

variable [Engine] [Nontrivial N] [ProfileAPI] [Nonempty J]

variable (X)

lemma reserve (hu : D.U = Wind.mix) {top low} (res : r.Reserve t top low) :
    (X.base D).Has (fun k => Set.range ((X.x k).relief top low)) := by
  have h : X.Docked (X.base D) 0 := dock hu (.of_forall fun k => (X.x k).station_base)
  have hd := (h.dye hu).mp (.of_stock (.of_forall fun _ => Set.subset_union_right))
  have good := h.ready.seals_records X.ht res h.roof hd
  obtain ⟨z,hz⟩ := X.hr.zero_mem
  let g i p b := D.varStep (a.site p) (t.pulse X.page.V i) (t.degree i * b) rte.m
  have has (i j) : (X.base D).Has (g i (r.w j) (top i)) := by
    have hc := good i z
    rw [hz,Apt.site_zero] at hc
    exact (h.fit_pulse hu i).better_step hu rte (good i j).mark.read hc
  rw [has_range (fun
    | (i,none) => g i 0 (top i)
    | (i,some j) => g i (r.w j) (low i)) ?_]
  · rintro ⟨i,_|j⟩
    · exact hz ▸ has i z
    · exact (has i j).varStep_lower
        (mul_le_mul_of_nonneg_left (res.lt i).le (by positivity))
  · rintro ⟨i,_|j⟩ k <;> dsimp only [g] <;> rw [Stage.varStep,Stage.step,X.pulse_eq] <;> rfl
end Reel

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask
