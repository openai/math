module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Guarantee
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Seen
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.TestAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.TestBasics

/-!
Sensor calibration in the scripted system, using TestAPI.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask

open Vertical

variable {p : ℕ} [Fact p.Prime] {I J W N L : Type}
variable [Nontrivial N] [Finite L] [Finite I] [Finite J] [Finite W] [Nonempty J]
variable {r : Config I J W} {t : Tape I L (QpBar p)} {a : Apt N}

lemma free_sensor_iff [VerticalSystem] [TestAPI] [Nonempty L]
    (hr : r.Valid) (w : Window p N) (x : w.State L) :
    w.Free x (fun k => sensor r t a (w.c k)) ↔ Seen r t a (w.spectrum x) := by
  have he : (fun k => sensor r t a (w.c k)) =
      (⨆ j, w.record (a.site (r.w j)) id) ⊔
      (⨆ i, w.test a 0 (Reading.physical (t.color i)) (r.trunc i)) := by
    funext k
    rw [Pi.sup_apply, iSup_apply, iSup_apply]
    rfl
  rw [he, w.free_sup, w.free_iSup, w.free_iSup]
  refine and_congr (forall_congr' (fun _ => w.held_iff.symm)) (forall_congr' fun i => ?_)
  rw [← w.pull_id (w.test _ _ _ _)]
  exact w.free_test_iff (Reading.valid_physical _) (hr.trunc_lsc i)
    (fun h => w.affordable_of_integrable h (hr.trunc_integrable i))

variable [Engine] (s : Script)
lemma calibrated [Nonempty L] (hr : r.Valid) :
    letI := s.system
    TestAPI → Calibrated r t a := by
  let := s.system
  intro h c x
  let w : Window p N := ⟨c, _, Wind.tail_mix⟩
  exact ((free_sensor_iff hr w x).trans (seen_script s hr w x)).symm

theorem api :
    letI := s.system
    TestAPI → API := by
  let := s.system
  intro h
  constructor
  intro q _ I' J' W' L' N' _ _ _ _ _ _ r' t' hr ht a'
  cases isEmpty_or_nonempty L' with
  | inl he => exact guarantee_empty
  | inr hn => exact guarantee hr ht (calibrated s hr h)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask
