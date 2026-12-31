module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Flow.Unified.SoloOrd
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking.Ordinary
import OAI.NumberTheory.Langlands.Study.StudyWittRect
import OAI.NumberTheory.Langlands.Jensen.TameCriteria

/-! Disk deformation representative as ordinary Jensen primitive. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Flow.Unified

open Arith Cyc Filter Topology BLine Jensen

variable [LMS.RevalueAPI.{0}]
variable {B : Base} {s : Spindle B.R} {d : Flow B s} {M : Marking B}
  {w : ℝ} {p : Nat.Primes} {m : SoloLeg}
  (h : d.Unified M) (hf : m.Fits p w)

lemma ordinary [LMS.CompletionTheory.{0}] [LMS.HaveSections.{0,0}]
    {S : Study (K p)} {U f t} (dom : S.Domain U) (reg : S.RegOn U f) (har : HarmOn U t)
    {r H : ℝ} (hr : 0 < r) (hr' : r < 1) (hH : 0 < H)
    (inside : ∀ z, pt z ∈ U → ‖f z‖ ≤ r ∧ t z ∈ Set.Icc 0 H) :
    (fun z => (d.soloY w p m (f z) (t z)).pt) ∈
      M.ordinary p S U ((s.X w).row (h.pos hf)) := by
  simp only [Marking.ordinary, Set.mem_ofPred_eq, Place.Lat.rep_pt]
  constructor
  · apply UniformTameOn.of_bounded
    · intro z hz δ hδ
      obtain ⟨hz₁,hz₂,-⟩ := inside z hz
      filter_upwards [h.constant hf (hz₁.trans_lt hr') (reg.continuousAt_pt dom.sub hz)
        (har _ hz) hz₂] with y hy e
      rw [hy, dist_self]
      exact hδ
    · intro y hy
      refine ⟨H, ?_⟩
      filter_upwards [(tendsto_pt_cn y).eventually (dom.isOpen.eventually_mem hy)] with z hz e
      obtain ⟨-,hz₁,hz₂⟩ := inside z hz
      obtain ⟨lo,hi⟩ := h.window (z := f z) hf hz₁
      constructor
      · refine (shift_mono_right _ (neg_nonpos.mpr hH.le)).trans ?_
        rw [shift_zero, ← e.pt_zero]
        exact e.pt_mono lo
      · refine le_trans ?_ (shift_mono_right _ hz₂)
        rw [← e.pt_scalarLat]
        exact e.pt_mono hi
  · intro e
    left
    obtain ⟨D, rfl'⟩ := h w p e m hf
    rw [← rfl']
    exact D.marked dom reg har _ _ hr hr' hH inside

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Flow.Unified
