module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Easel.Bound
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Slate
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Printed

/-!
Physical pages.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Easel

open Assembly Oscillator Filter Literal Mask Capture

variable {p : ℕ} [Fact p.Prime] {I J W N L M : Type}

variable [Fintype I] [Fintype J] [Fintype W] [Finite M]
variable {r : Config I J W} {t : Tape I M (QpBar p)} {a : Apt N}
variable {c : LocalScene p N} {m n : ℕ} (x : Run r t a c m n)

def sheet (k : ℕ) (b : Bool) (j : J) : Capture c M I :=
  ⟨x.kit, fun i => x.U i b j, x.fare - (1 / (k+1 : ℝ)) / 2⟩

lemma valid {k : ℕ} (h : PriceOK (1 / (k+1 : ℝ)) x) (b j) : (sheet x k b j).Valid 0 id k :=
  ⟨h, fun _ => (x.live_U ..).extend x.station_kit (x.station_good 0) x.kit_good⟩

private lemma station : Printed c (x.station 0) := by
  unfold Printed
  have he : (x.station 0).stock = r.scroll a ∪ (((x.strip 0).kit c M).stock) := by
    rw [← x.stock]; rfl
  rw [he,Pad.kit_stock]
  refine (Program.iUnion fun _ => program_slate).union ?_
  refine .iUnion ?_
  rintro ⟨i,b,j⟩
  exact .span _ ⟨_,(x.live_U ..).here⟩ _

lemma printed : Printed c x.kit := by
  refine (station x).add ?_
  rw [Run.dry, ← Set.iUnion_singleton_eq_range, ← Set.iUnion_singleton_eq_range]
  refine .union (.iUnion ?_) (.iUnion ?_)
  · rintro ⟨i,b,j,_⟩
    exact .step _ ⟨_,(x.live_U ..).here⟩ _ _
  · intro i
    exact .step _ ⟨_,(x.live_G ..).here⟩ _ _

lemma endpoints (o : Var) (ho : o ∈ x.kit.osc.dom) :
    (x.kit.osc.port o).lo = -r.span n ∧ (x.kit.osc.port o).hi = r.span n := by
  obtain ⟨⟨i,b,_|j⟩,rfl⟩ := (x.station_dom 0 _).mp ho
  · have h := (x.flew 0 i b).extend x.station_kit
    obtain ⟨_,_,he⟩ := h.port
    rw [he,h.good.port_lo,h.good.port_hi]
    simp [VCut.lo,VCut.hi,Config.flight]
  · change ((x.station 0).osc.port (x.peg (i,b,j))).lo = _ ∧
      ((x.station 0).osc.port (x.peg (i,b,j))).hi = _
    rw [x.peg_port]
    exact ⟨x.lo ..,x.hi ..⟩

end Easel

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
