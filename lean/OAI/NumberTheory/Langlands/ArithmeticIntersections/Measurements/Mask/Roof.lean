module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.VerticalGoal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.ProfileAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.Means
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.WorldConvex
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Cell.CellBasis

/-!
The record-price roof applies to all images.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask

open Vertical Assembly World Filter _root_.MeasureTheory

variable [Engine] {p : ℕ} [Fact p.Prime] {N L I J W : Type} [Finite L] [Nontrivial N]
variable {D : Stage p N (.fixed L)} {w v : World D}
variable {a : Apt N} {r : Config I J W} {t : Tape I L (QpBar p)}

private lemma fail (hn : ¬ D.rawData.Proper w) (x : D.model.A w 0) : x = 0 := by
  simp only [Data.Proper,not_forall,not_not] at hn
  obtain ⟨u,hu⟩ := hn
  have hz : (1 : D.model.A w 0) = 0 := by
    refine Means.one.null_iff.mp fun b => ⟨live_one,?_⟩
    have h : w.Read (0,u) 1 (2*b) := (hu _).2
    convert h.vertical_interp (t := -u) read_one (r := 1/2) ⟨by norm_num,by norm_num⟩ using 2 <;> ring
  rw [← mul_one x,hz,mul_zero]

def Tape.color (t : Tape I L (QpBar p)) (i : I) := PF.letter ∘ t.y i

variable [ProfileAPI] (hw : D.rawData.Proper w)
local notation "S" => D.model.spectrum hw

lemma Filed.layer_iff (h : Filed r a w) (hr : r.Valid) (i q b) :
    Layer a (t.image w i) q b ↔ ENNReal.ofReal b ≤
      (S).profile a 0 id (Reading.physical (t.color i)) q := by
  have hc : Bits (D.rawData.Holds w) (0,0) id := fun e => h.center hr e
  have cell (c d) : Grade ((D.model.cuts w 0 a).proj c (t.image w i)) d ↔
      ∀ q ∈ c, ENNReal.ofReal d ≤ (S).profile a 0 id (Reading.physical (t.color i)) q := by
    rw [← (S).physical_cell hc, (S).signal_def]
    rfl
  constructor
  · intro h
    obtain ⟨d,-,hd,hd'⟩ := exists_seq_strictMono_tendsto b
    refine le_of_tendsto' (ENNReal.tendsto_ofReal hd') fun n => ?_
    obtain ⟨c,hq,hc⟩ := h _ (hd n)
    exact (cell ..).mp hc q hq
  · intro h d hd
    rcases le_or_gt d 0 with hd'|hd'
    · exact ⟨⊤,Cell.mem_top _,(cell ..).mpr (by simp [ENNReal.ofReal_of_nonpos hd'])⟩
    have lsc := (S).profile_lsc a 0 id (Reading.valid_physical (t.color i))
    obtain ⟨c,hq,hc⟩ := Cell.exists_mem_subset
      (lsc q _ ((ENNReal.ofReal_lt_ofReal_iff (hd'.trans hd)).mpr hd |>.trans_le h))
    exact ⟨c,hq,(cell ..).mpr (fun z hz => (hc hz).le)⟩

lemma Filed.roof (h : Filed r a w) (hr : r.Valid) (i q) :
    Layer a (t.image w i) q (r.g q) := by
  by_cases hn : D.rawData.Proper w
  · have hc : Bits (D.rawData.Holds w) (0,0) id := fun e => h.center hr e
    let : Nonempty W := hr.zero_mem.nonempty
    refine layer_iSup fun j => (h.layer_iff hn hr ..).mpr ?_
    have hv : Bits (D.rawData.Holds w) (a.atTime 0 (r.w j)) id := by
      rw [Apt.atTime,zero_add]
      exact fun e => h j e
    exact ((D.model.spectrum hn).baseline hc hv q).le_depth (Reading.valid_physical _)
  · rw [fail hn (t.image w i)]
    exact layer_zero

lemma Filed.floor (h : Filed r a w) (hr : r.Valid) (i) :
    Grade (t.image w i) 0 := by
  by_cases hn : D.rawData.Proper w
  · have hc : Bits (D.rawData.Holds w) (0,0) id := fun e => h.center hr e
    have hz := ((D.model.spectrum hn).physical_cell hc a (t.color i) ⊤ 0).mpr (by simp)
    rw [CellCuts.proj_top,(D.model.spectrum hn).signal_def] at hz
    exact hz
  · rw [fail hn (t.image w i)]; exact grade_zero

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask
