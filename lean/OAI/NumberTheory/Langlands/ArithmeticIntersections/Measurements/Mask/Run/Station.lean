module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Run
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Pad.PadBasic

/-!
Baseline station with strip oscillators and center stock.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask

namespace Run

open Vertical Literal Oscillator OC Filter

variable {p : ℕ} [Fact p.Prime] {I J W N L : Type}
variable [Fintype I] [Fintype J] [Fintype W] [Finite L]
variable {r : Config I J W} {t : Tape I L (QpBar p)} {a : Apt N}
variable {c : LocalScene p N} {m n : ℕ} (x : Run r t a c m n)

abbrev Slot (I J : Type) := I × Bool × J

def peg : Slot I J ↪ Var where
  toFun | (i,s,j) => x.wire (i,s,some j)
  inj' := by rintro ⟨_,_,_⟩ ⟨_,_,_⟩; simp

variable (B : ℝ)

def depth (r : Config I J W) (B : ℝ) : Slot I J → ℝ
  | (i,s,j) => r.d i s j - B

/-- Strip port parameters at downward shift B. -/
def port (r : Config I J W) (n : ℕ) (B : ℝ) (k : Slot I J) : Port where
  row := if k.2.1 then -r.span n else r.span n
  power := if k.2.1 then r.span n else -r.span n
  cut := 0
  bRow := depth r B k + r.span n * r.near
  bPower := depth r B k - r.span n * r.far
  level := 1
  base := depth r B k - r.span n * r.far - 2

def strip : Pad (Slot I J) :=
  ⟨x.peg, port r n B, 0, depth r B⟩

lemma tax : (x.strip 0).tax (-B) = x.strip B := by
  ext k <;> simp [strip, Pad.tax, port, depth] <;> ring

/-- Record and oscillator baseline. -/
def station : Kit c.s p N L := (x.strip B).over c x.core

lemma core_station : x.core.Sub (x.station B) := Kit.sub_union_left

lemma fresh : (x.strip B).Fresh x.core := by
  rw [Pad.fresh_iff]
  rintro ⟨_,_,_⟩
  simp [strip,peg,x.dom]

section Times

variable (k : Slot I J)
include x

private lemma neg : -r.span n < r.span n :=
  neg_lt_self x.long.span

lemma lo : (port r n B k).lo = -r.span n := by
  simp only [Port.lo,port]
  split
  · exact min_eq_left x.neg.le
  · exact min_eq_right x.neg.le

lemma hi : (port r n B k).hi = r.span n := by
  simp only [Port.hi,port]
  split
  · exact max_eq_right x.neg.le
  · exact max_eq_left x.neg.le

lemma first : (port r n B k).rowFirst = k.2.1 := by
  rcases k with ⟨_,_|_,_⟩
  · simpa [Port.rowFirst,port] using x.neg
  · simpa [Port.rowFirst,port] using x.neg.le

end Times

lemma strip_good : (x.strip B).Good := by
  have ha (k : Slot I J) : (port r n B k).Active 0 := by
    rw [Port.Active,x.lo,x.hi]
    exact ⟨neg_neg_of_pos x.long.span,x.long.span⟩
  have hnear := mul_pos x.long.span x.hr.near_pos
  have hfar := mul_pos x.long.span (x.hr.near_pos.trans x.hr.near_lt)
  unfold strip
  refine ⟨fun k => ⟨ha k, ?_, ?_⟩, ha, fun _ => ?_, fun _ => ?_⟩
  all_goals simp only [port]; linarith

lemma station_good : (x.station B).Good :=
  (x.strip_good B).over x.good (x.fresh B)

lemma strip_station : ((x.strip B).kit c L).Sub (x.station B) :=
  (x.fresh B).sub_over

lemma flew (i s) :
    (r.flight n i s).Installed (x.station B) (x.wire (i,s,none)) (t.ink i) :=
  (x.fly i s).extend (x.core_station _)

lemma peg_mem (k) : x.peg k ∈ (x.station B).osc.dom :=
  (x.strip_station B).osc.dom ((x.strip B).name_mem k)

lemma peg_port (k) : (x.station B).osc.port (x.peg k) = port r n B k :=
  ((x.strip_station B).osc.port _ ((x.strip B).name_mem k)).trans (Pad.osc_port ..)

lemma peg_delta (k) : (x.station B).osc.delta (x.peg k) = 0 :=
  ((x.strip_station B).osc.delta _ ((x.strip B).name_mem k)).trans (Pad.osc_delta ..)

lemma wire_mem (w) : x.wire w ∈ (x.station B).osc.dom := by
  rcases w with ⟨i,s,_|j⟩
  · exact (x.flew B i s).mem
  · exact x.peg_mem B (i,s,j)

lemma station_dom (o) : o ∈ (x.station B).osc.dom ↔ ∃ w, x.wire w = o := by
  refine ⟨?_, by rintro ⟨w,rfl⟩; exact x.wire_mem B w⟩
  rw [station,Pad.over,Kit.union_osc,Osc.union_dom,Finset.mem_union,x.dom,
    Pad.kit_osc,Pad.osc_dom,Pad.mem_dom]
  rintro (⟨_,_,rfl⟩|⟨⟨_,_,_⟩,rfl⟩) <;> exact ⟨_,rfl⟩

end Run

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask
