module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Canvas.Apply
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Tape.Gauge
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Tape.Valid.Detect
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Poly

/-!
# Gauged readings for the mask

Also the reserves: given the roof on the cut signal and the side
requests, gauge readings (high at center and at record sites) already
hold without having made the special request.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask

open Vertical World Filter _root_.MeasureTheory

variable {p : ℕ} [Fact p.Prime] {N L I J W : Type}

namespace Canvas

variable [Engine] [Nontrivial N] [Finite L] {D : Stage p N (.fixed L)}
variable {w v : World D} {a : Apt N} {B : ℝ}
variable {r : Config I J W} {hr : r.Valid}
variable [Fintype J] {m : Canvas p L I J}

namespace Ready

variable (h : m.Ready hr a 0 w)
include h

lemma better (i) {b : ℝ} (hn : b < 0) (hb : ∀ s j, b < r.d i s j)
    (x : Book N) (hz : w.Read x (m.Z i) 0)
    (hu : ∀ s j, w.Read x (m.U i s j) (r.d i s j - 0)) :
    w.Better x (m.V i) b := by
  rw [V,sub_eq_add_neg]
  refine Better.add ⟨0,hn,h.z _,hz⟩ (Better.neg
    (better_sum _ fun _ _ => better_sum _ fun _ _ => ?_))
  refine ⟨_,?_,h.u ..,hu _ _⟩
  rw [sub_zero]
  exact hb ..

lemma better_center (i) : w.Better (0,0) (m.V i) (r.h i) :=
  h.better i (hr.h_neg i) (hr.h_lt i) _
    (((el_means (h.z i)).grade_iff _).mp (h.gz _)).2
    (fun _ _ => (((el_means (h.u ..)).grade_iff _).mp (h.gu ..)).2)

variable {t : Tape I L (QpBar p)}

lemma compact_pulse (i) : w.Compact (t.pulse m.V i) := compact_poly _ h.cv

variable [Fintype I]

lemma seals (ht : t.Valid r.h) :
    (∀ i, w.Read (a.site r.point) (t.pulse m.V i) (t.degree i * r.h i)) ↔
      m.Heads r a 0 w := by
  simp only [Heads,sub_zero]
  exact ⟨fun hp i => (ht.detect hr.h_neg (fun j => ⟨h.compact_pulse j,hp j⟩) h.cv i).read,
    fun hh i => (ht.pulse_mark ht.margin (fun j => ⟨h.cv j,hh j⟩) i).read⟩

lemma seals_center (ht : t.Valid r.h) (i) :
    w.Better (0,0) (t.pulse m.V i) (t.degree i * r.h i) :=
  ht.pulse_better ht.margin h.better_center i

open scoped RealInnerProductSpace in
lemma seals_records [Finite W] [Nonempty J]
    (ht : t.Valid r.h) {top low} (res : r.Reserve t top low)
    (hz : ∀ i, w.High a (m.Z i) r.g) (hd : m.Dyes r a 0 w) (i k) :
    w.Better (a.site (r.w k)) (t.pulse m.V i) (t.degree i * top i) := by
  refine ht.pulse_better res.margin (fun j => ?_) i
  obtain ⟨p⟩ := (inferInstance : Nonempty J)
  refine h.better j ((res.lt_pad j true p).trans (hr.d_neg ..)) (res.lt_pad j) _
    ?_ (fun s p => (hd j s p k).2)
  refine High.read ((hz j).le fun q => ?_) (h.z _) (h.gz _)
  rw [add_zero]
  exact le_ciSup (Set.finite_range (fun k => ⟪r.w k,q⟫)).bddAbove k

end Ready

end Canvas

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask
