module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Canvas

/-!
# Applying paint: direct reading characterization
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

omit [Fintype J] in
/-- Request readings at both side and pad positions. -/
def Dyes (m : Canvas p L I J) (r : Config I J W) (a : Apt N) (B : ℝ) (w : World D) : Prop :=
  ∀ i s j t,
    w.Read (a.site (r.side i s j t).1) (m.U i s j) ((r.side i s j t).2 - B) ∧
    w.Read (a.site (r.w t)) (m.U i s j) (r.d i s j - B)

/-- Direct special readings. -/
def Heads (m : Canvas p L I J) (r : Config I J W) (a : Apt N) (B : ℝ) (w : World D) : Prop :=
  ∀ i, w.Read (a.site r.point) (m.V i) (r.h i - B)

variable [Finite W]
open scoped RealInnerProductSpace

omit [Fintype J] in
lemma Tint.dyes (ht : m.Tint r a B w) (h : m.Ready hr a B w) : m.Dyes r a B w := by
  intro i s j t
  constructor
  · refine High.read_on ((ht i s j).le fun q => ?_) (h.u ..) (hr.not_wing s) (h.side ..)
    rw [← add_sub_assoc]
    exact sub_le_sub (le_max_of_le_left
      (le_ciSup (Set.finite_range (fun t => r.term i s j t q)).bddAbove t)) le_rfl
  · refine High.read_on ((ht i s j).le fun q => ?_) (h.u ..) (hr.not_wing s) (h.side ..)
    rw [← add_sub_assoc]
    exact sub_le_sub (le_max_of_le_right
      (add_le_add (le_ciSup (Set.finite_range (fun t => ⟪r.w t,q⟫)).bddAbove t) le_rfl)) le_rfl

omit [Finite W] in
lemma Paint.heads (hp : m.Paint r a B w) (h : m.Ready hr a B w) (hB : 0 ≤ B) :
    m.Heads r a B w := by
  intro i
  refine High.read ((hp.2 i).le (fun q => ?_)) (h.cv i)
    (h.gv i (sub_nonpos.mpr ((hr.h_neg i).le.trans hB))
      (fun s j => sub_le_sub (hr.h_lt i s j).le le_rfl))
  rw [← add_sub_assoc, Config.head]

omit [Fintype J] in
lemma Dyes.tint (hd : m.Dyes r a B w) (h : m.Ready hr a B w) : m.Tint r a B w := by
  let := hr.nonempty
  intro i s j
  refine .of_forall fun q => ?_
  obtain ⟨t,ht⟩ := exists_eq_ciSup_of_finite (f := fun t => r.term i s j t q)
  obtain ⟨k,hk⟩ := exists_eq_ciSup_of_finite (f := fun k => ⟪r.w k,q⟫)
  dsimp only
  rw [Config.F, Config.clause, Config.g, ← ht, ← hk,Config.term,sup_sub,add_sub_assoc,add_sub_assoc]
  have hx := h.u i s j
  have e := el_means hx
  exact (e.layer hx (hd i s j t).1 q).max (e.layer hx (hd i s j k).2 q)

lemma paint (h : m.Ready hr a B w) (hd : m.Dyes r a B w) (hh : m.Heads r a B w) :
    m.Paint r a B w := by
  refine ⟨hd.tint h, fun i => (high_read (h.cv i) (hh i)).le fun q => ?_⟩
  rw [← add_sub_assoc, Config.head]

end Canvas

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask
