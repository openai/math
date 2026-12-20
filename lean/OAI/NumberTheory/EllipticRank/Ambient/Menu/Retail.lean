module

public import OAI.NumberTheory.EllipticRank.Ambient.Menu.Flyer
public import OAI.NumberTheory.EllipticRank.Ambient.Production

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open scoped Classical

namespace Flyer
variable {z : Scenery} (f : Flyer z)

/-- Finiteness caps for retail. -/
structure Box : Prop where
  width (a) : |f.widths a| ≤ (z.n : ℝ)^2
  a : |Real.log f.s.a| ≤ (z.n : ℝ)^2
  b : |Real.log f.s.b| ≤ (z.n : ℝ)^2
  order : (f.s.m z.n : ℝ) ≤ (z.n : ℝ)^2
  price (j) : commonPrice (f.A j) < (z.n : ℝ)^2

end Flyer

namespace Program
variable (z : Program)

/-- The list covers every potential item (under caps) printing
exact promises for any flyer in the box. -/
def Retail : Prop :=
  ∀ (f : Flyer z.toScenery), f.Box →
  ∀ i : z.Item, f.Print i.sku 0 →
    |i.e| ≤ (z.n : ℝ)^2 → |i.h| ≤ (z.n : ℝ)^2 →
      ∃ j : z.U, f.Print (z.item j).sku z.tix ∧
        i.e ≤ (z.item j).e + z.tix ∧ (z.item j).h ≤ i.h + z.tix

variable [Nonempty z.U]

def regret (entropy height : ℝ) (j : z.U) : ℝ :=
  max (entropy - (z.item j).e) ((z.item j).h - height)

theorem exists_index (f : Flyer z.toScenery) (e h : ℝ) :
    ∃ i : z.U, ∀ j, f.Print (z.item j).sku z.tix →
      f.Print (z.item i).sku z.tix ∧ z.regret e h i ≤ z.regret e h j := by
  let := Fintype.ofFinite z.U
  let S : Finset z.U := Finset.univ.filter fun j => f.Print (z.item j).sku z.tix
  have mem j : j ∈ S ↔ _ := Finset.mem_filter_univ _
  by_cases hs : S.Nonempty
  · obtain ⟨i,a,b⟩ := S.exists_min_image (z.regret e h) hs
    exact ⟨i,fun j pj => ⟨(mem _).mp a,b j ((mem j).mpr pj)⟩⟩
  · exact ⟨Classical.ofNonempty,fun j pj => (hs ⟨j,(mem _).mpr pj⟩).elim⟩

/-- Minimax regret lookup. -/
def index (f : Flyer z.toScenery) (e h : ℝ) : z.U :=
  (z.exists_index f e h).choose

abbrev pick (f : Flyer z.toScenery) (e h : ℝ) : z.Item :=
  z.item (z.index f e h)

theorem index_spec (r : z.Retail) {f : Flyer z.toScenery} (box : f.Box)
    {i : z.Item} (p : f.Print i.sku 0)
    (ae : |i.e| ≤ (z.n : ℝ)^2) (ah : |i.h| ≤ (z.n : ℝ)^2)
    (e h : ℝ) :
    f.Print (z.pick f e h).sku z.tix ∧
      e - (z.pick f e h).e ≤ max (e - i.e) (i.h - h) + z.tix ∧
      (z.pick f e h).h - h ≤ max (e - i.e) (i.h - h) + z.tix := by
  obtain ⟨j,q,a,b⟩ := r f box i p ae ah
  obtain ⟨pr,le⟩ := (z.exists_index f e h).choose_spec j q
  refine ⟨pr,max_le_iff.mp (le.trans ?_)⟩
  rw [← max_add_add_right]
  exact max_le_max (by linarith) (by linarith)

end Program
end OAI.NumberTheory.EllipticRank.Casting
