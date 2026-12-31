module

public import OAI.NumberTheory.Langlands.AG.QPFlat
public import OAI.NumberTheory.Langlands.AG.Cy.CyEmbedding
public import OAI.NumberTheory.Langlands.AG.ChowDegree
public import OAI.NumberTheory.Langlands.AG.ChowModel
public import OAI.NumberTheory.Langlands.AG.Length

/-!
# Cycle calibration for flat maps
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

open Space

variable (k : Type) [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]

/-- Calibration by lengths of the cycles and flat pullbacks. -/
class QPCycleAPI : Prop where
  pull_cycle {X Y : Space k} [QP X] [QP Y] {f : Y ⟶ X} {d : ℕ}
      (h : BFlat f d) {M : QC X} {i : ℤ} (hm : M.CohOn (dimLE X i)) :
    Cy.pull f (M.cycle i) = ((QC.pull f).obj M).cycle (i + d)
  pull_pt {X : Space k} [QP X] {d : ℕ} (h : BFlat (toPt X) d) :
    Cy.pull (toPt X) (Cy.gen (basePt k)) = (QC.unit X).cycle d
  pull_smooth {X Y : Space k} [QP X] [QP Y] {f : Y ⟶ X} {d : ℕ}
      (h : BSmooth f d) (y : Y.Pt) (hy : iDim y = iDim (ptMap f y) + d) :
    Cy.pull f (Cy.gen (ptMap f y)) y = 1
  reduced {X : Space k} [QP X] (hr : Reduced X)
      {i : ℤ} (hd : ∀ x : X.Pt, iDim x ≤ i) (x : X.Pt) (hx : iDim x = i) :
    (QC.unit X).cycle i x = 1

variable {k} [QPCycleAPI k] {X Y : Space k} [QP X] [QP Y]
  {f : Y ⟶ X} {d : ℕ}

lemma Cy.pull_gen_qp [GLengthAPI k] (h : BFlat f d) (x : X.Pt) :
    pull f (gen x) = ((QC.pull f).obj (pointSheaf x)).cycle (iDim x + d) := by
  rw [← G.cycle_point rfl, G.cycle_cl (G.point_cohDim le_rfl)]
  exact QPCycleAPI.pull_cycle h (G.point_cohDim le_rfl)

lemma reduced_cycle (hr : Reduced X) {i : ℤ} (hd : ∀ x : X.Pt, iDim x ≤ i) (x : X.Pt) :
    (QC.unit X).cycle i x = if iDim x = i then 1 else 0 := by
  split
  · exact QPCycleAPI.reduced hr hd _ ‹_›
  · rename_i hn
    by_contra he
    exact hn ((QC.unit X).cycle_graded i (Finsupp.mem_support_iff.mpr he))

variable [ChowModelAPI k] [FlatCyclesAPI k]

lemma Cy.pull_smooth (h : BSmooth f d) (z : Cy X) (y : Y.Pt)
    (hy : iDim y = iDim (ptMap f y) + d) :
    Cy.pull f z y = z (ptMap f y) := by
  rw [Cy.pull_apply h.flat, QPCycleAPI.pull_smooth h y hy, mul_one]

lemma Cy.pull_smooth_zero (h : BSmooth f 0) (z : Cy X) (y : Y.Pt) :
    Cy.pull f z y = z (ptMap f y) :=
  pull_smooth h z y (by rw [iDim_flat h.flat]; simp)

lemma fundamental_unit (h : BFlat (toPt X) d) :
    fundamental X = Cy.classMap X ((QC.unit X).cycle d) := by
  rw [← QPCycleAPI.pull_pt h, Cy.classMap_pull, Cy.classMap_gen]
  rfl

lemma unit_cycle_gen (hr : Reduced X) {x : X.Pt} (hx : ∀ y, x ≤ y) :
    (QC.unit X).cycle (iDim x) = Cy.gen x := by
  have h := CycleAPI.dim_finite X
  ext y
  rw [reduced_cycle hr (fun z => iDim_le h (hx z))]
  have := CycleAPI.t0 X
  rcases (hx y).eq_or_lt with rfl|hl
  · simp
  · rw [ite_eq_right (iDim_lt h hl).ne, Cy.gen_of_ne hl.ne']

lemma fundamental_gen [QPFlatAPI k] (hr : Reduced X)
    {x : X.Pt} (hx : ∀ y, x ≤ y) :
    fundamental X = cl X x := by
  have h : PureDim X (dimCl x).toNat := by
    intro y hy
    have := CycleAPI.t0 X
    rw [← (hx y).antisymm (hy (hx y))]
    exact (ENat.natCast_toNat (dimCl_ne_top_of_dim (CycleAPI.dim_finite X) x)).symm
  rw [fundamental_unit h.bflat, ← Cy.classMap_gen, ← unit_cycle_gen hr hx]
  rfl

end OAI.NumberTheory.Langlands.AG
