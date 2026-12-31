module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Color.Clustered.Clusters
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Color.Valid.CellSplit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowRat

/-!
## Direct splitting into inertia clusters
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape

open scoped Ac
open Arith

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : ETape P L}

section

variable {D E : Type*} [Lattice D] [BoundedOrder D] [Ranked D] [Lattice E] [BoundedOrder E]
  [Ranked E] (f : RankMono D E)

private theorem sup_iff_inf (x y) :
    f x ⊔ f y = f (x ⊔ y) ↔ f (x ⊓ y) = f x ⊓ f y := by
  have e : rk (f x ⊔ f y) + rk (f x ⊓ f y) = rk (f (x ⊔ y)) + rk (f (x ⊓ y)) := by
    simp [rk_sup_add_rk_inf, ← mul_add]
  constructor
  · intro h
    refine eq_of_le_of_rk_ge (le_inf (f.monotone inf_le_left) (f.monotone inf_le_right)) ?_
    rw [h] at e
    exact (add_left_cancel e).le
  · intro h
    refine eq_of_le_of_rk_ge (sup_le (f.monotone le_sup_left) (f.monotone le_sup_right)) ?_
    rw [h] at e
    exact (add_right_cancel e).ge

end

namespace Color

/-- A union of clusters at `v`. -/
def Whole {F : GField} (v : FinPlace F) (s : Set F.G) :=
  ∀ g ∈ s, ∀ σ ∈ v.inertia ℚ, g * σ ∈ s

variable {F : GField}

abbrev sectorCell (c : t.Color F) (A : Palette R F) (v : FinPlace F) (a b) (B w s) :=
  A.sp v a b (t.S B w) (c.cell B w s)

abbrev spl (c : t.Color F) {v : R.Place} (σ : Specialization v) (a b) (B w s) :=
  σ.sp a b (t.S B w) (c.cell B w s)

namespace Valid

section

variable {c : t.Color F} {v : R.Place} {σ : Specialization v} [σ.Good]
  {a b : ℝ} {B : Box L} {w : ℝ} {s r : Set F.G} (hc : c.Valid)
include hc

theorem spl_range :
    c.spl σ a b B w s =
      ((v.reduce a b).map (c.sat B w s).incl).range :=
  σ.sp_of_sat a b (hc.rational B w s)

theorem spl_mono : Monotone (c.spl σ a b B w) :=
  (σ.sp_mono a b (t.S B w)).comp hc.mono_cell

private theorem ord_iff :
    c.spl σ a b B w s ⊔ c.spl σ a b B w r = c.spl σ a b B w (s ∪ r) ↔
      c.spl σ a b B w (s ∩ r) = c.spl σ a b B w s ⊓ c.spl σ a b B w r := by
  unfold spl
  rw [hc.union, hc.cell_inter]
  exact sup_iff_inf (σ.spMono a b (t.S B w)) _ _

theorem spl_empty : c.spl σ a b B w ∅ = ⊥ := by
  rw [spl, hc.cell_empty]
  exact σ.sp_bot ..

theorem spl_univ : c.spl σ a b B w Set.univ = ⊤ := by
  rw [spl, hc.cell_univ]
  exact σ.sp_top ..

variable (span : c.spl σ a b B w s ⊔ c.spl σ a b B w sᶜ = ⊤)
include span

theorem spl_compl :
    IsCompl (c.spl σ a b B w s) (c.spl σ a b B w sᶜ) := by
  refine ⟨?_,codisjoint_iff.mpr span⟩
  rw [disjoint_iff, ← hc.ord_iff.mp (by rw [span, Set.union_compl_self, hc.spl_univ]),
    Set.inter_compl_self, hc.spl_empty]

theorem spl_disjoint (hd : Disjoint s r) :
    Disjoint (c.spl σ a b B w s) (c.spl σ a b B w r) :=
  (hc.spl_compl span).disjoint.mono_right
    (hc.spl_mono (Set.subset_compl_iff_disjoint_right.mpr hd.symm))

theorem spl_union :
    c.spl σ a b B w (s ∪ r) = c.spl σ a b B w s ⊔ c.spl σ a b B w r := by
  refine le_antisymm ?_ (sup_le (hc.spl_mono Set.subset_union_left)
    (hc.spl_mono Set.subset_union_right))
  have hd : Disjoint s (r \ s) := Set.disjoint_sdiff_right
  rw [← Set.union_sdiff_self, ← hc.ord_iff.mpr (by
    rw [(hc.spl_disjoint span hd).eq_bot,
      Set.disjoint_iff_inter_eq_empty.mp hd, hc.spl_empty])]
  exact sup_le_sup_left (hc.spl_mono Set.sdiff_subset) _

theorem spl_inter :
    c.spl σ a b B w (s ∩ r) = c.spl σ a b B w s ⊓ c.spl σ a b B w r :=
  hc.ord_iff.mp (hc.spl_union span).symm

end

variable {c : t.Color F} {A : Palette R F} {v : FinPlace F} [(A.spec v).Good]
  {a b : ℝ} {B : Box L} {w : ℝ} {s r : Set F.G} (hc : c.Valid)
include hc

theorem sectorCell_range :
    c.sectorCell A v a b B w s =
      ((A.reduce v a b).map (c.sat B w s).incl).range :=
  (A.spec v).sp_of_sat a b (hc.rational B w s)

theorem sectorCell_mono : Monotone (c.sectorCell A v a b B w) :=
  ((A.spec v).sp_mono a b (t.S B w)).comp hc.mono_cell

variable (cl : c.Clustered A) (hab : a ≤ b)
include cl hab

theorem sectorCell_compl (hs : Whole v s) :
    IsCompl (c.sectorCell A v a b B w s) (c.sectorCell A v a b B w sᶜ) := by
  exact hc.spl_compl (σ := A.spec v) (cl.spans v B w s hab hs)

theorem sectorCell_disjoint (hs : Whole v s) (hd : Disjoint s r) :
    Disjoint (c.sectorCell A v a b B w s) (c.sectorCell A v a b B w r) :=
  hc.spl_disjoint (σ := A.spec v) (cl.spans v B w s hab hs) hd

theorem sectorCell_union (hs : Whole v s) :
    c.sectorCell A v a b B w (s ∪ r) = c.sectorCell A v a b B w s ⊔ c.sectorCell A v a b B w r := by
  exact hc.spl_union (σ := A.spec v) (cl.spans v B w s hab hs)

theorem sectorCell_inter (hs : Whole v s) :
    c.sectorCell A v a b B w (s ∩ r) = c.sectorCell A v a b B w s ⊓ c.sectorCell A v a b B w r :=
  hc.spl_inter (σ := A.spec v) (cl.spans v B w s hab hs)

end Valid
end Color

end OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape
