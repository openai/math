module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Pages
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchSector.Place
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Mask

/-!
# Arch sectors on scalar arch panes (of a bead)

`B.paneMask h j U` projects the pane to sectors in clopen U, and
`B.paneSector h j φ` acts by a locally constant integer.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead

open _root_.CategoryTheory CategoryTheory TopologicalSpace P2 P3 Log

variable {C : Context} (B : Bead C) (h : ℝ) (j : ℕ)

/-- Readdress a clopen of sectors on place space. -/
def paneClopen (U : Clopens ArchSector) : Clopens (PlaceOver infinity) :=
  ⟨_, U.isClopen.preimage ArchSector.toPlace.symm.continuous⟩

theorem mem_paneClopen {U : Clopens ArchSector} {x} :
    x ∈ paneClopen U ↔ ArchSector.toPlace.symm x ∈ U := Iff.rfl

def paneMask (U : Clopens ArchSector) : B.paneObj h j ⟶ B.paneObj h j :=
  ((pane h j).mask B.wire (paneClopen U)).raw

lemma paneMask_top : B.paneMask h j ⊤ = 𝟙 _ := by
  rw [paneMask, Pane.mask_id (U := paneClopen ⊤) (C.R.binary_sWire _) (fun _ _ => trivial)]
  rfl

@[reassoc]
lemma paneMask_mul (U V : Clopens ArchSector) :
    B.paneMask h j U ≫ B.paneMask h j V = B.paneMask h j (U ⊓ V) :=
  congrArg Log.Proj.Hom.raw (Pane.mask_mask (C.R.binary_sWire B.axis)
    (pane h j) (paneClopen U) (paneClopen V))

def paneMeasure : LC.Measure ArchSector (B.paneObj h j ⟶ B.paneObj h j) where
  val := B.paneMask h j
  bot := congrArg Log.Proj.Hom.raw ((pane h j).measure (C.R.binary_sWire B.axis)).bot
  sup {U V} hd := by
    have hd' : Disjoint (paneClopen U) (paneClopen V) := by
      rw [← Clopens.coe_disjoint] at hd ⊢
      exact hd.preimage _
    exact congrArg Log.Proj.Hom.raw (((pane h j).measure (C.R.binary_sWire B.axis)).sup hd')

/-- Integral action by an integer sector label. -/
def paneSector : LocallyConstant ArchSector ℤ →ₗ[ℤ] (B.paneObj h j ⟶ B.paneObj h j) :=
  (B.paneMeasure h j).integrate ℤ

lemma paneSector_indicator (U : Clopens ArchSector) (z : ℤ) :
    B.paneSector h j (LC.indicator U z) = z • B.paneMask h j U :=
  LC.Measure.integrate_indicator ..

lemma paneSector_const (z : ℤ) :
    B.paneSector h j (.const _ z) = z • (𝟙 _) := by
  rw [← LC.indicator_top, paneSector_indicator, paneMask_top]

lemma paneSector_sum (φ : LocallyConstant ArchSector ℤ) :
    B.paneSector h j φ = ∑ z ∈ LC.values φ, z • B.paneMask h j (LC.fiber φ z) := rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead
