module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Box
public import OAI.NumberTheory.Langlands.BiproData
public import OAI.NumberTheory.Langlands.BiproData.BiproBuild
public import Mathlib.Data.Fintype.EquivFin
public import OAI.NumberTheory.Langlands.BiproData.AbelBiproMat

/-!
# Box coordinates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open scoped Ac

/-! ## Basis of a box -/

namespace Box

variable (C : Ac.{0}) [Tensor C]

/-- Recursive basis data. -/
def basisOn (x : Box) : BiproData.On (fun _ : x.Ix => tUnit C) (x.obj C) :=
  Box.rec ((BiproData.empty (fun _ : Empty => tUnit C)).toOn)
    (BiproData.single Unit (tUnit C)).toOn
    (fun a b P Q => (BiproData.sum (fun _ : a.Ix ⊕ b.Ix => tUnit C) P.data Q.data).toOn)
    (fun _ _ P Q =>
      ((P.data.tensor Q.data).replace (fun _ => (tLUnit _).symm)).toOn)
    x

/-- The basis. -/
abbrev basis (x : Box) := (x.basisOn C).data

abbrev incl (x : Box) : x.Ix → Mor (tUnit C) (x.obj C) := (x.basis C).incl
abbrev proj (x : Box) : x.Ix → Mor (x.obj C) (tUnit C) := (x.basis C).proj

end Box

/-! ## Representing finite sets by boxes -/

namespace Box

/-- Model of a finite indexing set. -/
structure Model (ι : Type) where
  box : Box
  index : box.Ix ≃ ι

variable {ι κ : Type}

abbrev Model.reindex (x : Model ι) (e : ι ≃ κ) : Model κ := ⟨_, x.index.trans e⟩

abbrev Model.prod (x : Model ι) (y : Model κ) : Model (ι × κ) :=
  ⟨x.box.prod y.box, Equiv.prodCongr x.index y.index⟩

theorem exists_size (n : ℕ) : ∃ x : Box, Fintype.card x.Ix = n := by
  induction n with
  | zero => exact ⟨zero, Fintype.card_eq_zero⟩
  | succ n ih =>
    obtain ⟨x,h⟩ := ih
    refine ⟨x.sum one, ?_⟩
    change Fintype.card (x.Ix ⊕ Unit) = _
    simp [h]

/-- Principal model. -/
def model (ι : Type) [Finite ι] : Model ι :=
  letI := Fintype.ofFinite ι
  let h := exists_size (Fintype.card ι)
  ⟨h.choose, Fintype.equivOfCardEq h.choose_spec⟩

end Box

/-! ## Box matrices -/

namespace Box

variable (C : Ac.{0}) [Tensor C] [QLinear C]
variable {ι κ : Type}

/-- Matrix realization on box objects. -/
def mat (x y : Box) (M : Matrix y.Ix x.Ix ℚ) : Mor (x.obj C) (y.obj C) :=
  (x.basis C).mat (y.basis C) M (aid _)

/-- Matrix realization in models. -/
def Model.mat (x : Model ι) (y : Model κ) (M : Matrix κ ι ℚ) :
    Mor (x.box.obj C) (y.box.obj C) :=
  x.box.mat C y.box (M.submatrix y.index x.index)

end Box

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
