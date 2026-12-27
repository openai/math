module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CellCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Fee

/-!
# Global tree-wide geometry

A section cell with chosen root, support and thresholds. Used in constructing
wide systems of raw arithmetic matrices from the integral model. No validity
conditions in the type.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat

/-- Underlying geometry of a tree wire. -/
@[ext] structure TreeWireData where
  cell : TCell
  /-- Finite set of active axes, including spectators if nonreference. -/
  support : Set ℝ
  root : ℝ
  ceil : ℝ
  floor : ℝ

namespace TreeWireData

variable (X : TreeWireData)

/-- The twist shift for sections. -/
def pole (a : Wide.Pole (Place ℚ)) : TT ℝ :=
  LegTwist.unary X.root (Pole.uniform a)

/-- The twist shift for the band starting at depth `k`. -/
def depth (v : Place ℚ) (k : ℝ) : TT ℝ :=
  LegTwist.unary X.root ((-k) • Pole.atBase v)

/-- The root-marking cut for a band. -/
def mark (v : Place ℚ) (k l : ℝ) : Cut (TT ℝ) :=
  LegTwist.pinCut X.root ⟨max (l-k) 0 • Pole.atBase v,
    smul_nonneg (le_max_right ..) (by
      intro y
      change (0 : ℝ) ≤ (Label.baseSet v).indicator 1 y
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) _)⟩

lemma coe_mark (v : Place ℚ) (k l : ℝ) :
    (X.mark v k l).val = LegTwist.unary X.root (max (l-k) 0 • Pole.atBase v) :=
  rfl

/-- Section-cell address of `E a`. -/
@[instance_reducible] def cellE (a : Wide.Pole (Place ℚ)) : TCell :=
  X.cell.shift (X.pole a)


/-- Section-cell address of `B v k l`. -/
@[instance_reducible] def cellB (v : Place ℚ) (k l : ℝ) : TCell :=
  (X.cell.cut (X.mark v k l)).shift (X.depth v k)

abbrev High (a : Wide.Pole (Place ℚ)) : Prop := X.ceil ≤ Wide.deg a
abbrev Low (a : Wide.Pole (Place ℚ)) : Prop := Wide.deg a ≤ X.floor

variable (a : Wide.Pole (Place ℚ)) (v : Place ℚ) (k l : ℝ)

@[simp] lemma cellE_w : (X.cellE a).w = X.cell.w := rfl
@[simp] lemma cellE_ps : (X.cellE a).ps = X.cell.ps := rfl
@[simp] lemma cellE_d : (X.cellE a).d = X.cell.d + X.pole a := rfl

@[simp] lemma cellB_w : (X.cellB v k l).w = X.cell.w := rfl
@[simp] lemma cellB_ps : (X.cellB v k l).ps = X.mark v k l ::ₘ X.cell.ps := rfl
@[simp] lemma cellB_d : (X.cellB v k l).d = X.cell.d + X.depth v k := rfl

end TreeWireData
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
