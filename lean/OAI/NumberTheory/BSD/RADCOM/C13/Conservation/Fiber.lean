module
public import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.Defs
public import OAI.NumberTheory.BSD.RADCOM.C13.Sparse
public import OAI.NumberTheory.BSD.RADCOM.HMat.Cross
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.WidthBasic

/-!
# Mixed degree: common notation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Conservation

/-- One-colour row on a specified subset. -/
structure Row (s : Finset ℕ) (c : Color) (v : QRow ℕ) : Prop where
  ray : v.Ray c
  cols : v.Cols s

/-- Square step on a specified subset. -/
structure Step (s : Finset ℕ) (d : HMat ℕ) : Prop where
  step : d.Step
  on : d.On s

/-- Translations in the fibres: widths with zero marker block. -/
def shifts (m u : Finset ℕ) : Submodule ℚ (HMat ℕ) where
  carrier := {x | x.Width (m ∪ u) ∧ x.onSet m = 0}
  zero_mem' := ⟨.zero, by simp⟩
  add_mem' ha hb := ⟨ha.1.add hb.1, by simp [ha.2, hb.2]⟩
  smul_mem' c _ ha := ⟨ha.1.rat_smul _, by simp [ha.2]⟩

variable {T : Tower} {W : Coh} (F : Pen T W.C)

/-- Nested pair of regular lex cuts. -/
structure Pair (L H : HMat ℕ → W.G.Cut) : Prop where
  lo : Lex F L
  hi : Lex F H
  le {b} : b ∈ F.dom → L b ≤ H b

/-- First energy hypothesis: increments along free steps don't depend on
free or cross blocks. -/
def Powered (m u : Finset ℕ) : Prop :=
  ∀ ⦃X⦄, Lex F X → ∀ ⦃y⦄, Step u y →
    FibreConst F.dom (shifts m u) (fun b => diff (F.cutDeg X) b y)

end OAI.NumberTheory.BSD.RADCOM.C13.Conservation
