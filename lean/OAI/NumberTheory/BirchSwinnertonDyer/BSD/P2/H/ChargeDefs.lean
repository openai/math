module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Pitch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScoreCore

/-!
# Definitions: charge lattices and their HN output
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H

open _root_.CategoryTheory CategoryTheory

variable {A : Arith} {X : A.C}

/-- Modification of a bundle at one place by a nonpositive score: sum of shifts
of saturations, each score value being used as a negative depth duration. -/
def Shift.patch (v : Shift A) (f : SimpleScore (Cut X)) : Subobject X :=
  f.grid.sup fun s => (v (-s)).onSub (sat (f.level s))

/-- Family of pairwise coprime shifts. -/
structure Region (A : Arith) (ι : Type*) where
  shift : ι → Shift A
  coprm {i j : ι} : i ≠ j → (shift i).Coprm (shift j)

namespace Region

variable {ι : Type*} [Fintype ι] (R : Region A ι)

abbrev weight (R : Region A ι) (i : ι) : ℝ := (R.shift i).weight

/-- Simultaneous modification, for nonpositive scores. -/
def modify (R : Region A ι) (f : ι → SimpleScore (Cut X)) : Subobject X :=
  Finset.univ.inf fun i => (R.shift i).patch (f i)

/-- HN output over any signed scores. Use `R.hn_eq_tone` for nonpositive scores
and `R.hn_shift` to compare to other scores. -/
def hn (R : Region A ι) (f : ι → SimpleScore (Cut X)) : Score (Cut X) :=
  let b := fun i => (f i).separates.choose
  (tone (R.modify (fun i => (f i).shift (-b i)))).shift (∑ i, R.weight i * b i)

end Region

theorem Shift.patch_def (v : Shift A) (f : SimpleScore (Cut X)) :
    v.patch f = f.grid.sup (fun s => (v (-s)).onSub (sat (f.level s))) := by rfl

namespace Region
variable {ι : Type*} [Fintype ι] (R : Region A ι)

theorem modify_def (f : ι → SimpleScore (Cut X)) :
    R.modify f = Finset.univ.inf (fun i => (R.shift i).patch (f i)) := by rfl

theorem hn_def (f : ι → SimpleScore (Cut X)) :
    R.hn f =
    let b := fun i => (f i).separates.choose
    (tone (R.modify (fun i => (f i).shift (-b i)))).shift (∑ i, R.weight i * b i) := by rfl

end Region
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H
