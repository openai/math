module

public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.LinearAlgebra.Eigenspace.Pi
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Joint spectrum and projectors
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sharp

open Filter Topology

variable {n : ℕ}

/-- The space, commuting invertible operators (as a lattice action), and vector. -/
structure Space (n : ℕ) where
  V : Type
  [group : NormedAddCommGroup V]
  [module : NormedSpace ℂ V]
  [finite : FiniteDimensional ℂ V]
  step : (Fin n → ℤ) → Module.End ℂ V
  step_zero : step 0 = 1
  step_add (a b) : step (a + b) = step a * step b
  z : V

attribute [instance] Space.group Space.module Space.finite

abbrev Lag (n : ℕ) := Fin n → ℤ
abbrev Weight (n : ℕ) := Fin n → ℝ

def e (i : Fin n) : Lag n := Pi.single i 1

namespace Space

variable (S : Space n)

def joint (a : Fin n → ℂ) : Submodule ℂ S.V :=
  ⨅ i, (S.step (e i)).maxGenEigenspace (a i)

/-- Joint generalized eigenvalues that occur in the space. -/
def Spec := {a : Fin n → ℂ // S.joint a ≠ ⊥}

instance see : CoeFun S.Spec fun _ => Fin n → ℂ := ⟨Subtype.val⟩

def slot (a : S.Spec) := S.joint a

lemma commute (a b : Lag n) : Commute (S.step a) (S.step b) := by
  unfold Commute SemiconjBy
  rw [← step_add, ← step_add, add_comm]

theorem split : iSupIndep S.slot ∧ iSup S.slot = ⊤ := by
  constructor
  · have h : iSupIndep S.joint :=
      Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo _
       fun _ _ => Module.End.mapsTo_maxGenEigenspace_of_comm (S.commute _ _)
    exact h.comp Subtype.val_injective
  · have h : iSup S.joint = ⊤ :=
      Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_forall_mapsTo _
       (fun _ _ => Module.End.mapsTo_maxGenEigenspace_of_comm (S.commute _ _))
       fun _ => Module.End.iSup_maxGenEigenspace_eq_top _
    refine top_unique ?_
    rw [← h]
    refine iSup_le fun a => ?_
    by_cases ha : S.joint a = ⊥
    · rw [ha]; exact bot_le
    exact le_iSup S.slot ⟨a, ha⟩

lemma slot_le (a : S.Spec) (i : Fin n) :
    S.slot a ≤ (S.step (e i)).maxGenEigenspace (a i) :=
  iInf_le (fun j => (S.step (e j)).maxGenEigenspace (a j)) i

lemma eigen (a : S.Spec) (i : Fin n) : (S.step (e i)).HasEigenvalue (a i) :=
  Module.End.HasUnifEigenvalue.lt (k := ⊤) zero_lt_one <|
   (bot_lt_iff_ne_bot.mpr a.property |>.trans_le (S.slot_le _ _)).ne'

instance : Fintype S.Spec := by
  let f (a : S.Spec) (i : Fin n) : (S.step (e i)).Eigenvalues := ⟨a i, S.eigen a i⟩
  have : Finite S.Spec := Finite.of_injective f fun a b he => Subtype.ext <| funext fun i =>
    congrArg Subtype.val (congrFun he i)
  exact Fintype.ofFinite _

lemma unit (k) : IsUnit (S.step k) :=
  ⟨⟨_, S.step (-k), by rw [← step_add, add_neg_cancel, step_zero],
    by rw [← step_add, neg_add_cancel, step_zero]⟩, rfl⟩

lemma Spec.ne {S : Space n} (a : S.Spec) (i : Fin n) : a i ≠ 0 :=
  fun h => spectrum.zero_notMem ℂ (S.unit _) (h ▸ (S.eigen a i).mem_spectrum)

open Classical

local instance : DirectSum.Decomposition S.slot :=
  DirectSum.IsInternal.chooseDecomposition _ <|
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top S.split.1 S.split.2

def part (a : S.Spec) : S.slot a := DirectSum.decompose S.slot S.z a

theorem sum_part : ∑ a : S.Spec, (S.part a : S.V) = S.z := by
  have h := DirectSum.sum_support_decompose S.slot S.z
  rw [← Finset.sum_subset (Finset.subset_univ _)]
  · exact h
  · intro a _ ha
    simpa [part] using ha

/-- Definition detec:weight; `Q` denotes log of the prime. -/
def Spec.weight {S : Space n} (a : S.Spec) (Q : ℝ) : Weight n :=
  fun i => Real.log ‖a i‖ / Q

def pool (Q : ℝ) (w : Weight n) : Finset S.Spec :=
  Finset.univ.filter fun a => a.weight Q = w

/-- Weight projector applied to `z`. -/
def piece (Q : ℝ) (w : Weight n) : S.V :=
  ∑ a ∈ S.pool Q w, (S.part a : S.V)

@[simp] lemma mem_pool (Q : ℝ) (w : Weight n) (a : S.Spec) :
    a ∈ S.pool Q w ↔ a.weight Q = w := by simp [pool]

end Space

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Sharp
