module

public import OAI.NumberTheory.BSD.C05.Flags.Push
public import OAI.NumberTheory.BSD.Cat.Qlen

/-!
# Further definitions on flags

* Strict upper levels, dual flag, two-variable joint law.
* Central translations on products.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness MeasureTheory OrderDual
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.BSD

variable {X : Type*} [Flags X] {L : Type*} [RankLat L]

/-- Strict upper level. -/
def scut (x : X) (t : ℝ) : Obj X := ⨆ s, ⨆ (_ : t < s), cut x s

/-- Dual flag with negated scores. -/
def dualF (x : F L) : F Lᵒᵈ :=
  assemble _ fun t => (@toDual L) (scut x (-t))

/-- Undo dual flag (avoids `Lᵒᵈᵒᵈ`, which has different instances). -/
def undualF (x : F Lᵒᵈ) : F L :=
  assemble _ fun t => (@ofDual L) (scut x (-t))

theorem exists_joint (x y : X) :
    ∃ ν : Measure (ℝ × ℝ), ∃ S μ, MaxFlat S ∧ ScoreLaw S μ ∧ x ∈ S ∧ y ∈ S ∧
      μ.map (fun ω => (ω x, ω y)) = ν := by
  obtain ⟨S, hS, hx, hy⟩ := exists_maxFlat_pair x y
  obtain ⟨μ, hμ⟩ := hS.scores
  exact ⟨_, S, μ, hS, hμ, hx, hy, rfl⟩

/-- Two-score joint law in length units. -/
def joint (x y : X) : Measure (ℝ × ℝ) := (exists_joint x y).choose

theorem joint_spec (x y : X) :
    ∃ S μ, MaxFlat S ∧ ScoreLaw S μ ∧ x ∈ S ∧ y ∈ S ∧
      μ.map (fun ω => (ω x, ω y)) = joint x y :=
  (exists_joint x y).choose_spec

instance (x y : X) : IsFiniteMeasure (joint x y) := by
  obtain ⟨S, μ, -, hμ, -, -, h⟩ := joint_spec x y
  have := hμ.finite
  rw [← h]
  infer_instance

namespace LatPi

variable {ι : Type*} [Fintype ι] {M : ι → Type*} [∀ i, RankLat (M i)]

def central (s : ι → ℝ) : F (LatPi M) := WProd.join fun i => anchor (s i)

def slide (s : ι → ℝ) (x : F (LatPi M)) : F (LatPi M) := cadd x (central s)

@[simp]
lemma get_central (s : ι → ℝ) (i : ι) :
    WProd.get (central (M := M) s) i = anchor (s i) := by simp [central]

@[simp]
lemma get_slide (s : ι → ℝ) (x : F (LatPi M)) (i : ι) :
    WProd.get (slide s x) i = shift (WProd.get x i) (s i) := by simp [slide]

end LatPi

end OAI.NumberTheory.BSD
