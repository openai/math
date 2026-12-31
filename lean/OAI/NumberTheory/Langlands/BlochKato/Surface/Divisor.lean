module

public import OAI.NumberTheory.Langlands.BlochKato.Surface.Axis
public import OAI.NumberTheory.Langlands.BlochKato.Section.DivSys
import Mathlib.Algebra.Order.Monoid.Prod

/-!
# Surface divisor system

Paper 9 section lattice. The group of divisors is the direct sum of relative
ages and two axis components. The principal condition is nullity (energy zero)
of the age.

We use the order on *pointwise* functions (not a.e. classes), both for
axes and ages. So the bidegree need not be separating.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Surface

open Analysis.Langlands
open Section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

@[expose] public section

/-- Age bidegree. -/
def moment : Age G →ₗ[ℝ] Width :=
  LinearMap.pi fun i => if i then Age.V else Age.H

@[simp] theorem moment_h (f : Age G) : moment f false = Age.H f := rfl
@[simp] theorem moment_v (f : Age G) : moment f true = Age.V f := rfl

theorem moment_mono : Monotone (moment (G := G)) := by
  intro f g h i
  cases i
  · exact Age.H_mono h
  · exact Age.V_mono h

end

variable (B : Surface G)

local notation "Pair" => Age G × (Bool → B.Axis)

def weight : Pair →ₗ[ℝ] Width where
  toFun d i := moment d.1 i + B.mass (d.2 i)
  map_add' x y := by ext; simp; exact add_add_add_comm ..
  map_smul' c d := by ext; simp [mul_add]

public section

/-- Section divisor system. -/
def D : DivSys where
  carrier := Pair
  deg := weight B
  deg_mono := by
    intro _ _ h i
    exact add_le_add (moment_mono h.1 i) (B.mass_mono (h.2 i))
  pr := B.score.null.comap (LinearMap.fst ℝ _ _)
  majorize i d ε he := by
    obtain ⟨g, hg, ge, h⟩ := B.majorize i d.1 he
    change moment g i < moment d.1 i + ε at h
    refine ⟨⟨(g, d.2), hg⟩, ⟨ge, le_rfl⟩, ?_⟩
    change moment g i + B.mass _ < moment d.1 i + B.mass _ + ε
    rw [add_right_comm _ _ ε]
    exact add_lt_add_left h _
  fresh i d hd a ha := by
    obtain ⟨y, hy, hdj, hm⟩ := B.fresh_axis (hd.2 i) ha
    refine ⟨⟨(0, fun j => if i = j then y else 0), B.score.null.zero_mem⟩, ⟨le_rfl, ?_⟩,
      Prod.ext (inf_of_le_right hd.1) ?_, ?_⟩
    · intro j
      change 0 ≤ if i = j then y else 0
      split
      · exact hy
      · exact le_rfl
    · funext j
      change d.2 j ⊓ (if i = j then y else 0) = 0
      by_cases h : i = j
      · rw [ite_eq_left h, ← h, hdj]
      · rw [ite_eq_right h]
        exact inf_of_le_right (hd.2 j)
    · funext j
      change moment (0 : Age G) j + B.mass (if i = j then y else 0) = _
      by_cases h : i = j <;> simp [h, wp, hm]

/-- Relative age component of a divisor. -/
def age : LHom B.D (Age G) where
  toFun d := (d : Pair).1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl

/-- Projection on one axis component. -/
def side (i : Bool) : LHom B.D B.Axis where
  toFun d := (d : Pair).2 i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl

@[ext] theorem extDiv {x y : B.D} (h : B.age x = B.age y)
    (k : ∀ i, B.side i x = B.side i y) : x = y := Prod.ext h (funext k)

theorem le_iff {x y : B.D} :
    x ≤ y ↔ B.age x ≤ B.age y ∧ ∀ i, B.side i x ≤ B.side i y := Iff.rfl

theorem nonneg_iff {x : B.D} :
    0 ≤ x ↔ 0 ≤ B.age x ∧ ∀ i, 0 ≤ B.side i x := Iff.rfl

theorem deg_eq (d : B.D) (i) :
    B.D.deg d i = moment (B.age d) i + B.mass (B.side i d) := (rfl)

theorem mem_pr (d : B.D) : d ∈ B.D.pr ↔ B.age d ∈ B.score.null := Iff.rfl

/-- Assemble a divisor. -/
def make (f : Age G) (a : Bool → B.Axis) : B.D := (f, a)

@[simp] theorem age_make (f a) : B.age (B.make f a) = f := (rfl)
@[simp] theorem side_make (i f a) : B.side i (B.make f a) = a i := (rfl)

end

end OAI.NumberTheory.Langlands.BlochKato.Surface
