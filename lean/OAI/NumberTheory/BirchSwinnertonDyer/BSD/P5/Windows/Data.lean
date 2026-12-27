module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Center
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Thin


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory CategoryTheory.Limits
open BSD.Bound BSD.Depth BSD.P3.Vol
open Filter
open scoped ENNReal

namespace BSD.P5.Windows

/-- The sector where we need the extra decay. -/
def Sun (T : ℝ) (z : ℂ) : Prop := T / 2 ≤ z.re ∧ |z.im| ≤ z.re

variable {C : Type*} [Category C] [Preadditive C] [CostCat C]

/-- A static comparison respecting depths. -/
structure Pinned {X Y : EntCat C} (f : X ⟶ Y) : Prop where
  delayed : Delayed 0 f
  back : (EntCat.static C).map ((EntCat.head C).map f) = f

namespace Pinned

variable {X Y Z : EntCat C} {f : X ⟶ Y} {g : Y ⟶ Z}

theorem id (X : EntCat C) : Pinned (𝟙 X) where
  delayed := .id
  back := by rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]

theorem comp (hf : Pinned f) (hg : Pinned g) : Pinned (f ≫ g) where
  delayed := by simpa using hf.delayed.comp hg.delayed
  back := by rw [Functor.map_comp, Functor.map_comp, hf.back, hg.back]

theorem sub {f' : X ⟶ Y} (hf : Pinned f) (hf' : Pinned f') : Pinned (f - f') where
  delayed := hf.delayed.sub hf'.delayed
  back := by rw [Functor.map_sub, Functor.map_sub, hf.back, hf'.back]

theorem of_static {X Y : PropCat C} {f : X ⟶ Y} (hf : Delayed 0 f) :
    Pinned ((EntCat.static C).map f) where
  delayed := hf.estatic
  back := by
    suffices (EntCat.head C).map ((EntCat.static C).map f) = f by rw [this]
    ext
    simp

end Pinned

/-- An enlargement of a lane space, e.g. to padded endpoints. -/
structure Grow (X : EntCat C) where
  Y : EntCat C
  s : X ⟶ Y
  r : Y ⟶ X
  inv : s ≫ r = 𝟙 X
  s_pinned : Pinned s
  r_pinned : Pinned r

namespace Grow

def same (X : EntCat C) : Grow X where
  Y := X
  s := 𝟙 _
  r := 𝟙 _
  inv := by simp
  s_pinned := .id _
  r_pinned := .id _

variable {X : EntCat C} (g : Grow X)

/-- Transport by zero on the complement. -/
def enlarge (f : X ⟶ X) : g.Y ⟶ g.Y := g.r ≫ f ≫ g.s

@[simp]
theorem same_enlarge (f : X ⟶ X) : (same X).enlarge f = f := by simp [enlarge, same]

theorem comp (f f' : X ⟶ X) :
    g.enlarge f ≫ g.enlarge f' = g.enlarge (f ≫ f') := by
  simp only [enlarge, Category.assoc, reassoc_of% g.inv]

theorem pinned {f : X ⟶ X} (hf : Pinned f) : Pinned (g.enlarge f) :=
  g.r_pinned.comp (hf.comp g.s_pinned)

theorem delayed {f : X ⟶ X} {δ : ℝ} (hf : Delayed δ f) : Delayed δ (g.enlarge f) := by
  simpa only [zero_add, add_zero, enlarge] using g.r_pinned.delayed.comp (hf.comp g.s_pinned.delayed)

end Grow

variable {I : Type*}

/-- Low-degree regime, restricting to sufficiently large T. -/
abbrev Low (T N : I → ℝ) (B t₀ : ℝ) :=
  {i // t₀ ≤ T i ∧ N i ≤ B * T i}

end BSD.P5.Windows

end OAI.NumberTheory.BirchSwinnertonDyer
