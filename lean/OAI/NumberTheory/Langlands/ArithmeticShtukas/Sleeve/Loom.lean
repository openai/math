module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Power
public import OAI.NumberTheory.Langlands.Sealed
public import OAI.NumberTheory.Langlands.CompleteDef

/-! Period controls at each positive depth for vertical descent. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve

open CategoryTheory

abbrev Depth := {d : ℝ // 0 < d}

variable {C D : TriCat.{0}}

structure Loom (P : Price C) where
  T : Depth → (C ⥤ C)
  g : ∀ d, T d ⟶ T d
  display (d) : P.Display P (T d)
  fee (d) : P.Fee (fun X => P.cost ((g d).app X))
  nil_susp (d : Depth) (k : ℕ) ⦃X Y⦄ : C.susp X Y →
    (power ((g d).app Y) k = 0 ↔ power ((g d).app X) k = 0)

namespace Loom

variable {P : Price C} {Q : Price D}

def K (t : Loom P) (d : Depth) (X : C) : ℝ := P.cost ((t.g d).app X)

/-- Control and thickness. Phase bounds are included since transfer may
commute with the period only up to a further display. -/
structure Tight (t : Loom P) (d : Depth) (k : ℕ) (X : C) : Prop where
  bound (δ : Depth) : t.K δ X ≤ k * (δ : ℝ)
  nil : power ((t.g d).app X) k = 0
  phase : P.Icc (-k) k X

def Passes (t : Loom P) (t' : Loom Q) (F : C ⥤ D) : Prop :=
  ∀ k, ∃ l, ∀ ⦃d X⦄, t.Tight d k X → t'.Tight d l (F.obj X)

end Loom

open Filter

/-- We work at depths `w/(j+1)`, estimating the record uniformly along
a common filter on `j`. -/
structure Mesh where
  w : Depth
  along : Filter ℕ
  neBot : along.NeBot

def Mesh.d (m : Mesh) (j : ℕ) : Depth :=
  ⟨(m.w : ℝ) / (j + 1 : ℝ), div_pos m.w.property (by positivity)⟩

namespace Loom

variable {P : Price C}

/-- Layer hypotheses on the starting category. The bound asks only
pointwise control of all passive images of a fixed object. No
`T(g)=g_T` or centrality is assumed; a period may just divide the
next one. -/
structure Layers (t : Loom P) (m : Mesh) (y : C → ℝ) : Prop where
  bound (X : C) : ∃ B : ℝ, ∀ j (δ : Depth),
    t.K δ ((t.T (m.d j)).obj X) ≤ B * (δ : ℝ)
  nil (X : C) (j : ℕ) : power ((t.g (m.d j)).app X) (j + 1) = 0
  preserves (X : C) (j : ℕ) : y ((t.T (m.d j)).obj X) = y X
  factor (X : C) (j : ℕ) :
    ∃ f, (t.T (m.d j)).map ((t.g (m.d j)).app X) ≫ f =
      (t.g (m.d j)).app ((t.T (m.d j)).obj X)

end Loom

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve
