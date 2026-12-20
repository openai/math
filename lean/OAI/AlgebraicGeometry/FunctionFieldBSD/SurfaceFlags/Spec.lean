module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.Basic
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.CutScheme
public import OAI.NumberTheory.Transcendence.Geo.Proj.Ample
public import OAI.NumberTheory.Transcendence.Geo.Proj.Tautological
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank

/-! # Geometric conditions on BFlag; static panel of the argument -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

namespace BFlag

variable {X S : Scheme.{0}} {k : Type} [Field k] (F : BFlag X)

abbrev D (m : ℕ) := X.thick F.x m

abbrev ι (m : ℕ) : F.D m ⟶ X := X.thickι F.x m

abbrev axisD (b : Side) (m : ℕ) : (F.D m).Raw := (F.ι m).rawMap (F.axis b)

abbrev K (b : Side) (m n : ℕ) := (F.D m).thick (F.axisD b m) n

abbrev κι (b : Side) (m n : ℕ) : F.K b m n ⟶ F.D m :=
  (F.D m).thickι (F.axisD b m) n

theorem nonunit_D {m} (p : F.D m) : ¬ IsUnit (F.x (F.ι m p)) :=
  fun h => (F.reg_x.thick m).nonunit p (h.pow _)

instance : Fintype Side := ⟨{.Y, .W}, fun b => by cases b <;> simp⟩

theorem generatesD (m : ℕ) :
    ((F.ι m).lineMap F.H).Generates (fun b => F.axisD b m) := by
  refine ⟨fun b => (F.reg_axis b).pull _, fun p => ?_⟩
  rcases F.unit_y_or_w (F.nonunit_D p) with h | h
  · exact ⟨.Y, h.map ((F.ι m).mapOs p)⟩
  · exact ⟨.W, h.map ((F.ι m).mapOs p)⟩

def onLine (π : X ⟶ S) (m : ℕ) : F.D m ⟶ S ⨯ PSpace Side :=
  prod.lift (F.ι m ≫ π) (F.generatesD m).hom

/-- Flag in a flat family; allows x-dilation. -/
structure Over (π : X ⟶ S) (d : ℕ) : Prop where
  two_le : 2 ≤ d
  flat : Flat π
  qc : QuasiCompact π
  lft : LocallyOfFiniteType π
  sep : IsSeparated π
  x_regular (p : X) : IsRegular (F.x p)
  finite_onLine : IsFinite (F.onLine π 1)
  flat_onLine : Flat (F.onLine π 1)
  rank_onLine (p) : (F.onLine π 1).finrank p = d

structure Split (π : X ⟶ S) (d : ℕ) : Prop extends F.Over π d where
  hx_eq : F.Hx = F.H
  split (b) (i : Fin d) :
    ∃ σ : S ⟶ X, σ ≫ π = 𝟙 S ∧ σ.rawMap F.x = 0 ∧ σ.rawMap (F.axis b) = 0 ∧
      ∀ j : Fin d, σ.rawMap (F.mark b j) = if i = j then 1 else 0

structure Surface (π : X ⟶ Sp k) (d : ℕ) : Prop extends F.Split π d where
  projective : IsProjective π
  ample : F.H.IsAmple
  integral : IsIntegral X
  integral_D : IsIntegral (F.D 1)
  dim : Order.krullDim X = 2
  dim_D : Order.krullDim (F.D 1) = 1

end BFlag

structure Panel (k : Type) [Field k] (d : ℕ) where
  X : Scheme.{0}
  π : X ⟶ Sp k
  F : BFlag X
  surface : F.Surface π d

namespace Panel

variable {k : Type} [Field k] {d : ℕ} (P : Panel k d)

abbrev D := P.F.D
abbrev ι := P.F.ι
abbrev K := P.F.K
abbrev κι := P.F.κι

end Panel

end OAI.AlgebraicGeometry.FunctionFieldBSD
