module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Gauge
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Sheet
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Book

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

namespace Deformation

open Plane BFlag

variable {S T X Y : Scheme.{0}} {k : Type} [Field k] {d : ℕ}

/-- Line on the plane in which spectral coordinate lives. -/
abbrev stageLine (N : S.Line) := (F S).H * (π S).lineMap N

/-- Spectral family with lifted corner sections and markings. -/
structure Family (S : Scheme.{0}) (d : ℕ) where
  X : Scheme.{0}
  p : X ⟶ Plane S
  two : 2 ≤ d
  N : S.Line
  P : Polynomial (Plane S).Raw
  u : X.Raw
  book : Book d (stageLine N) P
  casts : Casts (stageLine N) P p u
  cover : IsCover d p
  a : Side → Fin d → S.Raw
  ink : Gauge S
  mark : Side → ℕ → X.Raw
  reg_mark (b i) (x : X) : IsUnit ((flag p).z x) →
    ((p ≫ π S).lineMap ink.L).RegAt x (mark b i)
  roots (b i) :
    ∃ σ, σ ≫ p = corner S b ∧ σ.rawMap u = a b i ∧
      ∀ j : Fin d, σ.rawMap (mark b j) = if i = j then ink.t else 0

namespace Family

variable (M : Family S d)

abbrev s := M.p ≫ π _
abbrev F := flag M.p

/-- Attachment of a sheet to a family. For projected endpoints this will
be Cartesian; also used with pre-composition by projection. -/
structure Attaches (o : Sp k ⟶ S) (U : Sheet k d) (i : U.X ⟶ M.X) : Prop where
  square : i ≫ M.p = U.p ≫ map o

  u : i.rawMap M.u = U.u
  a (b j) : o.rawMap (M.a b j) = Sp.raw (U.a b j)
  good : M.ink.pull o = 1

def Contains (o : Sp k ⟶ S) (U : Sheet k d) : Prop :=
  ∃ i, M.Attaches o U i ∧ IsPullback i U.s M.s o

/-- Fully marked pullback flag. -/
structure Painted (G : BFlag X) (i : X ⟶ M.X) : Prop where
  hx : G.Hx = i.lineMap M.F.H
  h : G.H = i.lineMap M.F.H
  x : G.x = i.rawMap M.F.x
  y : G.y = i.rawMap M.F.y
  w : G.w = i.rawMap M.F.w
  mark (b j) : G.mark b j = i.rawMap (M.mark b j)

variable {M} {i : X ⟶ M.X} {G : BFlag X}

lemma Painted.pull (h : M.Painted G i) (j : Y ⟶ X) : M.Painted (G.pull j) (j ≫ i) := by
  constructor
  all_goals simp [h.hx,h.h,h.x,h.y,h.w,h.mark]

lemma Painted.unique {G' : BFlag X} (h : M.Painted G i) (h' : M.Painted G' i) : G = G' :=
  BFlag.ext (h.hx.trans h'.hx.symm) (h.h.trans h'.h.symm) (h.x.trans h'.x.symm)
    (h.y.trans h'.y.symm) (h.w.trans h'.w.symm)
    (funext fun b => funext fun j => (h.mark b j).trans (h'.mark b j).symm)

end Family
end Deformation
end OAI.AlgebraicGeometry.FunctionFieldBSD
