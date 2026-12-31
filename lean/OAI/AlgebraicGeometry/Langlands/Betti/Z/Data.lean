module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.GAlg.Seal
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Square
public import Mathlib.Analysis.Complex.Basic

/-! # Abstract seal argument: input data -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Betti.Z
open EtaleTheory HTheory CategoryTheory NumberTheory.Langlands.AG Space

variable (T B : HTheory ℂ ℂ)

variable {X : Over (spec ℂ)} {d : ℕ}

/-- Supported on diagonal. -/
def DiagSupport (S : Square X d) (z : B.H S.Y (2*d)) : Prop :=
  ∀ ⦃U : Over (spec ℂ)⦄ (j : U ⟶ S.Y), OpenImm j.left →
    Disjoint (Set.range (ptMap j.left)) (Set.range (ptMap S.diag.left)) →
    B.pull j _ z = 0

/-- Topological inputs to diagonal argument. -/
structure Sink : Prop where
  point : (B.H (basePt ℂ)).Point
  disjoint {ι : Type} [Finite ι] {X : Over (spec ℂ)} {Y : ι → Over (spec ℂ)} {f : ∀ i, Y i ⟶ X}
    (hX : SP X) (hY : ∀ i, SP (Y i)) (hf : Pieces f) (n : ℕ) :
    Function.Bijective (B.piecesMap f n)
  kunneth {X : Over (spec ℂ)} {d} (S : Square X d) :
    GMod.Kunneth (B.cross S.l S.r)
  central {X : Over (spec ℂ)} {d} (S : Square X d) (z : B.H S.Y (2*d)) :
    DiagSupport B S z → B.Central S z

structure Thin (G : B.Filtration) : Prop where
  cupFil {X : Over (spec ℂ)} (hx : CSP X) {d : ℕ} (hd : dim X.left = d) :
    GAlg.CupFil (G X) d
  pull {X Y : Over (spec ℂ)} (hx : SP X) (hy : SP Y) (f : X ⟶ Y) {n p x} :
    x ∈ G Y n p → B.pull f n x ∈ G X n p

abbrev Map := ∀ ⦃X : Over (spec ℂ)⦄, SP X → (T.H X).Hom (B.H X)

variable {T B}

def Natural (f : Map T B) : Prop :=
  ∀ ⦃X Y : Over (spec ℂ)⦄ (hx : SP X) (hy : SP Y) (g : X ⟶ Y) ⦃n⦄ (x : T.H Y n),
    f hx n (T.pull g n x) = B.pull g n (f hy n x)

def Strict (f : Map T B) (F : T.Filtration) (G : B.Filtration) : Prop :=
  ∀ ⦃X : Over (spec ℂ)⦄ (hx : SP X) ⦃n p x⦄, f hx n x ∈ G X n p ↔ x ∈ F X n p

def Preserves (f : Map T B) (F : T.Filtration) (G : B.Filtration) : Prop :=
  ∀ ⦃X : Over (spec ℂ)⦄ (hx : SP X) ⦃n p x⦄, x ∈ F X n p → f hx n x ∈ G X n p

def Bijective (f : Map T B) : Prop :=
  ∀ ⦃X : Over (spec ℂ)⦄ (hx : SP X) n, Function.Bijective (f hx n)

variable (B)

/-- Class assignment, normalized or not. -/
abbrev Classes := ∀ ⦃X : Over (spec ℂ)⦄, SP X → Pic X.left →+ B.H X 2

variable {B}

def via (f : Map T B) : Classes B :=
  fun {X} h => (f h 2).toAddMonoidHom.comp (T.c X)

/-- A chart making the point ideal principal. -/
structure PointChart (d : ℕ) {X U : Over (spec ℂ)} (x : basePt ℂ ⟶ X) (q : U ⟶ X)
    (I : QIdeal X.left) (s : QIdeal.Stamp U.left) : Prop where
  pos : 0 < d
  cspX : CSP X
  cspU : CSP U
  dimX : dim X.left = d
  dimU : dim U.left = d
  defines : I.Defines x.left
  ideal : s.ideal = I.pull q.left
  iso : IsoOver q.left I.good

structure Sharp (c : Classes B) : Prop where
  support {X U : Over (spec ℂ)} (hx : SP X) (u : U ⟶ X)
    (hu : OpenImm u.left) (l : Pic X.left) (h : Pic.pull u.left l = 0) :
    B.pull u 2 (c hx l) = 0
  point {d : ℕ} {X U : Over (spec ℂ)} {x : basePt ℂ ⟶ X} {q : U ⟶ X} {I} {s}
    (h : PointChart d x q I s) :
    (B.H U).pow (c h.cspU.toSP s.L.cls) d ≠ 0

/-- PD consequence for Betti. -/
structure Duality (G : B.Filtration) : Prop where
  finite {X : Over (spec ℂ)} (hx : SP X) (n : ℕ) : Module.Finite ℂ (B.H X n)
  pd {X : Over (spec ℂ)} {d : ℕ} (S : Square X d) : ∃ z, B.PD S z
  opposite {X : Over (spec ℂ)} (hx : CSP X) {d : ℕ} (hd : dim X.left = d) :
    GAlg.OppositeCup (G X) (2*d) d

/-- Geometric input to point-class argument. -/
def Slices (S : Square X d) (ρ : Resolution d S.diag) : Prop :=
  ∃ (U : Over (spec ℂ)) (q : U ⟶ X) (v : U ⟶ ρ.B) (I : QIdeal X.left),
    PointChart d S.pt q I (ρ.s.pull v.left) ∧
    q ≫ S.slice S.pt = v ≫ ρ.π

def Target (f : Map T B) : Prop :=
  Bijective f ∧ ∀ ⦃X : Over (spec ℂ)⦄ ⦃d : ℕ⦄ (S : Square X d), ∃ z, B.PD S z

end OAI.AlgebraicGeometry.Langlands.Betti.Z
