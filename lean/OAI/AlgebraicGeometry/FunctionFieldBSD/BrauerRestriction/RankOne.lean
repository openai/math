module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Bound
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.CMPure
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Polarized
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.CutScheme
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.GenericLine
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.Sheaf
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.Tensor

/-!
# Rank-one threshold (spec)

Let D be an ample divisor on X. Suppose a tensor P = A ⊗ B (opposite
charges) admits an expression P|_(dD) = E ⊗ F, endowing the same
factors with new (neutral) transports — this equality is strict in
raw strict-henselian coordinates, so decomposables for E ⊗ F are a priori
decomposable also with respect to A,B.

Assume d ≥ twice the regularity bound of P and of E,F restricted to D,
plus a constant. Then if E,F both admit nonzero sections over dD,
the gerbe splits at the generic point.
-/

@[expose] public section

open CategoryTheory _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Slab

structure Threshold {X : Scheme.{0}} [IsIntegral X] (L : X.Line) (s : X.Raw)
    (C : ℤ) : Prop where
  detect {d : ℕ} {b : ℤ}
    {i j : Type} [Fintype i] [Fintype j] [DecidableEq i] [DecidableEq j]
    {A : X.TB i} {B : X.TB j} {g : X.Gerb}
    {E : (X.thick s d).TB i} {F : (X.thick s d).TB j}
    (hd : 1 ≤ d) (h : 2*b + C ≤ d)
    (hA : A.Charge g) (hB : B.Charge g⁻¹)
    (hE : E.Neutral) (hF : F.Neutral)
    (eq : (A.tensor B).pull (X.thickι s d) = E.tensor F)
    (bd : (A.tensor B).sheaf.HasBound L b)
    (bdE : (E.pull (X.thickIncl s hd)).sheaf.HasBound ((X.thickι s 1).lineMap L) b)
    (bdF : (F.pull (X.thickIncl s hd)).sheaf.HasBound ((X.thickι s 1).lineMap L) b)
    (neE : Nontrivial E.sheaf.Sections)
    (neF : Nontrivial F.sheaf.Sections) :
    g.GenericLine

class RankOne : Prop where
  exists_threshold {X : Scheme.{0}} [IsIntegral X] {L : X.Line} {s : X.Raw}
    [IsIntegral (X.thick s 1)] {k : Type} [Field k]
    (f : X ⟶ Sp k) [IsProper f]
    (ha : L.IsAmple) (hs : L.Reg s) (hn : ∀ x, IsRegular (s x))
    {dimX dimD : ℕ} (hX : X.CMPure dimX) (hD : (X.thick s 1).CMPure dimD)
    (hx : 2 ≤ dimX) (hy : 1 ≤ dimD) :
    ∃ C, 0 ≤ C ∧ Threshold L s C

end OAI.AlgebraicGeometry.FunctionFieldBSD.Slab
