module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.Package
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.Selmer
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Heights.NearZero
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Heights.NeronTateHeight
public import OAI.AlgebraicGeometry.FunctionFieldBSD.TateShafarevich.Definition

/-!
# Spec: arithmetic cohomology of Selmer complexes
-/

@[expose] public section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Sel

class Arithmetic : Prop where
  obtain_package {p : ℕ} [Fact p.Prime] (f : Family (Line.win p))
      {h : f.Aη.ratPt →+ f.Dη.ratPt →+ ℚ} (hh : IsHeight (Line.B p) _ _ f.Pη h)
      (fg : Module.Finite ℤ f.Dη.ratPt)
      (D : Condition f.A) (hs : D.Sound) (hn : NearZero f D)
      (ht : Module.IsTorsionFree ℤ D.loc.ker) :
    Nonempty (Package D.frame h D.Q ((Line.B p).Sha f.Aη))

end OAI.AlgebraicGeometry.FunctionFieldBSD.Sel
