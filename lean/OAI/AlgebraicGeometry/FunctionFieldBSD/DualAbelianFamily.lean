module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Bi
public import OAI.AlgebraicGeometry.FunctionFieldBSD.GlobalFunctionFields.Window
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Definition
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Lift

/-! # Dual families over an open in the curve -/

@[expose] public section
noncomputable section
open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence AGp

namespace OAI.AlgebraicGeometry.FunctionFieldBSD
variable {B : Base}

/-- A pair of dual abelian schemes on an open, their generic fibers, and Néron models. -/
structure Family (w : Window B) where
  A : AGp w.U
  D : AGp w.U
  P : Bi A D
  dual : DualPair A D P
  Aη : AGp (Sp B.K)
  Dη : AGp (Sp B.K)
  N : NeronModel B.η.hom Aη
  M : NeronModel B.η.hom Dη
  aU : Cart w.j A N.G
  dU : Cart w.j D M.G

namespace Family
variable {w : Window B} (f : Family w)

def aη : Cart w.η f.Aη f.A := (f.N.cart.exists_factor f.aU w.triangle).choose

def dη : Cart w.η f.Dη f.D := (f.M.cart.exists_factor f.dU w.triangle).choose

lemma aη_comp : (f.aη.comp f.aU).cast w.triangle = f.N.cart :=
  (f.N.cart.exists_factor f.aU w.triangle).choose_spec

lemma dη_comp : (f.dη.comp f.dU).cast w.triangle = f.M.cart :=
  (f.M.cart.exists_factor f.dU w.triangle).choose_spec

def Pη : Bi f.Aη f.Dη := f.P.base f.aη f.dη

theorem isDual : IsDual f.Aη f.Dη f.Pη := f.dual.fiber _ _

instance : Smooth f.A.alg.π := f.dual.left.smooth
instance : Smooth f.D.alg.π := f.dual.right.smooth
instance : Smooth f.Aη.alg.π := f.isDual.left.smooth
instance : Smooth f.Dη.alg.π := f.isDual.right.smooth

end OAI.AlgebraicGeometry.FunctionFieldBSD.Family
