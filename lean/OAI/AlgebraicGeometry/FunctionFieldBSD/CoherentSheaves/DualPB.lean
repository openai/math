module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.DualVB
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Pull
public import OAI.NumberTheory.Transcendence.Geo.QC.Push
import OAI.NumberTheory.Transcendence.PeriodRelations.Ogus.Tensor

/-! Duals and pullback. -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace OAI.NumberTheory.Transcendence.ModSh

variable {X Y : Scheme.{0}} {f : Y ⟶ X} {M N P : X.Mod} {M' N' P' : Y.Mod}
  {u : Map f.map𝒪 M M'} {v : Map f.map𝒪 N N'}

def Pairing.bc (p : M.Pairing N P) (hu : u.IsBC) (hv : v.IsBC)
    (w : Map f.map𝒪 P P') : M'.Pairing N' P' :=
  ((hu.tensor hv).lift (w.precomp p.lift)).curry

lemma Pairing.bc_apply (p : M.Pairing N P) (hu : u.IsBC) (hv : v.IsBC)
    (w : Map f.map𝒪 P P') (y : Y) (m : M (f y)) (n : N (f y)) :
    p.bc hu hv w y (u y m) (v y n) = w y (p _ m n) := by
  change (hu.tensor hv).lift (w.precomp p.lift) y
    (u y m ⊗ₜ[Y.𝒪 y] v y n) = _
  rw [← u.tensor_tmul v, Map.IsBC.lift_apply]
  exact congrArg (w y) (p.lift_tmul (f y) m n)

namespace Map.IsBC

def ihomMap (hu : u.IsBC) (h : M.FP) (v : Map f.map𝒪 N N') :
    Map f.map𝒪 (h.ihom N) ((hu.fp h).ihom N') :=
  ((h.ihom N).unit f).postcomp
    ((hu.fp h).curry ((h.eval N).bc ((h.ihom N).isBC_unit f) hu v))

lemma ihomMap_apply (hu : u.IsBC) (h : M.FP) (v : Map f.map𝒪 N N')
    (y : Y) (g : M (f y) →ₗ[X.𝒪 (f y)] N (f y)) (m : M (f y)) :
    hu.ihomMap h v y g (u y m) = v y (g m) :=
  (h.eval N).bc_apply ((h.ihom N).isBC_unit f) hu v y g m

abbrev fdualMap (hu : u.IsBC) (h : M.FP) :
    Map f.map𝒪 h.fdual (hu.fp h).fdual :=
  hu.ihomMap h f.map𝒪.toMod

lemma fdualMap_apply (hu : u.IsBC) (h : M.FP)
    (y : Y) (g : Module.Dual (X.𝒪 (f y)) (M (f y))) (m : M (f y)) :
    hu.fdualMap h y g (u y m) = f.map𝒪 y (g m) :=
  hu.ihomMap_apply h f.map𝒪.toMod y g m

lemma fdual (hu : u.IsBC) (h : M.VB) : (hu.fdualMap h.fp).IsBC := by
  intro y
  have := (h (f y)).free
  have := (h (f y)).finite
  have he : hu.fdualMap h.fp y = OAI.NumberTheory.Transcendence.PeriodRelations.Ogus.dualMap (u y) :=
    LinearMap.ext fun g => (hu y).ext fun m =>
      (hu.fdualMap_apply h.fp y g m).trans (OAI.NumberTheory.Transcendence.PeriodRelations.Ogus.dualMap_apply (hu y) _ _).symm
  rw [he]
  exact OAI.NumberTheory.Transcendence.PeriodRelations.Ogus.dualMapBC (hu y)

end Map.IsBC

def VB.pbFdual (h : M.VB) (f : Y ⟶ X) :
    (h.fp.fdual.pb f).Equiv (h.fp.pb f).fdual :=
  ((M.isBC_unit f).fdual h).pbEquiv

lemma VB.pbFdual_apply (h : M.VB) (f : Y ⟶ X)
    (y : Y) (g : Module.Dual (X.𝒪 (f y)) (M (f y))) (m : M (f y)) :
    h.pbFdual f y (h.fp.fdual.unit f y g) (M.unit f y m) = f.map𝒪 y (g m) := by
  rw [pbFdual, Map.IsBC.pbEquiv_unit, Map.IsBC.fdualMap_apply]

def VB.pbDual (h : M.VB) (f : Y ⟶ X) :
    (M.dual.pb f).Equiv (M.pb f).dual := by
  rw [dual_eq h.fp, dual_eq (h.fp.pb f)]
  exact h.pbFdual f

end OAI.NumberTheory.Transcendence.ModSh
