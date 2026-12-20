module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Functorial
public import OAI.NumberTheory.Transcendence.Geo.ModSh.VB
public import OAI.NumberTheory.Transcendence.Geo.Proj.LineScheme
public import OAI.NumberTheory.Transcendence.Geo.Proj.LineBC
import OAI.NumberTheory.Transcendence.Geo.QC.Push
import OAI.NumberTheory.Transcendence.PeriodRelations.Ogus.Tensor

/-!
# Pullback of modules
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Function
open scoped TensorProduct

namespace OAI.NumberTheory.Transcendence.ModSh

variable {X Y : Scheme.{0}} {M N : X.Mod} {M' N' : Y.Mod} {f : Y ⟶ X}

lemma Map.IsBC.tensor {u : Map f.map𝒪 M M'} {v : Map f.map𝒪 N N'}
    (hu : u.IsBC) (hv : v.IsBC) : (u.tensor v).IsBC :=
  fun y => OAI.NumberTheory.Transcendence.PeriodRelations.Ogus.tensorBC (hu y) (hv y)

lemma Map.IsBC.vbOfRank {u : Map f.map𝒪 M M'} (hu : u.IsBC) {r : ℕ}
    (h : M.VBOfRank r) : M'.VBOfRank r :=
  fun _ => hu.isPullOn.freeAt Filter.univ_mem (h _)

variable (f)

lemma QC.pb (h : M.QC) : (M.pb f).QC := (M.isBC_unit f).qc h

lemma FP.pb (h : M.FP) : (M.pb f).FP := (M.isBC_unit f).fp h

lemma VB.pb (h : M.VB) : (M.pb f).VB := (M.isBC_unit f).vb h

lemma VBOfRank.pb {r : ℕ} (h : M.VBOfRank r) : (M.pb f).VBOfRank r :=
  (M.isBC_unit f).vbOfRank h

variable (M N) (L : X.Line)

def pbSelf : (X.𝒪.self.pb f).Equiv Y.𝒪.self :=
  f.map𝒪.isBC_toMod.pbEquiv

lemma pbSelf_unit (y : Y) (r : X.𝒪 (f y)) :
    pbSelf f y (X.𝒪.self.unit f y r) = f.map𝒪 y r :=
  f.map𝒪.isBC_toMod.pbEquiv_unit y r

def pbTensor : ((M.tensor N).pb f).Equiv ((M.pb f).tensor (N.pb f)) :=
  ((M.isBC_unit f).tensor (N.isBC_unit f)).pbEquiv

lemma pbTensor_unit_tmul (y : Y) (m : M (f y)) (n : N (f y)) :
    M.pbTensor N f y ((M.tensor N).unit f y (m ⊗ₜ[X.𝒪 (f y)] n)) =
      M.unit f y m ⊗ₜ[Y.𝒪 y] N.unit f y n :=
  (((M.isBC_unit f).tensor (N.isBC_unit f)).pbEquiv_unit y _).trans
    ((M.unit f).tensor_tmul (N.unit f) y m n)

def pbTwist : ((M.twist L).pb f).Equiv ((M.pb f).twist (f.lineMap L)) :=
  ((M.isBC_unit f).twist L).pbEquiv

lemma pbTwist_unit (y : Y) (m : M (f y)) :
    M.pbTwist f L y ((M.twist L).unit f y m) = M.unit f y m :=
  ((M.isBC_unit f).twist L).pbEquiv_unit y m

def pbLine : (L.toMod.pb f).Equiv (f.lineMap L).toMod :=
  (f.map𝒪.isBC_mapLine L).pbEquiv

lemma pbLine_unit (y : Y) (r : X.𝒪 (f y)) :
    pbLine f L y (L.toMod.unit f y r) = f.map𝒪 y r :=
  (f.map𝒪.isBC_mapLine L).pbEquiv_unit y r

end OAI.NumberTheory.Transcendence.ModSh
