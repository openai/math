module

public import OAI.NumberTheory.BSD.C03.Realize.Raw
public import OAI.NumberTheory.BSD.C03.Form.Tensor
public import OAI.NumberTheory.BSD.C03.Form.Transport
public import OAI.NumberTheory.BSD.C03.Place.Defs
public import OAI.NumberTheory.BSD.Cat.Link

@[expose] public section
noncomputable section
set_option autoImplicit false
open Classical OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.AddSeed

namespace OAI.NumberTheory.BSD.Realize.Raw

variable {V : Type} {ν : V → ℝ} (R : Raw ν)

structure Embedding (A : AC) [A.Tensor] where
  j : Stage.AddFun R.G A.G
  [exactJ : j.Exact]
  [volJ : j.Vol]
  [monoidalJ : j.Monoidal]

  form (x : R.P.Obj) : A.Form (j.obj (R.F.obj x))
  neutral (x) : (form x).bundle.Neutral
  integral {x y} (f : x ⟶ₚ y) :
    (form x).Integral (form y) (j.map (R.F.map f))
  tens (x y) :
    (form (x ⊗ₚ y)).transport ((j.mapIso (R.F.tensIso x y)).trans (j.tensIso _ _)) =
      (form x).tens (form y)
  unit :
    (form R.P.unit).transport ((j.mapIso R.F.unitIso).trans j.unitIso) = A.unit.form

  deg (x) (X : R.Cut x) :
    (form x).bundle.deg (j.cut X) = negTop (R.h x X)

  place : V → A.Place
  weight (v) : (place v).n = ν v
  coprime {v w} : v ≠ w → (place v).coprime (place w)
  dlen_inf_spec (x v) {t : ℝ} (ht : 0 ≤ t) (X Y : R.Cut x) :
    A.dlen ((place v).spec t (form x).bundle (j.cut X) ⊓
      (place v).spec t (form x).bundle (j.cut Y)) =
      ν v * len ((R.con x).spec v X t ⊓ (R.con x).spec v Y t)

attribute [instance] Embedding.exactJ Embedding.volJ Embedding.monoidalJ

end OAI.NumberTheory.BSD.Realize.Raw
