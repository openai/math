module

public import OAI.NumberTheory.BSD.Cat.Env.Realization
public import OAI.NumberTheory.BSD.Cat.Env.TensorOver
public import OAI.NumberTheory.BSD.C03.Ops
public import OAI.NumberTheory.BSD.C09.Chart.Warp
public import OAI.NumberTheory.BSD.Cat.Form.ChartBase
import OAI.NumberTheory.BSD.Cat.Form.ChartOps

/-!
# Tensor data and realization

Also the essential smallness condition on charts and further
realization API (compatibility with pairs, isomorphisms).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD

open ShaFiniteness Stage Obj

variable {G : Stage}

namespace Chart

variable [G.Full] {P : Palette G} (D : Chart P)

/-- Essential smallness of the category of expressions (with integral
maps). -/
def EssSmall : Prop :=
  ∃ (I : Type 1) (x : I → P.Expr), ∀ y : P.Expr, ∃ i e, D.Isom (x i) y e

theorem essSmall_of_small [Small.{1} P.Expr] : D.EssSmall := by
  let f := equivShrink.{1} P.Expr
  refine ⟨_, f.symm, fun y => ⟨f y, ?_⟩⟩
  rw [f.symm_apply_apply]
  exact ⟨_, D.isom_refl y⟩

end Chart

namespace Palette

variable [G.Tensor]

/-- Data of tensor product and unit. -/
structure TensorData (P : Palette G) where
  unit : P.Expr
  unitIso : P.obj unit ≅ₒ G.unit
  mul : P.Warp P P

namespace TensorData

variable {P : Palette G} (T : P.TensorData)

variable (x y z : P.Expr)

def assocIso :
    P.obj (T.mul.obj (T.mul.obj x y) z) ≅ₒ P.obj (T.mul.obj x (T.mul.obj y z)) :=
  let l := (T.mul.iso _ z).trans ((T.mul.iso x y).tens (.refl _))
  let r := (T.mul.iso x _).trans ((Iso.refl _).tens (T.mul.iso y z))
  l.trans ((Obj.assoc _ _ _).trans r.symm)

def braidIso :
    P.obj (T.mul.obj x y) ≅ₒ P.obj (T.mul.obj y x) :=
  (T.mul.iso x y).trans ((Obj.braid _ _).trans (T.mul.iso y x).symm)

def unitLeftIso : P.obj (T.mul.obj T.unit x) ≅ₒ P.obj x :=
  let l := (T.mul.iso _ x).trans (T.unitIso.tens (.refl _))
  l.trans (Obj.unitLeft _)

def unitRightIso : P.obj (T.mul.obj x T.unit) ≅ₒ P.obj x :=
  let l := (T.mul.iso x _).trans ((Iso.refl _).tens T.unitIso)
  l.trans (Obj.unitRight _)

/-- Preservation of structural isomorphisms. -/
structure Coherent [G.Full] (D : Chart P) : Prop where
  assoc (x y z : P.Expr) : D.Isom _ _ (T.assocIso x y z)
  braid (x y : P.Expr) : D.Isom _ _ (T.braidIso x y)
  unitLeft (x : P.Expr) : D.Isom _ _ (T.unitLeftIso x)
  unitRight (x : P.Expr) : D.Isom _ _ (T.unitRightIso x)

end TensorData
end Palette

namespace Envelope.Realization

variable {A : AC} {P : Palette A.G} {D : Chart P} (R : Realization A D)

theorem integral_of_map {x y : P.Expr} (f : R.bundle x ⟶ᵦ R.bundle y) :
    D.Integral x y f.fiber :=
  (R.integral_iff x y f.fiber).mp f.integral

theorem isom_of_iso {x y : P.Expr} (e : R.bundle x ≅ᵦ R.bundle y) :
    D.Isom x y e.fiber :=
  ⟨R.integral_of_map e.hom, R.integral_of_map e.symm.hom⟩

def mapIso {x y : P.Expr} {e : P.obj x ≅ₒ P.obj y} (he : D.Isom x y e) :
    R.bundle x ≅ᵦ R.bundle y :=
  (R.bundle x).ofIntegralIso (R.bundle y) e
    (R.map he.hom).integral (R.map he.symm_hom).integral

@[simp] theorem mapIso_fiber {x y : P.Expr} {e : P.obj x ≅ₒ P.obj y}
    (he : D.Isom x y e) : (R.mapIso he).fiber = e := rfl

theorem pair_integral (x y : P.Expr) :
    (R.bundle (P.pair x y)).Integral (R.bundle x ×ᵦ R.bundle y) (P.pairIso x y).hom :=
  ((R.map (D.integral_fst x y)).prod (R.map (D.integral_snd x y))).integral

/-- Realization respects pairs. -/
def pairIso (x y : P.Expr) :
    R.bundle (P.pair x y) ≅ᵦ R.bundle x ×ᵦ R.bundle y :=
  (R.pair_integral x y).toIso (by
    rw [AC.Bundle.mass_prod, R.mass, R.mass, R.mass, D.d_pair_top])

@[simp] theorem pairIso_fiber (x y : P.Expr) :
    (R.pairIso x y).fiber = P.pairIso x y := rfl

def isoOver {B E : A.Bundle} {e : B.fiber ≅ₒ E.fiber}
    (h : ∃ f : B ≅ᵦ E, f.fiber = e) : B ≅ᵦ E where
  obj := h.choose.obj
  fiber := e
  comm := by
    have hf := h.choose.comm
    rw [h.choose_spec] at hf
    exact hf

variable [A.Tensor]

/-- Realization respects tensors and unit. -/
structure Tensor (T : P.TensorData) : Prop where
  unit : ∃ e : R.bundle T.unit ≅ᵦ A.unit, e.fiber = T.unitIso
  tens (x y) : ∃ e : R.bundle (T.mul.obj x y) ≅ᵦ R.bundle x ⊗ᵦ R.bundle y,
    e.fiber = T.mul.iso x y

namespace Tensor

variable {R} {T : P.TensorData} (H : R.Tensor T)

include H

def unitIso : R.bundle T.unit ≅ᵦ A.unit :=
  isoOver H.unit

def tensIso (x y : P.Expr) :
    R.bundle (T.mul.obj x y) ≅ᵦ R.bundle x ⊗ᵦ R.bundle y :=
  isoOver (H.tens x y)

@[simp] theorem unitIso_fiber : H.unitIso.fiber = T.unitIso := rfl

@[simp] theorem tensIso_fiber (x y : P.Expr) :
    (H.tensIso x y).fiber = T.mul.iso x y := rfl

end Tensor
end Envelope.Realization

end OAI.NumberTheory.BSD
