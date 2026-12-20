module
public import OAI.NumberTheory.BSD.Cat.Cyl.Ambient
public import OAI.NumberTheory.BSD.Cat.Link

/-!
# Tensor reconstruction on retained sublattices

See `Ambient` for setup.

* `A.IsRetained ret`: sublattices on the ambient model (shared
  background `b`) satisfying closure properties.
* `A.Independent ret`: vanishing of discrepancy on those sublattices,
  i.e., rank multiplicativity on shared-background rectangles.
* `A.Reconstruction ret`: a new tensor category over the old one,
  with an additive/exact/rank-preserving comparison identifying its
  subobjects on generators with the retained cuts.
* `A.reconstruct`: existence of such data.

This file is the interface; existence proof elsewhere. (Additive case
by `OAI.NumberTheory.BSD.Cat.Retain`; upgrade to tensor via `OAI.NumberTheory.BSD.Cat.Cyl.API`.)
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Cat
open ShaFiniteness Stage
open scoped ShaFiniteness.AddSeed

namespace Ambient

variable {S : AddSeed} [S.Tensor] {G : Stage} [G.Tensor]
variable {M : S.Model G} [M.Monoidal]
variable (A : Ambient M) (ret : ∀ x, (A.obj x).Cut → Prop)

structure IsRetained : Prop where
  old {x} (U : (M.obj x).Cut) : ret x (A.old U)
  inf {x U V} : ret x U → ret x V → ret x (U ⊓ V)
  map {x y : S.Obj} (f : x ⟶ₚ y) {U} : ret x U → ret y ((A.model.map f).map U)
  comap {x y : S.Obj} (f : x ⟶ₚ y) {V} : ret y V → ret x ((A.model.map f).comap V)
  right (y) {x U} : ret x U → ret _ (A.right y U)
  closed (x) : IsClosed {U | ret x U}

def Independent : Prop :=
  ∀ ⦃x y U V⦄, ret x U → ret y V → A.disc U V = 0

/-- Tensor comparison for postcomposition of the generator model with `J`. -/
def postIso (M : S.Model G) [M.Monoidal] {D : Stage} [D.Tensor]
    (J : AddFun G D) [J.Monoidal] (x y : S.Obj) :
    J.obj (M.obj (x ⊗ₚ y)) ≅ₒ J.obj (M.obj x) ⊗ₒ J.obj (M.obj y) :=
  (J.mapIso (M.tensIso x y)).trans (J.tensIso _ _)

structure Reconstruction where
  D : Stage
  [full : D.Full]
  [bounded : D.Bounded]
  [tensor : D.Tensor]
  [flat : D.TensorFlat]
  [tvol : D.TensorVol]
  J : AddFun G D
  [exactJ : J.Exact]
  [volJ : J.Vol]
  [monoidalJ : J.Monoidal]
  gen : (M.post J).Generates
  R : AddFun D A.H
  [exactR : R.Exact]
  [volR : R.Vol]
  α (X : G.Obj) : R.Link (J.obj X) (A.act.obj X)
  natural {X Y : G.Obj} (f : X ⟶ₒ Y) :
    (α X).relHom (α Y) (J.map f) (A.act.map f)
  cut {X : G.Obj} (U : X.Cut) :
    (α X).cut (J.cut U) = A.act.cut U
  ret_iff (x) (U : (A.obj x).Cut) : ret x U ↔ ∃ P, (α (M.obj x)).cut P = U
  right (y) {x} (P : (J.obj (M.obj x)).Cut) :
    (α (M.obj (x ⊗ₚ y))).cut ((postIso M J x y).symm.hom.map
      ((J.obj (M.obj y)).tensRight.cut P)) = A.right y ((α (M.obj x)).cut P)
  left (x) {y} (Q : (J.obj (M.obj y)).Cut) :
    (α (M.obj (x ⊗ₚ y))).cut ((postIso M J x y).symm.hom.map
      ((J.obj (M.obj x)).tensLeft.cut Q)) = A.left x ((α (M.obj y)).cut Q)

namespace Reconstruction
attribute [instance] full bounded tensor flat tvol exactJ volJ monoidalJ exactR volR

variable {A ret} (P : A.Reconstruction ret)

/-- Specialize the comparison to generators. -/
def link (x : S.Obj) : P.R.Link ((M.post P.J).obj x) (A.obj x) := P.α (M.obj x)

theorem rel {x y : S.Obj} (f : x ⟶ₚ y) :
    (P.link x).relHom (P.link y) ((M.post P.J).map f) (A.model.map f) :=
  P.natural (M.map f)

theorem old {x} (U : (M.obj x).Cut) :
    (P.link x).cut (P.J.cut U) = A.old U :=
  P.cut U

theorem retained {x} (U : ((M.post P.J).obj x).Cut) : ret x ((P.link x).cut U) :=
  (P.ret_iff x _).mpr ⟨U,rfl⟩

end Reconstruction
end Ambient

/-- Existence of reconstruction over a rank-one background. -/
class RetainedTensors : Prop where
  reconstruct {S : AddSeed.{2,1}} [S.Tensor] {G : Stage} [G.Tensor] [G.TensorFlat] [G.TensorVol]
    {M : S.Model G} [M.Monoidal] (A : Ambient M) (small : S.EssSmall) (gen : M.Generates)
    (one : A.b.vol = 1) {ret} (h : A.IsRetained ret) (indep : A.Independent ret) :
    Nonempty (A.Reconstruction ret)

namespace Ambient

export RetainedTensors (reconstruct)

end Ambient
end OAI.NumberTheory.BSD.Cat
