import OAI.Geometry.Skein.CupCap.Duality
import OAI.Geometry.Skein.SpatialAlgebra.Reflection

/-!
Cup pairings determine mates of morphisms. Reflection reverses products and is compatible with
transport of the two endpoints.
-/

namespace OAI.Geometry.Skein.CupCap

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG Function _root_.CategoryTheory
open TangleCategory EnhancedSewing FramedFamily PhasedTangle Cylinder BallGerm CylinderMovie
  LittleDisks CylinderReparam
open OAI.CategoryTheory.DG SpatialAlgebra

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} {e : Cylinder.Boundary h Y}

abbrev CupSystem.Hom (F : GlobalDiagram h) {M : Manifold.Collars.CollaredPiece 2}
    {b : Background h M}
    (x y : DecoratedTangle b) :=
  (actual F b).cohomHom x y

namespace CupSystem

variable {F : GlobalDiagram h}

def castEndpoints {M : Manifold.Collars.CollaredPiece 2} {b : Background h M}
    {x y x' y' : DecoratedTangle b}
    (u : x = x') (v : y = y') (f : CupSystem.Hom F x y) : CupSystem.Hom F x' y' :=
  u ▸ v ▸ f

abbrev mapHom {M N : Manifold.Collars.CollaredPiece 2} {b : Background h M} {c : Background h N}
    (a : PhasedTangle.Unary b c) {x y : DecoratedTangle b} (f : CupSystem.Hom F x y) :
    CupSystem.Hom F (applyUnary a x) (applyUnary a y) :=
  mapH ((push F a).map x y) f

abbrev reflectFun (r : Mirror F) (e : Cylinder.Boundary h Y) :=
  r.flip e.signature ≫ DGCat.opp.map (push F e.flip)

abbrev reflect (r : Mirror F) {x y : DecoratedTangle e.signature} (f : CupSystem.Hom F x y) :
    CupSystem.Hom F y.mirror x.mirror :=
  mapH ((reflectFun r e).map x y) f

abbrev concatReverse [IntervalOperations] (e : Cylinder.Boundary h Y) (g : OrderedPair) :=
  joinOp (e := e) (d := e.rev) rfl g

abbrev boundaryColor {P : Topology.Prism} (e : BoundaryPrism h Y P) :
    Color (allSignatures h) P where
  i := _
  signature p := (e.get p).signature
  allowed _ := trivial
  pp := e.piecewiseSmooth.signature

abbrev OrderedPairPiecewiseSmooth {P : Topology.Prism} (g : P → OrderedPair) :=
  (LittleDisk.plot ℝ).IsPlot (fun p => (g p).l) ∧ (LittleDisk.plot ℝ).IsPlot (fun p => (g p).r)

end CupSystem
open CupSystem

structure CupSystem [IntervalOperations] {F : GlobalDiagram h} (r : Mirror F) where
  cup {Y : Manifold.Collars.OrientedManifold 2} {e : Cylinder.Boundary h Y} (x : DecoratedTangle e.signature) (g : OrderedPair) :
    CupSystem.Hom F (constantDecoration e.src) (cupTarget x g)
  gr {Y : Manifold.Collars.OrientedManifold 2} {e : Cylinder.Boundary h Y} (x : DecoratedTangle e.signature) (g : OrderedPair) :
    Morita.Homogeneous (0, degreeShift e) (cup x g)
  reprLeft {Y : Manifold.Collars.OrientedManifold 2} {e : Cylinder.Boundary h Y} (x y : DecoratedTangle e.signature) :
    Bijective fun f : CupSystem.Hom F x y =>
      mapHom (slotL (concatReverse e .half) x.mirror) f ⋄ cup x .half
  reprRight {Y : Manifold.Collars.OrientedManifold 2} {e : Cylinder.Boundary h Y} (x : DecoratedTangle e.signature) (y : DecoratedTangle e.rev.signature) :
    Bijective fun f : CupSystem.Hom F x.mirror y =>
      mapHom (slotR (concatReverse e .half) x) f ⋄ cup x .half

  mate {e : Cylinder.Boundary h Manifold.Collars.planeDisk} {x y : DecoratedTangle e.signature} (f : CupSystem.Hom F x y) :
    mapHom (slotL (concatReverse e .half) x.mirror) f ⋄ cup x .half =
    mapHom (slotR (concatReverse e .half) y) (CupSystem.reflect r f) ⋄ cup y .half
  quarter {Y : Manifold.Collars.OrientedManifold 2} {e d : Cylinder.Boundary h Y} (x : DecoratedTangle e.signature) (y : DecoratedTangle d.signature) (eq : e.tgt = d.src) :
    cup (CylinderReparam.concat x y eq .half) .half =
      CupSystem.castEndpoints (enclose_constantDecoration x eq) (enclose_target x y eq)
        (mapHom (enclose x eq) (cup y .half)) ⋄ cup x outer
  one {Y : Manifold.Collars.OrientedManifold 2} (b : PhasedTangle.Boundary h Y.toOpenManifold) :
    CupSystem.castEndpoints rfl (constantDecoration_target b .half) (cup (constantDecoration b) .half) = (actual F _).one _
  horizontal {Y Z : Manifold.Collars.OrientedManifold 2} {e : Cylinder.Boundary h Y} {d : Cylinder.Boundary h Z}
      (x : DecoratedTangle e.signature) (y : DecoratedTangle d.signature)
      (a : PhasedTangle.Unary (Boundary.unit e.src).signature (Boundary.unit d.src).signature)
      (foot : Y.X → Z.X)
      (hf : (a.placements ()).f = Prod.map foot id)
      (hx : applyUnary a (constantDecoration e.src) = constantDecoration d.src)
      (hy : applyUnary a (cupTarget x .half) = cupTarget y .half) :
    CupSystem.castEndpoints hx hy (mapHom a (cup x .half)) = cup y .half

  transport {P : Topology.Prism} {Y : Manifold.Collars.OrientedManifold 2} {e : BoundaryPrism h Y P} (x : ObjectFamily (boundaryColor e))
      (g : P → OrderedPair) (pp : OrderedPairPiecewiseSmooth g)
      (s t : ObjectFamily (boundaryColor (.unit e.src)))
      (hs : ∀ p, constantDecoration (e.get p).src = s.get p)
      (ht : ∀ p, cupTarget (x.get p) (g p) = t.get p) :
    ∃ w : (fiber F _).cohomHom s t, ∀ p : P,
      mapH ((sample F _ p).map s t) w = CupSystem.castEndpoints (hs p) (ht p) (cup (x.get p) (g p))

end

end OAI.Geometry.Skein.CupCap

/-! ## The square of band reflection -/

namespace OAI.Geometry.Skein.CupCap.CupSystem

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category
open TangleCategory EnhancedSewing FramedFamily PhasedTangle Cylinder BallGerm CylinderMovie
  LittleDisks
open OAI.CategoryTheory.DG SpatialAlgebra OAI.CategoryTheory.DG.DGCat
  SpatialAlgebra.InverseReflection

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2}
  {M : Manifold.Collars.CollaredPiece 2}
variable (F : GlobalDiagram h)

private theorem id_of_geom {b : Background h M} (f : PhasedTangle.Unary b b)
    (e : (f.placements ()).f = id) (g : f.gauges () = 1) :
    f = selfOp b := by
  refine Insertion.ext (fun _ => e) (funext fun _ => g) ?_ ?_
  · funext a
    have := f.pull_insertRaw a ()
    rw [e, pullFrame_id] at this
    exact tangle_ext this
  · funext a
    have := f.pull_insert a ()
    rw [e, g, gaugePull_id] at this
    exact DecoratedTangle.ext this

private theorem undoReflection
    (r : OrientationChoice) (s : r = givenOrientation) (b : Background h M)
    (f : PhasedTangle.Unary (background r b) b) (e : (f.placements ()).f = id) (g : f.gauges () =
        1) :
    eqToHom (congrArg (fun x : Σ M, Background h M =>
        opp.obj (opp.obj (actual F x.2).toCategory)) (background_eq r s b).symm) ≫
      opp.map (opp.map (push F f)) = 𝟙 _ := by
  subst r
  have ef : push F f = 𝟙 _ := (congrArg (push F) (id_of_geom f e g)).trans (push_self F b)
  erw [ef]
  rfl

theorem reflect_sq {F : GlobalDiagram h} (r : Mirror F) (e : Cylinder.Boundary h Y) :
    reflectFun r e ≫ opp.map (reflectFun r e.rev) =
    opInvolution.step (actual F e.signature).toCategory := by
  unfold reflectFun
  rw [assoc, ← opp.map_comp, r.flip_push_assoc, ← opp.map_comp, ← push_nest,
    opp.map_comp, ← assoc, r.flip_sq, assoc]
  erw [undoReflection F twiceReversed twiceReversed_eq e.signature]
  · exact comp_id _
  · rw [nest_e]
    exact (flipBand_involutive (Y := Y)).comp_self
  · rw [nest_g]
    exact one_mul _

end

end OAI.Geometry.Skein.CupCap.CupSystem

namespace OAI.Geometry.Skein.CupCap.CupSystem

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open TangleCategory EnhancedSewing PhasedTangle Cylinder CylinderMovie LittleDisks CylinderReparam
open OAI.CategoryTheory.DG SpatialAlgebra

variable {h : PhaseMode} [IntervalOperations] {F : GlobalDiagram h} {r : Mirror F}

def HasMate (E : CupSystem r) : Prop :=
  ∀ {Y : Manifold.Collars.OrientedManifold 2} {e : Cylinder.Boundary h Y}
    {x y : DecoratedTangle e.signature} (f : CupSystem.Hom F x y),
    mapHom (slotL (concatReverse e .half) x.mirror) f ⋄ E.cup x .half =
    mapHom (slotR (concatReverse e .half) y) (CupSystem.reflect r f) ⋄ E.cup y .half

end

end OAI.Geometry.Skein.CupCap.CupSystem

/-! Reflection on H for band sections. -/

namespace OAI.Geometry.Skein.CupCap.CyclicTrace

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG _root_.CategoryTheory Function
open TangleCategory EnhancedSewing FramedFamily PhasedTangle Cylinder BallGerm CylinderMovie
  LittleDisks CylinderReparam
open OAI.CategoryTheory.DG SpatialAlgebra CupSystem

open OAI.CategoryTheory.DG.DGCat

section

variable {A B C : DGCat}

abbrev castHom {x y x' y' : A.Obj} (a : x = x') (b : y = y')
    (f : A.bundled.underlying.cohomHom x y) :
    A.bundled.underlying.cohomHom x' y' := a ▸ b ▸ f

abbrev mapHom (u : A ⟶ B) {x y : A.Obj} (f : A.bundled.underlying.cohomHom x y) :
    B.bundled.underlying.cohomHom (u.obj x) (u.obj y) := mapH (u.map x y) f

lemma mapHom_comp (u : A ⟶ B) (v : B ⟶ C) {x y : A.Obj} (f : A.bundled.underlying.cohomHom x y) :
    CyclicTrace.mapHom (u ≫ v) f = CyclicTrace.mapHom v (CyclicTrace.mapHom u f) := by
  obtain ⟨_, _, rfl⟩ := (A.homComplex _ _).surj f
  rfl

lemma mapHom_zero (u : A ⟶ B) (x y : A.Obj) :
    CyclicTrace.mapHom u (0 : A.bundled.underlying.cohomHom x y) = 0 :=
      (mapH (u.map x y)).map.map_zero

lemma mapHom_add (u : A ⟶ B) {x y : A.Obj} (f g : A.bundled.underlying.cohomHom x y) :
    CyclicTrace.mapHom u (f + g) = CyclicTrace.mapHom u f + CyclicTrace.mapHom u g :=
      (mapH (u.map x y)).map.map_add _ _

lemma mapHom_smul (u : A ⟶ B) {x y : A.Obj} (c : ℂ) (f : A.bundled.underlying.cohomHom x y) :
    CyclicTrace.mapHom u (c • f) = c • CyclicTrace.mapHom u f := (mapH (u.map x y)).map.map_smul _ _

lemma mapHom_mul (u : A ⟶ B) {x y z : A.Obj} (g : A.bundled.underlying.cohomHom y z)
    (f : A.bundled.underlying.cohomHom x y) :
    CyclicTrace.mapHom u (g ⋄ f) = CyclicTrace.mapHom u g ⋄ CyclicTrace.mapHom u f := by
  obtain ⟨_, _, rfl⟩ := (A.homComplex _ _).surj g
  obtain ⟨_, _, rfl⟩ := (A.homComplex _ _).surj f
  exact Cochain.cl_congr _ (u.map_comp _ _)

lemma mapHom_one (u : A ⟶ B) (x : A.Obj) :
    CyclicTrace.mapHom u (A.bundled.underlying.one x) = B.bundled.underlying.one (u.obj x) :=
  Cochain.cl_congr _ (u.map_unit x)

lemma mapHom_rest {x y : A.Obj} (f : A.bundled.underlying.cohomHom x y) :
    CyclicTrace.mapHom (opInvolution.step A) f = f := by
  obtain ⟨_, _, rfl⟩ := (A.homComplex _ _).surj f
  rfl

lemma no_sign {I : Type} {A : Morita.IndexedCategory I} {i j k : I} {x : A.cohomHom k j}
    {y : A.cohomHom j i} {p q}
    (hx : Morita.Homogeneous p x) (hy : Morita.Homogeneous q y) (e : koszulSign q p = 1) :
    A.op.mul (i := i) (j := j) (k := k) x y = A.mul y x := by

  obtain ⟨_, gx, _, rfl⟩ := hx.representative
  obtain ⟨_, gy, _, rfl⟩ := hy.representative
  have h := (A.compPair ..).braided_apply gy gx
  rw [e, one_smul] at h
  exact Cochain.cl_congr _ h

end

variable {h : PhaseMode} {Y Z : Manifold.Collars.OrientedManifold 2} {F : GlobalDiagram h}
  {M N : Manifold.Collars.CollaredPiece 2} {b : Background h M}

section
variable {c : Background h N} {x y z x' y' z' : DecoratedTangle b}

lemma castEndpoints_inj (u : x = x') (v : y = y') :
    Injective (CupSystem.castEndpoints (F := F) u v) := by
  cases u; cases v; exact fun _ _ h => h

lemma castEndpoints_twice {x'' y''} (u' : x' = x'') (v' : y' = y'')
    (u : x = x') (v : y = y') (f : CupSystem.Hom F x y) :
    CupSystem.castEndpoints u' v' (CupSystem.castEndpoints u v f) = CupSystem.castEndpoints
      (u.trans u') (v.trans v') f := by
  cases u; cases v; rfl

lemma castEndpoints_rfl (f : CupSystem.Hom F x y) : CupSystem.castEndpoints rfl rfl f = f := rfl

lemma castEndpoints_gr (u : x = x') (v : y = y') {f : CupSystem.Hom F x y} {p}
    (hf : Morita.Homogeneous p f) :
    Morita.Homogeneous p (CupSystem.castEndpoints u v f) := by
  cases u; cases v; exact hf

lemma castEndpoints_zero (u : x = x') (v : y = y') :
    CupSystem.castEndpoints u v (0 : CupSystem.Hom F x y) = 0 := by
  cases u; cases v; rfl

lemma castEndpoints_add (u : x = x') (v : y = y') (f g : CupSystem.Hom F x y) :
    CupSystem.castEndpoints u v (f + g) = CupSystem.castEndpoints u v f +
      CupSystem.castEndpoints u v g := by
  cases u; cases v; rfl

lemma castEndpoints_smul (u : x = x') (v : y = y') (c : ℂ) (f : CupSystem.Hom F x y) :
    CupSystem.castEndpoints u v (c • f) = c • CupSystem.castEndpoints u v f := by
  cases u; cases v; rfl

lemma castEndpoints_mul (v : y = y') (u : x = x') (w : z = z') (g : CupSystem.Hom F y z)
    (f : CupSystem.Hom F x y) :
    CupSystem.castEndpoints u w (g ⋄ f) = CupSystem.castEndpoints v w g ⋄ CupSystem.castEndpoints u
      v f := by
  cases u; cases v; cases w; rfl

variable (a : PhasedTangle.Unary b c)

lemma send_castEndpoints (u : x = x') (v : y = y') (f : CupSystem.Hom F x y) :
    CupSystem.mapHom a (CupSystem.castEndpoints u v f) = CupSystem.castEndpoints (congrArg _ u)
      (congrArg _ v) (CupSystem.mapHom a f) := by
  cases u; cases v; rfl

lemma send_mul (g : CupSystem.Hom F y z) (f : CupSystem.Hom F x y) :
    CupSystem.mapHom a (g ⋄ f) = CupSystem.mapHom a g ⋄ CupSystem.mapHom a f :=
  mapHom_mul _ _ _

end

variable {e : Cylinder.Boundary h Y} {x y z : DecoratedTangle e.signature} (r : Mirror F)

lemma reflect_castEndpoints {x' y'} (u : x = x') (v : y = y') (f : CupSystem.Hom F x y) :
    CupSystem.reflect r (CupSystem.castEndpoints u v f) = CupSystem.castEndpoints (congrArg _ v)
      (congrArg _ u) (CupSystem.reflect r f) := by
  cases u; cases v; rfl

lemma reflect_zero : CupSystem.reflect r (0 : CupSystem.Hom F x y) = 0 :=
  mapHom_zero (reflectFun r e) x y

lemma reflect_add (f g : CupSystem.Hom F x y) :
    CupSystem.reflect r (f + g) = CupSystem.reflect r f + CupSystem.reflect r g :=
      mapHom_add (reflectFun r e) f g

lemma reflect_smul (c : ℂ) (f : CupSystem.Hom F x y) :
    CupSystem.reflect r (c • f) = c • CupSystem.reflect r f := mapHom_smul (reflectFun r e) c f

lemma reflect_gr {p} {f : CupSystem.Hom F x y} (hf : Morita.Homogeneous p f) :
    Morita.Homogeneous p (CupSystem.reflect r f) :=
  (mapH _).preservesDegree hf

lemma reflect_one (x : DecoratedTangle e.signature) :
    CupSystem.reflect r ((actual F _).one x) = (actual F _).one x.mirror :=
  mapHom_one (reflectFun r e) x

private lemma revmul {A B : DGCat} (u : A ⟶ opp.obj B) {x y z : A.Obj}
    {g : A.bundled.underlying.cohomHom y z} {f : A.bundled.underlying.cohomHom x y} {p q}
    (hg : Morita.Homogeneous p g) (hf : Morita.Homogeneous q f) (hs : koszulSign q p = 1) :
    CyclicTrace.mapHom u (g ⋄ f) = B.bundled.underlying.mul (CyclicTrace.mapHom u f)
      (CyclicTrace.mapHom u g) :=
  (mapHom_mul u g f).trans (no_sign (A := B.bundled.underlying) (x := CyclicTrace.mapHom u g)
      (y := CyclicTrace.mapHom u f)
    ((mapH (u.map y z)).preservesDegree hg) ((mapH (u.map x y)).preservesDegree hf) hs)

section
variable {A B C : DGCat}

private abbrev Motion (σ : A.Obj → B.Obj) :=
  ∀ {x y}, A.bundled.underlying.cohomHom x y → B.bundled.underlying.cohomHom (σ x) (σ y)

-- A graph on the objects and H-level arrows.
private inductive InducesOnHom (u : A ⟶ B) :
    (σ : A.Obj → B.Obj) → CyclicTrace.Motion σ → Prop where
  | mk : InducesOnHom u u.obj (fun f => CyclicTrace.mapHom u f)

private lemma inducesOnHom_mul {u : A ⟶ opp.obj B} {σ} {φ}
    (h : InducesOnHom u σ φ) {x y z : A.Obj}
    {g : A.bundled.underlying.cohomHom y z} {f : A.bundled.underlying.cohomHom x y} {p q}
    (hg : Morita.Homogeneous p g) (hf : Morita.Homogeneous q f) (hs : koszulSign q p = 1) :
    φ (g ⋄ f) = B.bundled.underlying.mul (φ f) (φ g) := by
  cases h
  exact revmul u hg hf hs

private lemma inducesOnHom_comp {u : A ⟶ B} {v : B ⟶ C} {σ τ φ ψ}
    (h : InducesOnHom u σ φ) (g : InducesOnHom v τ ψ) :
    InducesOnHom (u ≫ v) (fun x => τ (σ x)) (fun f => ψ (φ f)) := by
  cases h
  cases g
  simp only [← mapHom_comp]
  exact .mk

private lemma inducesOnHom_opp {u : A ⟶ B} {σ φ}
    (h : InducesOnHom u σ φ) :
    InducesOnHom (opp.map u) σ (fun f => φ f) := by
  cases h; exact .mk

private lemma inducesOnHom_congr_opp {u v : A ⟶ opp.obj B} {σ τ φ ψ}
    (h : InducesOnHom u σ φ) (g : InducesOnHom v τ ψ) (e : u = v)
    {x y : A.Obj} (f : A.bundled.underlying.cohomHom x y)
    (a : σ x = τ x) (b : σ y = τ y) :
    CyclicTrace.castHom (A := B) b a (φ f) = ψ f := by
  subst v
  cases h; cases g; rfl

private lemma inducesOnHom_twice {u : A ⟶ opp.obj (opp.obj A)} {σ φ}
    (h : InducesOnHom u σ φ) (e : u = opInvolution.step A) {x y}
      (f : A.bundled.underlying.cohomHom x y)
    (a : σ x = x) (b : σ y = y) :
    CyclicTrace.castHom (A := A) a b (φ f) = f := by
  subst u
  cases h
  exact mapHom_rest _

end

private lemma inducesOnHom_reflect (e : Cylinder.Boundary h Y) :
    InducesOnHom (reflectFun r e) DecoratedTangle.mirror (fun f => CupSystem.reflect r f) := .mk

lemma reflect_mul {g : CupSystem.Hom F y z} {f : CupSystem.Hom F x y} {p q}
    (hg : Morita.Homogeneous p g) (hf : Morita.Homogeneous q f) (hs : koszulSign q p = 1) :
    CupSystem.reflect r (g ⋄ f) = CupSystem.reflect r f ⋄ CupSystem.reflect r g :=
  inducesOnHom_mul (inducesOnHom_reflect r e) hg hf hs

private lemma double (e : Cylinder.Boundary h Y) :
    InducesOnHom (opInvolution.step (actual F e.signature).toCategory) (fun x => x.mirror.mirror)
      (fun f => CupSystem.reflect (e := e.rev) r (CupSystem.reflect (e := e) r f)) := by
  rw [← reflect_sq r e]
  exact inducesOnHom_comp (inducesOnHom_reflect r e) (inducesOnHom_opp
      (inducesOnHom_reflect r e.rev))

private lemma inducesOnHom_back
    {σ : DecoratedTangle e.signature → DecoratedTangle e.signature}
    {φ : ∀ {x y}, CupSystem.Hom F x y → CupSystem.Hom F (σ x) (σ y)}
    (hs : InducesOnHom (opInvolution.step (actual F e.signature).toCategory) σ φ)
    (f : CupSystem.Hom F x y) (a : σ x = x) (b : σ y = y) :
    CupSystem.castEndpoints a b (φ f) = f :=
  inducesOnHom_twice hs rfl f a b

lemma reflect_reflect (f : CupSystem.Hom F x y) :
    CupSystem.castEndpoints (b := e.signature) (mirror_mirror x) (mirror_mirror y)
      (CupSystem.reflect (e := e.rev) r (CupSystem.reflect (e := e) r f)) = f :=
  inducesOnHom_back (double r e) f (mirror_mirror x) (mirror_mirror y)

lemma reflect_inj : Injective (CupSystem.reflect r (x := x) (y := y)) := by
  intro f g h
  rw [← reflect_reflect r f, h, reflect_reflect]

section Naturality

variable {d : Cylinder.Boundary h Z} (a : PhasedTangle.Unary e.signature d.signature)
  (v : PhasedTangle.Unary e.rev.signature d.rev.signature)

def IntertwinesReflection : Prop :=
  flipBand Z ∘ (a.placements ()).f = (v.placements ()).f ∘ flipBand Y

lemma reflectFun_push (hf : IntertwinesReflection a v)
    (hx : (applyUnary a x).mirror = applyUnary v x.mirror) :
    push F a ≫ reflectFun r d = reflectFun r e ≫ opp.map (push F v) := by
  have hv : nest d.flip a.opposite = nest v e.flip := by
    refine Insertion.insertionSample_ext ?_ (fun _ => x.opposite) hx
    funext i
    cases i
    apply Manifold.Collars.OrientedEmbedding.ext_fun
    rw [nest_e, nest_e]
    exact hf
  unfold reflectFun
  rw [r.flip_push_assoc, Category.assoc, ← opp.map_comp, ← opp.map_comp,
    ← push_nest, ← push_nest, hv]

private lemma inducesOnHom_send (a : PhasedTangle.Unary e.signature d.signature) :
    InducesOnHom (push F a) (applyUnary a) (fun f => CupSystem.mapHom a f) := .mk

private lemma compare
    {u v : (actual F e.signature).toCategory ⟶ opp.obj (actual F d.signature).toCategory}
    {σ τ : DecoratedTangle e.signature → DecoratedTangle d.signature}
    {φ : ∀ {x y}, CupSystem.Hom F x y → CupSystem.Hom F (σ y) (σ x)}
    {ψ : ∀ {x y}, CupSystem.Hom F x y → CupSystem.Hom F (τ y) (τ x)}
    (h : InducesOnHom u σ φ) (g : InducesOnHom v τ ψ) (eq : u = v)
    (f : CupSystem.Hom F x y) (a : σ x = τ x) (b : σ y = τ y) :
    CupSystem.castEndpoints b a (φ f) = ψ f :=
  inducesOnHom_congr_opp h g eq f a b

lemma reflect_send (hf : IntertwinesReflection a v)
    (hx : (applyUnary a x).mirror = applyUnary v x.mirror)
    (hy : (applyUnary a y).mirror = applyUnary v y.mirror)
    (f : CupSystem.Hom F x y) :
    CupSystem.castEndpoints hy hx (CupSystem.reflect r (CupSystem.mapHom a f)) =
      CupSystem.mapHom v (CupSystem.reflect r f) :=
  compare
    (inducesOnHom_comp (inducesOnHom_send a) (inducesOnHom_reflect r d))
    (inducesOnHom_comp (inducesOnHom_reflect r e) (inducesOnHom_opp (inducesOnHom_send v)))
    (reflectFun_push r a v hf hx) f hx hy

end Naturality

variable {p : PhasedTangle.Boundary h Y.toOpenManifold}
  {q : PhasedTangle.Boundary h Z.toOpenManifold}

abbrev UnitEnd (F : GlobalDiagram h) (p : PhasedTangle.Boundary h Y.toOpenManifold) :=
  CupSystem.Hom F (constantDecoration p) (constantDecoration p)

/-- Reflection on the through algebra. -/
def rev (f : UnitEnd F p) : UnitEnd F p :=
  CupSystem.castEndpoints (mirror_constantDecoration p) (mirror_constantDecoration p)
    (CupSystem.reflect r f)

lemma rev_add (f g : UnitEnd F p) : rev r (f + g) = rev r f + rev r g := by
  unfold rev
  rw [reflect_add, castEndpoints_add]

lemma rev_smul (c : ℂ) (f : UnitEnd F p) : rev r (c • f) = c • rev r f := by
  unfold rev
  rw [reflect_smul, castEndpoints_smul]

lemma rev_mul {i j} {f g : UnitEnd F p}
    (hg : Morita.Homogeneous i g) (hf : Morita.Homogeneous j f) (hs : koszulSign j i = 1) :
    rev r (g ⋄ f) = rev r f ⋄ rev r g := by
  rw [rev, rev, rev]
  rw [reflect_mul r hg hf hs]
  exact castEndpoints_mul (b := (Boundary.unit p).signature) (mirror_constantDecoration p) ..

lemma rev_rev (f : UnitEnd F p) : rev r (rev r f) = f := by
  rw [rev, rev, reflect_castEndpoints, castEndpoints_twice]
  exact reflect_reflect r f

variable (a : PhasedTangle.Unary (Boundary.unit p).signature (Boundary.unit q).signature)

lemma reflect_post (hf : IntertwinesReflection a a)
    {x y : DecoratedTangle (Boundary.unit p).signature}
    {x' y' : DecoratedTangle (Boundary.unit q).signature}
    (mx : x.mirror = x) (my : y.mirror = y)
    (mx' : x'.mirror = x') (my' : y'.mirror = y')
    (hx : applyUnary a x = x') (hy : applyUnary a y = y')
    (f : CupSystem.Hom F x y) :
    CupSystem.castEndpoints (b := (Boundary.unit q).signature) my' mx'
      (CupSystem.reflect r (CupSystem.castEndpoints hx hy (CupSystem.mapHom a f))) =
    CupSystem.castEndpoints hy hx (CupSystem.mapHom a (CupSystem.castEndpoints
          (b := (Boundary.unit p).signature) my mx (CupSystem.reflect r f))) := by
  subst x'; subst y'
  rw [castEndpoints_rfl, castEndpoints_rfl, send_castEndpoints]
  have hX : (applyUnary a x).mirror = applyUnary a x.mirror :=
    mx'.trans (congrArg _ mx.symm)
  have hY : (applyUnary a y).mirror = applyUnary a y.mirror :=
    my'.trans (congrArg _ my.symm)
  rw [← reflect_send r a a hf hX hY, castEndpoints_twice]

lemma rev_send (hf : IntertwinesReflection a a)
    (ht : applyUnary a (constantDecoration p) = constantDecoration q)
    (f : UnitEnd F p) :
    rev r (CupSystem.castEndpoints ht ht (CupSystem.mapHom a f)) = CupSystem.castEndpoints ht ht
      (CupSystem.mapHom a (rev r f)) := by
  rw [rev, rev]
  exact reflect_post r a hf (mirror_constantDecoration p) (mirror_constantDecoration p)
    (mirror_constantDecoration q) (mirror_constantDecoration q) ht ht f

end

end OAI.Geometry.Skein.CupCap.CyclicTrace
