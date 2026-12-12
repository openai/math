import OAI.Geometry.ExoticSphere.Excision.Transport
import OAI.Geometry.ExoticSphere.Holonomy.MotionAndErasure
import OAI.Geometry.Skein.SpatialAlgebra.CylinderAlgebraOfDiagram

/-!
Transport along regular families respects binary operations and the prism identities.
-/

/-! ## Binary transport laws -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Excision.Monodromy
open OAI.CategoryTheory.DG _root_.CategoryTheory Category MonoidalCategory
open OAI.CategoryTheory.DG.MarkedDG OAI.CategoryTheory.DG.ArrowMonoid
  OAI.CategoryTheory.DG.ArrowUnit

attribute [local irreducible] CategoryTheory.BigradedDG.tensor CategoryTheory.BigradedDG.Cochain.coh

open Skein.SpatialAlgebra Skein.EnhancedSewing
open Skein.PhasedTangle hiding Fiber

variable {h : PhaseMode} {F : GlobalDiagram h} (s : IsLocal F)
variable {P Q : Topology.Prism} {e : Bool → P}

section
variable {M : Manifold.Collars.CollaredPiece 2} {b : Background h M}

lemma labelTransport_eq_prismTransport (n : ObjectFamily (constantFamily P b)) :
    labelTransport s e n = s.prismTransport (e false) (e true) n :=
  s.mat_prismTransport_ext (pathCylinder s e b).transport_via.cohomology
    (s.via_prismTransport b (e false) (e true)).cohomology
    (fun _ => (labelTransport_steady ..).trans (s.prismTransport_constantObject ..).symm) n

variable {S : PhasePair}

lemma enterPhasedFiber_familyTransport {x : PhasedSite h} (a : P → PhasedTangle x)
    (pp : DecoratedTanglePlot (fun t => decoratedTangle (a t))) :
    (strict (enterPhasedFiber F x)).arrowUnit (familyTransport s e a pp) =
      s.prismTransport (e false) (e true) (show ObjectFamily (constantFamily P (site x)) from ⟨_,
            pp⟩) :=
  (familyTransport_labelTransport ..).trans (labelTransport_eq_prismTransport ..)

lemma constantPath_eq_transport (R : S.Reflection) (x : unitInterval → PhasedTangle (nil h M)) (pp)
    {a b} (j : Skein.CylinderMovie.ObjectPath a b) (t : ∀ i : unitInterval, j.curve i.val =
        decoratedTangle (x i)) :
    (strict (enterPhasedFiber (S.globalDiagram h) _)).arrowUnit (ofIso (constantPath R h x pp)) =
      (S.isLocal h).pathTransport j := by
  erw [constantPath_tone, enterPhasedFiber_familyTransport]
  exact congrArg ((S.isLocal h).prismTransport (ends false) (ends true))
    (ObjectFamily.ext fun i => (t i).symm)

end

section
open Skein.SpatialAlgebra.BinaryArrow Skein.SpatialAlgebra.Index

variable {b : Bool → Color (allSignatures h) P} {c : Color (allSignatures h) P}

lemma binaryAction_step (m : OperationFamily b c) (r : Q ⟶ P) :
    s.labeledPair m ≫ strict ((labelledDiagram F).map ((singleton c).active_step r)) =
      (strict ((labelledDiagram F).map ((singleton (b false)).active_step r)) ⊗ₘ
        strict ((labelledDiagram F).map ((singleton (b true)).active_step r))) ≫ s.labeledPair (m.pull r) := by
  refine s.labeledPair_natural s (f := m) (g := m.pull r)
    (d := (labelledDiagram F).map ((binaryArrow b).active_step r)) ?_ ?_
  · have z := ((labelledDiagram F).natural (cuts b) (cuts (fun i => (b i).pull r))
      (f := (binaryArrow b).step r)
      (l := (singleton (b false)).step r)
      (r := (singleton (b true)).step r)
      ((binaryArrow b).active_step r) ((singleton (b false)).active_step r)
      ((singleton (b true)).active_step r)
      (projection_step (x := binaryArrow b) r (0 : Fin 2))
      (projection_step (x := binaryArrow b) r (1 : Fin 2))).symm
    exact z
  · exact ActiveMaps.map_square (labelledDiagram F) (binaryArrow_step m r).symm

lemma headPair_pull (m : OperationFamily b c) (r : Q ⟶ P) :
    s.fiberPair m ≫ strict (fiberPull F c r) =
      (strict (fiberPull F (b false) r) ⊗ₘ strict (fiberPull F (b true) r)) ≫
        s.fiberPair (m.pull r) :=
  pairAtFiber_natural _ _ _ _ (fiberPull_enter ..) (fiberPull_enter ..)
    (fiberPull_enter ..) (binaryAction_step s m r)

lemma sample_pair (m : OperationFamily b c) (p : P) :
    s.fiberPair m ≫ strict (sample F c p) =
      (strict (sample F (b false) p) ⊗ₘ strict (sample F (b true) p)) ≫
        s.pair (m.op p) := by
  erw [← cancel_mono (strict (toVertexFiber F _)), assoc, ← strict_comp, sample_enter,
    headPair_pull, assoc, s.pair_enter]
  symm
  erw [← assoc, tensorHom_comp_tensorHom,
    ← strict_comp, ← strict_comp, sample_enter, sample_enter]
  rfl

end

variable {W : Bool → Manifold.Collars.CollaredPiece 2} {M : Manifold.Collars.CollaredPiece 2}
variable {d : ∀ i, Background h (W i)} {a : Background h M}

section
variable (m : OperationFamily (fun i => constantFamily P (d i)) (constantFamily P a))

attribute [local irreducible] actual fiber IsLocal.pair IsLocal.fiberPair

lemma via_moving_pair (p q : P) :
    Comparison (s.pair (m.op p)) (s.pair (m.op q))
      (fun x => s.prismTransport p q (m.evaluate (both (constantObject x.1 P)
              (constantObject x.2 P)))) := by
  let g :=
    (strict (extendConstant F (d false) P) ⊗ₘ strict (extendConstant F (d true) P)) ≫ s.fiberPair m
  have h (r : P) : g ≫ strict (sample F (constantFamily P a) r) = s.pair (m.op r) := by
    unfold g
    erw [assoc, sample_pair, ← assoc, tensorHom_comp_tensorHom,
      ← strict_comp, ← strict_comp, extendConstant_sample, extendConstant_sample,
      strict_id, strict_id, tensorHom_id, id_whiskerRight, id_comp]
  have v := (s.via_prismTransport a p q).pre g
  erw [h p, h q] at v
  exact v.congr fun _ => congrArg _ (s.fiberPair_obj ..)

end

private lemma via_eq {X Y : MarkedDG} {f g : X ⟶ Y} {b c}
    (v : Comparison f g b) (w : Comparison f g c) {x y : X.Obj} {t : ArrowUnit X.dg}
      (h : RepresentsIso x y t)
    (e : b y = c y) : b x = c x :=
  mul_right_cancel ((v.natural_arrowUnit h).trans ((congrArg (_ * ·) e).trans
        (w.natural_arrowUnit h).symm))

lemma prismTransport_pair (f : Insertion d a) (p q : P)
    (x : ObjectFamily (constantFamily P (d false))) (y : ObjectFamily (constantFamily P (d true))) :
    (s.pair f).arrowUnit (tensorCode (x.get p) (y.get p) (s.prismTransport p q x)
        (s.prismTransport p q y)) =
      s.prismTransport p q ((constantFamilyOperationFamily P f).evaluate (both x y)) := by
  have v :=
    ((s.via_prismTransport (d false) p q).tensor (s.via_prismTransport (d true) p q)).post
      (s.pair f)
  have w := (s.via_prismTransport a p q).pre (s.fiberPair (constantFamilyOperationFamily P f))
  erw [sample_pair, sample_pair] at w
  obtain ⟨u, _, hu⟩ := ((dk_strict _).mpr (s.extendConstant ..)).cover x
  obtain ⟨z, _, hz⟩ := ((dk_strict _).mpr (s.extendConstant ..)).cover y
  erw [← s.fiberPair_obj (constantFamilyOperationFamily P f)]
  refine via_eq v w (hu.tensorCode hz) ?_
  erw [s.prismTransport_constantObject p q u, s.prismTransport_constantObject p q z, tensorCode_one,
      map_one, s.fiberPair_obj]
  symm
  rw [← s.prismTransport_constantObject p q (f.insert (both u z))]
  congr 1
  exact ObjectFamily.ext fun _ => congrArg f.insert (funext (both rfl rfl))

variable {u v w : PhasedSite h} {S : PhasePair} (R : S.Reflection)
variable (e : Bool → P)

abbrev RegularFamily {P : Topology.Prism} {u : PhasedSite h} (x : P → PhasedTangle u) :=
  DecoratedTanglePlot (fun p => decoratedTangle (x p))

def unaryFamily (f : P → UnaryOp u v) (hf : InsertionPlot (fun i => Skein.PhasedTangle.phasedUnary
        (f i))) :
    Skein.SpatialAlgebra.Unary (constantFamily P (site u)) (constantFamily P (site v)) :=
  plainOperationFamily _ hf

def binaryFamily (f : P → BinaryOp u v w) (hf : InsertionPlot (fun i => phasedBinary (f i))) :
    OperationFamily (fun i => constantFamily P (site (pairAt u v i))) (constantFamily P (site w)) :=
  plainOperationFamily _ hf

lemma unaryNaturality (f : P → UnaryOp u v) (hf : InsertionPlot
      (fun i => Skein.PhasedTangle.phasedUnary (f i)))
    (x : PhasedTangle u) : RegularFamily (fun i => (f i).obj x) :=
  ((unaryFamily f hf).apply (constantObject (decoratedTangle x) P)).pp

lemma binaryNaturality (f : P → BinaryOp u v w) (hf : InsertionPlot (fun i => phasedBinary (f i)))
    (x : PhasedTangle u) (y : PhasedTangle v) : RegularFamily (fun i => (f i).obj x y) :=
  ((binaryFamily f hf).evaluate (both (constantObject (decoratedTangle x) P)
        (constantObject (decoratedTangle y) P))).pp

@[reassoc] lemma unary_comp_enterPhasedFiber (f : UnaryOp u v) :
    (R.diskAction.one f).markedMap ≫ strict (enterPhasedFiber (S.globalDiagram h) v) =
      strict (enterPhasedFiber _ u) ≫ strict (push _ (Skein.PhasedTangle.phasedUnary f)) := by
  rw [R.diskAction_unary_markedMap, ← strict_comp, phasedUnary_enter, strict_comp]

@[reassoc] lemma binary_comp_enterPhasedFiber (f : BinaryOp u v w) :
    (R.diskAction.binaryOp f).markedMap ≫ strict (enterPhasedFiber (S.globalDiagram h) w) =
      (strict (enterPhasedFiber _ u) ⊗ₘ strict (enterPhasedFiber _ v)) ≫ (S.isLocal h).pair
        (phasedBinary f) := by
  rw [R.diskAction_binary_markedMap, IsLocal.phasedBinary_enter]

lemma familyTransport_via_one (f : P → UnaryOp u v)
    (hf : InsertionPlot (fun i => Skein.PhasedTangle.phasedUnary (f i))) :
    Comparison (R.diskAction.one (f (e false))).markedMap (R.diskAction.one (f (e true))).markedMap
      (fun x => familyTransport (S.isLocal h) e _ (unaryNaturality f hf x)) := by
  refine (qff_of_iso (strict (enterPhasedFiber (S.globalDiagram h) v))).comparison
    (fun x => says_familyTransport (S.isLocal h) e _ (unaryNaturality f hf x)) ?_
  rw [unary_comp_enterPhasedFiber, unary_comp_enterPhasedFiber]
  exact (((S.isLocal h).via_moving (unaryFamily f hf) (e false) (e true)).pre _).congr
    fun x => (enterPhasedFiber_familyTransport ..).symm

lemma familyTransport_via_two (f : P → BinaryOp u v w)
    (hf : InsertionPlot (fun i => phasedBinary (f i))) :
    Comparison (R.diskAction.binaryOp (f (e false))).markedMap (R.diskAction.binaryOp
        (f (e true))).markedMap
      (fun x => familyTransport (S.isLocal h) e _ (binaryNaturality f hf x.1 x.2)) := by
  refine (qff_of_iso (strict (enterPhasedFiber (S.globalDiagram h) w))).comparison
    (fun x => says_familyTransport (S.isLocal h) e _ (binaryNaturality f hf x.1 x.2)) ?_
  rw [binary_comp_enterPhasedFiber, binary_comp_enterPhasedFiber]
  exact ((via_moving_pair (S.isLocal h) (binaryFamily f hf) (e false) (e true)).pre _).congr
    fun x => (enterPhasedFiber_familyTransport ..).symm

lemma tone_mono {X Y : MarkedDG} (a : X ⟶ Y) [IsIso a] :
    Function.Injective a.arrowUnit := by
  have h : Function.LeftInverse (inv a).arrowUnit a.arrowUnit := fun _ =>
    by rw [← comp_arrowUnit,IsIso.hom_inv_id,id_arrowUnit]
  exact h.injective

attribute [local irreducible] MarkedDG.Hom.arrowUnit phasedFiber familyTransport

lemma familyTransport_one (f : UnaryOp u v) (x : P → PhasedTangle u) (hx : RegularFamily x) (hy) :
    (R.diskAction.one f).markedMap.arrowUnit (familyTransport (S.isLocal h) e x hx) =
      familyTransport (S.isLocal h) e (fun i => f.obj (x i)) hy := by
  apply tone_mono (strict (enterPhasedFiber (S.globalDiagram h) v))
  erw [← comp_arrowUnit, unary_comp_enterPhasedFiber, comp_arrowUnit, familyTransport_labelTransport,
      familyTransport_labelTransport]
  exact labelTransport_push (S.isLocal h) e (Skein.PhasedTangle.phasedUnary f) ⟨_, hx⟩

lemma familyTransport_two (f : BinaryOp u v w) (x : P → PhasedTangle u) (y : P → PhasedTangle v)
    (hx : RegularFamily x) (hy : RegularFamily y) (hz) :
    (R.diskAction.binaryOp f).markedMap.arrowUnit (tensorCode (x (e false)) (y (e false))
        (familyTransport (S.isLocal h) e x hx) (familyTransport (S.isLocal h) e y hy)) =
      familyTransport (S.isLocal h) e (fun i => f.obj (x i) (y i)) hz := by
  apply tone_mono (strict (enterPhasedFiber (S.globalDiagram h) w))
  erw [← comp_arrowUnit, binary_comp_enterPhasedFiber, comp_arrowUnit, tensor_arrowUnit _ _
    (says_familyTransport (S.isLocal h) e x hx) (says_familyTransport (S.isLocal h) e y hy),
    enterPhasedFiber_familyTransport, enterPhasedFiber_familyTransport, enterPhasedFiber_familyTransport]
  exact prismTransport_pair (S.isLocal h) (phasedBinary f) (e false) (e true)
    ⟨_, hx⟩ ⟨_, hy⟩

lemma familyTransport_held (x : PhasedTangle u) :
    familyTransport s e (fun _ => x) (.const _) = 1 := by
  apply tone_mono (strict (enterPhasedFiber F u))
  erw [enterPhasedFiber_familyTransport, map_one]
  exact s.prismTransport_constantObject (e false) (e true) (decoratedTangle x)

lemma familyTransport_triangle (a b c : Q ⟶ P) (e : Bool → Q)
    (x : P → PhasedTangle u) (h : RegularFamily x)
    (sa : a (e false) = c (e false))
    (sb : b (e false) = a (e true))
    (sc : b (e true) = c (e true)) (ha hb hc) :
    familyTransport s e (fun i => x (a i)) ha * familyTransport s e (fun i => x (b i)) hb =
      familyTransport s e (fun i => x (c i)) hc := by
  let n : ObjectFamily (constantFamily P (site u)) := ⟨_, h⟩
  apply tone_mono (strict (enterPhasedFiber F u))
  erw [map_mul, enterPhasedFiber_familyTransport, enterPhasedFiber_familyTransport, enterPhasedFiber_familyTransport,
      s.prismTransport_pull a (e false) (e true) n,
    s.prismTransport_pull b (e false) (e true) n, s.prismTransport_pull c (e false) (e true) n,
    sb, s.prismTransport_trans, sa, sc]

end Excision.Monodromy

end

end OAI.Geometry.ExoticSphere

/-! ## Prism laws -/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Excision.Monodromy
open OAI.CategoryTheory.DG _root_.CategoryTheory Category MonoidalCategory
open OAI.CategoryTheory.DG.MarkedDG OAI.CategoryTheory.DG.ArrowMonoid
  OAI.CategoryTheory.DG.ArrowUnit

attribute [local irreducible] CategoryTheory.BigradedDG.tensor CategoryTheory.BigradedDG.Cochain.coh

open Skein.SpatialAlgebra Skein.EnhancedSewing
open Skein.PhasedTangle hiding Fiber

namespace LinearPaths

open OAI.Topology.AffinePlot

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {s : Set E}

local notation "I" => Topology.Prism.interval

def segment (hs : Cell s) (a b : s) (t : I) : s :=
  ⟨AffineMap.lineMap a.val b.val t.val, hs.convex.mapsTo_lineMap a.prop b.prop t.prop⟩

lemma segment_lin (hs : Cell s) (a b : s) : IsPLMap (segment hs a b) :=
  .affine (I).cell (AffineMap.lineMap a.val b.val) (fun _ => rfl)

def side {P : Topology.Prism} (x y : P) : I ⟶ P :=
  ⟨segment P.cell x y, segment_lin ..⟩

abbrev simplex := Topology.Prism.simplex ⟨2⟩

def corner (i : Fin 3) : simplex :=
  Analysis.FunctionSimplex.stdSimplex.vertex (S := ℝ) i

section
variable (hs : Cell s) (v : Fin 3 → s)

def stretch : (Fin 3 → ℝ) →ᵃ[ℝ] E :=
  LinearMap.toAffineMap (∑ i, (LinearMap.proj i).smulRight (v i).val)

lemma stretch_apply (x : simplex) :
    stretch v x.val = ∑ i : Fin 3, x.val i • (v i).val :=
  by simp [stretch,LinearMap.sum_apply]

lemma stretch_corner (i) : stretch v (corner i).val = (v i).val := by
  rw [stretch_apply]
  simp [corner, Analysis.FunctionSimplex.stdSimplex.vertex, Pi.single_apply]

def affineTriangle (x : simplex) : s :=
  ⟨stretch v x.val, by
    rw [stretch_apply]
    exact hs.convex.sum_mem (fun i _ => x.prop.1 i) x.prop.2 (fun i _ => (v i).prop)⟩

lemma affineTriangle_lin : IsPLMap (affineTriangle hs v) :=
  .affine simplex.cell (stretch v) (fun _ => rfl)

lemma affineTriangle_side (i j) :
    affineTriangle hs v ∘ side (corner i) (corner j) = segment hs (v i) (v j) := by
  funext t
  refine Subtype.ext (((stretch v).apply_lineMap (corner i).val (corner j).val t.val).trans ?_)
  rw [stretch_corner, stretch_corner]
  rfl

end

structure Transport (s : Set E) (G : Type) [Group G] where
  along : ∀ f : I → s, IsPLMap f → G
  triangle : ∀ (P : Topology.Prism) (n : P → s) (hn : IsPLMap n)
    (a b c : I ⟶ P), a 0 = c 0 → b 0 = a 1 → b 1 = c 1 →
    along (n ∘ a) (hn.comp (Topology.Prism.piecewiseLinear a)) * along (n ∘ b) (hn.comp (Topology.Prism.piecewiseLinear b)) =
      along (n ∘ c) (hn.comp (Topology.Prism.piecewiseLinear c))

namespace Transport
variable {G : Type} [Group G] (t : Transport s G)

lemma congr {f g : I → s} {h k} (e : f = g) : t.along f h = t.along g k := by cases e; rfl

def alongSegment {P : Topology.Prism} (n : P → s) (hn : IsPLMap n) (x y : P) : G :=
  t.along (n ∘ side x y) (hn.comp (Topology.Prism.piecewiseLinear _))

lemma trans {P : Topology.Prism} (n : P → s) (hn : IsPLMap n) (x y z : P) :
    t.alongSegment n hn x y * t.alongSegment n hn y z = t.alongSegment n hn x z := by
  have h (x y : P) : side x y 0 = x := Subtype.ext (AffineMap.lineMap_apply_zero _ _)
  have k (x y : P) : side x y 1 = y := Subtype.ext (AffineMap.lineMap_apply_one _ _)
  exact t.triangle P n hn _ _ _ (by rw [h, h]) (by rw [h, k]) (by rw [k, k])

lemma alongSegment_along (f : I → s) (h : IsPLMap f) :
    t.alongSegment f h 0 1 = t.along f h := by
  refine t.congr (funext fun x => congrArg f (Subtype.ext ?_))
  change AffineMap.lineMap (0 : ℝ) 1 x.val = x.val
  simp [AffineMap.lineMap_apply_module]

variable (hs : Cell s)

def straight (x y : s) : G :=
  t.along (segment hs x y) (segment_lin ..)

lemma straight_comp (x y z : s) :
    t.straight hs x y * t.straight hs y z = t.straight hs x z := by
  let v : Fin 3 → s := ![x, y, z]
  have k (i j) :
      t.alongSegment _ (affineTriangle_lin hs v) (corner i) (corner j) = t.straight hs (v i)
        (v j) :=
    t.congr (affineTriangle_side ..)
  have h := t.trans _ (affineTriangle_lin hs v) (corner 0) (corner 1) (corner 2)
  rw [k, k, k] at h
  exact h

lemma along_eq (f : I → s) (h : IsPLMap f) :
    t.along f h = t.straight hs (f 0) (f 1) := by
  classical
  let k (u : I) := t.alongSegment f h 0 u * t.straight hs (f u) (f 1)
  let d (x : ℝ) := if hx : x ∈ unitInterval then k ⟨x, hx⟩ else 1
  have dk (u : I) : d u.val = k u := dite_eq_left u.prop
  have pw : (discrete G).Piecewise d unitInterval := by
    obtain ⟨g, p, e⟩ := (show IsPLMap f from h)
    refine p.by_piece fun a ha sub => ?_
    rintro ⟨l, r⟩
    obtain ⟨x, hx⟩ := ha.nonempty
    refine .one ha ⟨d x, fun y hy => ?_⟩
    let u : I := ⟨x, sub hx⟩
    let v : I := ⟨y, sub hy⟩
    have eq (w : I) (m : w.val ∈ a) : (f w).val = l w.val := (e w).symm.trans (r m)
    have line : t.alongSegment f h u v = t.straight hs (f u) (f v) := by
      refine t.congr (funext fun w => Subtype.ext ?_)
      refine (eq (side u v w) (ha.convex.mapsTo_lineMap hx hy w.prop)).trans ?_
      change _ = AffineMap.lineMap (f u).val (f v).val w.val
      rw [eq u hx, eq v hy]
      exact l.apply_lineMap _ _ _
    refine (dk v).trans (Eq.trans ?_ (dk u).symm)
    unfold k
    rw [← t.trans f h 0 u v, line, mul_assoc, straight_comp]
  have r := pw.eq_of_discrete (I).cell.convex.isPreconnected (1 : I).prop (0 : I).prop
  rw [dk, dk] at r
  have a : t.alongSegment f h 0 0 = 1 :=
    mul_right_cancel ((t.trans f h 0 0 0).trans (one_mul _).symm)
  have b : t.straight hs (f 1) (f 1) = 1 :=
    mul_right_cancel ((t.straight_comp hs (f 1) (f 1) (f 1)).trans (one_mul _).symm)
  simpa only [k, a, b, one_mul, mul_one, alongSegment_along] using r

lemma cell_triangle (hs : Cell s) (a b c : I → s) (ha hb hc)
    (sa : a 0 = c 0) (sp : b 0 = a 1) (sb : b 1 = c 1) :
    t.along a ha * t.along b hb = t.along c hc := by
  rw [t.along_eq hs, t.along_eq hs, t.along_eq hs, sp, t.straight_comp, sa, sb]

end Transport
end LinearPaths

open Holonomy

variable {S : PhasePair} {h : PhaseMode} {M : Manifold.Collars.CollaredPiece 2} (R : S.Reflection)

abbrev liftFamily (R : S.Reflection) (h : PhaseMode) : WireTransport R.diskAction h :=
  constantPath R h

lemma ofIso_transportWire {x y : ClosedWires h M} (p : unitInterval → ClosedWires h M)
    (hp : SmoothMotion p) (l : p 0 = x) (r : p 1 = y) :
    ofIso (transportWire (liftFamily R h) p hp l r) = familyTransport (S.isLocal h) ends p hp := by
  subst x y
  exact constantPath_tone ..

open OAI.Algebra.BigradedComplex

section
variable {I J : Type} {A : CategoryTheory.BigradedDG.Morita.IndexedCategory I}
  {B : CategoryTheory.BigradedDG.Morita.IndexedCategory J} {f g : I → J}
variable (a : CategoryTheory.BigradedDG.Morita.QuasiFunctor A B f)
  (b : CategoryTheory.BigradedDG.Morita.QuasiFunctor A B g) {x y : I}

lemma map_of_tone (e : CategoryTheory.BigradedDG.Morita.CohomologyIso A x y)
    (d : CategoryTheory.BigradedDG.Morita.CohomologyIso B (f x) (f y))
    (v : a.markedMap.arrowUnit (ofIso e) = ofIso d) :
    a.mapCohomology e.val = d.val := by
  have t : e.map a = d := ofIso_inj v
  exact congrArg CategoryTheory.BigradedDG.Morita.CohomologyIso.val t

lemma nat_of_tone {p} (v : Comparison a.markedMap b.markedMap p)
    (r : A.cohomHom x y)
    (e : CategoryTheory.BigradedDG.Morita.CohomologyIso B (f x) (g x))
      (d : CategoryTheory.BigradedDG.Morita.CohomologyIso B (f y) (g y))
    (he : ofIso e = p x) (hd : ofIso d = p y) :
    d.val ⋄ a.mapCohomology r = b.mapCohomology r ⋄ e.val := by
  apply tag_inj
  rw [tag_mul, tag_mul, ← val_ofIso, ← val_ofIso, he, hd]
  exact (v.natural (i := x) (j := y) (m := tag r) ⟨r, rfl⟩).symm

end

def transportTransport {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {s : Set E} (x : s → ClosedWires h M) (hx : DecoratedTanglePlot
        (fun i => decoratedTangle (x i))) :
    LinearPaths.Transport s (ArrowUnit (R.diskAction.emptyBoundaryCategory h M)) where
  along a ha := familyTransport (S.isLocal h) ends (x ∘ a) (hx.reindex ha)
  triangle _ n hn a b c sa sp sb :=
    familyTransport_triangle (S.isLocal h) a b c ends (x ∘ n) (hx.reindex hn) sa sp sb _ _ _

lemma liftFamily_tone (x : unitInterval → ClosedWires h M) (hx) :
    ofIso (liftFamily R h x hx) = familyTransport (S.isLocal h) ends x hx := constantPath_tone ..

attribute [local irreducible] constantPath familyTransport Hom.arrowUnit

lemma flat (h : PhaseMode) : FunctorialTransport (liftFamily R h) where
  prism hs x hx a b c ha hb hc sa sp sb := by
    rw [← CategoryTheory.BigradedDG.Morita.CohomologyIso.trans_val]
    refine congrArg CategoryTheory.BigradedDG.Morita.CohomologyIso.val (ofIso_inj ?_)
    rw [ofIso_trans, ofIso_transportWire, ofIso_transportWire, liftFamily_tone]
    exact (transportTransport R x hx).cell_triangle hs a b c ha hb hc sa sp sb
  stationary x := by
    rw [← CategoryTheory.BigradedDG.Morita.CohomologyIso.refl_val]
    refine congrArg CategoryTheory.BigradedDG.Morita.CohomologyIso.val (ofIso_inj ?_)
    rw [ofIso_refl, liftFamily_tone]
    exact familyTransport_held ..
  one u p s t := by
    apply map_of_tone
    rw [liftFamily_tone, liftFamily_tone]
    exact familyTransport_one R ends u p s t
  two u p q s t r := by
    refine map_of_tone (R.diskAction.binaryOp u) ((liftFamily R h p s).tensor (liftFamily R h q t))
      _ ?_
    rw [← tensorCode_ofIso, liftFamily_tone, liftFamily_tone, liftFamily_tone]
    exact familyTransport_two R ends u p q s t r
  one_nat u hu x y f s t :=
    nat_of_tone _ _ (familyTransport_via_one R ends u hu) f _ _ (liftFamily_tone R _ s) (liftFamily_tone R _ t)
  two_nat u hu x y a b f g s t :=
    nat_of_tone _ _ (familyTransport_via_two R ends u hu) (x := (x, a)) (y := (y, b))
      (CategoryTheory.BigradedDG.Morita.crossProduct f g) _ _ (liftFamily_tone R _ s) (liftFamily_tone R _ t)

section
variable {P : Topology.Prism} (e : Bool → P)

lemma labelTransport_erase {F : GlobalDiagram h} {G : GlobalDiagram .bare} (r : ForgetPhase F G)
    (s : IsLocal F) (t : IsLocal G)
    {b : Background h M} (n : ObjectFamily (constantFamily P b)) :
    (strict (r.forgetPhase b)).arrowUnit (labelTransport s e n) = labelTransport t e
      (b := b.forget) n.dim :=
  (pathCylinder s e b).transport_map (pathCylinder t e b.forget) (r.forgetPhase b)
    (r.fiberArrow (constantFamily P b))
    (r.forgetPhase_extendConstant ..) (fun _ => (r.forgetPhase_sample ..).symm) n

lemma familyTransport_down (S : PhasePair) {u : PhasedSite h} (x : P → PhasedTangle u)
    (hx : RegularFamily x) (hy) :
    (strict (S.down u)).arrowUnit (familyTransport (S.isLocal h) e x hx) =
      familyTransport (S.isLocal .bare) e (PhasedTangle.forget ∘ x) hy := by
  apply tone_mono (strict (enterPhasedFiber (S.globalDiagram .bare) u.forget))
  erw [← comp_arrowUnit, ← strict_comp, S.down_enter, strict_comp,
    comp_arrowUnit, familyTransport_labelTransport, familyTransport_labelTransport]
  exact labelTransport_erase e (S.erasing h) (S.isLocal h) (S.isLocal .bare) ⟨_, hx⟩

end

lemma drops : TransportErasure (liftFamily R) R.forgetfulTransport := by
  intro M p s t
  apply map_of_tone
  rw [liftFamily_tone, liftFamily_tone, R.forgetfulTransport_named]
  exact familyTransport_down ends S p s t

lemma enterBooth_h {u : PhasedSite h} {F : GlobalDiagram h} {i j : PhasedTangle u}
    (x : (phasedFiber F u).cohomHom i j) :
    (fieldGraph (enterPhasedFiber F u)).mapCohomology x = x := by
  rw [fieldGraph, CategoryTheory.BigradedDG.Morita.toQuasiFunctor_cohomology]
  change CategoryTheory.BigradedDG.mapH ((phasedFiber F u).homComplex i j).id x = _
  rw [CategoryTheory.BigradedDG.mapH_id]
  rfl

open Skein.CylinderMovie

lemma liftFamily_eq_transport (x : unitInterval → ClosedWires h M) (s)
    (j : ObjectPath (decoratedTangle (x 0)) (decoratedTangle (x 1)))
    (e : ∀ i : unitInterval, j.curve i.val = decoratedTangle (x i)) :
    (liftFamily R h x s).val = ((S.isLocal h).says_pathTransport j).iso.val :=
  (enterBooth_h (F := S.globalDiagram h) _).symm.trans
    (map_of_tone (fieldGraph (enterPhasedFiber _ _)) (liftFamily R h x s)
      ((S.isLocal h).says_pathTransport j).iso
      ((constantPath_eq_transport R x s j e).trans ((S.isLocal h).says_pathTransport j).arrowUnit_iso.symm))

lemma liftFamily_transportsEvaluation [HasMovieOperations] {K : Skein.BallOperations} {r : FilmEvaluation K R.diskAction}
    {p : GradedEvaluation r}
    (hp : ∀ {M} {x y : ClosedWires h M} (j : ObjectPath (decoratedTangle x) (decoratedTangle y)),
      p.evaluate (j.trace K) = ((S.isLocal h).says_pathTransport j).iso.val) :
    TransportsEvaluation (liftFamily R h) p :=
  fun x s j e => (hp j).trans (liftFamily_eq_transport R x s j e).symm

end Excision.Monodromy

end

end OAI.Geometry.ExoticSphere
