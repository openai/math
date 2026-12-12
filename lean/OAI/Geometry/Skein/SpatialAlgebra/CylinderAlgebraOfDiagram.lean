import OAI.Geometry.Skein.CompositionEnhancement
import OAI.Geometry.Skein.SpatialAlgebra.ActionOnObjects

/-!
Stationary transport and specialization of operations recover a cylinder algebra from a local
spatial diagram.
-/

/-! ## Specialization of a binary operation -/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Geometry.Skein.SpatialAlgebra
open _root_.CategoryTheory Category OAI.CategoryTheory.DG MonoidalCategory
open EnhancedSewing PhasedTangle CylinderMovie

variable {h : PhaseMode} {P : Topology.Prism}
variable {U : Signatures h} {T : Decorations U} {b : Bool → Color T P} {c : Color T P}

universe w

lemma Algebra.action_null (A : SpatialAlgebra.Algebra T) {I : Type} [Finite I] [IsEmpty I]
    (v : I → Color T P) (n : ObjectFamily c) (F : LaxLabels.{w} MarkedDG)
    (a : ∀ i, F.obj (A.cat (v i))) :
    (A.action (.null v n)).eval F a = MarkedDG.labelOfObj F (X := A.cat c) n := by
  let x := fun i => (isEmptyElim i : (A.cat (v i)).Obj)
  have e : a = fun i => F.labelOfObj (x i) := Subsingleton.elim ..
  rw [e]
  refine ((A.action (.null v n)).supportedMap.evalLabels_constObj F x).trans
    (congrArg F.labelOfObj (A.action_obj (.null v n) x))

namespace OperationFamily
variable (m : OperationFamily b c)

abbrev inverseReflectionL : Bool → Type := Multimap.binaryFamily Unit Empty

abbrev inverseReflectionR : Bool → Type := Multimap.binaryFamily Empty Unit

instance (i : Bool) : Finite (inverseReflectionL i) := by
  cases i; all_goals unfold inverseReflectionL Multimap.binaryFamily; infer_instance

instance (i : Bool) : Finite (inverseReflectionR i) := by
  cases i; all_goals unfold inverseReflectionR Multimap.binaryFamily; infer_instance

lemma sliceL : InputPartition (fun i (_ : inverseReflectionL i) => ()) := by
  constructor
  · rintro ⟨_|_,_⟩ ⟨_|_,_⟩ <;> first | contradiction | intro; rfl
  · exact fun _ => ⟨⟨false, ()⟩, rfl⟩

def keepL (n : ObjectFamily (b true)) : SpatialAlgebra.Unary (b false) c :=
  m.subst (fun _ => b false) sliceL
    (Multimap.binaryFamily (.unit _ ()) (.null _ n))

lemma keepL_legAt (n : ObjectFamily (b true)) (p : P) :
    (m.keepL n).legAt p = m.leg p false :=
  (m.leg_subst (fun _ => b false) sliceL
    (Multimap.binaryFamily (.unit _ ()) (.null _ n)) p false ()).trans (Leg.id_seq _)

lemma op_keepL (n : ObjectFamily (b true)) (p : P) :
    (m.keepL n).op p = slotL (m.op p) (n.get p) := by
  have e := m.keepL_legAt n p
  refine Insertion.ext (fun _ => congrArg (fun l => l.embedding.f) e)
    (funext fun _ => congrArg Leg.gauge e) (funext fun _ => ?_) (funext fun _ => ?_)

  · apply congrArg (m.op p).insertRaw; funext i; cases i <;> rfl
  · apply congrArg (m.op p).insert; funext i; cases i <;> rfl

lemma sliceR : InputPartition (fun i (_ : inverseReflectionR i) => ()) := by
  constructor
  · rintro ⟨_|_,_⟩ ⟨_|_,_⟩ <;> first | contradiction | intro; rfl
  · exact fun _ => ⟨⟨true, ()⟩, rfl⟩

def keepR (n : ObjectFamily (b false)) : SpatialAlgebra.Unary (b true) c :=
  m.subst (fun _ => b true) sliceR
    (Multimap.binaryFamily (.null _ n) (.unit _ ()))

lemma keepR_legAt (n : ObjectFamily (b false)) (p : P) :
    (m.keepR n).legAt p = m.leg p true :=
  (m.leg_subst (fun _ => b true) sliceR
    (Multimap.binaryFamily (.null _ n) (.unit _ ())) p true ()).trans (Leg.id_seq _)

lemma op_keepR (n : ObjectFamily (b false)) (p : P) :
    (m.keepR n).op p = slotR (m.op p) (n.get p) := by
  have e := m.keepR_legAt n p
  refine Insertion.ext (fun _ => congrArg (fun l => l.embedding.f) e)
    (funext fun _ => congrArg Leg.gauge e) (funext fun _ => ?_) (funext fun _ => ?_)

  · apply congrArg (m.op p).insertRaw; funext i; cases i <;> rfl
  · apply congrArg (m.op p).insert; funext i; cases i <;> rfl

end OperationFamily

namespace Algebra
variable (A : SpatialAlgebra.Algebra T) (m : OperationFamily b c)

@[reassoc] lemma binaryAction_keepL (n : ObjectFamily (b true)) :
    MarkedDG.factorL _ (Y := A.cat (b true)) n ≫ A.binaryAction m =
      A.unary (m.keepL n) := by
  apply Multimap.atom_ext
  intro F x
  rw [LaxLabels.map_comp, MarkedDG.map_factorL, binaryAction, Multimap.binary_eval,
    unary, Multimap.unary_eval, OperationFamily.keepL, A.action_subst, Multimap.subst_eval]
  congr 1
  funext i; cases i
  · erw [A.action_unit, Multimap.var_eval]
  · erw [A.action_null]

@[reassoc] lemma binaryAction_keepR (n : ObjectFamily (b false)) :
    MarkedDG.factorR (X := A.cat (b false)) n _ ≫ A.binaryAction m =
      A.unary (m.keepR n) := by
  apply Multimap.atom_ext
  intro F x
  rw [LaxLabels.map_comp, MarkedDG.map_factorR, binaryAction, Multimap.binary_eval,
    unary, Multimap.unary_eval, OperationFamily.keepR, A.action_subst, Multimap.subst_eval]
  congr 1
  funext i; cases i
  · erw [A.action_null]
  · erw [A.action_unit, Multimap.var_eval]

end Algebra

open OAI.CategoryTheory.DG.MarkedDG (strict)
namespace IsLocal

section
variable {Z : SpatialAlgebra.Diagram T} (s : IsLocal Z)

lemma fiber_keepL (m : OperationFamily b c) (n : ObjectFamily (b true)) :
    MarkedDG.factorL _ (Y := (fiber Z (b true)).indexed) n ≫ s.fiberPair m =
      strict (fiberUnary Z (m.keepL n)) :=
  ((congrArg (_ ≫ ·) (s.binaryAction m).symm).trans (s.algebra.binaryAction_keepL m n)).trans
    (s.unary _)

lemma fiber_keepR (m : OperationFamily b c) (n : ObjectFamily (b false)) :
    MarkedDG.factorR (X := (fiber Z (b false)).indexed) n _ ≫ s.fiberPair m =
      strict (fiberUnary Z (m.keepR n)) :=
  ((congrArg (_ ≫ ·) (s.binaryAction m).symm).trans (s.algebra.binaryAction_keepR m n)).trans
    (s.unary _)

end
variable {F : GlobalDiagram h} (s : IsLocal F)
variable {M : Manifold.Collars.CollaredPiece 2} {R : Bool → Manifold.Collars.CollaredPiece 2}
  {d : ∀ i, Background h (R i)}
  {g : Background h M}

/-- Specializing the second argument. -/
@[reassoc] lemma pair_slotL (f : Insertion d g) (x : DecoratedTangle (d true)) :
    MarkedDG.factorL _ (Y := (actual F (d true)).indexed) x ≫ s.pair f =
      strict (push F (slotL f x)) := by
  have e : (binaryAtVertex f).keepL (ofObject x) = vertexUnary (slotL f x) :=
    OperationFamily.ext (fun p => OperationFamily.op_keepL ..) rfl
  erw [← cancel_mono (strict (toVertexFiber F g)), assoc, s.pair_enter,
    ← assoc, MarkedDG.factorL_nat, assoc,
    s.fiber_keepL (binaryAtVertex f) (ofObject x), e,
    ← MarkedDG.strict_comp, ← MarkedDG.strict_comp, push_enter]

/-- Specializing the first argument. -/
@[reassoc] lemma pair_slotR (f : Insertion d g) (x : DecoratedTangle (d false)) :
    MarkedDG.factorR (X := (actual F (d false)).indexed) x _ ≫ s.pair f =
      strict (push F (slotR f x)) := by
  have e : (binaryAtVertex f).keepR (ofObject x) = vertexUnary (slotR f x) :=
    OperationFamily.ext (fun p => OperationFamily.op_keepR ..) rfl
  erw [← cancel_mono (strict (toVertexFiber F g)), assoc, s.pair_enter,
    ← assoc, MarkedDG.factorR_nat, assoc,
    s.fiber_keepR (binaryAtVertex f) (ofObject x), e,
    ← MarkedDG.strict_comp, ← MarkedDG.strict_comp, push_enter]

end IsLocal
end Geometry.Skein.SpatialAlgebra

namespace CategoryTheory.DG.MarkedDG
open _root_.CategoryTheory Category MonoidalCategory

variable {X Y : MarkedDG}

lemma cohomology_state (x : X.Obj) :
    (state x).cohomology = CohomologyCat.state (X := X.cohomologyObj) x := by
  apply CohomologyCat.unit_ext; rfl

lemma cohomology_factorL (X : MarkedDG) (y : Y.Obj) :
    (factorL X y).cohomology = CohomologyCat.factorL _ (Y := Y.cohomologyObj) y := by
  erw [factorL, comp_cohomology, right_cohomology, tensor_cohomology, cohomology_state, id_cohomology]; rfl

lemma cohomology_factorR (x : X.Obj) (Y : MarkedDG) :
    (factorR x Y).cohomology = CohomologyCat.factorR (X := X.cohomologyObj) x _ := by
  erw [factorR, comp_cohomology, left_cohomology, tensor_cohomology, cohomology_state, id_cohomology]; rfl

end CategoryTheory.DG.MarkedDG

namespace Geometry.Skein.SpatialAlgebra.IsLocal
open _root_.CategoryTheory Category OAI.CategoryTheory.DG MonoidalCategory
open EnhancedSewing PhasedTangle CylinderMovie

variable {h : PhaseMode} {F : GlobalDiagram h} (s : IsLocal F)
variable {M : Manifold.Collars.CollaredPiece 2} {R : Bool → Manifold.Collars.CollaredPiece 2}
  {d : ∀ i, Background h (R i)}
  {g : Background h M}

@[reassoc] lemma pair_mat_slotL (f : Insertion d g) (x : DecoratedTangle (d true)) :
    CohomologyCat.factorL _ (Y := (actual F (d true)).asBimoduleObject) x ≫ (s.pair f).cohomology =
      CohomologyCat.Q.map (push F (slotL f x)) := by
  erw [← MarkedDG.cohomology_factorL (actual F (d false)).indexed
      (Y := (actual F (d true)).indexed),
    ← MarkedDG.comp_cohomology, s.pair_slotL, CohomologyCat.strict_cohomology]

@[reassoc] lemma pair_mat_slotR (f : Insertion d g) (x : DecoratedTangle (d false)) :
    CohomologyCat.factorR (X := (actual F (d false)).asBimoduleObject) x _ ≫ (s.pair f).cohomology =
      CohomologyCat.Q.map (push F (slotR f x)) := by
  erw [← MarkedDG.cohomology_factorR (X := (actual F (d false)).indexed) x
      (actual F (d true)).indexed,
    ← MarkedDG.comp_cohomology, s.pair_slotR, CohomologyCat.strict_cohomology]

end Geometry.Skein.SpatialAlgebra.IsLocal

end

end OAI

namespace OAI.Geometry.Skein.SpatialAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG MonoidalCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open EnhancedSewing PhasedTangle CylinderMovie
open OAI.CategoryTheory.DG.ArrowUnit OAI.CategoryTheory.DG.ArrowMonoid
attribute [local instance] DGCat.relativeDK

variable {h : PhaseMode} {M N L : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism}
variable {b : Background h M} {c : Background h N} {x y z w : DecoratedTangle b}

section
open FramedFamily
local notation "I" => Topology.Prism.interval

private lemma dim_line : SmoothChangeOn (vec ℝ) R unitIntervalSet unitIntervalSet id where
  maps _ m := m
  smooth _ _ := (smoothAt_of_global contDiff_id.contMDiff _).smoothGermWithin

private lemma dim_square :
    SmoothChangeOn (vec (ℝ × ℝ)) (R.prod R) unitSquareSet unitSquareSet id where
  maps _ m := m
  smooth _ _ :=
    (SmoothAt.pair
      (smoothAt_of_global (B := R) contDiff_fst.contMDiff _)
      (smoothAt_of_global (B := R) contDiff_snd.contMDiff _)).smoothGermWithin

def objectOverPath (j : ObjectPath x y) : ObjectFamily (constantColor b I) :=
  ⟨_, (j.smoothFamily.reparam dim_line).family.plot⟩

variable {f g : PhasedTangle.Unary b c}

def operationOverPath (r : OperationPath f g) :
    SpatialAlgebra.Unary (constantColor b I) (constantColor c I) :=
  plainOperationFamily _ (r.smoothFamily.reparam dim_line).family.plot

end

open OAI.CategoryTheory.DG.MarkedDG (strict)

variable {F : GlobalDiagram h} (s : IsLocal F)

lemma named_via_of_sections {X Y : MarkedDG} {a d : X ⟶ Y}
    (ff : MarkedDG.QuasiFullyFaithful a) (f : Y ⟶ X)
    (e : f ≫ a = 𝟙 _) (e' : f ≫ d = 𝟙 _) :
    ∃ t, MarkedDG.Comparison a d t ∧ ∀ i, t (f.obj i) = 1 := by
  obtain ⟨t, v, k⟩ := ff.comparison_lift (a := a ≫ f) (b := 𝟙 _)
    (MarkedDG.comparison_one.mpr (by rw [assoc, e, id_comp, comp_id]))
  have vp := v.post d
  rw [assoc, e', id_comp, comp_id] at vp
  refine ⟨_, vp, fun i => ?_⟩
  have say := (v.pre f).representsIso i
  rw [← assoc, e, id_comp, comp_id] at say
  have tg : t (f.obj i) = 1 :=
    ff.arrowUnit_inj say (representsIso_one.mpr rfl) (by rw [map_one]; exact k _)
  rw [tg, map_one]

include s in
private lemma has_track (b : Background h M) (p q : P) :
    ∃ t, MarkedDG.Comparison (strict (sample F (constantColor b P) p))
      (strict (sample F (constantColor b P) q)) t ∧ ∀ i, t (constantObject i P) = 1 :=
  named_via_of_sections (d := strict (sample F (constantColor b P) q))
    ((MarkedDG.dk_strict _).mpr (s.sample (constantColor b P) p)).qff
    (strict (extendConstant F b P))
    (by erw [← MarkedDG.strict_comp, extendConstant_sample]; rfl)
    (by erw [← MarkedDG.strict_comp, extendConstant_sample]; rfl)

def IsLocal.prismTransport (p q : P) :
    ObjectFamily (constantColor b P) → ArrowUnit (actual F b) :=
  (has_track s b p q).choose

lemma IsLocal.via_prismTransport (b : Background h M) (p q : P) :
    MarkedDG.Comparison (strict (SpatialAlgebra.sample F (constantColor b P) p))
      (strict (SpatialAlgebra.sample F (constantColor b P) q)) (s.prismTransport p q) :=
  (has_track s b p q).choose_spec.1

lemma IsLocal.prismTransport_constantObject (p q : P) (x : DecoratedTangle b) :
    s.prismTransport p q (constantObject x P) = 1 :=
  (has_track s b p q).choose_spec.2 _

lemma IsLocal.mat_prismTransport (b : Background h M) (p q : P) :
    CohomologyCat.Comparison (CohomologyCat.Q.map (SpatialAlgebra.sample F (constantColor b P) p))
      (CohomologyCat.Q.map (SpatialAlgebra.sample F (constantColor b P) q)) (s.prismTransport p q) := by
  erw [← CohomologyCat.strict_cohomology, ← CohomologyCat.strict_cohomology]
  exact (s.via_prismTransport ..).cohomology

lemma dk_on_mat {X Y : DGCat} {f : X ⟶ Y} (h : DGCat.DKEquivalence f) :
    CohomologyCat.DKEquivalence (CohomologyCat.Q.map f) := by
  erw [← CohomologyCat.strict_cohomology]
  exact (MarkedDG.cohomology_dk_iff _).mpr ((MarkedDG.dk_strict _).mpr h)

namespace IsLocal
local notation "eval" => SpatialAlgebra.sample

include s in
lemma mat_prismTransport_ext {X : CohomologyCat}
    {a d : (fiber F (constantColor b P)).asBimoduleObject ⟶ X} {t v}
    (u : CohomologyCat.Comparison a d t) (w : CohomologyCat.Comparison a d v)
    (h : ∀ x, t (constantObject x P) = v (constantObject x P))
    (n : ObjectFamily (constantColor b P)) : t n = v n := by
  obtain ⟨x, _, hx⟩ := (dk_on_mat (s.extendConstant b P)).cover n
  exact mul_right_cancel ((u.natural_arrowUnit hx).trans ((congrArg (_ * ·) (h x)).trans
        (w.natural_arrowUnit hx).symm))

lemma prismTransport_trans (p q r : P) (n : ObjectFamily (constantColor b P)) :
    s.prismTransport p q n * s.prismTransport q r n = s.prismTransport p r n :=
  s.mat_prismTransport_ext ((s.mat_prismTransport b p q).trans (s.mat_prismTransport b q r))
    (s.mat_prismTransport ..)
    (fun _ => by simp [s.prismTransport_constantObject]) n

lemma prismTransport_pull (f : Q ⟶ P) (p q : Q) (n : ObjectFamily (constantColor b P)) :
    s.prismTransport p q (n.pull f) = s.prismTransport (f p) (f q) n := by
  have e :=
    (s.mat_prismTransport b p q).pre (CohomologyCat.Q.map (SpatialAlgebra.fiberPull F
          (constantColor b P) f))
  erw [← Functor.map_comp, ← Functor.map_comp, sample_pull _ _ f p, sample_pull _ _ f q] at e
  exact s.mat_prismTransport_ext e (s.mat_prismTransport ..)
    (fun x => (s.prismTransport_constantObject p q x).trans (s.prismTransport_constantObject ..).symm) n

lemma prismTransport_constantFamily (f : PhasedTangle.Unary b c) (p q : P)
    (n : ObjectFamily (constantColor b P)) :
    (CohomologyCat.Q.map (push F f)).arrowUnit (s.prismTransport p q n) =
      s.prismTransport p q (Unary.apply (constantFamilyOperationFamily P f) n) := by
  have l := (s.mat_prismTransport b p q).post (CohomologyCat.Q.map (push F f))
  have r :=
    (s.mat_prismTransport c p q).pre (CohomologyCat.Q.map
        (fiberUnary F (constantFamilyOperationFamily P f)))
  erw [← Functor.map_comp, ← Functor.map_comp, ← sample_push, ← sample_push,
    Functor.map_comp, Functor.map_comp (f := eval F (constantColor b P) q)] at r
  refine s.mat_prismTransport_ext l r (fun x => ?_) n
  rw [prismTransport_constantObject, map_one]
  exact (s.prismTransport_constantObject p q (applyUnary f x)).symm

lemma via_moving (f : SpatialAlgebra.Unary (constantColor b P) (constantColor c P)) (p q : P) :
    MarkedDG.Comparison (strict (push F (f.op p))) (strict (push F (f.op q)))
      (fun x => s.prismTransport p q (f.apply (constantObject x P))) := by
  let g := SpatialAlgebra.extendConstant F b P ≫ fiberUnary F f
  have e (r : P) : strict g ≫ strict (eval F (constantColor c P) r) = strict (push F (f.op r)) := by
    unfold g
    erw [← MarkedDG.strict_comp, assoc, ← sample_push, extendConstant_sample_assoc]
  have v := (s.via_prismTransport c p q).pre (strict g)
  erw [e p, e q] at v
  exact v

def pathTransport (j : ObjectPath x y) : ArrowUnit (actual F b) :=
  s.prismTransport 0 1 (objectOverPath j)

lemma says_pathTransport (j : ObjectPath x y) : RepresentsIso x y (s.pathTransport j) := by
  have h : RepresentsIso (j.curve 0) (j.curve 1) (s.pathTransport j) :=
    (s.via_prismTransport b (0 : Topology.Prism.interval) 1).representsIso (objectOverPath j)
  rwa [j.start, j.finish] at h

lemma pathTransport_constant (x : DecoratedTangle b) :
    s.pathTransport (.constant x) = 1 :=
  s.prismTransport_constantObject (0 : Topology.Prism.interval) 1 x

lemma pathTransport_apply (f : PhasedTangle.Unary b c) (j : ObjectPath x y) :
    (CohomologyCat.Q.map (push F f)).arrowUnit (s.pathTransport j) = s.pathTransport (j.apply f) :=
  s.prismTransport_constantFamily ..

lemma comparison_of_operationPath {f g : PhasedTangle.Unary b c} (r : OperationPath f g) :
    MarkedDG.Comparison (strict (push F f)) (strict (push F g))
      (fun x => s.pathTransport (r.onAct x)) := by
  have h := s.via_moving (operationOverPath r) 0 1
  change MarkedDG.Comparison (strict (push F (r.curve 0))) (strict (push F (r.curve 1))) _ at h
  erw [r.start, r.finish] at h
  exact h

local notation "I" => Topology.Prism.interval

lemma pathTransport_leg (j : ObjectPath x y) (l : I ⟶ P) (n : ObjectFamily (constantColor b P))
    (e : ∀ t : I, n.get (l t) = j.curve t.val) :
    s.pathTransport j = s.prismTransport (l 0) (l 1) n := by
  have k : n.pull l = objectOverPath j := ObjectFamily.ext e
  unfold pathTransport
  erw [← k]
  exact s.prismTransport_pull ..

lemma pathTransport_square {p : ObjectPath x y} {q : ObjectPath y w}
    {r : ObjectPath x z} {t : ObjectPath z w} (e : Square p q r t) :
    s.pathTransport p * s.pathTransport q = s.pathTransport r * s.pathTransport t := by
  obtain ⟨f, h, h₀, h₁, h₂, h₃⟩ := e
  let n : ObjectFamily (constantColor b (Topology.Prism.prod I I)) :=
    ⟨_, (h.reparam dim_square).family.plot⟩
  rw [s.pathTransport_leg p (Topology.Prism.onLeft I (0 : I)) n (fun x => h₀ _ x.prop),
    s.pathTransport_leg q (Topology.Prism.onRight (1 : I) I) n (fun x => h₁ _ x.prop),
    s.pathTransport_leg r (Topology.Prism.onRight (0 : I) I) n (fun x => h₂ _ x.prop),
    s.pathTransport_leg t (Topology.Prism.onLeft I (1 : I)) n (fun x => h₃ _ x.prop)]
  erw [prismTransport_trans, prismTransport_trans]
  rfl

end IsLocal

end

end OAI.Geometry.Skein.SpatialAlgebra

namespace OAI.Geometry.Skein.SpatialAlgebra

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG MonoidalCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open EnhancedSewing PhasedTangle CylinderMovie
open OAI.CategoryTheory.DG.ArrowUnit OAI.CategoryTheory.DG.ArrowMonoid
attribute [local instance] DGCat.relativeDK

variable {h : PhaseMode} {M N L : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism}
variable {b : Background h M} {c : Background h N} {x y z w : DecoratedTangle b}

section
variable {X Y Z : CohomologyCat} {x x' : X.Obj} {y y' : Y.Obj}
open OAI.CategoryTheory.DG.CohomologyCat

private lemma exchange_mat (f : X ⊗ Y ⟶ Z) {a : X.dg.cohomHom x x'} {g : Y.dg.cohomHom y y'}
    {i j} (ha : Morita.Homogeneous i a) (hg : Morita.Homogeneous j g) :
    (CohomologyCat.factorL X y' ≫ f).map a ⋄ (CohomologyCat.factorR x Y ≫ f).map g =
      koszulSign i j • ((CohomologyCat.factorR x' Y ≫ f).map g ⋄ (CohomologyCat.factorL X y ≫
            f).map a) := by
  have e := Morita.Kunneth.tensor_mul (X.dg.one x') hg ha (Y.dg.one y)
  rw [Morita.id_cohomComp, Morita.cohomComp_id] at e
  have reverse : (X ⊗ Y).dg.mul (i := (x, y)) (j := (x', y)) (k := (x', y'))
      ((CohomologyCat.factorR x' Y).map g) ((CohomologyCat.factorL X y).map a) =
      koszulSign j i • CohomologyCat.both a g := by
    rw [factorR_map, factorL_map]
    exact e
  let l := f.map_mul (i := (x, y)) (j := (x, y')) (k := (x', y'))
    ((CohomologyCat.factorL X y').map a) ((CohomologyCat.factorR x Y).map g)
  let r := f.map_mul (i := (x, y)) (j := (x', y)) (k := (x', y'))
    ((CohomologyCat.factorR x' Y).map g) ((CohomologyCat.factorL X y).map a)
  refine l.symm.trans (Eq.trans ?_ (congrArg (koszulSign i j • ·) r))
  change _ = (koszulSign i j) • f.map (i := (x, y)) (j := (x', y')) _
  rw [← both_eq, reverse, map_smul, smul_smul, koszulSign_comm i j, koszulSign_sq, one_smul]

end

namespace IsLocal
variable {F : GlobalDiagram h} (s : IsLocal F)

abbrev sendMat (F : GlobalDiagram h) (f : PhasedTangle.Unary b c) :
    (actual F b).asBimoduleObject ⟶ (actual F c).asBimoduleObject :=
  CohomologyCat.Q.map (push F f)

section
variable {R : Bool → Manifold.Collars.CollaredPiece 2} {d : ∀ i, Background h (R i)}

include s in
lemma exchange (f : Insertion d c)
    {x x' : DecoratedTangle (d false)} {y y' : DecoratedTangle (d true)}
    {a : (actual F (d false)).cohomHom x x'} {g : (actual F (d true)).cohomHom y y'}
    {i j} (ha : Morita.Homogeneous i a) (hg : Morita.Homogeneous j g) :
    (sendMat F (slotL f y')).map a ⋄ (sendMat F (slotR f x)).map g =
      koszulSign i j • ((sendMat F (slotR f x')).map g ⋄ (sendMat F (slotL f y)).map a) := by
  let X := (actual F (d false)).asBimoduleObject
  let Y := (actual F (d true)).asBimoduleObject
  let Z := (actual F c).asBimoduleObject
  let β : (X ⊗ Y).Obj → Z.Obj := fun p => applyBinary f p.1 p.2
  let w : HomologyFunctor (X ⊗ Y) Z β :=
    HomologyFunctor.over (s.pair f).cohomology β (fun p => s.pair_obj f p.1 p.2)
  have hw : w.hom = (s.pair f).cohomology := HomologyFunctor.over_hom ..
  have l (y : Y.Obj) :
      (HomologyFunctor.of (CohomologyCat.factorL X y ≫ w.hom)).map a = (sendMat F (slotL f y)).map a := by
    have e :
        HomologyFunctor.of (CohomologyCat.factorL X y ≫ w.hom) = HomologyFunctor.of
          (sendMat F (slotL f y)) :=
      HomologyFunctor.ext ((congrArg (_ ≫ ·) hw).trans (s.pair_mat_slotL f y))
    rw [e]; rfl
  have r (x : X.Obj) :
      (HomologyFunctor.of (CohomologyCat.factorR x Y ≫ w.hom)).map g = (sendMat F (slotR f x)).map g := by
    have e :
        HomologyFunctor.of (CohomologyCat.factorR x Y ≫ w.hom) = HomologyFunctor.of
          (sendMat F (slotR f x)) :=
      HomologyFunctor.ext ((congrArg (_ ≫ ·) hw).trans (s.pair_mat_slotR f x))
    rw [e]; rfl
  rw [← l y', ← l y, ← r x, ← r x']
  exact exchange_mat w.hom ha hg

end

private lemma trace_tag (j : ObjectPath x y) :
    tag (s.says_pathTransport j).iso.val = (s.pathTransport j).val :=
  congrArg Units.val (s.says_pathTransport j).arrowUnit_iso

def cylinderAlgebra : CylinderAlgebra h where
  cat := actual F
  send f := (sendMat F f).map
  trace j := (s.says_pathTransport j).iso.val
  trace_gr j := (s.says_pathTransport j).iso.degree
  constant x := tag_inj (((s.trace_tag _).trans (congrArg Units.val (s.pathTransport_constant x))).trans
    (tag_one _).symm)
  square e := tag_inj (by
    rw [tag_mul, tag_mul, trace_tag, trace_tag, trace_tag, trace_tag]
    exact congrArg Units.val (s.pathTransport_square e))
  self {_ b _ _} a := tag_inj (by
    change (sendMat F (selfOp b)).monoidMap (tag a) = _
    erw [sendMat, push_self, CohomologyCat.Q.map_id, CohomologyCat.id_monoidMap])
  nested f g a := tag_inj (by
    change (sendMat F (nest g f)).monoidMap (tag a) = _
    erw [sendMat, push_nest, Functor.map_comp]
    rfl)
  mul f := (sendMat F f).map_mul
  apply_trace f j := tag_inj (by
    change (sendMat F f).monoidMap (tag (s.says_pathTransport j).iso.val) = _
    rw [trace_tag, trace_tag]
    exact congrArg Units.val (s.pathTransport_apply f j))
  natural r a := tag_inj (by
    rw [tag_mul, tag_mul, trace_tag, trace_tag]
    have v := (s.comparison_of_operationPath r).cohomology
    erw [CohomologyCat.strict_cohomology, CohomologyCat.strict_cohomology] at v
    exact (v.natural (represents_tag a)).symm)
  exchange := s.exchange

lemma tag_trace (j : ObjectPath x y) :
    tag (s.cylinderAlgebra.trace j) = (s.pathTransport j).val :=
  s.trace_tag _

lemma tone_iso (j : ObjectPath x y) :
    ofIso (s.cylinderAlgebra.iso j) = s.pathTransport j :=
  Units.ext (s.tag_trace j)

end IsLocal

namespace PhasePair
variable (S : PhasePair)

abbrev cylinderAlgebra (h : PhaseMode) := (S.isLocal h).cylinderAlgebra

end PhasePair

end

end OAI.Geometry.Skein.SpatialAlgebra
