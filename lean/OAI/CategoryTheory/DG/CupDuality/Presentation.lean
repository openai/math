import OAI.CategoryTheory.BigradedDG.CompositionConstraint
import OAI.CategoryTheory.BigradedDG.TransportOfClasses
import OAI.CategoryTheory.DG.CupDuality.FiberComparison
import OAI.Geometry.Skein.MirrorComparison.DualPairs
import OAI.Geometry.Skein.MirrorComparison.MarkedSections

/-!
A presentation of the cup on a single strand compares its two actions by an invertible family of
cohomology classes.
-/

namespace OAI.CategoryTheory.DG.CupDuality

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category GrassmannH Function

open MonoidalCategory
open BigradedDG OAI.Algebra.BigradedComplex
open OAI.Geometry.Skein.EnhancedSewing OAI.Geometry.Skein.PhasedTangle
  OAI.Geometry.Skein.SpatialAlgebra OAI.Geometry.Skein.Cylinder OAI.Geometry.Skein.CupCap
  OAI.Geometry.Skein.CylinderMovie OAI.Geometry.Skein.CylinderReparam
  BigradedDG.MarkedRepresentation
open DerivedHom

section
variable {D : DG.DGCat} {M N : DGModule D} {a b : D.Obj}

lemma mapModuleH_inv (i : Ho.of M ≅ Ho.of N) (m : GrassmannFiberH M a) :
    mapModuleH i.inv (mapModuleH i.hom m) = m := by rw [← mapModuleH_comp,i.hom_inv_id,mapModuleH_id]

lemma iso_bij (i : Ho.of M ≅ Ho.of N) :
    Bijective (mapModuleH (a := a) i.hom) :=
  bijective_iff_has_inverse.mpr ⟨_, mapModuleH_inv i, mapModuleH_inv i.symm⟩

lemma mapModuleH_act (f : DerivedHom M N) (x : GrassmannHomH D a b) (m : GrassmannFiberH M a) :
    mapModuleH f (act M x m) = act N x (mapModuleH f m) := by
  induction f using DerivedHom.induct with
  | arr f =>
    rw [mapModuleH_ho, mapModuleH_ho]
    exact send_act ..
  | @rev M N f w =>
    obtain ⟨y, rfl⟩ := (iso_bij w.isoHo).surjective m
    have : act N x (mapModuleH (ho f) y) = mapModuleH (ho f) (act M x y) := by
      rw [mapModuleH_ho, mapModuleH_ho]; exact (send_act ..).symm
    change act N x (mapModuleH w.isoHo.hom y) = mapModuleH w.isoHo.hom _ at this
    rw [this, mapModuleH_inv, mapModuleH_inv]
  | comp _ _ p q => rw [mapModuleH_comp,mapModuleH_comp,p,q]

lemma unshift_act (u : ℤ) (x : GrassmannHomH D a b) (m : GrassmannFiberH (M.shiftQ u) a) :
    unshift u (act (M.shiftQ u) x m) = act M x (unshift u m) := by
  obtain ⟨m, rfl⟩ := (shift_bijective (X := M.C a) u).surjective m
  have h : act (M.shiftQ u) x (shift u m) = shift u (act M x m) := by
    unfold GrassmannH.act
    apply ((represents_rep x).bi ((represents_rep m).shift u) (Morita.shiftPairRight u
          (M.act a b))).unique
    rw [Grassmann.bi_shiftQ₂]
    exact ((represents_rep x).bi (represents_rep m) _).shift u
  rw [h, unshift_shift, unshift_shift]

end

lemma shiftQ_pure {X : Cochain} (x : GrassmannH X) (u : ℤ) (h : IsPure (0, -u) x) :
    IsPure 0 (shift u x) := by
  have e : (0,-u) + ((0,u) : Degree) = 0 := by ext <;> simp
  rw [← e]
  exact ⟨shiftQ_mem (X := X.coh) u h.1, h.2⟩

lemma reflect_pure {X Y : Cochain} (f : Morita.CohomologyMap X Y) (p : Bijective f) (g : Degree)
    (x : GrassmannH X) (h : IsPure g (GrassmannH.map f x)) : IsPure g x := by
  have : GrassmannH.map (f.inv p) (GrassmannH.map f x) = x := Grassmann.ext fun s => f.inv_apply p _
  exact this ▸ h.map (f.inv p)

section
variable {D : DG.DGCat} {i j i' j' k k' : D.Obj}

def castHom (p : i = i') (q : j = j') :
    GrassmannHomH D i j ≃ GrassmannHomH D i' j' :=
  Equiv.cast (congr (congrArg (GrassmannHomH D) p) q)

lemma castHom_heq (p : i = i') (q : j = j') (x : GrassmannHomH D i j) :
    HEq (CupDuality.castHom p q x) x := cast_heq ..

lemma pure_castHom (p : i = i') (q : j = j') (x : GrassmannHomH D i j) (g : Degree) :
    IsPure g (CupDuality.castHom p q x) ↔ IsPure g x := by subst i j; exact Iff.rfl

lemma mul_heq (p : i = i') (q : j = j') (r : k = k')
    {y : GrassmannHomH D j k} {z : GrassmannHomH D j' k'} (e : HEq y z) (x : GrassmannHomH D i j) :
    HEq (y ⋄ₕ x) (z ⋄ₕ CupDuality.castHom p q x) := by
  subst i j k; rw [eq_of_heq e]; rfl

end

section Base
variable {w : PointedTarget} {A B : DG.DGCat} {K : TotalKernel}

abbrev restrictedKernel (w : PointedTarget) (K : TotalKernel) (p : w.src ⟶ A ⊗ B) (l : A ⟶ K.base.1)
    (n : B ⟶ K.base.2) :=
  DGModule.restrict (p ≫ (l ⊗ₘ n)) K.kernel

abbrev pr₁ {D : DG.DGCat} (p : D ⟶ A ⊗ B) (d : D.Obj) : A.Obj := (p.obj d).1

abbrev pr₂ {D : DG.DGCat} (p : D ⟶ A ⊗ B) (d : D.Obj) : B.Obj := (p.obj d).2

variable {p : w.src ⟶ A ⊗ B} {l : A ⟶ K.base.1} {n : B ⟶ K.base.2} {u : ℤ}
    (i : Ho.of (w.shiftedRepresentable u) ≅ Ho.of (restrictedKernel w K p l n))
    {d d' : w.src.Obj}

def toPointedHom (m : K.EnvelopeFiberH (l.obj (pr₁ p d)) (n.obj (pr₂ p d))) : w.PointedHom d :=
  unshift u (mapModuleH (a := d) (P := restrictedKernel w K p l n) (Q := w.shiftedRepresentable u)
      i.inv m)

lemma toPointedHom_action (z : GrassmannHomH w.src d d') (x : GrassmannHomH A (pr₁ p d) (pr₁ p d'))
    (y : GrassmannHomH B (pr₂ p d) (pr₂ p d')) (h : via p z = GrassmannH.tensorHom x y) (m) :
    toPointedHom i (K.actPairH (via l x) (via n y) m) =
      via w.arrow z ⋄ₕ toPointedHom i m := by
  have e : K.actPairH (via l x) (via n y) m = act (restrictedKernel w K p l n) z m := by
    unfold restrictedKernel
    rw [act_restrict, via_comp, h, via_tensorHom]; rfl
  rw [e, toPointedHom, mapModuleH_act]
  unfold PointedTarget.shiftedRepresentable
  rw [unshift_act, act_restrict]
  rfl

lemma toPointedHom_bij : Bijective (toPointedHom (d := d) i) :=
  (unshift_bijective u).comp (iso_bij i.symm)

lemma toPointedHom_dot (x : w.PointedHom d) :
    toPointedHom (d := d) i (mapModuleH (a := d) (P := w.shiftedRepresentable u)
        (Q := restrictedKernel w K p l n) i.hom (w.shiftClass u x)) = x := by
  rw [toPointedHom, mapModuleH_inv]; exact unshift_shift ..

lemma map_shiftClass_pure (x : w.PointedHom d) (h : IsPure (0, -u) x) :
    IsPure 0 (mapModuleH i.hom (w.shiftClass u x)) :=
  (shiftQ_pure x u h).map _

end Base

abbrev swapThenMap {D A B U V : DG.DGCat} (p : D ⟶ A ⊗ B) (l : A ⟶ U) (n : B ⟶ V) :=
  p ≫ (β_ _ _).hom ≫ (n ⊗ₘ l)

section

variable {D A B U V : DG.DGCat} {p : D ⟶ A ⊗ B}
    (l : A ⟶ U) (n : B ⟶ V) {d d' : D.Obj}
    {z : GrassmannHomH D d d'} {x : GrassmannHomH A (pr₁ p d) (pr₁ p d')}
    {y : GrassmannHomH B (pr₂ p d) (pr₂ p d')}

lemma swapThenMap_via (h : via p z = GrassmannH.tensorHom x y) :
    via (swapThenMap p l n) z = GrassmannH.tensorHom (via n y) (via l x) := by
  have b : via (β_ A B).hom (GrassmannH.tensorHom x y) = GrassmannH.tensorHom y x :=
    arrow_braiding x y
  unfold swapThenMap
  rw [via_comp, via_comp, h, b, via_tensorHom]

end

lemma tensorHom_heq {A B : DG.DGCat} {a : A.Obj} {b : B.Obj} {i i' : A.Obj} {j j' : B.Obj}
    (p : i = i') (q : j = j') {x : GrassmannHomH A a i} {x' : GrassmannHomH A a i'}
    {y : GrassmannHomH B b j} {y' : GrassmannHomH B b j'} (h : HEq x x') (k : HEq y y') :
    HEq (GrassmannH.tensorHom x y) (GrassmannH.tensorHom x' y') := by
  subst i j
  rw [eq_of_heq h, eq_of_heq k]

variable {h : PhaseMode} [IntervalOperations] {F : GlobalDiagram h}
  {M : Geometry.Manifold.Collars.OrientedManifold 2} {A B : DG.DGCat} {w : PointedTarget}

abbrev reverseCat (F : GlobalDiagram h) (e : Geometry.Skein.Cylinder.Boundary h M) :=
  (actual F e.rev.signature).toCategory

abbrev edgeCat (F : GlobalDiagram h) (e : Geometry.Skein.Cylinder.Boundary h M) :=
  (actual F e.signature).toCategory

abbrev unitCat (F : GlobalDiagram h) (e : Geometry.Skein.Cylinder.Boundary h M) :=
  (actual F (Boundary.unit e.src).signature).toCategory

open MarkedDG (strict)

structure CupPresentation (s : IsLocal F) (e : Geometry.Skein.Cylinder.Boundary h M)
    (w : PointedTarget)
    (p : w.src ⟶ A ⊗ B) (l : A ⟶ reverseCat F e) (n : B ⟶ edgeCat F e)
    (c : w.tgt ⟶ unitCat F e) : Prop where
  pair_qff : DGCat.QuasiFullyFaithful p
  left_qff : DGCat.QuasiFullyFaithful l
  right_qff : DGCat.QuasiFullyFaithful n
  unit_qff : DGCat.QuasiFullyFaithful c
  cover a b : ∃ d, l.obj (pr₁ p d) = l.obj a ∧ n.obj (pr₂ p d) = n.obj b
  join (x : DecoratedTangle e.signature) (y : DecoratedTangle e.rev.signature) :
    strict (swapThenMap p l n) ≫ s.pair (CupSystem.concatReverse e .half) = strict (w.arrow ≫ c)
  map_basepoint : c.obj w.basepoint = constantDecoration e.src
  map_target d : c.obj (w.arrow.obj d) =
    Geometry.Skein.CylinderReparam.concat (n.obj (pr₂ p d)) (l.obj (pr₁ p d)) rfl .half

namespace CupPresentation

variable {s : IsLocal F} {e : Geometry.Skein.Cylinder.Boundary h M} {p : w.src ⟶ A ⊗ B}
    {l : A ⟶ reverseCat F e} {n : B ⟶ edgeCat F e} {c : w.tgt ⟶ unitCat F e}
    (J : CupPresentation s e w p l n c)

include J

variable {K : TotalKernel} {f : A ⟶ K.base.1} {g : B ⟶ K.base.2} {u : ℤ}
    (i : Ho.of (w.shiftedRepresentable u) ≅ Ho.of (restrictedKernel w K p f g))
    {d d' : w.src.Obj}

def compare (m : K.EnvelopeFiberH (f.obj (pr₁ p d)) (g.obj (pr₂ p d))) :
    (cupActions F e).view (l.obj (pr₁ p d)) (n.obj (pr₂ p d)) :=
  CupDuality.castHom J.map_basepoint (J.map_target d) (via c (toPointedHom i m))

variable (x : GrassmannHomH A (pr₁ p d) (pr₁ p d'))
    (y : GrassmannHomH B (pr₂ p d) (pr₂ p d'))
    (m : K.EnvelopeFiberH (f.obj (pr₁ p d)) (g.obj (pr₂ p d)))

lemma compare_move (z : GrassmannHomH w.src d d') (h : via p z = GrassmannH.tensorHom x y)
    {k} (e₁ : c.obj (w.arrow.obj d') = k)
    (v : GrassmannHomH (unitCat F e)
      (Geometry.Skein.CylinderReparam.concat (n.obj (pr₂ p d)) (l.obj (pr₁ p d)) rfl .half) k)
    (t : HEq (via (w.arrow ≫ c) z) v) :
    HEq (J.compare i (K.actPairH (via f x) (via g y) m)) (v ⋄ₕ J.compare i m) := by
  unfold CupPresentation.compare
  refine (castHom_heq ..).trans ?_
  rw [toPointedHom_action i z x y h, via_mul, ← via_comp]
  exact mul_heq _ _ e₁ t _

lemma compare_left (u : n.obj (pr₂ p d') = n.obj (pr₂ p d))
    (h : HEq (via n y) (ident _ (n.obj (pr₂ p d)))) :
    HEq (J.compare i (K.actPairH (via f x) (via g y) m))
      ((cupActions F e).left (via l x) (J.compare i m)) := by
  obtain ⟨z, k⟩ := ((DGCat.qff_via_iff p).mp J.pair_qff d d').surjective (GrassmannH.tensorHom x y)
  let r := n.obj (pr₂ p d)
  refine J.compare_move i x y m z k
    ((J.map_target d').trans (congrArg (fun q => Geometry.Skein.CylinderReparam.concat q (l.obj (pr₁ p d')) rfl .half) u))
    (via (push F (slotR (CupSystem.concatReverse e .half) r)) (via l x)) ?_
  exact (Transport.right s (CupSystem.concatReverse e .half) (swapThenMap p l n) (w.arrow ≫ c)
    (J.join r (l.obj (pr₁ p d))) z r (via l x)
    rfl (Prod.ext u rfl)
    ((heq_of_eq (swapThenMap_via l n k)).trans (tensorHom_heq u rfl h .rfl)) :)

lemma compare_right (u : l.obj (pr₁ p d') = l.obj (pr₁ p d))
    (h : HEq (via l x) (ident _ (l.obj (pr₁ p d)))) :
    HEq (J.compare i (K.actPairH (via f x) (via g y) m))
      ((cupActions F e).right (via n y) (J.compare i m)) := by
  obtain ⟨z, k⟩ := ((DGCat.qff_via_iff p).mp J.pair_qff d d').surjective (GrassmannH.tensorHom x y)
  let r := l.obj (pr₁ p d)
  refine J.compare_move i x y m z k
    ((J.map_target d').trans (congrArg (fun q => Geometry.Skein.CylinderReparam.concat (n.obj (pr₂ p d')) q rfl .half) u))
    (via (push F (slotL (CupSystem.concatReverse e .half) r)) (via n y)) ?_
  exact (Transport.left s (CupSystem.concatReverse e .half) (swapThenMap p l n) (w.arrow ≫ c)
    (J.join (n.obj (pr₂ p d)) r) z (via n y) r
    rfl (Prod.ext rfl u)
    ((heq_of_eq (swapThenMap_via l n k)).trans (tensorHom_heq rfl u .rfl h)) :)

variable (hf : DGCat.DKEquivalence f) (hg : DGCat.DKEquivalence g)

def fiberComparison : FiberComparison K f g l n (pr₁ p) (pr₂ p) (cupActions F e) where
  left_dk := hf
  right_dk := hg
  left_qff := J.left_qff
  right_qff := J.right_qff
  cover := J.cover
  compare _ := J.compare i
  bij _ := (CupDuality.castHom _ _).bijective.comp
    (((DGCat.qff_via_iff c).mp J.unit_qff _ _).comp (toPointedHom_bij i))
  compare_left x y t h m := J.compare_left i x y m t h
  compare_right x y t h m := J.compare_right i x y m t h

variable {r : Mirror F} (b : CupSystem r)

omit J in
lemma pure_cupActions {a : DecoratedTangle e.rev.signature} {v : DecoratedTangle e.signature}
    {z : (cupActions F e).view a v}
    (h : IsCupClass b z) : IsPure (0, degreeShift e) z := by
  obtain ⟨rfl, t⟩ := h
  rw [eq_of_heq t]
  exact pure_spec (b.gr v .half)

theorem isCupClass_and_biuniversal
    (hu : degreeShift e = -u)
    (z : w.PointedHom d)
    (tie : DecoratedTangle.mirror (n.obj (pr₂ p d)) = l.obj (pr₁ p d))
    (lit : HEq (via c z) (cupClass b (n.obj (pr₂ p d))))
    (sig : mapModuleH i.hom (w.shiftClass u z) = m) :
    IsCupClass b ((J.fiberComparison i hf hg).compare d m) ∧ K.Biuniversal m := by
  have a : IsCupClass b (CupDuality.castHom J.map_basepoint (J.map_target d) (via c z)) :=
    ⟨tie, (castHom_heq ..).trans lit⟩
  have e' : toPointedHom i m = z := (congrArg _ sig.symm).trans (toPointedHom_dot i z)
  have s : IsCupClass b ((J.fiberComparison i hf hg).compare d m) :=
    show IsCupClass b (J.compare i m) by unfold CupPresentation.compare; rw [e']; exact a
  refine ⟨s, (J.fiberComparison i hf hg).biuniversal m ?_ s.left s.right⟩
  subst m
  refine map_shiftClass_pure i z (reflect_pure (Morita.CohomologyMap.ofMap (c.map _ _))
    ((map_bij _).mp ((DGCat.qff_via_iff c).mp J.unit_qff _ _)) _ z ?_)
  rw [← hu]
  exact ((pure_castHom J.map_basepoint (J.map_target d) (via c z) _).mp (pure_cupActions b a) :)

end CupPresentation

end

end OAI.CategoryTheory.DG.CupDuality

namespace OAI.CategoryTheory.DG.CupDuality

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category GrassmannH Function

open OAI.Geometry.Skein.EnhancedSewing OAI.Geometry.Skein.PhasedTangle
  OAI.Geometry.Skein.SpatialAlgebra OAI.Geometry.Skein.Cylinder OAI.Geometry.Skein.CupCap
  OAI.Geometry.Skein.CylinderMovie OAI.Geometry.Skein.CylinderReparam
open OAI.Geometry.Skein.MirrorComparison MonoidalCategory
attribute [local instance] DGCat.relativeDK

variable {I : Type} {h : PhaseMode} {Y : I → Geometry.Manifold.Collars.OrientedManifold 2}

lemma segal {J : Type*} [Category* J] [HasProjections J] {X Y : SplitDiagram J DG.DGCat}
    {f : X ⟶ Y} (w : WeakEq f) : X.Segal ↔ Y.Segal := by
  unfold SplitDiagram.Segal
  refine forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun c => ?_
  rw [← WeakEq.left (WeakEq.tensor (w _) (w _)), ← f.split, WeakEq.right (w _)]

lemma segal_base {W : FramedDiagram h Y} {t : ComparisonSpan W} (r : t.CofibrantPresentation) :
    t.B.Segal :=
  (segal t.forgetMap_we).mpr (r.segal.pull (Geometry.Skein.CupDescent.eraseSpacingS ..))

variable [IntervalOperations] {P : Topology.Prism} (a : Geometry.Skein.MirrorComparison.Color h Y P)
    {F : GlobalDiagram h} {t : ComparisonSpan (framedDiagram Y F)}
    (s : IsLocal F) (ready : t.CofibrantPresentation)

abbrev reverseEdge := (a.x.get P.point).rev

variable (t)

abbrev firstProjection := compareSingleton a t P.point

abbrev secondProjection := compareSingleton (reversedColor a) t P.point

abbrev pointedTarget := (singletonTest a).evalDiagram t.B

abbrev fstObj (d : (pointedTarget a t).src.Obj) := pr₁ (splitDualPair a t.B) d

abbrev sndObj (d : (pointedTarget a t).src.Obj) := pr₂ (splitDualPair a t.B) d

omit [IntervalOperations] in
lemma firstProjection_obj (d : (pointedTarget a t).src.Obj) :
    (CupDuality.firstProjection a t).obj (fstObj a t d) = firstValue a t.main d P.point :=
  plus_singleton ..

omit [IntervalOperations] in
lemma secondProjection_obj (d : (pointedTarget a t).src.Obj) :
    (CupDuality.secondProjection a t).obj (sndObj a t d) = secondValue a t.main d P.point :=
  back_singleton ..

omit [IntervalOperations] in
lemma swapThenMap_eq :
    swapThenMap (splitDualPair a t.B) (CupDuality.firstProjection a t)
      (CupDuality.secondProjection a t) = compareBoth a t P.point := by
  unfold swapThenMap
  rw [dualComparison_splitReverse, compareBoth_splitReverse, assoc,
      SymmetricCategory.symmetry_assoc]

variable {t}
include ready

lemma cupPresentation :
    CupPresentation s (reverseEdge a) (pointedTarget a t)
      (splitDualPair a t.B) (CupDuality.firstProjection a t) (CupDuality.secondProjection a t)
        (evaluatePair a t.main P.point) where
  pair_qff := (segal_base ready (firstProjection_cuts a)).1
  left_qff := ((t.main_we _).comp (evaluateSingleton_we a _ P.point s)).1
  right_qff := ((t.main_we _).comp (evaluateSingleton_we (reversedColor a) _ P.point s)).1
  unit_qff := ((t.main_we _).comp (evaluateSingleton_we (doubledColor a) _ P.point s)).1
  map_basepoint := evaluatePair_source ..
  map_target d := by
    refine (evaluatePair_stack a t.main d P.point).trans ?_
    rw [← firstProjection_obj, ← secondProjection_obj]
  cover i j := by
    obtain ⟨d, h, k⟩ := choose_pair t ready.surj
      ((t.main.app (Geometry.Skein.MirrorComparison.singleton a)).obj i)
      ((t.main.app (Geometry.Skein.MirrorComparison.singleton (reversedColor a))).obj j)
    exact ⟨d, congrArg (evaluateSingleton a F P.point).obj h,
      congrArg (evaluateSingleton (reversedColor a) F P.point).obj k⟩
  join x y := by
    have h : s.pair (CupSystem.concatReverse (reverseEdge a) .half) = composePair a s P.point :=
      (BigradedDG.MarkedRepresentation.via_join s x y).symm
    rw [h, swapThenMap_eq]
    exact compareBoth_composePair ..

variable {A N : UnframedDiagram h Y} {G : KernelDiagram A N}
    {f : t.B ⟶ below.obj A} {g : reversedDiagram t.B ⟶ below.obj N}
    {r : Mirror F} {e : CupSystem r}
    {m : MarkedSection (t.alignedObjects (mirrorIso Y r)) G f g}

include s

theorem exists_fiberComparison (hf : WeakEq f) (hg : WeakEq g)
    (announce : m.CompatibleWithComparison e) :
    ∃ L : FiberComparison (kernelPair G (Geometry.Skein.MirrorComparison.singleton a))
      (f.app (Geometry.Skein.MirrorComparison.singleton a))
      (g.app (Geometry.Skein.MirrorComparison.singleton a))
      (CupDuality.firstProjection a t) (CupDuality.secondProjection a t) (fstObj a t) (sndObj a t)
        (cupActions F (reverseEdge a)),
      ∀ d l,
        IsCupClass e (L.compare d (m.get (x := Geometry.Skein.MirrorComparison.singleton a) d l)) ∧
        (kernelPair G (Geometry.Skein.MirrorComparison.singleton a)).Biuniversal
          (m.get (x := Geometry.Skein.MirrorComparison.singleton a) d l) := by
  obtain ⟨w, _, k⟩ := announce a
  let i : Ho.of ((pointedTarget a t).shiftedRepresentable (weight a)) ≅
      Ho.of (restrictedKernel (pointedTarget a t) (kernelPair G (Geometry.Skein.MirrorComparison.singleton a)) (splitDualPair a t.B)
        (f.app (Geometry.Skein.MirrorComparison.singleton a)) (g.app (Geometry.Skein.MirrorComparison.singleton a))) := (asIso w :)
  refine ⟨(cupPresentation a s ready).fiberComparison i (hf _) (hg _), fun d l => ?_⟩
  have kind := (alignedObjects_singleton_iff r t a d).mp l
  obtain ⟨z, h⟩ := (unique_representsCup a t.main d e s t.main_we kind).exists
  exact (cupPresentation a s ready).isCupClass_and_biuniversal (d := d) i
    (m.get (x := Geometry.Skein.MirrorComparison.singleton a) d l)
    (hf _) (hg _) e (degreeShift_rev _) z
    (((congrArg DecoratedTangle.mirror (secondProjection_obj a t d)).trans (kind _)).trans (firstProjection_obj a t d).symm)

    (by change HEq _ (cupClass e ((CupDuality.secondProjection a t).obj (sndObj a t d)))
        rewrite [secondProjection_obj]
        exact h)
    (k d l z h)

end

end OAI.CategoryTheory.DG.CupDuality

namespace OAI.CategoryTheory.DG.CupDuality

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category GrassmannH Function

open MonoidalCategory
open OAI.Geometry.Skein.MirrorComparison RepLift RoofComparison
open MarkedDG (strict)

/-! A family of invertible `GrassmannH` classes connecting two legs, indexed by labels paired
via a common source, generates a matching. If they respect active and splits so does the
matching. Here we allow the common source to be restricted by a `Marking`. -/

section
variable {A B : DG.DGCat} {a a' : A.Obj} {b b' : B.Obj}

lemma iso_map (f : A ⟶ B) (x : HomologyIso A a a') (y : HomologyIso B b b')
    (e : f.obj a = b) (e' : f.obj a' = b')
    (h : HEq (via f (pure x.val)) (pure y.val)) :
    (strict f).arrowUnit (ArrowUnit.ofIso x) = ArrowUnit.ofIso y := by
  subst b b'
  apply Units.ext
  rw [MarkedDG.Hom.val_arrowUnit, ArrowUnit.val_ofIso, ArrowUnit.val_ofIso]
  change mapHomTag f (homTag A x.val) = homTag B y.val
  rw [mapHomTag_apply]
  congr 1
  have k := congrArg (Grassmann.coeff ∅) (eq_of_heq h)
  rw [coeff_pure_zero y.degree] at k
  exact (congrArg (CupDuality.send f) (coeff_pure_zero x.degree).symm).trans k

lemma iso_pair (x : HomologyIso A a a') (y : HomologyIso B b b') :
    GrassmannH.tensorHom (pure x.val) (pure y.val) = pure (x.tensor y).val := by
  rw [GrassmannH.tensorHom, ← post_product]
  erw [post_monomial_empty _ (Grassmann.paritySign_invariant x.degree)
      (Grassmann.paritySign_invariant y.degree)]
  rfl

end

variable {J : Type} [SmallCategory J] [HasProjections J] {A B C T N : SplitDiagram J DG.DGCat}

structure IsoFamily (s : Marking A) (a : ObjectMap A B) (b : ObjectMap A C)
    (g : B ⟶ T) (f : C ⟶ T) where
  component {x} (d : (A.obj x).Obj) (l : s.accepts d) :
    GrassmannHomH (T.obj x) ((g.app x).obj (a.obj d)) ((f.app x).obj (b.obj d))
  invertible {x} (d : (A.obj x).Obj) l : IsInvertibleClass (component d l)
  natural {x y} {i : x ⟶ y} (u : Active i) d l :
    HEq (via (T.map u) (component d l)) (component _ (s.map u l))
  cut {x y z} {p : x ⟶ y} {q : x ⟶ z} (c : Cuts p q) d l :
    HEq (via (T.split c) (component d l)) (GrassmannH.tensorHom (component _ (s.fst c l)) (component _ (s.snd c l)))

namespace IsoFamily

variable {s : Marking A} {a : ObjectMap A B} {b : ObjectMap A C} {g : B ⟶ T} {f : C ⟶ T}
    (S : IsoFamily s a b g f) {x y z : J}

def iso (d : (A.obj x).Obj) (l : s.accepts d) :
    HomologyIso (T.obj x) ((g.app x).obj (a.obj d)) ((f.app x).obj (b.obj d)) :=
  (S.invertible d l).toHIso.choose

lemma iso_val (d : (A.obj x).Obj) (l : s.accepts d) :
    pure (S.iso d l).val = S.component d l :=
  (congrArg pure (S.invertible d l).toHIso.choose_spec).trans (S.invertible d l).pure.rest

abbrev isoTag (d : (A.obj x).Obj) (l : s.accepts d) :=
  ArrowUnit.ofIso (S.iso d l)

def R (x : J) : ComponentRelation (B.obj x) (C.obj x) (T.obj x) :=
  fun i j p => ∃ d l, a.obj d = i ∧ b.obj d = j ∧ S.isoTag d l = p

lemma holds (d : (A.obj x).Obj) (l : s.accepts d) :
    S.R x (a.obj d) (b.obj d) (S.isoTag d l) := ⟨d, l, rfl, rfl, rfl⟩

lemma map {i : x ⟶ y} (u : Active i) :
    ComponentRelation.Map (S.R x) (S.R y) (B.map u) (C.map u) (T.map u) := by
  rintro _ _ _ ⟨d, l, rfl, rfl, rfl⟩
  refine ⟨_, s.map u l, a.map u d, b.map u d, (iso_map _ _ _
    (((a.comp (.hom g)).map u d).symm)
    (((b.comp (.hom f)).map u d).symm) ?_).symm⟩
  rw [iso_val, iso_val]
  exact S.natural ..

lemma split {p : x ⟶ y} {q : x ⟶ z} (c : Cuts p q) :
    ComponentRelation.Cut (S.R x) (S.R y) (S.R z)
      (B.split c) (C.split c) (T.split c) (g.app y) (g.app z) := by
  rintro _ _ _ ⟨d, l, rfl, rfl, rfl⟩
  rw [a.split, b.split]
  refine ⟨_, _, S.holds _ (s.fst c l), S.holds _ (s.snd c l), ?_⟩
  unfold isoTag
  rw [ArrowUnit.tensorCode_ofIso]
  apply iso_map _ _ _ ((a.comp (.hom g)).split c d) ((b.comp (.hom f)).split c d)
  rw [← iso_pair, iso_val, iso_val, iso_val]
  exact S.cut ..

structure Agrees (s : Marking A) (a : ObjectMap A B) (b : ObjectMap A C)
    (i : B ⟶ N) (j : C ⟶ N) : Prop where
  aligns {x : J} (d : (A.obj x).Obj) : s.accepts d →
    (i.app x).obj (a.obj d) = (j.app x).obj (b.obj d)
  covers {x : J} (k : (N.obj x).Obj) :
    ∃ d, (j.app x).obj (b.obj d) = k ∧ s.accepts d

variable {i : B ⟶ N} {j : C ⟶ N} (h : Agrees s a b i j)

def link (h : Agrees s a b i j) : ComparisonRelation i j g f where
  relation := S.R _
  match_up := by rintro _ _ _ _ ⟨d,l,rfl,rfl,_⟩; exact h.aligns d l
  representsIso := by rintro _ _ _ _ ⟨d,l,rfl,rfl,rfl⟩; exact ArrowUnit.representsIso_ofIso _
  cover k := by
    obtain ⟨d, rfl, l⟩ := h.covers k
    exact ⟨_, _, _, h.aligns d l, S.holds d l⟩
  active := S.map
  split := S.split

def Compatible (i : B ⟶ N) (j : C ⟶ N) (x : J) (P : Prop) :=
  ∀ (d d' : (A.obj x).Obj) l l' k t, ArrowMonoid.Represents (a.obj d) (a.obj d') k →
    ArrowMonoid.Represents (b.obj d) (b.obj d') t →
    mapHomTag (i.app x) k = mapHomTag (j.app x) t →
    P ∨ mapHomTag (j.app x) t = 1 →
    mapHomTag (g.app x) k * (S.isoTag d' l').val = (S.isoTag d l).val * mapHomTag (f.app x) t

attribute [local instance] DGCat.relativeDK

variable {wi : WeakEq i} {wj : WeakEq j} {wg : WeakEq g} {wf : WeakEq f} {P : Prop}

lemma compatible_id (L : S.Compatible i j x P) :
    ((S.link h).envelopingDiagram wi wj wg wf).VerticalCompatible x := by
  rintro _ _ _ _ _ _ ⟨d, l, rfl, rfl, rfl⟩ ⟨d', l', rfl, rfl, rfl⟩ k t rk rt m n
  exact L d d' l l' k t rk rt (m.trans n.symm) (.inr n)

lemma compatible_all (L : S.Compatible i j x P) (p : P) :
    ((S.link h).envelopingDiagram wi wj wg wf).HomCompatible x := by
  rintro _ _ _ _ _ _ ⟨d, l, rfl, rfl, rfl⟩ ⟨d', l', rfl, rfl, rfl⟩ k t rk rt eqn
  exact L d d' l l' k t rk rt eqn (.inl p)

end IsoFamily

end

end OAI.CategoryTheory.DG.CupDuality
