import OAI.CategoryTheory.BigradedDG.Morita.Birepresentability
import OAI.CategoryTheory.BigradedDG.Morita.KernelExtension
import OAI.Geometry.ExoticSphere.Annulus.BandDuality
import OAI.Geometry.ExoticSphere.Excision.StackingIntervals
import OAI.Geometry.ExoticSphere.PageEstimates.ChamberCompression
import OAI.Geometry.Skein.OrientedPages

/-!
Duality for the stacking operation gives the chamber pairing and its comparison at the vacuum.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Excision.ChamberOverlap
open Skein.EnhancedSewing Skein.VacuumPlacement OAI.CategoryTheory.BigradedDG.Morita.Pointed

variable {R : PhasedCategories}

section Duality

abbrev stackPairing (R : PhasedCategories) (h : PhaseMode)
    (P : Manifold.Collars.OrientedManifold 2) :=
  (stack R h P).kernel ≫ᶜ (slabCategory R h P).basepointEvaluation

variable {b : CylinderOps} {h : PhaseMode} (D : CategoryAction R h)
    (j : Annulus.BandDuality.DualityLaws R b) {P : Manifold.Collars.OrientedManifold 2}

include j in
lemma latch_dual (x y : slabCategory R h P)
    (e : (slabCategory R h P).category.Isomorphic (Annulus.BandDuality.dualLabel b x) y) :
    (stackPairing R h P).split.BirepresentableAt x y := by
  obtain ⟨u, w⟩ := j.invertibleClass x y e
  unfold stackPairing
  rw [stack_pair _ b]
  exact KernelClass.birepresentableAt_of_bijective _ _ _ _ u w.gr w.left w.right

def stackDuality (D : CategoryAction R h) (j : Annulus.BandDuality.DualityLaws R b)
    (P : Manifold.Collars.OrientedManifold 2) :
    PointedFunctor (slabCategory R h P) (slabCategory R h P).op where
  kernel := (stackPairing R h P).split
  representsBasepoint := KernelClass.split_representsBasepoint (by
    rw [stackPairing, ← KernelClass.assoc, ← PointedFunctor.kernel_compose, stack_snd D, PointedFunctor.kernel_unit, KernelClass.unit_compose])
  representable x := ⟨_, (latch_dual j x _ (.refl ..)).represents⟩

lemma ff_stackDuality : (stackDuality D j P).FullyFaithful :=
  KernelClass.contains_of_birepresentableAt (fun x => ⟨_, latch_dual j x _ (.refl ..)⟩)

lemma stackDuality_sends (x y : slabCategory R h P)
    (e : (slabCategory R h P).category.Isomorphic (Annulus.BandDuality.dualLabel b x) y) :
    (stackDuality D j P).Represents x y :=
  (latch_dual j x y e).represents

lemma stackDuality_run : (stackDuality D j P).kernel = (stackPairing R h P).split := rfl

end Duality

open Pages PageEstimates

variable {H : CategoryTheory.BigradedDG.Morita.PerfectHulls}

abbrev pageStackPairing (a : Page H R) :
    KernelClass ((ambientCategory a).tensor (ambientCategory a)) atObjectUnit :=
  stackPairing R .lifted a.surface

structure DualityComparison (a : Page H R) where
  duality : PointedFunctor (sourceCategory a).op (ambientCategory a)
  sends (i) : duality.Represents i (a.tangle i)
  morita : duality.IsMoritaEquivalence
  test :
    (((duality.tensor (toAmbient a)).kernel ≫ᶜ pageStackPairing a).split) = KernelClass.unit (sourceCategory a).op

variable (a : Page H R)

private lemma split_leaf {X Y : PointedCategory} (e : PointedFunctor X Y)
    (m : e.IsMoritaEquivalence)
    (r : KernelClass (Y.tensor Y) atObjectUnit)
    (v : PointedFunctor Y Y.op) (hr : v.kernel = r.split)
    (b : PointedFunctor X.op Y) (l : b ≫ᵥ v = e.op) :
    ((b.tensor e).kernel ≫ᶜ r).split = KernelClass.unit X.op := by
  rw [PointedFunctor.kernel_tensor, KernelClass.split_mix, ← hr, ← KernelClass.assoc,
      ← PointedFunctor.kernel_compose, l,
      ← PointedFunctor.rightAdjoint_op]
  exact m.opp.kernel_rightAdjoint

private lemma section_aux {X Y Z : PointedCategory} (e : PointedFunctor X Z)
    (m : e.IsMoritaEquivalence)
    (g : X → Y)
    (v : PointedFunctor Y Z) (hv : v.FullyFaithful) (t : ∀ i, ∃ z, v.Represents (g i) z ∧
        e.Represents i z) :
    ∃ b : PointedFunctor X Y, (∀ i, b.Represents i (g i)) ∧ b.IsMoritaEquivalence ∧ b ≫ᵥ v = e := by
  obtain ⟨b, l⟩ : ∃ b : PointedFunctor X Y, b ≫ᵥ v = e :=
    ⟨_, hv.lift_compose _ (fun i => ⟨_, t i⟩)⟩
  have p : (b ≫ᵥ v).IsMoritaEquivalence := l.symm ▸ m
  refine ⟨b, ?_, ⟨hv.compose_iff.mp p.fullyFaithful, hv.generates_of_compose p.generates⟩, l⟩
  intro i
  obtain ⟨z, n, h⟩ := t i
  rw [← hv.represents_compose_iff n, l]
  exact h

private lemma lift_aux {X Y : PointedCategory} (e : PointedFunctor X Y) (g : X → Y)
    (m : e.IsMoritaEquivalence) (t : ∀ i, e.Represents i (g i))
    (r : KernelClass (Y.tensor Y) atObjectUnit)
    (v : PointedFunctor Y Y.op) (hv : v.FullyFaithful)
    (hs : ∀ i, v.Represents (g i) (g i)) (hr : v.kernel = r.split) :
    ∃ b : PointedFunctor X.op Y, (∀ i, b.Represents i (g i)) ∧ b.IsMoritaEquivalence ∧
      ((b.tensor e).kernel ≫ᶜ r).split = KernelClass.unit X.op := by
  obtain ⟨b, t, p, l⟩ := section_aux e.op m.opp g v hv (fun i =>
    ⟨_, hs i, (e.represents_op _ _).mpr (t i)⟩)
  exact ⟨b, t, p, split_leaf e m r v hr b l⟩

def dualityComparison {b : CylinderOps} (s : a.GeneratorLaws) (D : CategoryAction R .lifted)
    (j : Annulus.BandDuality.DualityLaws R b)
    (even : ∀ i, (ambientCategory a).category.Isomorphic (Annulus.BandDuality.dualLabel b
          (a.tangle i)) (a.tangle i)) :
    DualityComparison a := Classical.choice (by
  obtain ⟨w, h, m, t⟩ :=
    lift_aux (toAmbient a) a.tangle (toAmbient_morita a s) (toAmbient_sends a)
      (pageStackPairing a)
      (stackDuality D j a.surface) (ff_stackDuality D j) (fun i => stackDuality_sends D j _ _ (even i))
      (stackDuality_run D j)
  exact ⟨⟨w, h, m, t⟩⟩)

end Excision.ChamberOverlap

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Excision.ChamberOverlap
open Skein.EnhancedSewing Skein.VacuumPlacement OAI.CategoryTheory.BigradedDG.Morita.Pointed
  PageEstimates Pages

private lemma image {X Z : PointedCategory} (v : PointedFunctor X Z) :
    ∃ (B : CategoryTheory.BigradedDG.Morita.IndexedCategory X) (b : PointedFunctor
        (atObject B X.basepoint) Z) (p : CategoryTheory.BigradedDG.Morita.QuasiFunctor X.A B id),
      b.FullyFaithful ∧ p.pointed X.basepoint ≫ᵥ b = v := by
  obtain ⟨g, e, s⟩ : ∃ g : X → Z, g X.basepoint = Z.basepoint ∧ ∀ i, v.Represents i (g i) := by
    obtain ⟨_, _, e, rfl⟩ := v.exists_present
    exact ⟨_, e, PointedFunctor.represents_of _ _⟩
  obtain ⟨p, h⟩ := (Z.fullyFaithful_fullInclusion g _ e).arrowLift v (f := id) rfl
    (fun i => ⟨_, Z.represents_fullInclusion g _ e i, s i⟩)
  exact ⟨_, _, p, Z.fullyFaithful_fullInclusion .., h⟩

variable {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {R : PhasedCategories} {a : Page H R}

variable {Z : PointedCategory}

private lemma rear_exists (v : PointedFunctor ((sourceOpp a).tensor (sourceCategory a)) Z)
    (d : KernelClass Z atObjectUnit)
    (s : (v.kernel ≫ᶜ d).split = KernelClass.unit (sourceOpp a)) :
    ∃ (b : DiagonalSplitting a) (base : PointedFunctor (pairedCategory b) Z),
      base.FullyFaithful ∧ pairing b ≫ᵥ base = v ∧ b.diag.kernelClass = base.kernel ≫ᶜ d := by
  obtain ⟨B, f, p, h, e⟩ := image v
  let D : CategoryTheory.BigradedDG.Morita.PointedLeftModule B a.vacuumPair := (f.kernel ≫ᶜ d).rep
  have eq : D.kernelClass = f.kernel ≫ᶜ d := KernelClass.rep_eq _
  refine ⟨⟨B, p, D, ?_⟩, f, h, e, eq⟩
  apply KernelClass.eq_iff.mp
  change ((p.pointedAt a.vacuumPair).comp D).split.kernelClass = KernelClass.unit (sourceOpp a)
  rw [KernelClass.split_eq, KernelClass.comp_eq, eq, ← KernelClass.assoc]
  erw [← PointedFunctor.kernel_pointedFunctor, ← PointedFunctor.kernel_compose, e]
  exact s

abbrev pageStack (a : Page H R) :
    PointedFunctor ((ambientCategory a).tensor (ambientCategory a)) (ambientCategory a) :=
  stack R .lifted a.surface

abbrev DualityComparison.double (w : DualityComparison a) :
    PointedFunctor ((sourceOpp a).tensor (sourceCategory a)) ((ambientCategory a).tensor
        (ambientCategory a)) :=
  w.duality.tensor (toAmbient a)

lemma DualityComparison.double_morita (w : DualityComparison a) (s : a.GeneratorLaws) :
    w.double.IsMoritaEquivalence :=
  w.morita.tensor (toAmbient_morita a s)

structure RealizesDiagonal (w : DualityComparison a)
    (k : PointedFunctor ((ambientCategory a).tensor (ambientCategory a)) Z)
    (r : PointedFunctor Z (ambientCategory a)) (b : DiagonalSplitting a) where
  base : PointedFunctor (pairedCategory b) Z
  ff : base.FullyFaithful
  pair : pairing b ≫ᵥ base = w.double ≫ᵥ k
  diag : b.diag.kernelClass = base.kernel ≫ᶜ r.kernel ≫ᶜ (ambientCategory a).basepointEvaluation

lemma comparison_exists (w : DualityComparison a)
    (k : PointedFunctor ((ambientCategory a).tensor (ambientCategory a)) Z)
    (r : PointedFunctor Z (ambientCategory a))
    (eq : k ≫ᵥ r = pageStack a) :
    ∃ b : DiagonalSplitting a, Nonempty (RealizesDiagonal w k r b) := by
  obtain ⟨b, f, h, t, d⟩ :=
    rear_exists (w.double ≫ᵥ k) (r.kernel ≫ᶜ (ambientCategory a).basepointEvaluation) (by
    rw [PointedFunctor.kernel_compose, KernelClass.assoc, ← KernelClass.assoc k.kernel,
        ← PointedFunctor.kernel_compose, eq]
    exact w.test)
  exact ⟨b, ⟨⟨f, h, t, d⟩⟩⟩

open Manifold.Collars.InteriorCuts Skein.TangleCategory Function Set

variable {Y : Manifold.Collars.OrientedManifold 2} {c : OpenCollar Y.toOpenManifold
    (slab a.surface)}

def tubes {P : Manifold.Collars.OrientedManifold 2} {m : OpenCollar Y.toOpenManifold (slab P)}
    (g : SplitCylinder P Y m) :
    SplitPlace (slab P) (slab P) g.R :=
  ⟨g.a, g.b, disjoint_left.mpr (by
    rintro _ ⟨x, rfl⟩ ⟨y, e⟩
    have k : (y.2.val + 2)/3 = (x.2.val - 2)/3 := by
      rw [← (g.thirds.right y).2, ← (g.thirds.left x).2]
      exact congrArg (fun z => (g.into.f z).2.val) e
    linarith [x.2.prop.right, y.2.prop.left])⟩

abbrev bridgeCategory (R : PhasedCategories) {P : Manifold.Collars.OrientedManifold 2}
    {m : OpenCollar Y.toOpenManifold (slab P)}
    (g : SplitCylinder P Y m) : PointedCategory :=
  pointedCategory R .lifted g.R.withoutBoundary

def bridgePair (a : Page H R) {c : OpenCollar Y.toOpenManifold (slab a.surface)}
    (g : SplitCylinder a.surface Y c) :
    PointedFunctor ((ambientCategory a).tensor (ambientCategory a)) (bridgeCategory R g) :=
  binaryPushforward R .lifted a.surface.cylinder a.surface.cylinder g.R.withoutBoundary (tubes g)

def bridgeInclusion (a : Page H R) {c : OpenCollar Y.toOpenManifold (slab a.surface)}
    (g : SplitCylinder a.surface Y c) :
    PointedFunctor (bridgeCategory R g) (ambientCategory a) :=
  pushforward R .lifted g.R.withoutBoundary a.surface.cylinder g.into

lemma bridgePair_bridgeInclusion (D : CategoryAction R .lifted)
    (g : SplitCylinder a.surface Y c) :
    bridgePair a g ≫ᵥ bridgeInclusion a g = pageStack a := by
  rw [bridgePair, bridgeInclusion]
  erw [← binaryPushforward_post D]
  exact thirds_straight D _ g.thirds

structure RearComparison (g : SplitCylinder a.surface Y c) (b : DiagonalSplitting a) where
  w : DualityComparison a
  comparison : RealizesDiagonal w (bridgePair a g) (bridgeInclusion a g) b

lemma rearComparison_exists (D : CategoryAction R .lifted)
    (g : SplitCylinder a.surface Y c) (w : DualityComparison a) :
    ∃ b : DiagonalSplitting a, Nonempty (RearComparison g b) :=
  let ⟨b, ⟨d⟩⟩ := comparison_exists w _ _ (bridgePair_bridgeInclusion D g)
  ⟨b, ⟨⟨w, d⟩⟩⟩

section Join
variable {U A B : Manifold.Collars.OrientedManifold 3} (R : PhasedCategories)
  (s : SeparatingCut Y U A B)

def joinedSides : SplitPlace A B U := ⟨s.west, s.east, s.disj⟩

lemma joint_sides (C : Gluing) :
    pairingFunctor R C s.span =
      binaryPushforward R .lifted s.head.negChamber s.tail.chamber U.withoutBoundary
        (joinedSides s) := by
  obtain ⟨l, r, _⟩ :=
    R.emptyBoundaryOps.binary_supported .lifted s.head.negChamber s.tail.chamber U.withoutBoundary
      (joinedSides s)
  let f :
      BinaryOp (nil .lifted s.head.negChamber) (nil .lifted s.tail.chamber)
        (nil .lifted U.withoutBoundary) :=
    C.pair s.span.split (h := .lifted) 0
  have eq : f = R.emptyBoundaryOps.binaryOp .lifted _ _ _ (joinedSides s) := by
    refine Skein.PhasedTangle.two_span ?_ ?_ Skein.EnhancedSewing.emptyTangle
      Skein.EnhancedSewing.emptyTangle ?_
    · rw [l]; exact (C.embeddings_eq ..).1
    · rw [r]; exact (C.embeddings_eq ..).2
    · rw [R.emptyBoundaryOps.binary_empty]; exact C.glue_empty ..
  have same (x) (k : x = R.emptyBoundaryOps.binaryOp .lifted s.head.negChamber s.tail.chamber
        U.withoutBoundary (joinedSides s))
      (e : x.obj Skein.EnhancedSewing.emptyTangle Skein.EnhancedSewing.emptyTangle = Skein.EnhancedSewing.emptyTangle) :
      PointedFunctor.of _ _ (R.binaryOp x) e =
        binaryPushforward R .lifted s.head.negChamber s.tail.chamber U.withoutBoundary (joinedSides s) := by
    subst x; rfl
  exact same f eq _

end Join

variable (a : Page H R) {m : OpenCollar Y.toOpenManifold (slab a.surface)}
  (g : SplitCylinder a.surface Y m)

abbrev westInclusion : PointedFunctor (ambientCategory a) (westBoundary R g.separatingCut.head) :=
  pushforward R .lifted _ _ g.aLeft

abbrev eastInclusion : PointedFunctor (ambientCategory a) (eastBoundary R g.separatingCut.tail) :=
  pushforward R .lifted _ _ (.refl _)

abbrev eastImage (i : a.Label) : eastBoundary R g.separatingCut.tail :=
  chamberInclusion R (M := a.surface.cylinder) (.refl _) (a.tangle i)

lemma frames (D : CategoryAction R .lifted) (C : Gluing) :
    (westInclusion a g).tensor (eastInclusion a g) ≫ᵥ pairingFunctor R C g.separatingCut.span =
      bridgePair a g := by
  have l :=
    binaryPushforward_pre D a.surface.cylinder a.surface.cylinder g.R.withoutBoundary g.separatingCut.head.negChamber g.separatingCut.tail.chamber
      g.aLeft (.refl _) (joinedSides g.separatingCut)
  have r :=
    binaryPushforward_pre D a.surface.cylinder a.surface.cylinder g.R.withoutBoundary a.surface.cylinder a.surface.cylinder
      (.refl _) g.inset (tubes g)
  have id' :
      pushforward R .lifted a.surface.cylinder a.surface.cylinder g.inset = PointedFunctor.unit _ :=
    (pushforward_isotopic D _ _ g.isotopic).symm.trans (pushforward_id D _)
  rw [id', pushforward_id D, ← PointedFunctor.unit_tensor,
      PointedFunctor.unit_compose] at r
  unfold westInclusion eastInclusion bridgePair
  erw [joint_sides, ← l, ← r]
  exact congrArg _ (pair_eq g.west g.east.symm)

variable {a g}

lemma RearComparison.begins {b : DiagonalSplitting a} (s : RearComparison g b)
    (D : CategoryAction R .lifted)
    (C : Gluing) (h : a.GeneratorLaws) :
    RealizesPairing b (pairingFunctor R C g.separatingCut.span) (eastImage a g) := by
  have w : (westInclusion a g).IsEquivalence := pushforward_iso_of_compresses D _ _ _ g.compresses
  have e : (eastInclusion a g).IsEquivalence := pushforward_onto D _ _ surjective_id
  refine ⟨_, _, s.comparison.base,
    s.w.morita.compose w.morita, (toAmbient_morita a h).compose e.morita,
    fun i => PointedFunctor.represents_compose (toAmbient_sends a i)
      (pushforward_sends _ _ _ _ _ _), s.comparison.ff, ?_⟩
  erw [s.comparison.pair, ← PointedFunctor.compose_tensor, PointedFunctor.assoc, frames a g D C]

end Excision.ChamberOverlap

end

end OAI.Geometry.ExoticSphere
