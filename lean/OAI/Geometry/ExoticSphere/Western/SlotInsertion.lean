import OAI.CategoryTheory.BigradedDG.BarLocalization
import OAI.CategoryTheory.BigradedDG.ReflectedSupport
import OAI.Geometry.ExoticSphere.Western.BalancedCap

/-!
Successive insertions in a torus collar change the phase while preserving the restricted test module
up to equivalence.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Western.SlotInsertion
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open OAI.CategoryTheory.BigradedDG.ReflectedSupport

open Decomposition Skein.EnhancedSewing AnnularWords Incidence Sweep Charge.Collar _root_.OAI.Geometry.ExoticSphere.Western.Cap
variable {r : HeightSplitting} {p : SeamDecomposition r} {o : WestComplement p}
variable {M : Models} {R : PhasedCategories} {h : Morita.PerfectHulls}
variable {rail : CylinderOps} {pin : Morita.DegreeZeroClass (vacuumEnd M R) ()}
variable {F : CollarData h rail pin p} {w : Slot → TorusCollar M r.positiveBoundary}

variable (d : Morita.RightAdjoints) (N : OmissionDiagram F o w)

attribute [local irreducible] Morita.Bimodule.comp Morita.QuasiFunctor.mapCohomology
  Morita.QuasiFunctor.compose

variable (L : BoundedTest N)

open Decomposition
variable {a : WestPages o}

def reflectPlacement {M N : Manifold.Collars.CollaredPiece 2}
    (e : Manifold.Collars.OrientedEmbedding M.inside N.neg.inside) :
    Manifold.Collars.OrientedEmbedding M.neg.inside N.inside where
  f := e.f
  inj := e.inj
  preservesOrientation := Manifold.Orientation.PreservesOrientation.negL (v := N.inside.orientation) e.preservesOrientation

abbrev markedSite (M : Manifold.Collars.CollaredPiece 2) := nil .lifted M

section
variable {X Y Z : Manifold.Collars.CollaredPiece 2}

abbrev forgetReflection (w : markedSite X.neg) : markedSite X :=
  PhasedTangle.unminus (s := markedSite X) w

abbrev markedObject (t : (markedSite X.neg).site.obj) : (markedSite X).site.obj :=
  ⟨t.w, t.neat, t.collar, t.relCompact⟩

def reflectInputs (u : BinaryOp (markedSite X) (markedSite Y) (markedSite Z.neg)) :
    BinaryOp (markedSite X.neg) (markedSite Y.neg) (markedSite Z) where
  underlying := {
    l := reflectPlacement u.underlying.l
    r := reflectPlacement u.underlying.r
    disjointRanges := u.underlying.disjointRanges
    obj := fun x y => markedObject (u.underlying.obj (markedObject x) (markedObject y))
    innerL := fun _ _ => u.underlying.innerL ..
    innerR := fun _ _ => u.underlying.innerR ..
    outside := fun _ _ _ _ => u.underlying.outside ..
  }
  phaseData x y :=
    let c := u.phaseData (forgetReflection x) (forgetReflection y)
    ⟨c.phase, c.compatiblePhase, c.collar, c.compactSupport⟩
  overL x y := u.overL (forgetReflection x) (forgetReflection y)
  overR x y := u.overR (forgetReflection x) (forgetReflection y)
  out x y p q := u.out (forgetReflection x) (forgetReflection y) (forgetReflection p) (forgetReflection q)

end

variable (e : DisjointArms a)

def pairedInsertion (R : PhasedCategories) :=
  R.emptyBoundaryOps.binaryOp .lifted (orientedPagePiece a .B) (orientedPagePiece a .C) o.interior.withoutBoundary.neg
    ⟨a.leftToWest, a.rightToWest, e⟩

def reflectedInsertion (R : PhasedCategories) :=
  reflectInputs (pairedInsertion e R)

abbrev reflection (R : PhasedCategories) (s : Side) := R.rev (markedSite (orientedPagePiece a s))

def reflectedAction (R : PhasedCategories) := R.binaryOp (reflectedInsertion e R)

def testPairing :=
  reflectedSupport (WritheCorrection.perfectHull h R (orientedPagePiece a .B))
    (WritheCorrection.perfectHull h R (orientedPagePiece a .C))
    (reflection R .B) (reflection R .C) (reflectedAction e R) (RestrictedTestModule d N L)
      (R.revFF _) (R.revFF _)

lemma testPairing_support (x y) :
    (testPairing d N L e).support (obj h R x) (obj h R y) =
      degreeSupport d N L (disjointPair R e x y) :=
  (testPairing d N L e).evaluates x y

end Western.SlotInsertion

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Western.SlotInsertion
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open OAI.CategoryTheory.BigradedDG.ReflectedSupport

open Decomposition Skein.EnhancedSewing AnnularWords Incidence Sweep Charge.Collar _root_.OAI.Geometry.ExoticSphere.Western.Cap
variable {r : HeightSplitting} {p : SeamDecomposition r} {o : WestComplement p}
variable {M : Models} {R : PhasedCategories} {h : Morita.PerfectHulls}
variable {rail : CylinderOps} {pin : Morita.DegreeZeroClass (vacuumEnd M R) ()}
variable {F : CollarData h rail pin p} {w : Slot → TorusCollar M r.positiveBoundary}

variable (d : Morita.RightAdjoints) (N : OmissionDiagram F o w)

attribute [local irreducible] Morita.Bimodule.comp Morita.QuasiFunctor.mapCohomology
  Morita.QuasiFunctor.compose

variable (L : BoundedTest N)

open MvPolynomial

abbrev slotOperator (s : Slot) : (OffsetCategory R o).cohomHom emptyTangle emptyTangle :=
  (N.omitted.rawEvaluation (X s)).val

lemma variable_mem_denominators (s : Slot) : X s ∈ denominators includedSeams := by
  have h : ∀ s : Slot, lo s ≠ 3 := by decide
  apply Submonoid.subset_closure
  refine Set.mem_iUnion₂.mpr ⟨lo s, h s, X (low s).2, ?_, ?_⟩
  · unfold seamDenominators Morita.NonvanishingPolynomials
    rw [Set.mem_ofPred, rename_X]
    exact X_ne_zero _
  · exact rename_X ..

lemma bijective_on_test {x} (v : (OffsetCategory R o).cohomHom x x) (g : Morita.Homogeneous 0 v)
    (s : Slot)
    (near : (OffsetCategory R o).LocallyNilpotentCommutator v (slotOperator N s)) :
    RightBijective (RestrictedTestModule d N L) v := by
  apply run_comp (h.hull _) L.rightModule (restrictedExtension d N).bimodule () v g
  rintro ⟨⟩
  have loc := N.omitted.full.endMap_isLocalization (emptyThinWire R rail N.restrictedSlots)
  exact bijective_action (Morita.pointedEndInclusion (OffsetCategory R o) emptyTangle).bimodule loc
    (moduleLocalization.bimoduleFractions loc)
    (d.chooseAdjoint N.omitted.localization) v () (fun _ => N.omitted.rawEvaluation (X s))
    ⟨_, variable_mem_denominators s, rfl⟩ near

end Western.SlotInsertion

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

namespace Western.SlotInsertion
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open OAI.CategoryTheory.BigradedDG.ReflectedSupport

open Decomposition Skein.EnhancedSewing AnnularWords Incidence Sweep Charge.Collar _root_.OAI.Geometry.ExoticSphere.Western.Cap
variable {r : HeightSplitting} {p : SeamDecomposition r} {o : WestComplement p}
variable {M : Models} {R : PhasedCategories} {h : Morita.PerfectHulls}
variable {rail : CylinderOps} {pin : Morita.DegreeZeroClass (vacuumEnd M R) ()}
variable {F : CollarData h rail pin p} {w : Slot → TorusCollar M r.positiveBoundary}

variable (d : Morita.RightAdjoints) (N : OmissionDiagram F o w)

attribute [local irreducible] Morita.Bimodule.comp Morita.QuasiFunctor.mapCohomology
  Morita.QuasiFunctor.compose

variable (L : BoundedTest N)

variable {a : WestPages o} (e : DisjointArms a)

abbrev EndPredicate (R : PhasedCategories) (s : PhasedSite .lifted) :=
  ∀ x, (R.C s).cohomHom x x → Prop

variable {s : PhasedSite .lifted}

def ShiftStep (q : EndPredicate R s) (x y : s) : Prop :=
  ∃ u : (R.C s).cohomHom x y, ∃ v : (R.C s).cohomHom y x, Morita.Homogeneous 0 u ∧
    Morita.Homogeneous 0 v ∧ q x (v ⋄ u)

def PhaseConnected (q : EndPredicate R s) : Prop :=
  ∀ x y : s, x.tangle = y.tangle → Relation.ReflTransGen (ShiftStep q) x y

lemma PhaseConnected.phase {X : Manifold.Collars.CollaredPiece 2}
    {q : EndPredicate R (markedSite X.neg)}
    (hops : PhaseConnected q) {p : perfectCategory h R X → Set Degree}
    (H : SupportBound (R.C (markedSite X.neg)) (f := PhasedTangle.minus (s := markedSite X))
      (fun x => q x.minus) (WritheCorrection.perfectHull h R X) p) :
    ∀ (x y : markedSite X), x.tangle = y.tangle → p (obj h R x) = p (obj h R y) := by
  have sub (x y : markedSite X.neg)
      (t : Relation.ReflTransGen (ShiftStep q) x y) :
      p (obj h R (forgetReflection x)) ⊆ p (obj h R (forgetReflection y)) := by
    induction t with
    | refl => exact Set.Subset.rfl
    | tail _ t ih =>
      obtain ⟨u, v, r, s, w⟩ := t
      exact ih.trans (H.invariant u v r s w)
  intro x y eq
  have e : x.minus.tangle = y.minus.tangle := by
    cases x; cases y; cases eq; rfl
  exact (sub _ _ (hops _ _ e)).antisymm (sub _ _ (hops _ _ e.symm))

structure BothPhaseConnected (d : Morita.RightAdjoints) (N : OmissionDiagram F o w)
    (e : DisjointArms a) :
    Prop where
  left (L : BoundedTest N) :
    PhaseConnected (InvertibleLeft (reflectedAction e R) (RestrictedTestModule d N L))
  right (L : BoundedTest N) :
    PhaseConnected (InvertibleRight (reflectedAction e R) (RestrictedTestModule d N L))

def testSupport (b : BothPhaseConnected d N e) : SupportPairing e d N where
  look L := (testPairing d N L e).support
  match_up L x y := testPairing_support d N L e x y
  left roof L y := {
    toDegreeSupport := ((testPairing d N L e).leftFamily y).bounds
    top x := HullSupport.top _ _ _ _ (testPairing d N L e) (roof L) x y
    phase := (b.left L).phase ((testPairing d N L e).leftFamily y)
  }
  right roof L x := {
    toDegreeSupport := ((testPairing d N L e).rightFamily x).bounds
    top y := HullSupport.top _ _ _ _ (testPairing d N L e) (roof L) x y
    phase := (b.right L).phase ((testPairing d N L e).rightFamily x)
  }

variable {d N e}

structure SeparateBounds (u : SupportPairing e d N) : Prop where
  left L y : Morita.BundledCategory.DegreeSupport _ (u.look L · y)
  right L x : Morita.BundledCategory.DegreeSupport _ (u.look L x)

lemma separate_bounds (b : BothPhaseConnected d N e) : SeparateBounds (testSupport d N e b) :=
  ⟨fun L y => ((testPairing d N L e).leftFamily y).bounds,
      fun L x => ((testPairing d N L e).rightFamily x).bounds⟩

end Western.SlotInsertion

end

end OAI.Geometry.ExoticSphere
