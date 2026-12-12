import OAI.Geometry.ExoticSphere.Restoration.OmittedFactor
import OAI.Geometry.ExoticSphere.Sweep.WidthBound
import OAI.Geometry.ExoticSphere.Western.PageBounds

/-!
We describe the balanced pair of offset categories and its restriction to the cap module.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

namespace Western.Cap
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open Decomposition Skein.EnhancedSewing
variable {r : HeightSplitting} {p : SeamDecomposition r} {o : WestComplement p} {a : WestPages o}
set_option genInjectivity false

variable (R : PhasedCategories) (c : Gluing) (t : CompressedPages a)

abbrev LabelPair (t : CompressedPages a) := nil .lifted t.P.toPiece × nil .lifted t.Q.toPiece

abbrev pairVacuum : LabelPair t := (emptyTangle, emptyTangle)

def glue (x : LabelPair t) : closedSite .lifted o.interior :=
  (R.emptyBoundaryOps.one .lifted _ _ t.inclusion).obj
    (c.join t.cut 0 x.1.minus x.2)

lemma glue_vacuum : glue R c t (pairVacuum t) = emptyTangle := by
  change (R.emptyBoundaryOps.one .lifted t.compressedBoundary.withoutBoundary
      o.interior.withoutBoundary t.inclusion).obj ((c.pair t.cut _).obj emptyTangle emptyTangle) = _
  erw [c.glue_empty, R.emptyBoundaryOps.unary_empty]

abbrev OffsetCategory (R : PhasedCategories) (o : WestComplement p) :=
  R.closedCategory .lifted o.interior

abbrev PairSubcategory := (OffsetCategory R o).restrict (glue R c t)

abbrev pairInclusion := (OffsetCategory R o).inclusion (glue R c t)

abbrev pointedPairInclusion := (pairInclusion R c t).pointedOfEq _ _ (glue_vacuum ..)

lemma pairInclusion_fullyFaithful : (pairInclusion R c t).FullyFaithful := by
  intro i j
  have e : ((pairInclusion R c t).mapCohomology (i := i) (i' := j) : _ → _) = id :=
    funext ((OffsetCategory R o).inclusion_apply (glue R c t))
  rw [e]
  exact Function.bijective_id

abbrev LeftCategory := R.emptyBoundaryCategory .lifted t.P.toPiece

abbrev RightCategory := R.emptyBoundaryCategory .lifted t.Q.toPiece

abbrev pairCategory := (LeftCategory R t).op ⊠ RightCategory R t

abbrev leftArm := R.unaryPlacementAction .lifted t.D t.P.toPiece t.i.inside

abbrev rightArm := R.unaryPlacementAction .lifted t.D t.Q.toPiece t.j.inside

def barModule (back : Morita.RightAdjoint (rightArm R t)) :
    Morita.PointedBimodule (LeftCategory R t).op (RightCategory R t).op emptyTangle emptyTangle :=
  ((back.atEq emptyTangle emptyTangle (R.emptyBoundaryOps.unary_empty ..)).comp
    ((leftArm R t).pointedOfEq emptyTangle emptyTangle (R.emptyBoundaryOps.unary_empty ..))).op

def restrictPair (pair : Morita.QuasiFunctor (pairCategory R t) (PairSubcategory R c t) id)
    (K : Morita.PointedLeftModule (PairSubcategory R c t) (pairVacuum t)) : Morita.PointedBimodule
      (LeftCategory R t).op (RightCategory R t).op emptyTangle emptyTangle :=
  let u := (pair.pointedAt (pairVacuum t)).comp K
  ⟨u.bimodule.split (), u.point, u.point_degree⟩

attribute [local irreducible] restrictPair barModule

structure BalancedPair where
  pair : Morita.QuasiFunctor (pairCategory R t) (PairSubcategory R c t) id
  balancedModule : Morita.PointedLeftModule (PairSubcategory R c t) (pairVacuum t)
  rightAdjoint : Morita.RightAdjoint (rightArm R t)
  restrict_eq_bar : Morita.PointedEquivalence (barModule R t rightAdjoint) (restrictPair R c t pair balancedModule)

abbrev collarInclusion (R : PhasedCategories) (o : WestComplement p) :=
  R.unaryPlacementAction .lifted o.interior.withoutBoundary r.Y.withoutBoundary o.inclusion

abbrev pointedInclusion (R : PhasedCategories) (o : WestComplement p) :=
  (collarInclusion R o).pointedOfEq emptyTangle emptyTangle (R.emptyBoundaryOps.unary_empty ..)

abbrev CapModule (R : PhasedCategories) (r : HeightSplitting) :=
  Morita.PointedLeftModule (R.C r.positiveBoundary) emptyTangle

variable {R c t}

abbrev BalancedPair.CapRestriction (H : BalancedPair R c t) (K : CapModule R r) :=
  Morita.PointedEquivalence H.balancedModule ((pointedPairInclusion R c t).comp
      ((pointedInclusion R o).comp K))

end Western.Cap

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Western.Cap
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open Decomposition Skein.EnhancedSewing
variable {r : HeightSplitting} {p : SeamDecomposition r} {o : WestComplement p} {a : WestPages o}
set_option genInjectivity false

open Pages
variable {R : PhasedCategories} {c : Gluing} {t : CompressedPages a} {h : Morita.PerfectHulls}
variable {H : BalancedPair R c t} {s : Page h R} {b : s.CornerData}

abbrev AnnulusInclusion (t : CompressedPages a) (s : Page h R) :=
  Manifold.Collars.OrientedEmbedding s.surface.cylinder.inside t.D.inside

def pushLabel (e : AnnulusInclusion t s) (i : s.Label) :=
  (R.emptyBoundaryOps.one .lifted s.surface.cylinder t.D e).obj (s.tangle i)

def labelPair (t : CompressedPages a) (e : AnnulusInclusion t s) (x : s.LabelPair) : LabelPair t :=
  ( (R.emptyBoundaryOps.one .lifted t.D t.P.toPiece t.i.inside).obj (pushLabel e x.1),
    (R.emptyBoundaryOps.one .lifted t.D t.Q.toPiece t.j.inside).obj (pushLabel e x.2))

lemma printPair_eq_vacuum (e : AnnulusInclusion t s) :
    labelPair t e s.vacuumPair = pairVacuum t := by
  simp only [labelPair, pushLabel, s.empty_eq_vacuum, R.emptyBoundaryOps.unary_empty, pairVacuum]

structure PageComparison (H : BalancedPair R c t) (b : s.CornerData) where
  annulusInclusion : AnnulusInclusion t s
  post : Morita.QuasiFunctor b.corner (PairSubcategory R c t) (labelPair t annulusInclusion)
  haul : Morita.RightAdjoint post
  balancedEquiv : Morita.PointedEquivalence ((haul.atEq _ _ (printPair_eq_vacuum annulusInclusion)).comp b.diagonal) H.balancedModule

end Western.Cap

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Western.Cap
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open Decomposition Skein.EnhancedSewing
variable {r : HeightSplitting} {p : SeamDecomposition r} {o : WestComplement p} {a : WestPages o}
set_option genInjectivity false

open Pages
variable {R : PhasedCategories} {c : Gluing} {t : CompressedPages a} {h : Morita.PerfectHulls}
variable {H : BalancedPair R c t} {s : Page h R} {b : s.CornerData}

open AnnularWords Incidence Sweep Charge.Collar

variable {M : Models} {rail : CylinderOps} {pin : Morita.DegreeZeroClass (vacuumEnd M R) ()}
variable {F : CollarData h rail pin p} {w : Slot → TorusCollar M r.positiveBoundary}

variable (S : PageComparison H b) (d : Morita.RightAdjoints) (N : OmissionDiagram F o w)

abbrev localizedAction := (d.chooseAdjoint N.omitted.localization).pointedBimodule

abbrev restrictedExtension :=
  (localizedAction d N).comp (Morita.pointedEndInclusion (OffsetCategory R o) emptyTangle)

def PageComparison.gluedLabel (x : s.LabelPair) :=
  glue R c t (labelPair t S.annulusInclusion x)

def SupportCriterion : Prop :=
  ∀ x, (restrictedExtension d N).PreservesColumnBound (S.gluedLabel x)

variable {S d N}

lemma PageComparison.boundOnColumns (S : PageComparison H b) (u : Morita.EndAlgebraReduction)
    (price : b.diagonal.CofiberBound 0) :
    Morita.EndAlgebraReduction.BoundOnColumns H.balancedModule
      (labelPair t S.annulusInclusion '' Set.univ) :=
  ((Morita.EndAlgebraReduction.boundOnColumns_univ price).step u S.haul
      (printPair_eq_vacuum S.annulusInclusion)).equiv S.balancedEquiv

theorem SupportCriterion.restricted_cofiber_bound (h : SupportCriterion S d N)
    (u : Morita.EndAlgebraReduction)
    (price : b.diagonal.CofiberBound 0) {K : CapModule R r} (j : H.CapRestriction K) :
    Restoration.OmittedFactor.RestrictedCofiberBound d N (Morita.atEndLeft K) := by
  have m : (localizedAction d N).PairsBijectively := d.pairsBijectively _
  have z := (S.boundOnColumns u price).equiv j
  have wort (x) (e : x ∈ labelPair t S.annulusInclusion '' Set.univ) :
      (restrictedExtension d N).PreservesColumnBound (glue R c t x) := by
    obtain ⟨y, _, rfl⟩ := e
    exact h y
  have q :=
    Morita.EndAlgebraReduction.BoundOnColumns.fullyFaithful u (pairInclusion R c t)
      (d.chooseAdjoint _) (pairInclusion_fullyFaithful R c t)
    (glue_vacuum ..) ((pointedInclusion R o).comp K)
    z (localizedAction d N) m wort
    (u.restrictAction (collarInclusion R o) emptyTangle emptyTangle (R.emptyBoundaryOps.unary_empty ..) K)
  exact q

end Western.Cap

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

namespace Western.Cap
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open Decomposition Skein.EnhancedSewing
variable {r : HeightSplitting} {p : SeamDecomposition r} {o : WestComplement p} {a : WestPages o}
set_option genInjectivity false

open Pages
variable {R : PhasedCategories} {c : Gluing} {t : CompressedPages a} {h : Morita.PerfectHulls}
variable {H : BalancedPair R c t} {s : Page h R} {b : s.CornerData}

open AnnularWords Incidence Sweep Charge.Collar

variable {M : Models} {rail : CylinderOps} {pin : Morita.DegreeZeroClass (vacuumEnd M R) ()}
variable {F : CollarData h rail pin p} {w : Slot → TorusCollar M r.positiveBoundary}

abbrev BoundedTest (N : OmissionDiagram F o w) := Morita.BoundedTestModule N.omitted.algebra

abbrev RestrictedTestModule (d : Morita.RightAdjoints) (N : OmissionDiagram F o w)
    (L : BoundedTest N) :
    Morita.RightModule (OffsetCategory R o) :=
  L.rightModule ⊚ (restrictedExtension d N).bimodule

abbrev degreeSupport (d : Morita.RightAdjoints) (N : OmissionDiagram F o w) (L : BoundedTest N)
    (x) :=
  Morita.cohomSupport ((RestrictedTestModule d N L).c () x)

def BoundedAtVacuum (d : Morita.RightAdjoints) (N : OmissionDiagram F o w) : Prop :=
  ∀ L z, Morita.BoundedAbove (degreeSupport d N L (underlyingWire rail N.restrictedSlots z))

def BoundedAbove (d : Morita.RightAdjoints) (N : OmissionDiagram F o w) : Prop :=
  ∀ L x, Morita.BoundedAbove (degreeSupport d N L x)

theorem BoundedAtVacuum.closure {d} {N : OmissionDiagram F o w}
    {T : SweepSystem R rail M}
    (low : BoundedAtVacuum d N)
    (tail : Morita.BoundedTestCriterion) (high : WidthBound T)
    (ch : WidthReduction R rail N.restrictedSlots)
    (dry : ∀ L, NilpotentPositiveModes T N.restrictedSlots (RestrictedTestModule d N L)) :
    BoundedAbove d N :=
  fun L => widthBound tail high ch (dry L) (low L)

end Western.Cap

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Western.Cap
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open Decomposition Skein.EnhancedSewing
variable {r : HeightSplitting} {p : SeamDecomposition r} {o : WestComplement p} {a : WestPages o}
set_option genInjectivity false

open Pages
variable {R : PhasedCategories} {c : Gluing} {t : CompressedPages a} {h : Morita.PerfectHulls}
variable {H : BalancedPair R c t} {s : Page h R} {b : s.CornerData}

open AnnularWords Incidence Sweep Charge.Collar

variable {M : Models} {rail : CylinderOps} {pin : Morita.DegreeZeroClass (vacuumEnd M R) ()}
variable {F : CollarData h rail pin p} {w : Slot → TorusCollar M r.positiveBoundary}

def DisjointArms (a : WestPages o) : Prop :=
  Disjoint (Set.range a.leftToWest.f) (Set.range a.rightToWest.f)

def disjointPair (R : PhasedCategories) (e : DisjointArms a) (x : nil .lifted (orientedPagePiece a .B))
    (y : nil .lifted (orientedPagePiece a .C)) :
    closedSite .lifted o.interior :=
  let z :=
    (R.emptyBoundaryOps.binaryOp .lifted (orientedPagePiece a .B) (orientedPagePiece a .C) o.interior.withoutBoundary.neg
        ⟨a.leftToWest, a.rightToWest, e⟩).obj x y
  ⟨⟨z.tangle.w, z.tangle.neat, z.tangle.collar, z.tangle.relCompact⟩, z.phase, z.compatiblePhase,
      z.collar, z.compactSupport⟩

variable (e : DisjointArms a) (l : PageBounds (orientedPagePiece a .B) s) (rgt : PageBounds (orientedPagePiece a .C) s)

def IdentifiesPair (S : PageComparison H b) : Prop :=
  ∀ x : s.LabelPair, Nonempty (Morita.CohomologyIso (OffsetCategory R o) (S.gluedLabel x)
      (disjointPair R e (l.loop x.1) (rgt.loop x.2)))

abbrev IdentifiedPair (S : PageComparison H b) :=
  { e : DisjointArms a // IdentifiesPair e l rgt S }

/-- Extension to reading support on each side. -/
structure SupportPairing (e : DisjointArms a) (d : Morita.RightAdjoints)
    (N : OmissionDiagram F o w) where
  look (L : BoundedTest N) : perfectCategory h R (orientedPagePiece a .B) → perfectCategory h R (orientedPagePiece a .C) → Set Degree
  match_up L x y : look L (obj h R x) (obj h R y) =
    degreeSupport d N L (disjointPair R e x y)
  left : BoundedAbove d N → ∀ L y, PhaseInvariantBound (look L · y)
  right : BoundedAbove d N → ∀ L x, PhaseInvariantBound (look L x ·)

variable (bare : WritheResolutions h R) {d : Morita.RightAdjoints} {N : OmissionDiagram F o w} {e}

structure SupportBounds (u : SupportPairing e d N) : Prop where
  good (L : BoundedTest N) (x : perfectCategory h R (orientedPagePiece a .B)) (y : perfectCategory h R (orientedPagePiece a .C)) (b : l.Elementary bare x) (c : rgt.Elementary bare y) :
    Morita.HasDeltaLowerBound (u.look L x y) 0
  zero (L : BoundedTest N) (x : perfectCategory h R (orientedPagePiece a .B)) (y : perfectCategory h R (orientedPagePiece a .C)) (b : l.Elementary bare x) (c : rgt.Elementary bare y)
    (red : l.Vanishing bare x ∨ rgt.Vanishing bare y) :
    u.look L x y = ∅

variable {S : PageComparison H b} {l rgt bare}

theorem IdentifiesPair.support_criterion (v : IdentifiesPair e l rgt S)
    (b : l.UniformBound bare) (c : rgt.UniformBound bare)
    {u : SupportPairing e d N} (g : SupportBounds l rgt bare u)
    (tail : Morita.BoundedTestCriterion) (low : Morita.NonpositiveCohomology N.omitted.algebra)
      (roof : BoundedAbove d N) :
    SupportCriterion S d N := by
  rintro ⟨i, j⟩
  apply tail.all_modules low
  intro L
  apply Morita.support_lowerBound_iff.mp
  have duo : Morita.HasDeltaLowerBound (u.look L (l.page i) (rgt.page j)) 0 := by
    refine c _ 0 ⟨u.right roof L _, ?_, ?_⟩ j
    · intro y k
      exact b _ _ ⟨u.left roof L y, fun x m => g.good L x y m k,
        fun x f => g.zero L x y f.good k (.inl f)⟩ i
    · intro y f
      have z x (m : l.Elementary bare x) := g.zero L x y m f.good (.inr f)
      apply Set.eq_empty_of_forall_notMem
      intro d h
      have k := b _ (totalDegree d + 1) ⟨u.left roof L y, fun x m _ h => False.elim
        (Set.notMem_empty _ ((z x m) ▸ h)), fun x f => z x f.good⟩ i d h
      omega
  unfold PageBounds.page at duo
  rw [u.match_up] at duo
  exact fun d' h => duo _ ((v (i, j)).some.support_subset (RestrictedTestModule d N L) h)

end Western.Cap

end

end OAI.Geometry.ExoticSphere
