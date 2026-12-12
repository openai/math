import OAI.Geometry.ExoticSphere.Annulus.DisjointFamilies
import OAI.Geometry.ExoticSphere.PageResolution.SimpleLabels

/-!
The page comparison tests injectivity in total degree one and bounds the degrees of maps between
generators.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace PageCuts
open Decomposition Skein.EnhancedSewing Pages.PlanarCurves Manifold.PlanarMulticurve
open PageResolution AnnularWords Annulus.BandDuality
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {H : Morita.PerfectHulls} {R : PhasedCategories} {b : CylinderOps} {n : ℕ} {I : Type}
  [Finite I]

abbrev Core (R : PhasedCategories) (b : CylinderOps) :=
  AnnularModelAt R b models .bare

abbrev Caps (k : Core R b) (H : Morita.PerfectHulls) (C : DisjointAnnuli n I)
    (a : MulticurveLabel n) :
    I → annulusCategory H R .bare :=
  fun i => (k.simpleSystem H).simple (strip C a i).weightLabel

def InjectiveAtOne {S T : Morita.BundledCategory} (p : S ⥤ₕ T) (x y : S) : Prop :=
  ∀ d (u : S.cohomology x y), Morita.Homogeneous d u → totalDegree d = 1 → p.mapCohomology u = 0 →
    u = 0

/-- Placement on tuple-input H injects at δ=1. -/
def PlacementInjectiveAtOne (F : Skein.TangleOperad.PerfectAction H R) (P : F.action.OperadLaws)
    (k : Core R b) :
    Prop :=
  ∀ {n : ℕ}, TwoOrThree n →
    ∀ {I : Type} [Finite I] (C : DisjointAnnuli n I)

    (a z : MulticurveLabel n), Spans C a.multiplicities → Spans C z.multiplicities →
    ∀ {M : Manifold.Collars.CollaredPiece 2} (v : DisjointPlacements (fun _ : I => annulusSlab) M), v.Full →
    ∀ (p : Manifold.Collars.OrientedEmbedding M.inside (slab n).inside), v.post (slab n) p = harness C →
      InjectiveAtOne (P.into .bare M (slab n) p)
        (v.on F.action .bare (Caps k H C a)) (v.on F.action .bare (Caps k H C z))

def NonpositiveFirstDegree (F : Skein.TangleOperad.PerfectAction H R) (k : Core R b) : Prop :=
  ∀ {n : ℕ}, TwoOrThree n →
    (∀ {I : Type} [Finite I] (C : DisjointAnnuli n I) (a : MulticurveLabel n),
        Spans C a.multiplicities →
      (unphasedPageCategory H R n).Isomorphic ((forgetPhase F n).obj (generator H R a))
        ((harness C).on F.action .bare (fun i => k.wordInHull H (strip C a i)))) →
    ∀ a z, ∀ {d} (u : (unphasedPageCategory H R n).cohomology
      ((forgetPhase F n).obj (generator H R a)) ((forgetPhase F n).obj (generator H R z))),
      Morita.Homogeneous d u → u ≠ 0 → d.1 ≤ 0

def SpansLines (L : PageSummands H R n) : Prop :=
  (pageCategory H R n).PositiveGenerators L.top

lemma generates_page_lines (T : PageFamily H R) (h : ∀ {n : ℕ} (s : TwoOrThree n),
      SpansLines (T s)) :
    Pages.HasPositiveSimples (PageFamily.pageCategories T) :=
  fun s => h (holes_short s)

abbrev Safe (k : Core R b) :=
  ∀ x y, JetBounds.DiagonalSupport ((SurfaceCategory R .bare models.annulus).homComplex
      (k.words.obj x) (k.words.obj y))

def GeneratesLines (F : Skein.TangleOperad.PerfectAction H R) (k : Core R b) : Prop :=
  Safe k → ∀ {n : ℕ}, TwoOrThree n → ∀ (L : PageSummands H R n), CompatibleAnnuli F k L →
    SpansLines L

lemma GeneratesLines.generates_page_lines {F : Skein.TangleOperad.PerfectAction H R} {k : Core R b}
    (e : GeneratesLines F k) (s : Safe k) (T : PageFamily H R) (g : CompatiblePages F k T) :
    Pages.HasPositiveSimples (PageFamily.pageCategories T) :=
  PageCuts.generates_page_lines _ (fun u => e s u _ (g u))

def AnnularWordRealization (H : Morita.PerfectHulls) (k : Core R b) : Prop :=
  ∀ w : Word .bare, ∃ (y : PhasedTangle (annulusBoundary .bare)), ∃ s,
    RotatedCircles w.toSigns s y.tangle.w ∧
    (annulusCategory H R .bare).Isomorphic ((annulusHull H R .bare).includeObj y) (k.wordInHull H w)

end PageCuts

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

open PageCuts PageResolution AnnularWords Skein.EnhancedSewing Pages.PlanarCurves
variable {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {R : PhasedCategories}
  {b : CylinderOps} {F : Skein.TangleOperad.PerfectAction H R}

lemma PageResolution.RowInvariance.circular (W : RowInvariance F) (k : Core R b) :
    AnnularWordRealization H k := by
  intro x
  obtain ⟨s, r⟩ := (straight_iff _).mp k.straight x
  obtain ⟨y, t⟩ := W.turned x.toSigns r.mono
  exact ⟨y, s, t, W.pie k x y ⟨_, .inr (.inr t)⟩⟩

lemma PageCuts.NonpositiveFirstDegree.vacuum_degree_bound {k : Core R b}
    (r : NonpositiveFirstDegree F k)
    (T : PageFamily H R) (g : CompatiblePages F k T) : vacuumDegreeBound H R := by
  have sh : Manifold.PlanarMulticurve.TwoOrThree 2 := ⟨le_rfl, by decide⟩
  intro a d u h ne
  refine r sh (g sh).generator _ _ _ ((forgetPhase F 2).mapCohomology.map_degree h) ?_
  intro e
  exact ne (((g sh).ff _ _).injective (e.trans (map_zero _).symm))

end

end OAI.Geometry.ExoticSphere
