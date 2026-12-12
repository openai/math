import OAI.Geometry.ExoticSphere.AnnularWords.SheetFactorization
import OAI.Geometry.ExoticSphere.Holonomy.MeridianMonodromy
import OAI.Geometry.ExoticSphere.Holonomy.MotionAndErasure
import OAI.Geometry.ExoticSphere.Holonomy.SheetRule

/-!
The meridian sheet calculation determines the paired trace for compatible readers with and without
phase.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Holonomy

open Manifold.Gluing Manifold.Cutting Manifold.Surface Set Function Filter _root_.Topology
open Skein.EnhancedSewing AnnularWords OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

set_option backward.isDefEq.respectTransparency false

open Skein

lemma windingNumber_meridian : windingNumber ⟦meridian⟧ = 1 := by
  refine windingNumber_eq meridian 1 (fun t => -(2 * Real.pi) * t)
    (continuous_const.mul continuous_subtype_val)
    (fun _ => rfl) ?_ ?_ <;> simp [azimuth, angleAt]

lemma meridian_arc : ⟦meridian⟧ = arc axis axis 1 := by
  rw [← windingNumber_meridian]
  exact (arc_windingNumber _).symm

lemma monodromy_meridian (ρ : LocalSystem torus.surface.X) :
    ρ.transport ⟦meridian⟧ = monodromy ρ := by
  rw [meridian_arc]; rfl

variable {K : BallOperations} {R : PhasedCategories} {b : CylinderOps}
variable {D : ∀ h, AnnularModelAt R b models h} {Q : FilmEvaluation K R}

def PairedTraceFormula (Q : FilmEvaluation K R) (A : ∀ h, HolonomyReader (D h)) : Prop :=
  ∀ (ρ : LocalSystem torus.surface.X) (p : PhasedFilm K (models.empty .lifted)
      (models.empty .lifted)),
    OppositeSheets p →
    (A .lifted).read ρ (.vac _ torus) (.vac _ torus) (Q.eval p) =
      (A .bare).read ρ (.vac _ torus) (.vac _ torus) (Q.eval (forgetPhase p))

structure SheetEvaluation (Q : FilmEvaluation K R) (D : ∀ h, AnnularModelAt R b models h) where
  holonomyReader : ∀ h, HolonomyReader (D h)
  matched : ∀ h, (holonomyReader h).Matched
  chart_decomposable : torus.Decomposable
  sheets : SheetRule Q (holonomyReader .bare)
  clear : PairedTraceFormula Q holonomyReader

namespace SheetEvaluation
variable (P : SheetEvaluation Q D)

lemma read_twin (ρ : LocalSystem torus.surface.X)
    (p : PhasedFilm K (models.empty .lifted) (models.empty .lifted)) (hp : OppositeSheets p) :
    (P.holonomyReader .lifted).read ρ (.vac _ torus) (.vac _ torus) (Q.eval p) =
      traceProduct (monodromy ρ) • 1 := by
  let x := Configuration.vac (D .bare) torus
  rw [P.clear ρ p hp, hp.factor Q true]
  erw [(P.holonomyReader .bare).map_comp P.chart_decomposable ρ x x x,
    P.sheets ρ _ false (singleSheet_bareSheet models K false),
    P.sheets ρ _ true (singleSheet_bareSheet models K true), monodromy_meridian]
  simp only [Bool.false_eq_true, ↓reduceIte, traceProduct]
  rw [smul_mul_assoc, one_mul, smul_smul]

include P in
lemma evaluation_pairedLoop
    (p : PhasedFilm K (models.empty .lifted) (models.empty .lifted)) (hp : OppositeSheets p) :
    Q.eval p = ((pairedSheet models K).evaluate Q).val := by
  apply sub_eq_zero.mp
  apply (P.holonomyReader .lifted).faithful P.chart_decomposable (.vac _ torus) (.vac _ torus)
  · exact Morita.Homogeneous.sub (hp.degree_zero ▸ Q.degree p)
      ((pairedSheet models K).evaluate Q).degree
  · intro ρ
    rw [map_sub]
    apply sub_eq_zero.mpr
    exact (P.read_twin ρ p hp).trans (P.read_twin ρ _ (oppositeSheets_pairedSheet models K)).symm

def hol : AnnularWords.TorusModel Q ⟨models, D⟩ where
  inclusion := models.annulusInTorus
  model h := HolonomyReader.holAt (P.matched h) P.chart_decomposable
  mark := pairedSheet models K
  oppositeSheets := oppositeSheets_pairedSheet models K
  paired_value := P.evaluation_pairedLoop
  paired_trace g := by
    refine (HolonomyReader.holAt_diskLabel (P.matched .lifted) P.chart_decomposable g _).trans ?_
    exact (P.read_twin _ _ (oppositeSheets_pairedSheet models K)).trans (by rw [monodromy_ofMonodromy])

end SheetEvaluation

end Holonomy

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Holonomy
open Skein.EnhancedSewing AnnularWords OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open Skein Skein.TangleCategory
set_option backward.isDefEq.respectTransparency false

variable {K : BallOperations} {c : FilmComposition K} {z : Placements K}
variable {b : DiskCategories c z} {S : DiskExtension b} (L : PhaseLift S.categories)
  (Y : GeometricRepresentation S L) {d : PhaseErasure L.phased}
variable (tr : ∀ (s : PhasedSite .lifted) {x y} (a : (L.phased.C s).cohomHom x y),
  (L.drop s.forget).mapCohomology ((d.forgetPhase s).mapCohomology a) = (L.drop s).mapCohomology a)

include tr

theorem forget_evaluation (M : Models) (p : PhasedFilm K (M.empty .lifted) (M.empty .lifted)) :
    (d.forgetPhase M.emptyBoundary).mapCohomology (Y.eval_phasedFilm.eval p) =
      Y.eval_phasedFilm.eval (forgetPhase p) := by
  apply (L.bare M.emptyBoundary.forget _ _).injective
  rw [tr, Y.erase]
  exact (Y.erase (forgetPhase p)).symm

variable {r : CylinderOps} {D : ∀ h, AnnularModelAt L.phased r models h}
  {l : ∀ h, WireTransport L.phased h}

theorem CompatibleReaders.clear_twin (g : CompatibleReaders D l d) (hs : torus.Decomposable) :
    PairedTraceFormula Y.eval_phasedFilm g.holonomyReader := by
  intro ρ p hp
  rw [← forget_evaluation L Y tr]
  exact (g.erase hs ρ _ (hp.degree_zero ▸ Y.eval_phasedFilm.degree p)).symm

end Holonomy

end

end OAI.Geometry.ExoticSphere
