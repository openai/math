import OAI.CategoryTheory.BigradedDG.Morita.PerfectExtensions
import OAI.Geometry.ExoticSphere.Charge.LegInsertions
import OAI.Geometry.ExoticSphere.SlotActions.CircleTranslations

/-!
The axis eigenvector and the fraction formulas control reflection and the grading bounds in the
vertex blocks.
-/

/-! ## Bridge and axis eigenvector -/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Charge.Offset.VertexAction

open Decomposition Skein.EnhancedSewing Skein.FramedCurve
  Skein.TorusSlopes
open Skein.PhasedTangle hiding Fiber LocalPhases
open Manifold.Gluing
open OAI.Algebra.BigradedComplex Incidence
open Collar SlotActions Annulus.MixedDiagrams
open scoped VertexCharge.CohomologyCharts

variable {r : HeightSplitting} {P : SeamDecomposition r} {i : Seam}
variable {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {R : PhasedCategories}
  {F : Skein.TangleOperad.PerfectAction H R}
variable {b : CylinderOps} {m : PlacementData AnnularWords.models P}
variable {a : GeometricActions H R b m .bare} {K : F.action.OperadLaws}

open VertexCharge.SeamModel

def ShortLegs (m : PlacementData AnnularWords.models P) : Prop :=
  ∀ {i} (d : IncidentSlots i), SupportedInCollar d (m.split d).l

lemma pipe (m : PlacementData AnnularWords.models P) (d : IncidentSlots i) :
    CollarFactorization d (m.split d).r shallow := by
  refine ⟨shallow_anti, fun z h => (VertexCharge.piece P i).interiorInclusion_embedding.injective
      ?_⟩
  obtain ⟨t, u, e⟩ := m.edge d z h
  rw [Manifold.Collars.CollaredPiece.interiorInclusion_innerCollar]
  exact e.trans (congrArg _ (Subtype.ext u))

abbrev actionComparison (d : ShortLegs m) (w : a.PerfectComparison K) :
    VertexAction.ActionComparison P i F.action a.actionLocalization.localizedHull where
  placement := m.lay R .bare
  preserves_vacuum _ := m.perfectHull ..
  short j := by rw [m.left]; exact d j
  pipe j := by rw [m.right]; exact pipe m j
  vertexMap := a.actionLocalization.localizeHull.vertices i
  slotMap := a.actionLocalization.localizeHull.slots
  vac := w.localizeHullPreservesMark.vacV i
  leg j x y := (w.localizeHullPreservesMark.leg j).isomorphic (x, y)

open Skein.SolidTorus hiding annulusCylinder
open Manifold.Cutting Manifold.Surface Skein.FramedFamily

def tubePlacement (z : Circle) :
    Manifold.Collars.OrientedEmbedding VertexCharge.diskBundle VertexCharge.diskBundle where
  f := VertexCharge.spinDiskBundle z
  preservesOrientation := VertexCharge.positive_spinDiskBundle z
  inj := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    obtain ⟨u, v⟩ := Prod.mk.inj h
    exact Prod.ext (mul_left_cancel u) (Subtype.ext
      (mul_left_cancel₀ (by simp) (show ((z⁻¹ : Circle) : ℂ) * b.val = _
        from congrArg Subtype.val v)))

private lemma placement_smooth {X Y : Manifold.Collars.OrientedManifold 3}
    (p : Manifold.Collars.OrientedEmbedding X Y) :
    X.atlas.SmoothMap Y.atlas p.f := fun x => (p.preservesOrientation.regular x).contMDiffAt

private lemma compose {m n k : ℕ} {X : OpenManifold m} {Y : OpenManifold n}
    {Z : OpenManifold k} {f : Y.X → Z.X} {g : X.X → Y.X}
    (s : Y.atlas.SmoothMap Z.atlas f) (t : X.atlas.SmoothMap Y.atlas g) :
    X.atlas.SmoothMap Z.atlas (f ∘ g) := ContMDiff.comp s t

private lemma spin_smooth {X Y : Manifold.Collars.OrientedManifold 3}
    (p : Manifold.Collars.OrientedEmbedding X Y) (q : Manifold.Collars.OrientedEmbedding Y X)
    {f : Circle × Y.X → Y.X} (s : (smoothCircle.prod Y.toOpenManifold).atlas.SmoothMap Y.atlas f) :
    (smoothCircle.prod X.toOpenManifold).atlas.SmoothMap X.atlas
      (fun z => q.f (f (z.1, p.f z.2))) := by
  have a :
      (smoothCircle.prod X.toOpenManifold).atlas.SmoothMap
        (smoothCircle.prod Y.toOpenManifold).atlas
      (fun z => (z.1, p.f z.2)) :=
    contMDiff_fst.prodMk (ContMDiff.comp (placement_smooth p) contMDiff_snd)
  exact compose (placement_smooth q) (compose s a)

/-- Well rotation in annular coordinates. -/
def tubeSpin : TranslationLoop Skein.SolidTorus.annulusCylinder.inside where
  path z := (inverseCylinderEquiv.comp (tubePlacement z)).comp cylinderEquiv
  one x := by
    change cylinderEquiv.f (VertexCharge.spinDiskBundle 1 _) = _
    rw [VertexCharge.spinDiskBundle_unit, rightInverse_cylinderEquiv x]
  smooth := spin_smooth inverseCylinderEquiv cylinderEquiv VertexCharge.smooth_spinDiskBundle

section Cable
variable (T : VertexCharge.SeamModel P i) (h : VertexCharge.cable i = true)

/-- Well inclusion in annular coordinates. -/
abbrev tubeInsertion := inverseCylinderEquiv.comp (T.tube h)

lemma tubeInsertion_eq : cylinderEquiv.comp (tubeInsertion T h) = T.tube h := by
  refine Manifold.Collars.OrientedEmbedding.ext_fun (funext fun x => ?_)
  exact congrArg (T.tube h).f (leftInverse_cylinderEquiv x)

lemma spin_compatible : tubeSpin.Couples (.vertex T) (tubeInsertion T h) := by
  intro z x
  change (T.tube h).f (inverseCylinderEquiv.f (cylinderEquiv.f _)) =
    T.spin z ((T.tube h).f (inverseCylinderEquiv.f x))
  rw [leftInverse_cylinderEquiv _, VertexCharge.VertexModel.spin_tube]
  rfl

lemma push_core_weight :
    pushCharge (tubeInsertion T h) (pushCharge cylinderEquiv
        (VertexCharge.diskBundleChargeClass.symm 1)) = T.centralCharge true := by
  refine (Topology.HermitianLine.Hc.push_comp cylinderEquiv.embedding (tubeInsertion T h).embedding
      _).symm.trans ?_
  change pushCharge (cylinderEquiv.comp (tubeInsertion T h)) _ = _
  rw [tubeInsertion_eq]
  refine (T.tube_chargeClass ..).trans ?_
  rw [VertexCharge.diskBundleChargeClass.apply_symm_apply, one_smul]
  rfl

end Cable

abbrev tubeSite := Skein.TangleOperad.Color.empty .bare Skein.SolidTorus.annulusCylinder

abbrev axisScalarVal (g : MixedEvaluation F.action) :=
  g.val tubeSite (pushCharge cylinderEquiv (VertexCharge.diskBundleChargeClass.symm 1))
    (axis.place cylinderEquiv)

/-- Annular axis input. -/
def AxisScalar (g : MixedEvaluation F.action) : Prop :=
  ∃ x ∈ axisScalarVal g, ∀ u, CategoryTheory.BigradedDG.Morita.Homogeneous 0 u → ∃ c : ℂ,
    u = c • (F.action.category tubeSite).one x

variable {T : ∀ i, VertexCharge.SeamModel P i} {w : a.PerfectComparison K}
variable (g : MixedEvaluation F.action)

private lemma tubeInsertion_mem {x} (hx : x ∈ axisScalarVal g)
    (h : true = true → VertexCharge.cable i = true) :
    (translationClassesOp K (tubeInsertion (T i) (h rfl))).obj x ∈
      g.val (vertexSite P i) ((T i).centralCharge true) ((T i).tail true h) := by
  obtain ⟨e, d⟩ := R.emptyBoundaryOps.unary_supported .bare _ _ (tubeInsertion (T i) (h rfl))
  have u := g.val_uno _ d hx
  rwa [e, push_core_weight, ← Ribbon.place_then, tubeInsertion_eq] at u

private lemma push_scalar {S T : CategoryTheory.BigradedDG.Morita.BundledCategory} (f : S ⥤ₕ T)
    {x u} {c : ℂ}
    (h : u = c • S.one x) : f.mapCohomology u = c • T.one (f.obj x) := by
  rw [h, map_smul, CategoryTheory.BigradedDG.Morita.BundledCategory.QuasiFunctor.h_one]

lemma lift_axis (d : ShortLegs m) (s : GeometricTranslations w T) (ax : AxisScalar g) :
    (actionComparison d w).ScalarAxis (T i) g s.localizedHull := by
  obtain ⟨x, hx, u⟩ := ax
  obtain ⟨c, e⟩ := u _ ((s.translationClasses.translationClass _ tubeSpin).gr x)
  intro h
  refine ⟨_, tubeInsertion_mem (K := K) g hx h, c, (s.localizeHull.vertex ..).trans ?_⟩
  exact push_scalar _ ((s.translationClasses.unary (spin_compatible (T i) (h rfl)) x).trans
      (push_scalar _ e))

variable {pin : CategoryTheory.BigradedDG.Morita.DegreeZeroClass
    (AnnularWords.vacuumEnd AnnularWords.models R) ()} {dust : PhaseErasure R}
variable {s : PhasedActions H b pin m (rawForgetPhase AnnularWords.models P dust)}

open ActionComparison OAI.CategoryTheory.BigradedDG.Morita.BundledCategory

/-- Geometric inputs at a `PhasedActions`. -/
structure BlockData (T : ∀ i, VertexCharge.SeamModel P i) (w : SlotActions.ActionComparison s K) :
    Prop where
  shortLegs : ShortLegs m
  axisScalar : AxisScalar g
  regular (i : Seam) : (actionComparison shortLegs w.bare).RegularGeneration (T i) g
  boundedAbove (i : Seam) : (actionComparison shortLegs w.bare).TransverseBound (T i) g
  elementaryGeneration (i : Seam) : ElementaryGeneration (T i) g

abbrev slotPictures (s : PhasedActions H b pin m (rawForgetPhase AnnularWords.models P dust)) :=
  (SlideInvariance.chargeLabels g .bare).sent s.bare.actionLocalization.localizeHull.slots
    (F.action.shift slot)

namespace BlockData

variable {g} {w : SlotActions.ActionComparison s K}
variable (B : BlockData g T w) (y : GeometricTranslations w.bare T)

abbrev chargeAction (i) :
    VertexBounds s.bare.actionLocalization.localizedHull (VertexAction.slotPictures g s) i :=
  (actionComparison B.shortLegs w.bare).chargeAction (T i) g (B.regular i) (B.boundedAbove i)

lemma charge_test_marked {flag a x} (j : (T i).NormalForm flag a)
    (h : x ∈ g.val (markedSite P i) 0 a) :
    (B.chargeAction i).BalancedPresentation y.localizedHull (VertexAction.slotPictures g s) flag
      ((s.localizationMap.localizedHull.vertices i).obj
          ((s.lit.actionLocalization.localizeHull.vertices i).obj x)) :=
  (actionComparison B.shortLegs w.bare).chargeTest (T i) g _
    (lift_axis g B.shortLegs y B.axisScalar) j
    (g.val_erase h) (((w.localizeHullNaturalIso.vertices i).isomorphic x).diagonalRetract)

lemma generated (i) :
    (B.chargeAction i).GeneratesByBalanced y.localizedHull (VertexAction.slotPictures g s)
      (s.localizationMap.localizedHull.vertices i) := by
  refine generates_iff.mpr (fun z => ?_)
  obtain ⟨x, ⟨e⟩⟩ := (w.lit.localizeHull_vertex i).dense z
  refine BuiltFrom.retract e ((B.elementaryGeneration i x).map
      (s.lit.actionLocalization.localizeHull.vertices i) ?_)
  rintro x ⟨_, _, j, h⟩
  exact .of ⟨⟨_, _, B.charge_test_marked y j h⟩, rfl⟩

end BlockData
end Charge.Offset.VertexAction

end

end OAI.Geometry.ExoticSphere

/-! ## Finite h bounds and reflection from fractions -/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Charge.Offset.VertexAction

open Decomposition Skein.EnhancedSewing Skein.FramedCurve
  Skein.TorusSlopes
open Skein.PhasedTangle hiding Fiber LocalPhases
open Manifold.Gluing
open OAI.Algebra.BigradedComplex Incidence
open Collar SlotActions Annulus.MixedDiagrams
open scoped VertexCharge.CohomologyCharts

open OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.BigradedDG.Morita.BundledCategory

namespace BoundedAbove

variable {S T : Morita.BundledCategory} {x y z w : S}

lemma of_chain_bound {d e} (p : S.RetractOfCopies x z d) (q : S.RetractOfCopies y w e)
    (r : BoundedAbove S z w) : BoundedAbove S x y := by
  obtain ⟨m, r⟩ := r
  refine ⟨m - d.1 + e.1, fun i s => ?_⟩
  have a := r _ (p.supportsHom q s)
  rw [Prod.fst_sub, Prod.fst_add] at a
  omega

private def ChainBound (X : Cochain) :=
  ∃ m : ℤ, ∀ r : Degree, (∃ u : Morita.Cohomology X, Morita.Homogeneous r u ∧ u ≠ 0) → r.1 ≤ m

private lemma chainBound_of_equiv {X Y Z : Cochain} {a b c f g h}
    (e : @Morita.GradedExactTriangle X Y Z a b c f g h)
    (p : ChainBound X) (q : ChainBound Z) : ChainBound Y := by
  obtain ⟨m, p⟩ := p
  obtain ⟨n, q⟩ := q
  refine ⟨max (m + a.1) (n - b.1), ?_⟩
  rintro i ⟨u, r, t⟩
  by_cases z : g u = 0
  · obtain ⟨v, s, rfl⟩ := e.fg.graded (d := i-a) (by rwa [sub_add_cancel]) z
    have nf : f 0 = 0 := e.fg.linear.choose_spec.symm ▸ map_zero _
    have := p _ ⟨v, s, fun h => t (h ▸ nf)⟩
    rw [Prod.fst_sub] at this
    omega
  · have := q _ ⟨_, e.gh.degree r, z⟩
    rw [Prod.fst_add] at this
    omega

variable {P Q : S → Prop}

lemma left (tx : S.Thick P x) (b : ∀ i, P i → BoundedAbove S i y) : BoundedAbove S x y := by
  induction tx with
  | of h => exact b _ h
  | zero h =>
    refine ⟨0, fun i s => ?_⟩
    obtain ⟨_, _, u, _⟩ := (RetractOfShifts.of_zero (P := fun _ _ => False) h).supportsHom_out s
    exact u.elim
  | shift h _ ih => exact of_chain_bound h.mutuallyGenerate.2 (.refl _) ih
  | retract h _ ih => exact of_chain_bound h.retractOfCopies (.refl _) ih
  | cone h _ _ p q =>
    obtain ⟨_, _, _, t⟩ := formsTriangle_iff.mp h
    exact chainBound_of_equiv (t.pre y).rotate p q

lemma right (ty : S.Thick Q y) (b : ∀ j, Q j → BoundedAbove S x j) : BoundedAbove S x y := by
  induction ty with
  | of h => exact b _ h
  | zero h =>
    refine ⟨0, fun i s => ?_⟩
    obtain ⟨_, _, u, _⟩ := (RetractOfShifts.of_zero (P := fun _ _ => False) h).supportsHom_in s
    exact u.elim
  | shift h _ ih => exact of_chain_bound (.refl _) h.mutuallyGenerate.2 ih
  | retract h _ ih => exact of_chain_bound (.refl _) h.retractOfCopies ih
  | cone h _ _ p q =>
    obtain ⟨_, _, _, t⟩ := formsTriangle_iff.mp h
    exact chainBound_of_equiv (t.post x).rotate q p

lemma both (tx : S.Thick P x) (ty : S.Thick Q y)
    (b : ∀ i j, P i → Q j → BoundedAbove S i j) : BoundedAbove S x y :=
  left tx (fun _ h => right ty fun _ k => b _ _ h k)

end BoundedAbove

namespace SupportReflection
variable {S T : Morita.BundledCategory} {f : S ⥤ₕ T} {x y : S} {d : Degree}

/-- Reflection of homogeneous support. -/
def Reflects (f : S ⥤ₕ T) :=
  ∀ x y d, T.SupportsHom (f.obj x) (f.obj y) d → S.SupportsHom x y d

lemma of_injective {u} (hu : Morita.Homogeneous d u) (nu : u ≠ 0) (h : ∃ v : S.cohomology x y,
      f.mapCohomology v = u) :
    S.SupportsHom x y d := by
  obtain ⟨v, g, e⟩ := Morita.Homogeneous.exists_lift (d := d) (r := 0) f.mapCohomology.toLinearMap
    (fun j => by rw [add_zero]; exact f.mapCohomology.graded j)
    (by rwa [add_zero]) h
  exact ⟨v, g, fun z => nu (by rw [←e, z, map_zero])⟩

lemma ff (h : f.underlying.FullyFaithful) : Reflects f := by
  rintro x y d ⟨_, g, n⟩
  exact of_injective (f := f) g n ((h x y).2 _)

lemma of_localization {I : Type} {G : Set (Morita.PolynomialRing I)} {a b}
    (w : FractionCriterion G a b f) :
    Reflects f := by
  rintro x y d ⟨u, g, n⟩
  obtain ⟨p, m, v, e⟩ := (w.homFractions x y).clearsDenominators u
  have t := ((b p).gr _).mul g
  rw [zero_add] at t
  apply of_injective (f := f) t _ ⟨v, e.symm⟩
  exact fun h => n (((w.homFractions x y).action_bijective _ m).1 (h.trans (map_zero _).symm))

lemma Reflects.boundedAbove (w : Reflects f) (r : BoundedAbove S x y) :
    BoundedAbove T (f.obj x) (f.obj y) :=
  ⟨_, fun _ s => r.choose_spec _ (w _ _ _ s)⟩

end SupportReflection

def Nonpositive (S : Morita.BundledCategory) (x y : S) :=
  ∀ d : Degree, S.SupportsHom x y d → d.1 ≤ 0

namespace Nonpositive
variable {S T : Morita.BundledCategory} {x y : S}

lemma boundedAbove (c : Nonpositive S x y) : BoundedAbove S x y := ⟨_, c⟩

lemma map (c : Nonpositive S x y) (f : S ⥤ₕ T) (h : SupportReflection.Reflects f) :
    Nonpositive T (f.obj x) (f.obj y) := fun d s => c d (h _ _ _ s)

end Nonpositive
end Charge.Offset.VertexAction

end

end OAI.Geometry.ExoticSphere
