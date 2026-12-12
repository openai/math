import OAI.Geometry.ExoticSphere.Charge.VertexRestriction

/-!
The discriminant in the boundary insertions is invertible even after scalar specialization at the
filled cable boundary.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

/-!
## Discriminant invertibility

The discriminant in leg insertions becomes a unit, even with an arbitrary complex scalar
substituted at the cable cone.
-/

namespace Charge.VerticalFiber
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
attribute [local irreducible] Morita.QuasiFunctor.mapCohomology Morita.QuasiFunctor.compose
  Morita.QuasiFunctor.tensor Morita.Bimodule.comp

open Decomposition Skein.EnhancedSewing Skein.FramedCurve
open Skein.PhasedTangle hiding Fiber LocalPhases Field
open SlotActions Skein.TorusSlopes
open Skein.SolidTorus hiding annulusCylinder
open OAI.Algebra.BigradedComplex Incidence
open scoped VertexCharge.CohomologyCharts
open Annulus.MixedDiagrams

variable {r : HeightSplitting} {P : SeamDecomposition r} {i : Seam}
variable {H : Morita.PerfectHulls} {R : PhasedCategories} {b : CylinderOps}
variable {F : Skein.TangleOperad.PerfectAction H R} (K : F.action.OperadLaws)

open Collar hiding TorusLabel
open MvPolynomial

def discriminant {A : Type*} [Ring A] (p : VertexCharge.Label → A) : A :=
  let x := p (some 0)
  let y := p (some 1)
  let z := p none
  (x + y + z - 4)^2 - x*y*z

lemma map_discriminant {A B M : Type*} [Ring A] [Ring B] [FunLike M A B]
    [RingHomClass M A B] (f : M) (p : VertexCharge.Label → A) :
    f (discriminant p) = discriminant (f ∘ p) := by
  simp [discriminant, map_ofNat]

variable (T : VertexCharge.SeamModel P i)

private lemma cable_legs_injective (h : VertexCharge.cable i = true) :
    Function.Injective (incidentCap i) :=
  have k : ∀ i : Seam, VertexCharge.cable i = true →
      ∀ a b : Slot, Incident i a → Incident i b → slotCap a = slotCap b → a = b := by decide
  fun _ _ e => Subtype.ext (k i h _ _ (Subtype.prop _) (Subtype.prop _) e)

private lemma discriminant_product (p : VertexCharge.Label → Morita.PolynomialRing
      (IncidentSlots i))
    (free : ∀ j, ∃ d, p j = X d) : discriminant p ∈ seamDenominators i := by
  intro e
  obtain ⟨_, a⟩ := free (some 0)
  obtain ⟨_, b⟩ := free (some 1)
  obtain ⟨_, c⟩ := free none
  have z := congrArg (aeval (fun _ => (0 : ℂ))) e
  norm_num [map_discriminant, discriminant, a, b, c, map_ofNat] at z

private lemma discriminant_cable (h : VertexCharge.cable i = true)
    (p : VertexCharge.Label → Morita.PolynomialRing (IncidentSlots i))
    {a b : IncidentSlots i} (hab : a ≠ b)
    (pa : p (some 0) = X a) (pb : p (some 1) = X b)
    {c} (pc : p none = C c) : discriminant p ∈ seamDenominators i := by
  intro e
  have z := congrArg (aeval (fun j => if j = incidentCap i a then 5 - c else 0)) e
  simp [discriminant, pa, pb, pc, map_ofNat, (cable_legs_injective h).ne (Ne.symm hab)] at z
  ring_nf at z
  exact one_ne_zero z

lemma isUnit_discriminant {A : Type*} [Ring A] [_root_.Algebra ℂ A]
    (rain : Morita.PolynomialRing (IncidentSlots i) →ₐ[ℂ] A)
    (ok : ∀ p ∈ seamDenominators i, IsUnit (rain p)) (t : VertexCharge.Label → A)
    (free : ∀ d : IncidentSlots i, t (T.freeBoundaries d).val = rain (X d))
    (cone : VertexCharge.cable i = true → ∃ c, t none = algebraMap ℂ _ c) :
    IsUnit (discriminant t) := by
  have atj (j : VertexCharge.Label) :
      ∃ p, t j = rain p ∧
        (∀ d : IncidentSlots i, j = (T.freeBoundaries d).val → p = X d) ∧
        (j = none → VertexCharge.cable i = true → ∃ c, p = C c) := by
    induction j using ports T with
    | free d =>
      refine ⟨_, free d, ?_, ?_⟩
      · intro d' e
        exact congrArg X (T.freeBoundaries.injective (Subtype.ext e))
      · intro e h; rw [(T.freeBoundaries d).prop e] at h; cases h
    | cone h =>
      obtain ⟨c, q⟩ := cone h
      refine ⟨C c, q.trans (rain.commutes c).symm, ?_, fun _ _ => ⟨c, rfl⟩⟩
      intro d e; rw [(T.freeBoundaries d).prop e.symm] at h; cases h
  choose p val f k using atj
  have e : t = _ ∘ p := funext val
  rw [e, ← map_discriminant]
  apply ok
  by_cases h : VertexCharge.cable i = true
  · have some_case (j : Fin 2) : ∃ d : IncidentSlots i, some j = (T.freeBoundaries d).val :=
      ⟨T.freeBoundaries.symm ⟨some j, by simp⟩, by simp⟩
    obtain ⟨a, ea⟩ := some_case 0
    obtain ⟨b, eb⟩ := some_case 1
    obtain ⟨_, ec⟩ := k none rfl h
    refine discriminant_cable h p ?_ (f _ a ea) (f _ b eb) ec
    rintro rfl
    rw [← ea] at eb; cases eb
  apply discriminant_product
  intro j
  induction j using ports T with
  | free d => exact ⟨d,f _ d rfl⟩
  | cone e => exact (h e).elim

variable {K T} {m : PlacementData AnnularWords.models P} {a : GeometricActions H R b m .bare}

variable (T)

def LegActions (w : a.PerfectComparison K) (x : TorusHull F) (y : PantsHull F)
    (t : VertexCharge.Label → Morita.DegreeZeroEnd (PantsHull F).underlying y) :=
  ∀ j, (PantsHull F).classOf (t j) =
    ((pairedAction K T j).right x).mapEndClass ((TorusHull F).classOf w.perfectHull.t)

private lemma insert_trace (p : SlotSystem) (d : IncidentSlots i) (x : p.vertices i) :
    ((p.leg d).right x).mapEndClass (p.slots.classOf p.t) =
      (p.vertices i).classOf ((p.vertex i (X d)).at x) := by
  rw [Morita.BundledCategory.QuasiFunctor.mapEndClass_classOf, SlotSystem.vertex_X]
  exact Morita.BundledCategory.classOf_eq_iff.mpr ((p.action d).centralAction_eq_up_to_iso p.t x)

private lemma end_eq_scalar {S : Morita.BundledCategory} {x y : S}
    {u : Morita.DegreeZeroEnd S.underlying x} {c : ℂ}
    (h : S.classOf u = S.classOf (x := y) (algebraMap ℂ _ c)) :
    u = algebraMap ℂ _ c := by
  have e (x : S) : (algebraMap ℂ S.Center c).at x = algebraMap ℂ _ c :=
    (Morita.BundledCategory.Center.proj S x).commutes c
  rw [← e] at h ⊢
  exact Morita.BundledCategory.classOf_central h

variable {T} {Q : PantsHull F ⥤ₕ VertexHull F P i} {w : a.PerfectComparison K}
  {x : TorusHull F} {y : PantsHull F} {t : VertexCharge.Label → Morita.DegreeZeroEnd
      (PantsHull F).underlying y}

lemma LegCompatibility.direct (W : LegCompatibility K T m Q) (s : LegActions T w x y t)
    (d : IncidentSlots i) :
    Q.mapEnd y (t (T.freeBoundaries d).val) =
      (w.perfectHull.vertex i (X d)).at (Q.obj y) := by
  apply Morita.BundledCategory.classOf_central (x' := Q.obj ((sleeveAction K i).obj x))
  rw [← Morita.BundledCategory.QuasiFunctor.mapEndClass_classOf, s,
      Morita.BundledCategory.QuasiFunctor.mapEndClass_right, W.free,
    (sleeveAction K i).mapEndClass_idClass, Q.mapEndClass_idClass, ← Morita.BundledCategory.QuasiFunctor.mapEndClass_right]
  exact insert_trace w.perfectHull d _

lemma LegCompatibility.interior (W : LegCompatibility K T m Q) (s : LegActions T w x y t)
    (h : VertexCharge.cable i = true) :
    ∃ c : ℂ, Q.mapEnd y (t none) = algebraMap ℂ _ c := by
  obtain ⟨c, u⟩ := W.cone h x w.perfectHull.t
  refine ⟨c, end_eq_scalar (y := Q.obj ((sleeveAction K i).obj x)) ?_⟩
  rw [← Morita.BundledCategory.QuasiFunctor.mapEndClass_classOf, s]
  exact u

private lemma isUnit_inserted_discriminant (T : VertexCharge.SeamModel P i) (p : SlotSystem)
    (l : p.LocalScalars) (x : p.vertices i)
    (t : VertexCharge.Label → Morita.DegreeZeroEnd (p.vertices i).underlying x)
    (free : ∀ d : IncidentSlots i, t (T.freeBoundaries d).val = (p.vertex i (X d)).at x)
    (cone : VertexCharge.cable i = true → ∃ c, t none = algebraMap ℂ _ c) :
    IsUnit (discriminant t) :=
  isUnit_discriminant T ((Morita.BundledCategory.Center.proj _ x).comp (p.vertex i))
    (fun _ h => (l.vertex h).map (Morita.BundledCategory.Center.proj _ x)) t free cone

lemma LegCompatibility.unit (W : LegCompatibility K T m Q) (s : LegActions T w x y t) :
    IsUnit ((a.actionLocalization.localizeHull.vertices i).mapEnd (Q.obj y)
        (Q.mapEnd y (discriminant t))) := by
  rw [map_discriminant, map_discriminant]
  apply isUnit_inserted_discriminant T a.actionLocalization.localizedHull
    a.actionLocalization.localizedHull_localScalars
  · intro d
    rw [Function.comp_apply, Function.comp_apply, W.direct s]
    exact w.localizeHullPreservesMark.vertex i _ _
  intro h
  obtain ⟨c, u⟩ := W.interior s h
  use c
  rw [Function.comp_apply, Function.comp_apply, u]
  exact ((a.actionLocalization.localizeHull.vertices i).mapEnd _).commutes c

lemma LegActions.like (s : LegActions T w x y t) :
    (PantsHull F).Isomorphic y ((sleeveAction K i).obj x) := by
  have c := s none
  rw [Morita.BundledCategory.QuasiFunctor.mapEndClass_classOf] at c
  apply (Morita.BundledCategory.classOf_isomorphic c).trans
  apply Morita.BundledCategory.idClass_eq_iff.mp
  rw [← Morita.BundledCategory.QuasiFunctor.mapEndClass_idClass,
      Morita.BundledCategory.QuasiFunctor.mapEndClass_right]
  exact (pairedAction_blank K T none _).trans ((sleeveAction K i).mapEndClass_idClass x)

lemma LegCompatibility.generated_by_vacuum (W : LegCompatibility K T m Q) (s : LegActions T w x y t)
    (u : (VertexHull F P i).InFactorIdeal (vacuum F (VertexCharge.piece P i))
        (Q.mapEnd y (discriminant t))) :
    GeneratedByVacuum a i (Q.obj ((sleeveAction K i).obj x)) 0 := by
  have d :=
    (u.map (a.actionLocalization.localizeHull.vertices i)).trans
      (w.localizeHullPreservesMark.vacV i).retractOfCopies
  exact (((s.like.symm.map Q).map (a.actionLocalization.localizeHull.vertices
          i)).retractOfCopies).transL (d.retractOfCopies (W.unit s))

lemma LegCompatibility.generated_dualPair (W : LegCompatibility K T m Q) (s : LegActions T w x y t)
    (l : (VertexHull F P i).Isomorphic (Q.obj (vacuum F pantsProductChart.cylinder))
        (vacuum F (VertexCharge.piece P i)))
    (e : (PantsHull F).InFactorIdeal (vacuum F pantsProductChart.cylinder) (discriminant t)) :
    GeneratedByVacuum a i (Q.obj ((sleeveAction K i).obj x)) 0 :=
  W.generated_by_vacuum s ((e.map Q).trans l.retractOfCopies)

lemma LegCompatibility.generated_single (W : LegCompatibility K T m Q) (s : LegActions T w x y t)
    (l : FactorsOnSleeve K i Q x)
    (A B u : Morita.DegreeZeroEnd (PantsHull F).underlying y) (C : Morita.DegreeZeroEnd
        (TorusHull F).underlying x)
    (e : discriminant t = u * (A * B - B * A))
    (n : (PantsHull F).classOf B = (sleeveAction K i).mapEndClass ((TorusHull F).classOf C)) :
    GeneratedByVacuum a i (Q.obj ((sleeveAction K i).obj x)) 0 := by
  have d := congrArg Q.mapEndClass n.symm
  simp only [Morita.BundledCategory.QuasiFunctor.mapEndClass_classOf] at d
  apply W.generated_by_vacuum s
  rw [e, map_mul, map_sub, map_mul, map_mul]
  exact ((Morita.BundledCategory.ScalarModuloIdeal.classOf (l C) d).comm _).left _

end Charge.VerticalFiber

/-! ## Reduction to raw arms around three cuffs -/

namespace Charge.VerticalFiber
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
attribute [local irreducible] Morita.QuasiFunctor.mapCohomology Morita.QuasiFunctor.compose
  Morita.QuasiFunctor.tensor Morita.Bimodule.comp

open Decomposition Skein.EnhancedSewing Skein.FramedCurve
open Skein.PhasedTangle hiding Fiber LocalPhases Field
open SlotActions Skein.TorusSlopes
open Skein.SolidTorus hiding annulusCylinder
open OAI.Algebra.BigradedComplex Incidence
open scoped VertexCharge.CohomologyCharts
open Annulus.MixedDiagrams

variable {r : HeightSplitting} {P : SeamDecomposition r} {i : Seam}
variable {H : Morita.PerfectHulls} {R : PhasedCategories} {b : CylinderOps}
variable {F : Skein.TangleOperad.PerfectAction H R} (K : F.action.OperadLaws)

open AnnularWords Holonomy Holonomy.Configuration

abbrev RawCategory (R : PhasedCategories) (M : ProductChart) :=
  (R.emptyBoundaryCategory .bare M.cylinder).bundled

abbrev TorusEnd (R : PhasedCategories) :=
  Morita.DegreeZeroEnd (RawCategory R torus).underlying emptyTangle

variable {M N O : ProductChart}

abbrev unary (R : PhasedCategories) (p : DirectEmbedding M N) :
    RawCategory R M ⥤ₕ RawCategory R N :=
  ⟨_, R.one (p.unaryOperation R .bare)⟩

abbrev binary (R : PhasedCategories) (p : SplitDirectEmbedding M N O) :
    Morita.BundledCategory.Bifunctor (RawCategory R M) (RawCategory R N) (RawCategory R O) :=
  ⟨_, R.binaryOp (p.two R .bare)⟩

variable (T : VertexCharge.SeamModel P i) (z : TorusEnd R)
variable {k : AnnularModelAt R b models .bare}

abbrev EndAt (x : Configuration k M) :=
  Morita.DegreeZeroEnd (RawCategory R M).underlying x.boundaryLabel

abbrev inSleeve (i : Seam) (x : Configuration k torus) := x.pushforward (sleeve i).run

def RawLegActions (x : Configuration k torus) (t : VertexCharge.Label → EndAt (inSleeve i x)) :=
  ∀ j, (RawCategory R pantsProductChart).classOf (t j) =
    ((binary R (pairedPlacement T j)).right x.boundaryLabel).mapEndClass
      ((RawCategory R torus).classOf z)

abbrev sleeveEndMap (i : Seam) (x : Configuration k torus) : EndAt x →ₐ[ℂ] EndAt (inSleeve i x) :=
  (unary R (sleeve i).run).mapEnd x.boundaryLabel

variable (k) in
structure DiscriminantFactorizations : Prop where
  pair : ∃ t, RawLegActions T z (torusConfig k dualPair) t ∧
    (RawCategory R pantsProductChart).InFactorIdeal emptyTangle (discriminant t)
  single : ∃ t, RawLegActions T z (torusConfig k singleFiber) t ∧
    ∃ A V, ∃ C, discriminant t =
      V * (A * sleeveEndMap i (torusConfig k singleFiber) C - sleeveEndMap i (torusConfig k singleFiber) C * A)

variable (F) in
abbrev toHull (M : ProductChart) : RawCategory R M ⥤ₕ bareHull F M.cylinder :=
  (H.hull _).inclusionFunctor

variable {K} (f : F.Comparison K)
include f

lemma unary_toHull (p : DirectEmbedding M N) (s) :
    (toHull F N).mapEndClass ((unary R p).mapEndClass s) =
      (K.unaryClass R.emptyBoundaryOps .bare M.cylinder N.cylinder p.toCylinderPlacement).mapEndClass
        ((toHull F M).mapEndClass s) := by
  rw [← Morita.BundledCategory.QuasiFunctor.mapEndClass_after,
      ← Morita.BundledCategory.QuasiFunctor.mapEndClass_after]
  exact ((f.compareUnary (p.unaryOperation R .bare)).mapEndClass s).symm

lemma binary_toHull (p : SplitDirectEmbedding M N O) (s t) :
    (toHull F O).mapEndClass ((binary R p).mapEndClass₂ s t) =
      (K.binaryClass R.emptyBoundaryOps .bare M.cylinder N.cylinder O.cylinder
          p.toCylinderPlacement).mapEndClass₂
        ((toHull F M).mapEndClass s) ((toHull F N).mapEndClass t) := by
  rw [← Morita.BundledCategory.QuasiFunctor.mapEndClass₂_after,
      ← Morita.BundledCategory.QuasiFunctor.mapEndClass₂_plug]
  exact ((f.compareBinary (p.two R .bare)).mapEndClass₂ s t).symm

lemma right_toHull (p : SplitDirectEmbedding M N O) (x : RawCategory R M) (t) :
    (toHull F O).mapEndClass (((binary R p).right x).mapEndClass t) =
      ((K.binaryClass R.emptyBoundaryOps .bare M.cylinder N.cylinder O.cylinder p.toCylinderPlacement).right
        ((toHull F M).obj x)).mapEndClass ((toHull F N).mapEndClass t) := by
  rw [Morita.BundledCategory.QuasiFunctor.mapEndClass_right, binary_toHull f,
      Morita.BundledCategory.QuasiFunctor.mapEndClass_idClass,
      Morita.BundledCategory.QuasiFunctor.mapEndClass_right]

variable {T} {m : PlacementData models P} {a : GeometricActions H R b m .bare}
variable (w : a.PerfectComparison K)

lemma RawLegActions.legActions {x : Configuration k torus} {t : VertexCharge.Label →
      EndAt (inSleeve i x)}
    (s : RawLegActions T a.raw.t x t) :
    LegActions T w ((toHull F torus).obj x.boundaryLabel) ((toHull F pantsProductChart).obj
        (inSleeve i x).boundaryLabel)
      ((toHull F pantsProductChart).mapEnd _ ∘ t) := by
  intro j
  exact (congrArg (toHull F pantsProductChart).mapEndClass (s j)).trans (right_toHull f _ _ _)

omit f in
private lemma commute {U V : Type*} [Ring U] [Ring V] [_root_.Algebra ℂ U] [_root_.Algebra ℂ V]
    (f : U →ₐ[ℂ] V) {t : VertexCharge.Label → U} {a b c : U}
    (e : discriminant t = c * (a*b - b*a)) :
    discriminant (f ∘ t) = f c * (f a*f b - f b*f a) := by
  rw [← map_discriminant, e, map_mul, map_sub, map_mul, map_mul]

include w

lemma DiscriminantFactorizations.rankBounds (h : DiscriminantFactorizations T a.raw.t k) :
    RankBounds K T a k := by
  constructor
  · intro Q W l
    obtain ⟨t, s, e⟩ := h.pair
    apply W.generated_dualPair (s.legActions f w) l
    rw [← map_discriminant]
    exact e.map (toHull F pantsProductChart)
  · intro Q W l
    obtain ⟨t, s, A, V, C, e⟩ := h.single
    let B := sleeveEndMap i (torusConfig k singleFiber) C
    let g := (toHull F pantsProductChart).mapEnd (inSleeve i (torusConfig k singleFiber)).boundaryLabel
    refine W.generated_single (s.legActions f w) l (g A) (g B) (g V)
      ((toHull F torus).mapEnd (torusConfig k singleFiber).boundaryLabel C) ?_ ?_
    · exact commute g e
    · exact unary_toHull f (sleeve i).run ((RawCategory R torus).classOf C)

end Charge.VerticalFiber

namespace Charge.VerticalFiber
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
attribute [local irreducible] Morita.QuasiFunctor.mapCohomology Morita.QuasiFunctor.compose
  Morita.QuasiFunctor.tensor Morita.Bimodule.comp

open Decomposition Skein.EnhancedSewing Skein.FramedCurve
open Skein.PhasedTangle hiding Fiber LocalPhases Field
open SlotActions Skein.TorusSlopes
open Skein.SolidTorus hiding annulusCylinder
open OAI.Algebra.BigradedComplex Incidence
open scoped VertexCharge.CohomologyCharts
open Annulus.MixedDiagrams

variable {r : HeightSplitting} {P : SeamDecomposition r} {i : Seam}
variable {H : Morita.PerfectHulls} {R : PhasedCategories} {b : CylinderOps}
variable {F : Skein.TangleOperad.PerfectAction H R} (K : F.action.OperadLaws)

open AnnularWords Holonomy Holonomy.Configuration

abbrev LocalSystem (M : ProductChart) := Holonomy.LocalSystem M.surface.X

variable {k : AnnularModelAt R b models .bare} (A : HolonomyReader k) {M : ProductChart}

def evalEnd (h : M.Decomposable) (ρ : VerticalFiber.LocalSystem M) (x : Configuration k M) :
    EndAt x →ₐ[ℂ] RepHom x.word x.word :=
  let f : EndAt x →ₗ[ℂ] RepHom x.word x.word := {
    toFun u := A.read ρ x x u.cls
    map_add' a b := map_add (A.read ρ x x) a.cls b.cls
    map_smul' c a := map_smul (A.read ρ x x) c a.cls
  }
  .ofLinearMap f (A.map_id h ρ x) (fun _ _ => A.map_comp h ρ x x x ..)

lemma evalEnd_ext (h : M.Decomposable) (x : Configuration k M) {a b : EndAt x}
    (e : ∀ ρ : VerticalFiber.LocalSystem M, evalEnd A h ρ x a = evalEnd A h ρ x b) : a = b := by
  apply sub_eq_zero.mp
  apply Morita.DegreeZeroEnd.unique
  exact A.faithful h _ _ _ (a-b).gr (fun ρ =>
    show evalEnd A h ρ x (a-b) = 0 by rw [map_sub,e,sub_self])

abbrev vacuumIndex : (Word.nil (h := .bare)).cols := Fin.elim0

def traceValue (z : TorusEnd R) (ρ : VerticalFiber.LocalSystem torus) : ℂ :=
  A.read ρ (.vac k torus) (.vac k torus) z.cls vacuumIndex vacuumIndex

variable (ht : torus.Decomposable) (T : VertexCharge.SeamModel P i) (z : TorusEnd R)

include ht in
private lemma join_traceValue (p : SplitDirectEmbedding torus torus M) (h : M.Decomposable)
    (x : Configuration k torus) :
    ∃ t : EndAt (x.pushforward p.l),
      (RawCategory R M).classOf t = ((binary R p).right x.boundaryLabel).mapEndClass
        ((RawCategory R torus).classOf z) ∧
      ∀ ρ, evalEnd A h ρ _ t = algebraMap ℂ _ (traceValue A z (p.r.pull ρ)) := by
  rw [← join_vac p x]
  let y := vac k torus
  let t : EndAt (x.join p y) := ((binary R p).right x.boundaryLabel).mapEnd emptyTangle z
  refine ⟨t, rfl, fun ρ => ?_⟩
  have eq :
      t.cls = (R.binaryOp (p.two R .bare)).mapCohomology₂
        ((RawCategory R torus).one x.boundaryLabel) z.cls :=
    (binary R p).right_h _ _
  have eta (a : x.word.cols) : Fin.append a vacuumIndex = a := by
    funext i
    exact Fin.append_left _ _ _
  rw [Algebra.algebraMap_eq_smul_one]
  ext a b
  have q :=
    A.map_tensor ht ht h p ρ x x y y ((RawCategory R torus).one x.boundaryLabel) z.cls a b
      vacuumIndex vacuumIndex
  erw [← eq, eta a, eta b, A.map_id ht] at q
  exact q.trans (mul_comm _ _)

include ht in
lemma exists_leg_actions (h : pantsProductChart.Decomposable) (x : Configuration k torus) :
    ∃ t, RawLegActions T z x t ∧
      ∀ j ρ, evalEnd A h ρ (inSleeve i x) (t j) = algebraMap ℂ _
        (traceValue A z ((pairedPlacement T j).r.pull ρ)) := by
  choose t s g using fun j => join_traceValue A ht z (pairedPlacement T j) h x
  exact ⟨t, s, g⟩

lemma fan_traceValue (h : pantsProductChart.Decomposable) (x : Configuration k torus) (c : EndAt x) (ρ) :
    evalEnd A h ρ (inSleeve i x) (sleeveEndMap i x c) =
      evalEnd A ht ((sleeve i).run.pull ρ) x c :=
  A.map_embedding ht h (sleeve i).run ρ x x c.cls

end Charge.VerticalFiber

end

end OAI.Geometry.ExoticSphere
