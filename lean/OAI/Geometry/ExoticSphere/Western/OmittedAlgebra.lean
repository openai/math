import OAI.Geometry.ExoticSphere.Charge.ChargeBlocks
import OAI.Geometry.ExoticSphere.Decomposition.CableCover

/-!
The pants and collar bounds imply nonpositivity of the localized algebra with one factor omitted.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace Western.UpperBound
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Decomposition Skein.EnhancedSewing

open OAI.CategoryTheory.DG _root_.CategoryTheory MonoidalCategory
  OAI.CategoryTheory.BigradedDG.Morita.Pointed
open scoped OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass

section
variable {A B C D : Morita.DGAlgebra}

lemma retract (f : Morita.AlgebraMorphismClass A B) (g : Morita.AlgebraMorphismClass B A)
    (e : f ≫ₜ g = .id _) (b : Morita.NonpositiveCohomology B) : Morita.NonpositiveCohomology A := by
  rintro d ⟨x, k, n⟩
  refine b d ⟨_, f.onCohomology.map_degree k, ?_⟩
  intro z
  apply n
  rw [← Morita.AlgebraMorphismClass.id_onCohomology x, ← e, Morita.AlgebraMorphismClass.comp_onCohomology, z, map_zero]

lemma iso (f : DerivedHom A B) [IsIso f] :
    Morita.NonpositiveCohomology A ↔ Morita.NonpositiveCohomology B := by
  unfold Morita.NonpositiveCohomology
  rw [KernelClass.sp_bij _ (DerivedBimodule.quasiFunctorClass_iso f)]

lemma weakEquiv_iff {f : A ⟶ B} (w : WeakEq f) :
    Morita.NonpositiveCohomology A ↔ Morita.NonpositiveCohomology B :=
  have := w.isIso
  iso (ho f)

lemma tensor (a : Morita.NonpositiveCohomology A) (b : Morita.NonpositiveCohomology B) :
    Morita.NonpositiveCohomology (A ⊗ B) :=
  KernelClass.upperBound_tensor a b

lemma nonpositive_of_base_change {s : A ⟶ B} {g : A ⟶ C} {i : B ⟶ D} {t : C ⟶ D}
    {q : s ≫ i = g ≫ t} (h : DerivedBimodule.TwoSidedBaseChange q)
    (a : Morita.NonpositiveCohomology A) (b : Morita.NonpositiveCohomology B)
      (c : Morita.NonpositiveCohomology C) :
    Morita.NonpositiveCohomology D := by
  change Morita.HasUpperBound (Morita.cohomSupport ((DerivedBimodule.restrictedDiag t i).c () ())) 0
  rw [← KernelClass.sp_bij _ ((DerivedBimodule.barMap q).bij h.1 () ())]
  exact Morita.BarSupport.nonpositive_bar (DerivedBimodule.cograph g)
    (DerivedBimodule.graphModule s) () () (fun _ => c) (fun _ => b) (fun _ _ => a)

lemma corner_bound : Morita.NonpositiveCohomology (𝟙_ Morita.DGAlgebra) := by
  rintro d ⟨x, g, n⟩
  obtain ⟨y, h, c, rfl⟩ := g.representative
  by_cases z : d = 0
  · exact z ▸ le_rfl
  · obtain rfl := CategoryTheory.DGCat.TensorUnit.eq_zero_of_degree_ne_zero z h
    exact (n (Cochain.cl_zero ..)).elim

end

open SlotAction

lemma lines (X : SplitDiagram (TermContext SignedColor) Morita.DGAlgebra) (s : X.Segal)
    (k : ∀ a, Morita.NonpositiveCohomology (X.obj ctx⟦a⟧)) : ∀ w, Morita.NonpositiveCohomology
      (X.obj w) := by
  rintro ⟨n, v⟩
  induction n with
  | zero =>
    let e : IsEmpty (TermContext.Pos (⟨0, v⟩ : TermContext SignedColor)) :=
      inferInstanceAs (IsEmpty (Fin 0))
    exact (weakEquiv_iff (WeakEq.iso (X.unit e).hom)).mpr corner_bound
  | succ n ih =>
    let w : TermContext SignedColor := ⟨_, v⟩
    let p : Fin 1 → Fin (n+1) := fun _ => 0
    have hp : StrictMono p := fun {a b} h => (h.ne (Subsingleton.elim a b)).elim
    have c : Cuts (w.pick p hp.injective) (w.pick Fin.succ Fin.strictMono_succ.injective) := by
      refine ⟨TermContext.projects_pick (x := w) p hp, TermContext.projects_pick
          (x := w) _ Fin.strictMono_succ, ?_⟩
      rw [TermContext.pick_live, TermContext.pick_live]
      simp only [Fin.range_succ, p, Set.range_const]
    have h : w.pre p = ctx⟦v 0⟧ := (TermContext.pack_eq 1 _).symm
    exact (weakEquiv_iff (s c)).mpr (UpperBound.tensor (h.symm ▸ k _) (ih _))

lemma sewing_bound {A : SignedColor → Morita.DGAlgebra} {B : Bool → Morita.DGAlgebra}
    (S : AlgebraAction A B) (bc : S.BC)
    (k : ∀ a, Morita.NonpositiveCohomology (A a)) (b : Bool) : Morita.NonpositiveCohomology
      (B b) := by
  have h :=
    lines S.vertexAlgebras.diagram S.vertexAlgebras.segal fun a => (iso (S.label a)).mpr (k a)
  exact (iso (S.endomorphismIso b)).mp
    (nonpositive_of_base_change (bc b) (h (GluingSquare.Incidences b).ctx) (h GluingSquare.Bands.ctx) (h (GluingSquare.Vertices b).ctx))

/-! ## Localization -/

open Charge.Offset.VertexAction

lemma localized_bound {L I : Type} {D : Set (Morita.PolynomialRing L)}
    {A : Morita.IndexedCategory I} (t : Morita.PolynomialLocalization A D)
    (i : I) (a : Morita.NonpositiveCohomology (A.endAlgebra i)) : Morita.NonpositiveCohomology
      (t.endAlgebra i) := by
  rintro d ⟨v, g, n⟩
  let f : A.bundled ⥤ₕ t.target.bundled := ⟨_, t.map⟩
  have h := t.isLocalization.post i i
  obtain ⟨s, m, u, e⟩ := h.clearsDenominators v
  have j := h.action_bijective s m
  obtain ⟨p, _, rfl⟩ := m
  have r := (t.map.mapCohomology.map_degree (t.degree p i)).mul g
  rw [zero_add] at r
  apply a d
  apply SupportReflection.of_injective (f := f) r _ ⟨u, e.symm⟩
  exact fun z => n (j.1 (z.trans (map_zero _).symm))

/-!
## Slot as a vacuum retract of a product pants

Use the identification of the band annulus with page one.
-/

open Manifold.Collars.InteriorCuts
  Holonomy.BandIntervals Manifold.Gluing
open Set Function

abbrev torus := AnnularWords.models.torus

abbrev torusChamber := UpperBound.torus.cylinder

namespace AnnularRetraction
open Pages.PlanarCurves

def torusPlacement :
    Manifold.Collars.OrientedEmbedding torusChamber.inside (VertexCharge.pageBundle 1) where
  f := VertexCharge.productChart annulusPlacement.f
  preservesOrientation := by
    rw [show torusChamber.inside.orientation = VertexCharge.oriTorusBand from VertexCharge.drum_dir]
    exact VertexCharge.productChart_pos annulusPlacement.preservesOrientation
  inj := by
    rintro ⟨⟨x, y⟩, w⟩ ⟨⟨a, b⟩, z⟩ h
    obtain ⟨rfl, e⟩ := Prod.mk.inj h
    cases annulusPlacement.inj e
    rfl

lemma surjective_torusPlacement : Surjective torusPlacement.f := by
  rintro ⟨x, y⟩
  obtain ⟨⟨a, b⟩, rfl⟩ := span_globe y
  exact ⟨((x, a), b), rfl⟩

lemma map_basepoint_fst : (annulusPlacement.f (1, 0)).1 = 1 := by
  change φ (0 : ℝ) • (↑(1 : Circle) : ℂ) = 1
  norm_num [φ]

def fill : Manifold.Collars.OrientedEmbedding Page (page 1) where
  f z := ⟨z.1, (mk_one _).mpr (by simpa using (puncturedPlane_iff _).mp z.2 0)⟩
  preservesOrientation := (positive_val _).of_comp_left Subtype.val_injective (positive_val _)
  inj _ _ e := Subtype.ext (congrArg (fun x : (page 1).X => x.1) e)

def lift :
    Manifold.Collars.OrientedEmbedding VertexCharge.pantsBundle (VertexCharge.pageBundle 1) where
  f := Prod.map _root_.id fill.f
  preservesOrientation := (Manifold.Orientation.PreservesOrientation.identity _).prod fill.preservesOrientation
  inj := injective_id.prodMap fill.inj

def join : Manifold.Collars.OrientedEmbedding VertexCharge.pantsBundle torusChamber.inside :=
  Manifold.Collars.InteriorCuts.pull lift torusPlacement (fun _ => surjective_torusPlacement _)

lemma mem_range (z : torusChamber.inside.X) (h : z.2 ≠ 0) : z ∈ range join.f := by
  let a := annulusPlacement.f (z.1.2, z.2)
  have one : a.1 ≠ 1 := by
    intro e
    exact h (congrArg Prod.snd (annulusPlacement.inj (Subtype.ext
            (e.trans map_basepoint_fst.symm))))
  have sea' : a.1 ∈ puncturedPlane 2 := by
    rw [puncturedPlane_iff]
    intro i
    fin_cases i
    · simpa using (mk_one _).mp a.2
    · simpa using one
  refine ⟨(z.1.1, ⟨_, sea'⟩), torusPlacement.inj ?_⟩
  exact pull_val ..

lemma exists_section (k : Manifold.Collars.OrientedEmbedding torusChamber.inside
      torusChamber.inside) (h : ∀ z, (k.f z).2 ≠ 0) :
    ∃ i : Manifold.Collars.OrientedEmbedding torusChamber.inside VertexCharge.pantsBundle,
      i.comp join = k :=
  ⟨Manifold.Collars.InteriorCuts.pull k join fun z => mem_range _ (h z),
      Manifold.Collars.OrientedEmbedding.ext_fun (funext (pull_val k join _))⟩

end AnnularRetraction

/-! ## The pieces before localization -/

open PageResolution Charge.Collar

abbrev VacuumNonpositive (R : PhasedCategories) (h : PhaseMode)
    (Y : Manifold.Collars.CollaredPiece 2) :=
  Morita.NonpositiveCohomology ((R.emptyBoundaryCategory h Y).endAlgebra emptyTangle)

private lemma cohomology_nonpositive {X Y U V : Cochain} (f : Morita.CohomologyMap X U)
    (i : Injective f)
    (g : Morita.CohomologyMap Y V) (j : Bijective g) (e : U = V) (a : Morita.HasUpperBound
        (Morita.cohomSupport Y) 0) :
    Morita.HasUpperBound (Morita.cohomSupport X) 0 := by
  subst V
  rintro d ⟨x, r, n⟩
  exact a d ((KernelClass.sp_bij _ j).ge ⟨_, f.map_degree r,
    fun z => n (i (z.trans (map_zero f).symm))⟩)

lemma marked_of_bare {P : TangleCategories} (L : PhaseLift P) (Y : Manifold.Collars.CollaredPiece 2)
    (v : NoCompactInteriorComponent Y)
    (a : VacuumNonpositive L.phased .bare Y) : VacuumNonpositive L.phased .lifted Y := by
  exact cohomology_nonpositive (L.drop (nil .lifted Y)).mapCohomology
    (L.inj v emptyTangle emptyTangle)
    (L.drop (nil .bare Y)).mapCohomology (L.bare _ emptyTangle emptyTangle) rfl a

lemma torus_vented : NoCompactInteriorComponent torusChamber :=
  letI : PreconnectedSpace torusChamber.inside.X := inferInstanceAs
    (PreconnectedSpace VertexCharge.TorusBand)
  VertexCharge.vent_of_inside torusChamber (.inl (1, 1))

open Excision.ChamberOverlap Skein.VacuumPlacement
variable {r : HeightSplitting} {P : SeamDecomposition r} {b : CylinderOps}

lemma torus_nonpositive {R : PhasedCategories} (D : CategoryAction R .bare)
    {e : GeneratingFamily R b} (k : PantsNonpositive e) :
    VacuumNonpositive R .bare torusChamber := by
  obtain ⟨i, E⟩ :=
    AnnularRetraction.exists_section (IntervalRescaling.left.slabRescaling UpperBound.torus) (by
    intro z h
    have := IntervalRescaling.left.value UpperBound.torus z
    rw [h] at this
    dsimp [IntervalRescaling.left] at this
    change (0 : ℝ) = _ at this
    linarith [z.2.prop.2])
  refine retract (pushforward R .bare torusChamber VertexCharge.pantsBundle.withoutBoundary
      i).onBasepointEnd
    (pushforward R .bare VertexCharge.pantsBundle.withoutBoundary torusChamber AnnularRetraction.join).onBasepointEnd ?_
    (k.vac (Y := VertexCharge.pantsBundle.withoutBoundary) (Suspension.circle Page).cylinderCover)
  rw [← PointedFunctor.onBasepointEnd_compose, ← pushforward_comp D, E]
  erw [IntervalRescaling.left.placementMap UpperBound.torus D, PointedFunctor.onBasepointEnd_unit]

lemma exists_pants_chart {i} (T : VertexCharge.SeamModel P i) :
    Nonempty (CylinderCover Page (VertexCharge.piece P i).inside) := by
  cases h : VertexCharge.cable i
  · exact ⟨pantsPlacement T h⟩
  · have a : Nonempty (Fin 2 ≃ VertexCharge.Free (VertexCharge.cable i)) := by
      rw [h]
      exact Fintype.card_eq.mp (by decide)
    obtain ⟨c⟩ := Seams.nonempty_cablePresentation T h (a.some.trans T.freeBoundaries.symm)
    exact ⟨c.mappingTorus.cylinderCover⟩

lemma vertex_nonpositive {R : PhasedCategories} {e : GeneratingFamily R b} (k : PantsNonpositive e)
    {i} (T : VertexCharge.SeamModel P i) :
    VacuumNonpositive R .bare (VertexCharge.piece P i) :=
  k.vac (exists_pants_chart T).some

variable {H : Morita.PerfectHulls} {raw : TangleCategories} (L : PhaseLift raw)
  (D : CategoryAction L.phased .bare)
  {pin : Morita.DegreeZeroClass (AnnularWords.vacuumEnd AnnularWords.models L.phased) ()}
  (F : CollarData H b pin P)
  (T : ∀ i, VertexCharge.SeamModel P i)
  {e : GeneratingFamily L.phased b}

include D T

lemma target_nonpositive (k : PantsNonpositive e) (c : SignedColor) :
    Morita.NonpositiveCohomology (BigradedTrace.genericTargets F c) := by
  cases c with
  | band => exact localized_bound F.annular.slot emptyTangle (marked_of_bare L torusChamber torus_vented (torus_nonpositive D k))
  | vertex i _ =>
    exact localized_bound (F.v i).vertex emptyTangle (marked_of_bare L (VertexCharge.piece P i)
        (T i).vent (vertex_nonpositive k (T i)))

theorem omission_nonpositive (k : PantsNonpositive e)
    {O : WestComplement P}
    {w : Incidence.Slot → Sweep.TorusCollar AnnularWords.models r.positiveBoundary}
    (s : OmissionDiagram F O w)
    (S : SlotAction.AlgebraAction (BigradedTrace.genericTargets F) (InterpretedAction.targets s))
    (bc : S.BC) :
    Morita.NonpositiveCohomology s.omitted.algebra :=
  sewing_bound S bc (target_nonpositive L D F T k) false

end Western.UpperBound

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Western

theorem omitted_algebra_nonpositive :
    CategoryTheory.BigradedDG.Morita.NonpositiveCohomology Charge.chargeSewing.omitted.algebra :=
  UpperBound.omission_nonpositive Excision.phaseLift (Excision.Phase.placementAction .bare)
    Charge.localizedCollars Decomposition.Seams.vertexModel
    Charge.Offset.pants_nonpositive Charge.chargeSewing Charge.Sewing.baseChange.algebraAction
      Charge.Vacuum.vacuum_blocks.bc

end Western

end

end OAI.Geometry.ExoticSphere
