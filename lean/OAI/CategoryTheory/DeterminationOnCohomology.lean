import OAI.CategoryTheory.DG.Nonpositive

/-!
Detection of maps on cohomology gives a uniqueness criterion for comparison morphisms and their
mates.
-/

/-! ## Measurement at a family of generating marks -/

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open DG
open _root_.CategoryTheory Functor Category
open Function (Bijective Surjective Injective)
open OAI.Algebra.BigradedComplex BigradedDG

variable {I J K : Type} {A : IndexedCategory I} {B : IndexedCategory J} {C : IndexedCategory K}
 {f g h : I → J} {F : QuasiFunctor A B f} {G : QuasiFunctor A B g} {H : QuasiFunctor A B h}

namespace QuasiFunctor
variable {s : K → I}

/-- Negative rigidity and classification of enhanced transformations by their components on a
selection s of labels. -/
structure DeterminedOn (F : QuasiFunctor A B f) (G : QuasiFunctor A B g) (s : K → I) : Prop where
  liftsCones : LiftsCones F.bimodule G.bimodule
  ext (u v : Transformation F G) : (∀ i, u.app (s i) = v.app (s i)) → u = v
  lift (p : ∀ i, B.cohomHom (f (s i)) (g (s i))) :
    (∀ i, Homogeneous 0 (p i)) →
    (∀ i j (x : A.cohomHom (s i) (s j)), G.mapCohomology x ⋄ p i = p j ⋄ F.mapCohomology x) →
    ∃ u : Transformation F G, ∀ i, u.app (s i) = p i
  detectsIso (u : Transformation F G) : (∀ i, IsInvertible (u.app (s i))) → IsIso u

namespace DeterminedOn

theorem detectedOnCohomology (h : DeterminedOn F G s) :
    DetectedOnCohomology F.bimodule G.bimodule :=
  detectedOnCohomology_iff.mpr fun u v k => h.ext u v fun _ => k _

theorem liftsAndDetects (h : DeterminedOn F F s) : MarkedDG.CoherentEnd F.markedMap :=
  (MarkedDG.coherentEnd_marked F).mpr ⟨h.liftsCones, h.detectedOnCohomology⟩

theorem comparison (h : DeterminedOn F G s)
    (p : ∀ i, CohomologyIso B (f (s i)) (g (s i)))
    (n : ∀ i j (x : A.cohomHom (s i) (s j)), G.mapCohomology x ⋄ (p i).val =
        (p j).val ⋄ F.mapCohomology x) :
    ∃ t, MarkedDG.Comparison F.markedMap G.markedMap t ∧ ∀ i, t (s i) = ArrowUnit.ofIso (p i) := by
  obtain ⟨u, hu⟩ := h.lift _ (fun i => (p i).degree) n
  have := h.detectsIso u fun i => by rw [hu]; exact ⟨_,(p i).inverse_laws⟩
  refine ⟨_, u.comparison, fun i => ?_⟩
  exact congrArg ArrowUnit.ofIso (CohomologyIso.unique (hu i))

theorem of_pre {P : QuasiFunctor C A s} (ff : P.FullyFaithful) (gen : A.bundled.Generates s)
    (h : DeterminedOn (P.compose F) (P.compose G) id) :
    DeterminedOn F G s where
  liftsCones := (ff.liftsCones_prepend gen ..).mp h.liftsCones
  ext u v e := (ff.pre_bijective gen).injective (h.ext _ _ fun i => by
    rw [Transformation.pre_app, Transformation.pre_app, e])
  lift p g n := by
    obtain ⟨v,hv⟩ := h.lift p g fun i j x => by rw [compose_h,compose_h]; exact n _ _ _
    obtain ⟨u, rfl⟩ := (ff.pre_bijective gen).surjective v
    exact ⟨u, fun i => by rw [← Transformation.pre_app u P]; exact hv i⟩
  detectsIso u e := ff.iso_of_pre gen u (h.detectsIso _ fun _ => by
    rw [Transformation.pre_app]; exact e _)

end DeterminedOn
end QuasiFunctor

end

end OAI.CategoryTheory.BigradedDG.Morita

/-!
## Purity implies measurement

Assume a family of generators of the source with cohomology of arrows between them supported
on nonpositive weights, and cross-arrows between images of generators supported on
nonnegative weights.
-/

namespace OAI.CategoryTheory

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open DG
open _root_.CategoryTheory Functor Category
open Function (Bijective Surjective Injective)
open OAI.Algebra.BigradedComplex BigradedDG

variable {I J K : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
  {C : Morita.IndexedCategory K}
 {f g h : I → J} {F : Morita.QuasiFunctor A B f} {G : Morita.QuasiFunctor A B g}
   {H : Morita.QuasiFunctor A B h}

namespace BigradedDG.Morita.RightAdjoint
open DG.DerivedHom DG.MoritaObj.Coherence
attribute [local irreducible] Bimodule.comp l mateRight
variable (d : RightAdjoint F)

private def chart (G : QuasiFunctor A B g) (i j : I) :
    CohomologyMap (B.homComplex (f j) (g i)) ((G.bimodule ⊚ d.bimodule).c i j) :=
  (CohomologyMap.atRight (G.bimodule.insertPair d.bimodule ..) (d.generator_gr j)).comp
    (CohomologyMap.atLeft (G.bimodule.pairRight ..) (G.degree_mark i))

private lemma chart_bij (G : QuasiFunctor A B g) (i j) :
    Bijective (d.chart G i j) :=
  (d.enter_bij G.bimodule i j).comp (G.universal i (f j))

private lemma chart_eq (G : QuasiFunctor A B g) (i j) (p) :
    d.chart G i j p = (G.mark i ◁ p) ⋈ d.generator j := rfl

private lemma chart_left (G : QuasiFunctor A B g) {i j k} (x : A.cohomHom i k) (p) :
    d.chart G k j (G.mapCohomology x ⋄ p) = x ▷ d.chart G i j p := by
  rw [chart_eq, chart_eq, barPairing_leftAction, ← rightAction_assoc, G.lift_mark, actions_commute]

private lemma chart_right (G : QuasiFunctor A B g) {i j k} (x : A.cohomHom k j) (p) :
    d.chart G i k (p ⋄ F.mapCohomology x) = d.chart G i j p ◁ x := by
  rw [chart_eq, chart_eq, barPairing_rightAction, ← rightAction_assoc, barPairing_balance,
      d.generator_turn]

private def mateEquiv : F.Transformation G ≃ DerivedHom A.diagonal (G.bimodule ⊚ d.bimodule) :=
  Equiv.trans (l F.bimodule).homFromEquiv.symm d.mateRight

private lemma mateEquiv_at (u : F.Transformation G) (i j : I) (x : A.diagonal.cohomology i j) :
    fiberH (d.mateEquiv u) x = d.chart G i j (G.mapCohomology (show A.cohomHom j i from x) ⋄ u.app
        j) := by
  change fiberH (d.mateRight ((l F.bimodule).hom ≫ u)) x = _
  rw [mateRight_h, fiberH_comp, fiberH_l]
  change u.fiberH ((show A.cohomHom j i from x) ▷ F.mark j) ⋈ _ = _
  rw [chart_left, chart_eq, barPairing_leftAction, fiberH_leftAct, u.act]

include d
private theorem measure (w : Height)
    (small : ∀ i j, w.Nonpositive (A.homComplex i j))
    (big : ∀ i j, w.CohomologyNonnegative (B.homComplex (f i) (g j))) :
    QuasiFunctor.DeterminedOn F G id := by
  have b : w.NonpositiveCategories A A := ⟨small, small⟩
  have lo : w.NonpositiveBimodule A.diagonal := fun i j => small j i
  have hi (i j) := (big j i).of_bijective _ (d.chart_bij G i j)
  refine ⟨?_, ?_, ?_, fun u => u.isIso⟩
  · exact (d.liftsCones (b.lifts_diagrams lo hi)).iso (l F.bimodule) (Iso.refl _)
  · dsimp only [id]; intro u v e
    apply d.mateEquiv.injective
    apply b.determined_by_cohomology lo hi
    intro i j x
    rw [mateEquiv_at, mateEquiv_at, e j]
  · dsimp only [id]; intro p gp n
    let q (i j) : CohomologyMap (A.diagonal.c i j) ((G.bimodule ⊚ d.bimodule).c i j) :=
      (d.chart G i j).comp ((CohomologyMap.atRight (B.compPair ..) (gp j)).comp G.mapCohomology)
    have qx (i j) (x : A.cohomHom j i) : q i j x = d.chart G i j (G.mapCohomology x ⋄ p j) := rfl
    obtain ⟨v, hv⟩ := b.lift_cohomology_map lo hi q (by
      intro i k j a x
      change q k j (a ⋄ show A.cohomHom j i from x) = _
      rw [qx,qx,G.mapCohomology_mul,cohomComp_assoc,chart_left]) (by
      intro i j k x a
      change q i k ((show A.cohomHom j i from x) ⋄ a) = _
      rw [qx, qx, G.mapCohomology_mul, cohomComp_assoc, n, ← cohomComp_assoc, chart_right])
    obtain ⟨u, rfl⟩ := d.mateEquiv.surjective v
    refine ⟨u, fun i => ?_⟩
    have e := hv i i (show A.diagonal.cohomology i i from A.one i)
    rw [mateEquiv_at, qx] at e
    have ex : G.mapCohomology (A.one i) ⋄ u.app i = G.mapCohomology (A.one i) ⋄ p i :=
      (d.chart_bij G i i).injective e
    rw [G.mapCohomology_one, id_cohomComp, id_cohomComp] at ex
    exact ex

end BigradedDG.Morita.RightAdjoint

theorem BigradedDG.Morita.QuasiFunctor.determinedOn (w : Height) (F : Morita.QuasiFunctor A B f)
    (G : Morita.QuasiFunctor A B g)
    {s : K → I} (gen : A.bundled.Generates s)
    (small : ∀ i j, w.CohomologyNonpositive (A.homComplex (s i) (s j)))
    (big : ∀ i j, w.CohomologyNonnegative (B.homComplex (f (s i)) (g (s j)))) :
    DeterminedOn F G s := by
  let t : Morita.DGFunctor (w.truncateCategory (A.restrict s)) A :=
    { obj := s
      map := fun _ _ => (w.cut 0 _).inc
      map_comp := fun _ _ => rfl
      map_unit := fun _ => rfl }
  have ff : (Morita.toQuasiFunctor t).FullyFaithful := by
    intro i j
    rw [funext (Morita.toQuasiFunctor_cohomology t i j)]
    exact w.class_bij (X := A.homComplex (s i) (s j)) (fun d l x h => small i j d x h l)
  exact .of_pre ff gen
    (Morita.RightAdjoint.measure (Morita.QuasiFunctor.rightAdjointData _) w (fun _ _ => Height.nonpositive_cut) big)

theorem BigradedDG.Morita.QuasiFunctor.DeterminedOn.comparison_unique {s : K → I}
    (m : Morita.QuasiFunctor.DeterminedOn F G s)
    {p q : I → ArrowUnit B}
    (v : MarkedDG.Comparison F.markedMap G.markedMap p)
      (z : MarkedDG.Comparison F.markedMap G.markedMap q)
    (e : ∀ i, p (s i) = q (s i)) : p = q := by
  obtain ⟨t, _, ht⟩ := v.exists_trans
  obtain ⟨u, _, hu⟩ := z.exists_trans
  have d : t = u := m.ext _ _ fun i => ArrowMonoid.tag_inj (by rw [ht, hu, e])
  exact funext fun i => Units.ext (by rw [← ht, ← hu, d])

namespace DG.MarkedDG

variable {X Y : MarkedDG}

theorem coherentEnd_pure (w : Height) (a : X ⟶ Y) {s : K → X.Obj}
    (gen : X.dg.bundled.Generates s)
    (small : ∀ i j, w.CohomologyNonpositive (X.dg.homComplex (s i) (s j)))
    (big : ∀ i j, w.CohomologyNonnegative (Y.dg.homComplex (a.obj (s i)) (a.obj (s j)))) :
    CoherentEnd a := by
  induction a using induction with | named f F =>
  exact (F.determinedOn w F gen small big).liftsAndDetects

theorem comparison_pure (w : Height) (a b : X ⟶ Y) {s : K → X.Obj}
    (gen : X.dg.bundled.Generates s)
    (small : ∀ i j, w.CohomologyNonpositive (X.dg.homComplex (s i) (s j)))
    (big : ∀ i j, w.CohomologyNonnegative (Y.dg.homComplex (a.obj (s i)) (b.obj (s j))))
    (p : ∀ i, Morita.CohomologyIso Y.dg (a.obj (s i)) (b.obj (s i)))
    (n : ∀ i j (x : X.dg.cohomHom (s i) (s j)), b.map x ⋄ (p i).val = (p j).val ⋄ a.map x) :
    ∃! t, Comparison a b t ∧ ∀ i, t (s i) = ArrowUnit.ofIso (p i) := by
  induction a using induction with | named _ F =>
  induction b using induction with | named _ G =>
  have m := F.determinedOn w G gen small big
  obtain ⟨t, v, e⟩ := m.comparison p n
  exact ⟨t, ⟨v, e⟩, fun u hu => m.comparison_unique hu.1 v (fun i => (hu.2 i).trans (e i).symm)⟩

end DG.MarkedDG

end

end OAI.CategoryTheory
