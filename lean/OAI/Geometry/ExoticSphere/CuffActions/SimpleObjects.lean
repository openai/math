import OAI.Geometry.ExoticSphere.Annulus.BandComposition
import OAI.Geometry.ExoticSphere.Annulus.DisjointGenerators
import OAI.Geometry.ExoticSphere.CuffActions.CuffCategory
import OAI.Geometry.ExoticSphere.GeneratorComparison

/-!
Annular simple objects on disjoint cuffs determine words compatible with forgetting the phase.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace CuffActions
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Skein.EnhancedSewing AnnularWords Decomposition Pages.PlanarCurves PageResolution
  Annulus.BandDuality Annulus.SimpleObjects

variable {H : Morita.PerfectHulls} {R : PhasedCategories} {b : CylinderOps} {h : PhaseMode}

abbrev TripleWord (h : PhaseMode) := Fin 3 → Word h

abbrev blankTripleWord (h : PhaseMode) : TripleWord h := fun _ => .nil

abbrev weights (x : TripleWord h) : TripleWeight h := fun j => (x j).weightLabel

abbrev charge (i : TripleWeight h) : Fin 3 → ℤ := fun j => (i j).charge

abbrev tripleWeightErase (i : TripleWeight h) : TripleWeight .bare := fun j => (i j).erase

abbrev tripleWordErase (x : TripleWord h) : TripleWord .bare := fun j => (x j).erase

lemma charge_weights (x : TripleWord h) (j) : charge (weights x) j = (x j).weight :=
  Word.weightLabel_charge (x j)

lemma charge_erase (i : TripleWeight h) : charge (tripleWeightErase i) = charge i :=
  funext fun _ => HighestWeight.charge_erase _

variable {F : Skein.TangleOperad.PerfectAction H R}

lemma cuffPlacements_full : cuffPlacements.Full := cuffPlacements_total

section
variable {P : F.action.OperadLaws} (k : AnnularModelAt R b models h)

lemma lines (full : P.Full) (sec : ∀ x y, JetBounds.DiagonalSupport
      ((SurfaceCategory R h models.annulus).homComplex (k.words.obj x) (k.words.obj y))) :
    (cuffCategory H R h).PositiveGenerators (cuffSimple F k) :=
  DisjointPlacements.lines full h cuffPlacements cuffPlacements_full
    (fun _ => (k.simpleSystem H).simple) (fun _ => k.lines_simpleSystem H sec)

variable (P)
include P

lemma wordObject_blank :
    (cuffCategory H R h).Isomorphic (wordObject F k (blankTripleWord h)) (vacuum H R h) := by
  change (cuffCategory H R h).Isomorphic (cuffPlacements.on F.action h
      (fun _ => k.wordInHull H .nil)) _
  rw [AnnularModelAt.wordInHull, WordRealization.obj, ite_eq_left (by rfl)]
  exact cuffPlacements.on_vacuum (h := h) P

lemma cuffSimple_nil :
    (cuffCategory H R h).Isomorphic (cuffSimple F k (nilTripleWeight h)) (vacuum H R h) :=
  (cuffPlacements.preserves_equivalence (h := h) P (fun _ => (k.simpleSystem H).simple_nil)).trans
    (wordObject_blank P k)

lemma vacuum_flat : (cuffCategory H R h).GeneratedOnDiagonal (cuffSimple F k) (vacuum H R h) :=
  Morita.BundledCategory.GeneratedInDegrees.isomorphic (.self _ rfl) (cuffSimple_nil P k)

lemma iso_of_weights (x : TripleWord h) (small : ∀ j, (x j).n ≤ 1) :
    (cuffCategory H R h).Isomorphic (cuffSimple F k (weights x)) (wordObject F k x) :=
  cuffPlacements.preserves_equivalence (h := h) P fun j =>
    ((k.simpleSystem H).like_small _ (by rw [Word.weightLabel_n]; exact small j)).trans ((k.simpleSystem H).word_eq_power (x j))

def bipWordObject (x : TripleWord h) :
    (cuffCategory H R h).Biproduct
      (fun c : ∀ j, (x j).weightLabel.Summand => cuffSimple F k (fun j => (c j).tag))
      (wordObject F k x) :=
  (cuffPlacements.perfectMap P h).biproduct (fun j => (k.simpleSystem H).biproduct_obj (x j))

lemma cuffSimple_ret_wordObject (i : TripleWeight h) (x : TripleWord h)
    (money : charge i = charge (weights x))
    (big : ∀ j, (i j).symmetricDegree ≤ (x j).n) :
    Nonempty ((cuffCategory H R h).Retract (cuffSimple F k i) (wordObject F k x)) :=
  ⟨(cuffPlacements.perfectMap P h).ret (fun j => ((k.simpleSystem H).retract_of_obj _ _
    ((congrFun money j).trans (charge_weights x j)) (big j)).some)⟩

lemma exists_wordObject (i : TripleWeight h) :
    ∃ x : TripleWord h, charge (weights x) = charge i ∧
      Nonempty ((cuffCategory H R h).Retract (cuffSimple F k i) (wordObject F k x)) := by
  choose x n w using fun j => HighestWeight.exists_bigger_word (i j)
  have wt := funext fun j => (w j).trans (charge_weights x j).symm
  exact ⟨x, wt.symm, cuffSimple_ret_wordObject P k i x wt n⟩

end

abbrev forgetPhase (F : Skein.TangleOperad.PerfectAction H R) :
    cuffCategory H R .lifted ⥤ₕ cuffCategory H R .bare :=
  F.action.forgetPhase (.empty .lifted cuffCylinder)

lemma forgetPhase_cuffSimple (P : F.action.OperadLaws) (W : RowInvariance F)
    (l : AnnularModelAt R b models .lifted) (k : AnnularModelAt R b models .bare)
    (i : TripleWeight .lifted) :
    (cuffCategory H R .bare).Isomorphic ((CuffActions.forgetPhase F).obj (cuffSimple F l i))
      (cuffSimple F k (tripleWeightErase i)) :=
  (cuffPlacements.erase P _).trans (cuffPlacements.preserves_equivalence P fun j =>
    (l.simpleSystem H).follow_erase (k.simpleSystem H) (forgetAnnularPhase F) W.forgetPhase_fullyFaithful (W.erase l k) (i j))

lemma forgetPhase_wordObject (P : F.action.OperadLaws) (W : RowInvariance F)
    (l : AnnularModelAt R b models .lifted) (k : AnnularModelAt R b models .bare)
    (x : TripleWord .lifted) :
    (cuffCategory H R .bare).Isomorphic ((CuffActions.forgetPhase F).obj (wordObject F l x))
      (wordObject F k (tripleWordErase x)) :=
  (cuffPlacements.erase P _).trans (cuffPlacements.preserves_equivalence P fun j => W.erase l k
      (x j))

open Manifold.Gluing Manifold.Cutting OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc

lemma cuffCylinder_vanish (m : ℕ) (hm : m < 2) : Subsingleton (Hc cuffCylinder.inside.X m) := by
  change Subsingleton (Hc ((Fin 3 × Circle × Band) × Band) m)
  let e := Rounding.bandEquiv
  apply vanish_homeo (((Homeomorph.prodAssoc (Fin 3) Circle Band).symm.prodCongr
    (Homeomorph.refl Band)).trans ((Homeomorph.prodAssoc _ _ _).trans
    ((Homeomorph.prodComm _ _).trans ((e.prodCongr e).prodCongr (Homeomorph.refl _)))))
  exact vanish_vector_prod (by simpa [Module.finrank_prod] using hm)

lemma forgetPhase_ff (lf : F.action.ForgetFullyFaithful) :
    (CuffActions.forgetPhase F).underlying.FullyFaithful :=
  lf (.empty .lifted cuffCylinder) (cuffCylinder_vanish _ (by decide))
    (cuffCylinder_vanish _ (by decide))

end CuffActions

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace CuffActions
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Skein.EnhancedSewing AnnularWords Decomposition Pages.PlanarCurves PageResolution
  Annulus.BandDuality Annulus.SimpleObjects

open Manifold.Collars.InteriorCuts
open Skein.PhasedTangle (both InputPartition)

variable {H : Morita.PerfectHulls} {R : PhasedCategories} {F : Skein.TangleOperad.PerfectAction H R}
  {h : PhaseMode}

def append (x y : TripleWord h) : TripleWord h := fun i => (x i).append (y i)

lemma charge_append (x y : TripleWord h) :
    charge (weights (CuffActions.append x y)) = charge (weights x) + charge (weights y) := by
  funext i
  simp only [Pi.add_apply, charge_weights]
  exact Signs.weight_append ..

private lemma up : InputPartition (fun (b : Bool) (i : Fin 3) => (i, b)) := by
  constructor
  · rintro ⟨b, i⟩ ⟨c, j⟩ e; cases e; rfl
  · rintro ⟨i, b⟩; exact ⟨⟨b, i⟩, rfl⟩

private lemma across : InputPartition (fun (i : Fin 3) (b : Bool) => (i, b)) := by
  constructor
  · rintro ⟨i, b⟩ ⟨j, c⟩ e; cases e; rfl
  · rintro ⟨i, b⟩; exact ⟨⟨i, b⟩, rfl⟩

private lemma overlap :
    (join threeAnnuli .half).subst (L := fun _ => annulusSlab) up (fun _ => cuffPlacements) =
      cuffPlacements.subst across (fun _ => join models.annulus .half) := by
  refine (join threeAnnuli .half).subst_eq (L := fun _ => annulusSlab) up
    (fun _ => cuffPlacements) _ ?_
  intro b i
  rw [DisjointPlacements.e_subst cuffPlacements across]
  cases b <;> rfl

abbrev tensor (F : Skein.TangleOperad.PerfectAction H R) (x y : cuffCategory H R h) :
    cuffCategory H R h :=
  Annulus.BandDuality.stack F.action threeAnnuli (h := h) x y

variable {b : CylinderOps}

private lemma stack_pie (P : F.action.OperadLaws) (k : AnnularModelAt R b models h) (x y : Word h) :
    (annulusCategory H R h).Isomorphic (Annulus.BandDuality.stack F.action models.annulus (h := h)
        (k.wordInHull H x) (k.wordInHull H y))
      (k.wordInHull H (x.append y)) :=
  (stack_composeLabels P b (k.words.obj x) (k.words.obj y)).trans
    ⟨(k.tensorIso.app x y).map (annulusHull H R h).inclusionFunctor.underlying⟩

lemma tensor_wordObject (P : F.action.OperadLaws) (k : AnnularModelAt R b models h)
    (x y : TripleWord h) :
    (cuffCategory H R h).Isomorphic (CuffActions.tensor F (wordObject F k x) (wordObject F k y))
      (wordObject F k (CuffActions.append x y)) := by
  let z : Fin 3 × Bool → F.action.nil h annulusSlab :=
    fun t => (both (k.wordInHull H (x t.1)) (k.wordInHull H (y t.1)) : Bool → F.action.nil h annulusSlab) t.2
  have w :=
    (join threeAnnuli .half).on_subst (L := fun _ => annulusSlab) up (fun _ => cuffPlacements) P z
  rw [overlap] at w
  have e :
      (fun b => cuffPlacements.on F.action h (fun i => z (i, b))) = both (wordObject F k x)
        (wordObject F k y) :=
    funext (by rintro (_|_) <;> rfl)
  rw [e] at w
  refine w.symm.trans ((cuffPlacements.on_subst (L := fun _ => annulusSlab) across _ P z).trans ?_)
  exact cuffPlacements.preserves_equivalence P (h := h) (fun i => stack_pie P k (x i) (y i))

open Manifold.Gluing Manifold.Cutting Skein.FramedFamily
open scoped ContDiff

private lemma smooth_reflection (z) : SmoothAt openBand openBand reverseBand z := by
  have b :
      Manifold.Orientation.PreservesOrientation Manifold.Orientation.bandOrientation
        Manifold.Orientation.bandOrientation.neg reverseBand :=
    Manifold.Orientation.positive_band_val.neg.of_comp_left Subtype.val_injective
      (Manifold.Orientation.positive_band_val.comp (Manifold.Orientation.negative_real (f := Neg.neg) contDiff_id.neg
        (by intro x; simpa only [deriv_neg, deriv_id'', neg_lt_zero]
          using (zero_lt_one' ℝ))))
  exact LocalDiffeoAt.smoothAt (b.regular z)

private lemma d_bounce (z) (v : ℝ) : (derivAt openBand openBand reverseBand z v : ℝ) = -v := by
  have k :=
    (LocalDiffeoAt.smoothAt (Manifold.Orientation.positive_band_val.regular _)).d_comp
      (smooth_reflection z)
  let g := fun x : ℝ => -x
  have s : SmoothAt R R g z.val :=
    smoothAt_of_global (show ContDiff ℝ ∞ g from contDiff_id.neg).contMDiff _
  have q := s.d_comp (LocalDiffeoAt.smoothAt (Manifold.Orientation.positive_band_val.regular z))
  erw [d_band_val] at k q
  refine (DFunLike.congr_fun (k.symm.trans q) v).trans ?_
  change derivAt R R g z.val v = _
  have w : derivAt R R g z.val = fderiv ℝ g z.val := d_self ..
  rw [w]
  change fderiv ℝ g z.val v = _
  have a : HasDerivAt g (-1) z.val := (hasDerivAt_id' z.val).neg
  rw [fderiv_eq_smul_deriv, a.deriv, smul_eq_mul, mul_neg_one]

private abbrev rowFlip (x : Word .bare) : Word .bare :=
  Word.ofSigns ⟨x.n, fun i => !(x.sign i.rev)⟩

def cuffWordFlip (x : TripleWord .bare) : TripleWord .bare :=
  fun j => rowFlip (x j)

private lemma weight_flip (x : Word .bare) :
    (rowFlip x).weight = -x.weight := by
  change (∑ i : Fin x.n, chargeSign (!(x.sign i.rev))) = _
  rw [Signs.weight, ← Finset.sum_neg_distrib, ← Equiv.sum_comp Fin.revPerm
      (fun i => -chargeSign (x.sign i))]
  apply Finset.sum_congr rfl
  intro i _
  change _ = -chargeSign (x.sign i.rev)
  cases x.sign i.rev <;> rfl

lemma charge_flip (x : TripleWord .bare) :
    charge (weights (cuffWordFlip x)) = -charge (weights x) := by
  funext j
  simp only [charge_weights, Pi.neg_apply]
  exact weight_flip (x j)

open Skein.Cylinder

private abbrev flip := flipBand models.annulus

private lemma d_prod_apply {a b c e : ℕ} {A : OpenManifold a} {B : OpenManifold b}
    {C : OpenManifold c} {D : OpenManifold e}
    {f : A.X → C.X} {g : B.X → D.X} {p : A.X × B.X}
    (h : SmoothAt A C f p.1) (k : SmoothAt B D g p.2)
    (v : ModelSpace A) (w : ModelSpace B) :
    derivAt (A.prod B) (C.prod D) (Prod.map f g) p (v, w) =
      (derivAt A C f p.1 v, derivAt B D g p.2 w) := by
  have h' : SmoothAt (A.prod B) C (f ∘ Prod.fst) p := h.comp smoothAt_fst
  have k' : SmoothAt (A.prod B) D (g ∘ Prod.snd) p := k.comp smoothAt_snd
  have d := h'.d_pair k'
  rw [h.d_comp smoothAt_fst, k.d_comp smoothAt_snd, d_fst, d_snd] at d
  exact DFunLike.congr_fun d (v, w)

private lemma flip_d (p : annulusInterior.X) (v : smoothAnnulus.atlas.E) :
    derivAt smoothAnnulus smoothAnnulus flip p v = (v.1, -v.2) := by
  have e :=
    d_prod_apply (A := models.annulus.toOpenManifold) (p := p) smoothAt_id
      (smooth_reflection _) v.1 v.2
  erw [d_bounce, d_id] at e
  exact e

private lemma row_carded (b : CylinderOps) {x : Word .bare} {s}
    {y : BandLabel .bare models.annulus} (h : ParallelCircles x.toSigns s y.tangle.w) :
    RealizesRow (rowFlip x).toSigns (dualLabel b y).tangle.w := by
  have eq :
      (dualLabel b y).tangle.w = Skein.TangleCategory.pullFrame smoothAnnulus flip y.tangle.w :=
    congrArg Skein.PhasedTangle.Field.frame (underlyingFrame_dualLabel b y)
  rw [eq]
  refine ⟨fun i => reverseBand (s i.rev), .inr (.inl ⟨?_, ?_, ?_⟩)⟩
  · intro i j lt
    exact neg_lt_neg (show (s j.rev).val < (s i.rev).val from h.mono (Fin.rev_lt_rev.mpr lt))
  · ext p
    change -((Skein.TangleCategory.pullFrame smoothAnnulus flip y.tangle.w) p) ≠ 0 ↔ _
    refine (not_congr neg_eq_zero).trans ((flipBand_here p).supp_iff.trans ?_)
    erw [h.axis]
    change (∃ i : Fin x.n, ∃ z, flip p = ((z, 0), s i)) ↔
        ∃ i : Fin x.n, ∃ z, p = ((z, 0), reverseBand (s i.rev))
    constructor
    · rintro ⟨i, z, e⟩
      refine ⟨i.rev, z, ?_⟩
      rw [Fin.rev_rev]
      exact (flipBand_involutive (Y := models.annulus) p).symm.trans (congrArg flip e)

    · rintro ⟨i, z, rfl⟩
      exact ⟨i.rev, z, flipBand_involutive (Y := models.annulus) ((z, 0), s i.rev)⟩
  · intro i z v
    let r : annulusInterior.X := ((z, 0), s i.rev)
    change -(y.tangle.w (flip (flip r)) (derivAt smoothAnnulus smoothAnnulus flip (flip r) v) 0) =
      v.2 ∧
        -(y.tangle.w (flip (flip r)) (derivAt smoothAnnulus smoothAnnulus flip (flip r) v) 1) =
          if !(x.sign i.rev) then v.1.2 else -v.1.2
    rw [flip_d, show flip (flip r) = r from flipBand_involutive _,
      (h.form i.rev z _).1, (h.form i.rev z _).2]
    cases x.sign i.rev <;> simp

open Skein.PhasedTangle (gaugePull gaugePull_cancel)

private lemma read_cuffPlacements (y : Fin 3 → BandLabel .bare models.annulus) (j) :
    gaugePull smoothAnnulus (cuffPlacements.e j).f 1 (underlyingFrame (Y := threeAnnuli)
        (cuffPlacements.wire y)) = underlyingFrame (y j) := by
  have h := (cuffPlacements.op .bare).pull_insert (fun i => Skein.PhasedTangle.decoratedTangle (y i)) j
  rw [Skein.PhasedTangle.Insertion.gauges_one] at h
  exact h

private lemma back_cuffPlacements (b : CylinderOps) (y : Fin 3 → BandLabel .bare models.annulus) :
    dualLabel (Y := threeAnnuli) b (cuffPlacements.wire y) = cuffPlacements.wire
      (fun j => dualLabel b (y j)) := by
  apply underlyingFrame_inj
  funext p
  obtain ⟨j, z, rfl⟩ := cuffPlacements_total p
  have e (x) :
      LocalDiffeoAt smoothAnnulus cuffCylinder.inside.toOpenManifold (cuffPlacements.e j).f x :=
    (cuffPlacements.e j).preservesOrientation.regular x
  apply (gaugePull_cancel (g := 1) (e z).bij.2).mp
  rw [read_cuffPlacements, underlyingFrame_dualLabel, underlyingFrame_dualLabel,
      ← read_cuffPlacements]
  refine (pullField_comp (e z).smoothAt (flipBand_here (Y := threeAnnuli) _).smoothAt _).trans ?_
  exact (pullField_comp (flipBand_here (Y := models.annulus) z).smoothAt (e _).smoothAt _).symm

lemma wordObject_pair (P : F.action.OperadLaws) (k : AnnularModelAt R b models .bare)
    (W : RowInvariance F) (r : CylinderOps) (x : TripleWord .bare) :
    ∃ y : PhasedTangle (cuffBoundary .bare),
      (cuffCategory H R .bare).Isomorphic (wordObject F k x) (F.action.objectOfBasedTangle y) ∧
      (cuffCategory H R .bare).Isomorphic (F.action.objectOfBasedTangle
          (dualLabel (Y := threeAnnuli) r y)) (wordObject F k (cuffWordFlip x)) := by
  let z := fun j => k.words.obj (x j)
  refine ⟨cuffPlacements.wire z, cuffPlacements.actual P z, ?_⟩
  rw [back_cuffPlacements]
  refine (cuffPlacements.actual P (fun j => dualLabel r (z j))).symm.trans ?_
  exact cuffPlacements.preserves_equivalence P (h := .bare) (fun j => W.pie k _ _ (by
    obtain ⟨s, h⟩ := (straight_iff k.words).mp k.straight (x j)
    exact row_carded r h))

end CuffActions

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace CuffActions
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Skein.EnhancedSewing AnnularWords Decomposition Pages.PlanarCurves PageResolution
  Annulus.BandDuality Annulus.SimpleObjects

open OAI.CategoryTheory.BigradedDG.Morita.BundledCategory PageCuts

variable {H : Morita.PerfectHulls} {R : PhasedCategories} {b : CylinderOps} {n : ℕ}

structure CuffModel (F : Skein.TangleOperad.PerfectAction H R) (P : F.action.OperadLaws)
    (l : AnnularModelAt R b models .lifted) (k : AnnularModelAt R b models .bare)
    (L : PageSummands H R n) : Prop where
  full : P.Full
  rowInvariance : RowInvariance F
  forgetPhase_fullyFaithful : (CuffActions.forgetPhase F).underlying.FullyFaithful
  bare : (cuffCategory H R .bare).PositiveGenerators (cuffSimple F k)
  lit : (cuffCategory H R .lifted).PositiveGenerators (cuffSimple F l)
  top : (pageCategory H R n).PositiveGenerators L.top
  aligned : CompatibleAnnuli F k L
  placement_injective_at_one : PlacementInjectiveAtOne F P k

variable {S U T : Morita.BundledCategory} {p : S ⥤ₕ T} {x y : S}

def unital (p : S ⥤ₕ T) : CohomologyNatIso (p.after S.identity) p where
  app _ := .refl _ _
  naturality a := by
    rw [QuasiFunctor.after_h, identity_h]; exact .refl _

lemma tests_isomorphic (test : InjectiveAtOne p x y) {z w} (a : S.Isomorphic z x)
    (b : S.Isomorphic w y) :
    InjectiveAtOne p z w := by
  intro d u hu e h
  apply (a.some.transportHom_bijective b.some).injective
  rw [map_zero]
  apply test d _ ((a.some.transportHom b.some).map_degree hu) e
  have v := (a.some.transportHom_square b.some u).map p.underlying
  change Morita.CohomologyIso.Square _ _ (p.mapCohomology u) (p.mapCohomology _) at v
  rw [← v.transportHom, h, map_zero]

lemma tests_fellow {p' : S ⥤ₕ T} (f : CohomologyNatIso p p') (test : InjectiveAtOne p x y) :
    InjectiveAtOne p' x y := by
  intro d u hu e h
  rw [← (f.naturality u).transportHom] at h
  exact test d u hu e (((f.app x).transportHom_bijective (f.app y)).injective (by rw [h, map_zero]))

lemma tests_after {q : T ⥤ₕ U} (test : InjectiveAtOne p x y)
    (k : InjectiveAtOne q (p.obj x) (p.obj y)) :
    InjectiveAtOne (q.after p) x y := by
  intro d u hu e h
  rw [QuasiFunctor.after_h] at h
  exact test d u hu e (k d _ (p.mapCohomology.map_degree hu) e h)

lemma tests_inj (inj : Function.Injective (p.mapCohomology (x := x) (y := y))) :
    InjectiveAtOne p x y :=
  fun _ _ _ _ h => inj (by rw [h, map_zero])

lemma tests_of_after {q : T ⥤ₕ U} (test : InjectiveAtOne (q.after p) x y) :
    InjectiveAtOne p x y :=
  fun d u g e h => test d u g e (by rw [QuasiFunctor.after_h, h, map_zero])

lemma rays_obj {I : Type} {xs : I → S} (f : S ⥤ₕ T) (ff : f.underlying.FullyFaithful)
    (r : S.PositiveFamily xs) :
    T.PositiveFamily (fun i => f.obj (xs i)) :=
  r.of_image (fun _ _ => f.mapCohomology) (fun _ _ => ff ..) (fun _ => f.h_one _)

lemma rays_of_obj {I : Type} {xs : I → S} (f : S ⥤ₕ T) (ff : f.underlying.FullyFaithful)
    (r : T.PositiveFamily (fun i => f.obj (xs i))) : S.PositiveFamily xs :=
  r.of_image (fun _ _ => f.mapCohomology.inv (ff ..)) (fun _ _ => f.mapCohomology.inv_bijective _)
    (fun i =>
    (ff ..).injective (by rw [f.mapCohomology.apply_inv,f.h_one]))

lemma gap_rays {I : Type} {xs : I → S}
    (r : S.PositiveFamily xs) (s : T.PositiveFamily (fun i => p.obj (xs i)))
    {i j} (test : InjectiveAtOne p (xs i) (xs j)) :
    Morita.ConeBound 1 (p.mapCohomology (x := xs i) (y := xs j)) where
  inj := by
    intro d h u g e
    rcases h.eq_or_lt with h|h
    · exact test d u g h e
    by_contra ne
    obtain ⟨_,l|⟨rfl,rfl⟩⟩ := r.diagonal i j d u g ne
    · omega
    obtain ⟨c, rfl⟩ := r.scalar i u g
    rw [map_smul, p.h_one] at e
    have z := (smul_eq_zero.mp e).resolve_right (s.nonzero i)
    exact ne (by rw [z, zero_smul])
  surj := by
    intro d h u g
    by_cases ne : u = 0
    · exact ⟨0, .zero, by rw [map_zero, ne]⟩
    obtain ⟨_,l|⟨rfl,rfl⟩⟩ := s.diagonal i j d u g ne
    · omega
    obtain ⟨c, rfl⟩ := s.scalar i u g
    exact ⟨c • S.one _, Morita.Homogeneous.smul _
        (S.underlying.one_degree _), by rw [map_smul, p.h_one]⟩

end CuffActions

end

end OAI.Geometry.ExoticSphere
