import OAI.Geometry.Skein.WeightedTangle.InputLifting
import OAI.Geometry.Skein.WeightedTangle.LiftedTerms.Realization

/-!
Compatible comparisons of enhanced and underlying operations assemble into a realization on enhanced
terms and arrows.
-/

namespace OAI.Geometry.Skein.WeightedTangle.LiftedTerms

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily

open TangleCategory (Frame support pullFrame)
open _root_.CategoryTheory OAI.CategoryTheory.DG PortAction Realization

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

open EnhancedComparison OAI.CategoryTheory.DG.BarGluing OAI.CategoryTheory.DG.CoherentSections
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

universe w w'
variable {A : OrdinaryTheory} {T : TwistedTheory A} {G : BareTheory} {R : DenseEmbedding G A}
    {S : SectionSystem.{w} SiteContexts} {Y : SectionSystem.{w'} EnhancedInputs}
variable {n m : ℕ} {c : EnhancedBoundary} {x : Fin n → EnhancedBoundary}
  {y : Fin m → EnhancedBoundary}

abbrev bareSites (x : Fin n → EnhancedBoundary) := fun i => (x i).profile

abbrev bundleInputs (x : Fin n → EnhancedBoundary) : EnhancedInputs := ⟨n, x⟩

abbrev singletonInput (c : EnhancedBoundary) : EnhancedInputs := bundleInputs (fun _ : Fin 1 => c)

abbrev castListLit (V : ∀ i, EnhancedOp y (x i)) (h : DisjointSupports fun i => (V i).used) :
    bundleInputs y ⟶ bundleInputs x := ⟨V, h⟩

namespace EnhancedOp
variable (W : EnhancedOp x c)

abbrev forgetWeights : StationaryOp (bareSites x) c.profile := W.forgetOnIndices

abbrev singletonOp : bundleInputs x ⟶ singletonInput c :=
  castListLit (x := fun _ : Fin 1 => c) (fun _ => W) (fun _ _ _ _ _ => Subsingleton.elim ..)

lemma forgetWeights_singletonOp : forgetfulFunctor.map W.singletonOp = W.forgetWeights.arrow := rfl

lemma forgetWeights_var (i) : (var x i).forgetWeights = .var _ i := forgetOnIndices_var x i

lemma x_applyToLifts (a : ∀ i, MarkedLift T (x i).boundary) :
    (W.applyToLifts a).x = W.forgetWeights.join (fun i => (a i).x) := rfl

lemma marks_applyToLifts (a : ∀ i, MarkedLift T (x i).boundary) :
    (W.applyToLifts a).marks = ⋃ i : W.used, PlacedLift.post (W.leg i.prop) '' (a i).marks := rfl

lemma var_applyToLifts (i) (a : ∀ i, MarkedLift T (x i).boundary) :
    (var x i).applyToLifts a = a i := by
  refine MarkedLift.ext rfl ?_ ?_
  · rw [x_applyToLifts, forgetWeights_var, StationaryOp.var_join]
  · let k : (var x i).used := ⟨i, rfl⟩
    let : Unique (var x i).used := ⟨⟨k⟩, fun j => Subtype.ext j.prop⟩
    have one (f : (var x i).used → Set (PlacedLift T (x i).chamber)) : (⋃ j, f j) = f k :=
      subset_antisymm (iUnion_subset fun j => (congrArg f (Subsingleton.elim j k)).le) (subset_iUnion ..)
    rw [marks_applyToLifts, one]
    exact image_id _

variable (V : ∀ i, EnhancedOp y (x i)) (h)

lemma forgetWeights_sub :
    (W.sub V h).forgetWeights = W.forgetWeights.sub (fun i => (V i).forgetWeights) h :=
  W.forgetOnIndices_sub V h

lemma singletonOp_sub : (W.sub V h).singletonOp = castListLit V h ≫ W.singletonOp := rfl

lemma sub_applyToLifts (a : ∀ j, MarkedLift T (y j).boundary) :
    (W.sub V h).applyToLifts a = W.applyToLifts (fun i => (V i).applyToLifts a) := by
  refine MarkedLift.ext rfl ?_ ?_
  · rw [x_applyToLifts, x_applyToLifts, forgetWeights_sub, StationaryOp.sub_join]
    rfl
  · rw [marks_applyToLifts, marks_applyToLifts]
    simp only [marks_applyToLifts, image_iUnion, image_image]

    let index : (Σ i : W.used, (V i).used) → (W.sub V h).used := fun p =>
      ⟨p.2.val, W.in_sub V h p.1.prop p.2.prop⟩
    have sur : Surjective index := by
      rintro ⟨j, d⟩
      obtain ⟨i, m, n⟩ := (W.mem_sub V h).mp d
      exact ⟨⟨⟨i, m⟩, ⟨j, n⟩⟩, rfl⟩
    rw [← sur.iUnion_comp, iUnion_sigma]
    refine iUnion_congr fun i => iUnion_congr fun j => ?_
    change PlacedLift.post ((W.sub V h).leg (W.in_sub V h i.prop j.prop)) '' _ = _
    rw [leg_sub]
    rfl

end EnhancedOp

abbrev pick (x : Fin n → EnhancedBoundary) (i) : bundleInputs x ⟶ singletonInput (x i) :=
  (EnhancedOp.var x i).singletonOp

lemma forgetWeights_pick (i) : forgetfulFunctor.map (pick x i) = slotAt (bareSites x) i := by
  rw [pick, EnhancedOp.forgetWeights_singletonOp, EnhancedOp.forgetWeights_var]

lemma pick_cast (V : ∀ i, EnhancedOp y (x i)) (h) (i) :
    castListLit V h ≫ pick x i = (V i).singletonOp :=
  TermContext.hom_ext fun _ => SubstitutionSystem.var_sub (x := bundleInputs x)
    (y := bundleInputs y) i V h

abbrev enhancedCategory (Y : SectionSystem.{w'} EnhancedInputs) (c : EnhancedBoundary) :=
  Y.dgFiber (singletonInput c)

abbrev castVal (Y : SectionSystem.{w'} EnhancedInputs) (e : Y.LiftedObject (bundleInputs x)) (i) :=
  Y.objectVal (Y.push e (pick x i))

structure ComparisonSpan (T : TwistedTheory A) (S : SectionSystem.{w} SiteContexts)
    (Y : SectionSystem.{w'} EnhancedInputs) where
  forgetful : SystemMap false forgetfulFunctor Y S
  evaluation : TermEvaluation S T.labels
  opEvaluation : OperationEvaluation evaluation False

namespace ComparisonSpan
variable (L : ComparisonSpan T S Y)

abbrev forgetfulMap (c : EnhancedBoundary) : enhancedCategory Y c ⟶ categoryAt S c.profile :=
  L.forgetful.app (singletonInput c)

structure View (c : EnhancedBoundary) where
  markedLift : MarkedLift T c.boundary
  seed : (enhancedCategory Y c).Obj
  comparison : BundledGrassmannHom (categoryAt S c.profile)
  isIso : IsoFromTo comparison ((L.forgetfulMap c).obj seed) (L.evaluation.eval markedLift.x)

lemma View.ext {a b : L.View c} (s : a.markedLift = b.markedLift)
    (v : a.seed = b.seed) (p : a.comparison = b.comparison) : a = b := by
  cases a; cases b; cases s; cases v; cases p; rfl

def Corresponds (a b : L.View c) (m : BundledGrassmannHom (categoryAt S c.profile)) : Prop :=
  ∃ v : BundledGrassmannHom (enhancedCategory Y c), v.src = a.seed ∧ v.dst = b.seed ∧
    CommSquare (v.map (L.forgetfulMap c)) m a.comparison b.comparison

abbrev Close (a b : L.View c) : Prop := L.Corresponds a b (.one a.comparison.dst)

structure Rel (a b : L.View c) : Prop where
  markedLift : a.markedLift = b.markedLift
  fwd : L.Close a b
  bwd : L.Close b a

lemma close_refl (a : L.View c) : L.Close a a :=
  ⟨.one _, rfl, rfl, by rw [BundledGrassmannHom.map_one, ← a.isIso.src]; exact CommSquare.identity _⟩

lemma Close.trans {a b d : L.View c} (p : L.Close a b) (q : L.Close b d) :
    L.Close a d := by
  obtain ⟨v, s, t, k⟩ := p
  obtain ⟨w, u, r, l⟩ := q
  exact ⟨v.compTotal w, s, r, by rw [BundledGrassmannHom.map_compTotal _ (t.trans u.symm)]; exact CommutesAtSource.trans k l⟩

lemma equiv : Equivalence (L.Rel (c := c)) :=
  ⟨fun a => ⟨rfl, L.close_refl a, L.close_refl a⟩,
   fun p => ⟨p.markedLift.symm, p.bwd, p.fwd⟩,
   fun p q => ⟨p.markedLift.trans q.markedLift, Close.trans _ p.fwd q.fwd, Close.trans _ q.bwd p.bwd⟩⟩

def HasInputs (e : Y.LiftedObject (bundleInputs x)) (a : ∀ i, L.View (x i)) : Prop :=
  ∀ i, castVal Y e i = (a i).seed

lemma hasInputs (a : ∀ i, L.View (x i)) : ∃ e, L.HasInputs e a :=
  Y.liftObjects_along (bundleInputs x).singleton (bundleInputs x).singleton_bijective
    (fun i => (a i).seed)

abbrev toBare (e : Y.LiftedObject (bundleInputs x)) : S.LiftedObject (inputContext (bareSites x)) :=
  L.forgetful.castLiftedObject e

lemma item (e : Y.LiftedObject (bundleInputs x)) (p : bundleInputs x ⟶ singletonInput c) :
    S.objectVal (S.push (L.toBare e) (forgetfulFunctor.map p)) =
      (L.forgetfulMap c).obj (Y.objectVal (Y.push e p)) :=
  (congrArg S.objectVal (L.forgetful.cast_push e p).symm).trans (L.forgetful.cast_objectVal _)

lemma arrowVal_forgetful_send (s : Y.LiftedArrow (bundleInputs x)) (p : bundleInputs x ⟶ singletonInput c) :
    S.arrowVal (S.send (L.forgetful.castLiftedArrow s) (forgetfulFunctor.map p)) =
      (Y.arrowVal (Y.send s p)).map (L.forgetfulMap c) :=
  (congrArg S.arrowVal (L.forgetful.cast_send s p).symm).trans (L.forgetful.cast_arrowVal _)

lemma slotHom_forgetful (s : Y.LiftedArrow (bundleInputs x)) (i) :
    slotHom S (L.forgetful.castLiftedArrow s) i =
      (Y.arrowVal (Y.send s (pick x i))).map (L.forgetfulMap (x i)) := by
  rw [slotHom, ← forgetWeights_pick]
  exact L.arrowVal_forgetful_send ..

variable {a b : ∀ i, L.View (x i)} {e e' : Y.LiftedObject (bundleInputs x)}

lemma up (h : L.HasInputs e a) :
    L.evaluation.Up False (fun i => (a i).markedLift.x) (L.toBare e)
      (fun i => (a i).comparison) where
  hasFiniteFibers i := (a i).markedLift.x.hasFiniteFibers_false
  leg i := by
    rw [slotVal, ← forgetWeights_pick, L.item, show Y.objectVal _ = _ from h i]
    exact (a i).isIso

variable (W : EnhancedOp x c)

def showAt (h : L.HasInputs e a) : L.View c where
  markedLift := W.applyToLifts fun i => (a i).markedLift
  seed := Y.objectVal (Y.push e W.singletonOp)
  comparison := L.opEvaluation.opIso W.forgetWeights _ (L.toBare e) (fun i => (a i).comparison)
  isIso := by
    rw [W.x_applyToLifts, ← L.item, EnhancedOp.forgetWeights_singletonOp]
    exact L.opEvaluation.isoFromTo W.forgetWeights (L.up h)

lemma showAt_var (h : L.HasInputs e a) (i) :
    L.showAt (.var x i) h = a i := by
  apply View.ext L (EnhancedOp.var_applyToLifts i (fun j => (a j).markedLift)) (h i)
  simp only [showAt, EnhancedOp.forgetWeights_var]
  exact L.opEvaluation.var i (L.up h)

lemma hasInputs_showAt (V : ∀ i, EnhancedOp y (x i)) (k)
    {d : Y.LiftedObject (bundleInputs y)} {z} (h : L.HasInputs d z) :
    L.HasInputs (Y.push d (castListLit V k)) (fun i => L.showAt (V i) h) := by
  intro i
  rw [castVal, ← Y.push_comp, pick_cast]
  rfl

lemma showAt_sub (V : ∀ i, EnhancedOp y (x i)) (k)
    {d : Y.LiftedObject (bundleInputs y)} {z} (h : L.HasInputs d z) :
    L.showAt (W.sub V k) h = L.showAt W (L.hasInputs_showAt V k h) := by
  apply View.ext L (W.sub_applyToLifts V k (fun j => (z j).markedLift))
  · simp only [showAt, W.singletonOp_sub, Y.push_comp]
  · simp only [showAt, W.forgetWeights_sub, EnhancedOp.x_applyToLifts, toBare,
        L.forgetful.cast_push]
    exact L.opEvaluation.sub W.forgetWeights (fun i => (V i).forgetWeights) k (L.up h)

lemma showAt_corresponds (h : L.HasInputs e a) (k : L.HasInputs e' b)
    (slot : ∀ i, BundledGrassmannHom (categoryAt S (x i).profile)) {z : BundledGrassmannHom
        (categoryAt S c.profile)}
    (g : ∀ i, L.Corresponds (a i) (b i) (slot i))
    (rule : ∀ s : S.LiftedArrow (inputContext (bareSites x)),
      S.src s = L.toBare e → S.dst s = L.toBare e' →
      (∀ i, CommSquare (slotHom S s i) (slot i) (a i).comparison (b i).comparison) →
      CommSquare (S.arrowVal (S.send s W.forgetWeights.arrow)) z (L.showAt W h).comparison (L.showAt W k).comparison) :
    L.Corresponds (L.showAt W h) (L.showAt W k) z := by
  choose v sv tv gv using g
  obtain ⟨t, src, dst, n⟩ :=
    Y.liftArrows_along (bundleInputs x).singleton (bundleInputs x).singleton_bijective e e' v
      (fun i => (sv i).trans (h i).symm)
      (fun i => (tv i).trans (k i).symm)
  refine ⟨Y.arrowVal (Y.send t W.singletonOp), ?_, ?_, ?_⟩
  · rw [Y.leg_src, src]; rfl
  · rw [Y.leg_dst, dst]; rfl
  rw [← L.arrowVal_forgetful_send, W.forgetWeights_singletonOp]
  exact rule _ ((L.forgetful.cast_src t).trans (congrArg _ src))
    ((L.forgetful.cast_dst t).trans (congrArg _ dst))
    (fun i => by rw [L.slotHom_forgetful, show Y.arrowVal (Y.send t (pick x i)) = _ from n i]; exact gv i)

lemma showAt_close (h : L.HasInputs e a) (k : L.HasInputs e' b)
    (r : ∀ i, (a i).markedLift = (b i).markedLift) (g : ∀ i, L.Close (a i) (b i)) :
    L.Close (L.showAt W h) (L.showAt W k) := by
  apply L.showAt_corresponds W h k _ g
  intro s p q l
  change CommutesAtSource _ _ _
  have atEq : (fun i => (b i).markedLift.x) = fun i => (a i).markedLift.x := by
    funext i; rw [r]
  simp only [showAt, atEq, ← p, ← q]
  exact L.opEvaluation.stable W.forgetWeights s (by rw [p]; exact L.up h) (by rw [q, ←atEq]; exact L.up k) l

lemma showAt_rel (h : L.HasInputs e a) (k : L.HasInputs e' b) (r : ∀ i, L.Rel (a i) (b i)) :
    L.Rel (L.showAt W h) (L.showAt W k) where
  markedLift := congrArg W.applyToLifts (funext fun i => (r i).markedLift)
  fwd := L.showAt_close W h k (fun i => (r i).markedLift) (fun i => (r i).fwd)
  bwd := L.showAt_close W k h (fun i => (r i).markedLift.symm) (fun i => (r i).bwd)

def showMarkedLift (a : ∀ i, L.View (x i)) : L.View c :=
  L.showAt W (L.hasInputs a).choose_spec

lemma show_rel (h : L.HasInputs e a) : L.Rel (L.showMarkedLift W a) (L.showAt W h) :=
  L.showAt_rel W _ _ (fun _ => L.equiv.refl _)

def model : Model T where
  X := L.View
  markedLift := View.markedLift
  rel := L.Rel
  equiv := L.equiv
  related := Rel.markedLift
  evaluate := L.showMarkedLift
  respectsEvaluation _ _ := rfl
  vary W _ _ r := L.showAt_rel W _ _ r
  var i a := by rw [showMarkedLift,L.showAt_var]; exact L.equiv.refl _
  sub W V k a := by
    rw [showMarkedLift, L.showAt_sub]
    exact L.equiv.symm (L.show_rel W _)

lemma showAt_move {D : ContextAction L.evaluation.interpretation} (valid : L.opEvaluation.Valid D)
    (h : L.HasInputs e a) (k : L.HasInputs e' b) (i : W.used)
    (rest : ∀ j : Fin n, j ≠ i.val → a j = b j)
    (z : GrassmannH (L.evaluation.interpretation.complex (a i).markedLift.x (b i).markedLift.x))
    (m : L.Corresponds (a i) (b i)
      (BundledGrassmannHom.put (x := L.evaluation.eval (a i).markedLift.x) (y := L.evaluation.eval (b i).markedLift.x) z)) :
    let A := W.partialSubstitution (fun j => (a j).markedLift) i
    L.Corresponds (L.showAt W h) (L.showAt W k)
      (BundledGrassmannHom.put (x := L.evaluation.eval (A.fill (a i).markedLift.x))
          (y := L.evaluation.eval (A.fill (b i).markedLift.x))
        (GrassmannH.map (D.act (x:=(a i).markedLift.x) (y:=(b i).markedLift.x) A) z)) := by
  let slot := update (fun j => BundledGrassmannHom.one (a j).comparison.dst) i.val
    (BundledGrassmannHom.put (x := L.evaluation.eval (a i).markedLift.x) (y := L.evaluation.eval (b i).markedLift.x) z)

  apply L.showAt_corresponds W h k slot
  · intro j
    unfold slot
    by_cases hj : j = i.val
    · subst j; rw [update_self]; exact m
    rw [update_of_ne hj, ← rest j hj]
    exact L.close_refl _
  intro s p q l
  simp only [showAt, ← p, ← q]
  exact valid W.forgetWeights (x := fun j => (a j).markedLift.x) (y := fun j => (b j).markedLift.x)
    i (fun j h => by rw [rest j h]) s
    (by rw [p]; exact L.up h) (by rw [q]; exact L.up k)
    (fun j ne => by simpa only [slot, update_of_ne ne] using l j)
    z (by simpa only [slot, update_self] using l i.val)

end ComparisonSpan

end

end OAI.Geometry.Skein.WeightedTangle.LiftedTerms

namespace OAI.Geometry.Skein.WeightedTangle.LiftedTerms

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily

open TangleCategory (Frame support pullFrame)
open _root_.CategoryTheory OAI.CategoryTheory.DG PortAction Realization

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

open EnhancedComparison OAI.CategoryTheory.DG.BarGluing OAI.CategoryTheory.DG.CoherentSections
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

universe w w'
variable {A : OrdinaryTheory} {T : TwistedTheory A} {G : BareTheory} {R : DenseEmbedding G A}
    {S : SectionSystem.{w} SiteContexts} {Y : SectionSystem.{w'} EnhancedInputs}
variable {n m : ℕ} {c : EnhancedBoundary} {x : Fin n → EnhancedBoundary}
  {y : Fin m → EnhancedBoundary}

open scoped OAI.CategoryTheory.DG.GrassmannH
set_option backward.isDefEq.lazyProjDelta false

section
variable {J K : DGCat} {a b d : J.Obj}

abbrev transfer (f : J ⟶ K) :
    Morita.CohomologyMap (J.bundled.homComplex a b) (K.bundled.homComplex (f.obj a) (f.obj b)) :=
  .ofMap (Grassmann.viaHom f a b)

lemma transfer_mul (f : J ⟶ K) (u : BarGluing.DGHom J a b) (v : BarGluing.DGHom J b d) :
    transfer f (v ⋄ u) = transfer f v ⋄ transfer f u := by
  obtain ⟨_, _, rfl⟩ := (J.homComplex ..).surj u
  obtain ⟨_, _, rfl⟩ := (J.homComplex ..).surj v
  unfold transfer Morita.IndexedCategory.mul
  rw [Pairing.H_cl]

  erw [mapH_cl, mapH_cl, mapH_cl, Pairing.H_cl]
  exact Cochain.cl_congr _ (DGCat.on_mul f rfl rfl rfl ..)

lemma transfer_surj (f : J ⟶ K) (h : DGCat.QuasiFullyFaithful f) (a b : J.Obj) :
    Surjective (transfer (a := a) (b := b) f) :=
  ((GrassmannH.map_bij _).mp (BundledGrassmannHom.via_bij h a b)).2

end

namespace ComparisonSpan
variable (L : ComparisonSpan T S Y)
variable (a b d : L.View c)

abbrev seedArrow := (enhancedCategory Y c).bundled.cohomology a.seed b.seed

def pass : Morita.CohomologyMap ((enhancedCategory Y c).bundled.homComplex a.seed b.seed)
    (L.evaluation.interpretation.complex a.markedLift.x b.markedLift.x) :=
  (Morita.CohomologyMap.atRight (Morita.IndexedCategory.compPair ..) a.isIso.iso.inv_degree).comp
    ((Morita.CohomologyMap.atLeft (Morita.IndexedCategory.compPair ..) b.isIso.gr).comp
        (transfer (L.forgetfulMap c)))

lemma pass_apply (u) :
    L.pass a b u = (b.isIso.val ⋄ transfer (L.forgetfulMap c) u) ⋄ a.isIso.iso.inv := rfl

lemma pass_mul (u : L.seedArrow a b) (v : L.seedArrow b d) :
    L.pass a d (v ⋄ u) = L.pass b d v ⋄ L.pass a b u := by
  rw [pass_apply, pass_apply, pass_apply, transfer_mul]
  simp only [Morita.cohomComp_assoc]
  rw [← Morita.cohomComp_assoc b.isIso.iso.inv, show b.isIso.iso.inv ⋄ b.isIso.val =
      _ from b.isIso.iso.inverse_laws.2,
    Morita.id_cohomComp]

lemma pass_surj (h : DGCat.QuasiFullyFaithful (L.forgetfulMap c)) : Surjective (L.pass a b) := by
  intro u
  obtain ⟨v, e⟩ := transfer_surj _ h a.seed b.seed (b.isIso.iso.inv ⋄ u ⋄ a.isIso.val)
  exact ⟨v, by
    rw [pass_apply, e, ← Morita.cohomComp_assoc b.isIso.val, show b.isIso.val ⋄ b.isIso.iso.inv =
        _ from b.isIso.iso.inverse_laws.1,
      Morita.id_cohomComp, Morita.cohomComp_assoc, show a.isIso.val ⋄ a.isIso.iso.inv = _ from a.isIso.iso.inverse_laws.1, Morita.cohomComp_id]⟩

abbrev bundleHom (x y : ClosedTerm T.labels True c.profile)
    (m : GrassmannH (L.evaluation.interpretation.complex x y)) :
    BundledGrassmannHom (categoryAt S c.profile) :=
  BundledGrassmannHom.put (x := L.evaluation.eval x) (y := L.evaluation.eval y) m

lemma bundleHom_pass (v : GrassmannHomH (enhancedCategory Y c) a.seed b.seed) :
    L.bundleHom a.markedLift.x b.markedLift.x (GrassmannH.map (L.pass a b) v) =
      (inverseOrSelf a.comparison).compTotal (((BundledGrassmannHom.put v).map
            (L.forgetfulMap c)).compTotal b.comparison) := by
  conv_rhs =>
    rw [← a.isIso.symm.plain_val, ← b.isIso.plain_val, BundledGrassmannHom.map_put,
      BundledGrassmannHom.plain, BundledGrassmannHom.plain, BundledGrassmannHom.put_compTotal, BundledGrassmannHom.put_compTotal]
  apply congrArg BundledGrassmannHom.put
  rw [pass, GrassmannH.map_comp, GrassmannH.map_comp,
      ← GrassmannH.post_pure_left _ b.isIso.gr, ← GrassmannH.post_pure_right _ _ a.isIso.iso.inv_degree]
  rfl

lemma pass_corresponds (v : GrassmannHomH (enhancedCategory Y c) a.seed b.seed) :
    L.Corresponds a b (L.bundleHom _ _ (GrassmannH.map (L.pass a b) v)) := by
  obtain ⟨z, p⟩ :=
    CommSquare.fill_bottom (u := ((BundledGrassmannHom.put v).map (L.forgetfulMap c)))
    a.isIso.invertible a.isIso.src b.isIso.src
  rw [bundleHom_pass, ← p.bottom_formula a.isIso.invertible]
  exact ⟨_, rfl, rfl, p⟩

lemma corresponds_pass (u : GrassmannH (L.evaluation.interpretation.complex a.markedLift.x
        b.markedLift.x))
    (h : L.Corresponds a b (L.bundleHom _ _ u)) :
    ∃ v, GrassmannH.map (L.pass a b) v = u := by
  obtain ⟨w, s, t, p⟩ := h
  exact ⟨w.asHom s t,
    BundledGrassmannHom.put_injective (by
      change L.bundleHom _ _ _ = L.bundleHom _ _ _
      rw [bundleHom_pass, BundledGrassmannHom.put_asHom]
      exact (p.bottom_formula a.isIso.invertible).symm)⟩

def label (u : Arrow L.evaluation.interpretation c.profile) (i : Grassmann.Support) :
    BundledGrassmannHom (categoryAt S c.profile) :=
  L.bundleHom _ _ (Grassmann.monomial i u.val)

def IsLifted (u : Arrow L.evaluation.interpretation c.profile) : Prop :=
  ∃ v, u = L.evaluation.interpretation.arrow a.markedLift.x b.markedLift.x (L.pass a b v)

lemma isLifted_label (u) (h : L.IsLifted a b u) (i) :
    L.Corresponds a b (L.label u i) := by
  obtain ⟨v, rfl⟩ := h
  change L.Corresponds a b (L.bundleHom _ _ (Grassmann.monomial i (L.pass a b v)))
  rw [← GrassmannH.map_monomial]
  exact L.pass_corresponds ..

open OAI.CategoryTheory.DG.Grassmann in
lemma image_dot (u : L.evaluation.interpretation.homology a.markedLift.x b.markedLift.x)
    (h : ∀ i, L.Corresponds a b (L.bundleHom _ _ (Grassmann.monomial i u))) :
    u ∈ range (L.pass a b) := by
  have atTag i : ∃ v, L.pass a b v = parityProj i u := by
    obtain ⟨v, e⟩ := L.corresponds_pass a b _ (h i)
    exact ⟨coeff i v, (congrArg (coeff i) e).trans (by rw [coeff_monomial, ite_eq_left rfl])⟩
  obtain ⟨v, e⟩ := atTag ∅
  obtain ⟨w, f⟩ := atTag {0}
  refine ⟨v+w, ?_⟩
  rw [_root_.map_add, e, f, parityProj_apply, parityProj_apply, paritySign_empty,
      paritySign_singleton]
  module

lemma of_label (u : Arrow L.evaluation.interpretation c.profile)
    (s : u.src = a.markedLift.x) (t : u.tgt = b.markedLift.x)
    (h : ∀ i, L.Corresponds a b (L.label u i)) :
    L.IsLifted a b u := by
  obtain ⟨x, y, z⟩ := u
  cases s; cases t
  obtain ⟨v, e⟩ := L.image_dot a b z h
  exact ⟨v, congrArg (L.evaluation.interpretation.arrow _ _) e.symm⟩

lemma point_image {x y : ClosedTerm T.labels True c.profile} (e : x = y) :
    ∃ u : L.evaluation.interpretation.homology x y,
      L.evaluation.interpretation.idArrow x = L.evaluation.interpretation.arrow x y u ∧
      ∃ z : GrassmannH (L.evaluation.interpretation.complex x y),
        L.bundleHom _ _ z = .one (L.evaluation.eval x) ∧ Grassmann.coeff ∅ z = u := by
  cases e
  exact ⟨_, rfl, GrassmannH.pure (L.evaluation.interpretation.one x), rfl,
      GrassmannH.coeff_pure_zero (Morita.IndexedCategory.one_degree ..)⟩

lemma isLifted_related (p : L.Rel a b) :
    L.IsLifted a b (L.evaluation.interpretation.idArrow a.markedLift.x) := by
  obtain ⟨u, e, z, k, f⟩ :=
    L.point_image (show a.markedLift.x = b.markedLift.x by rw [p.markedLift])
  obtain ⟨v, w⟩ := L.corresponds_pass a b z (by rw [k, ← a.isIso.dst]; exact p.fwd)
  exact ⟨Grassmann.coeff ∅ v, e.trans (congrArg _ ((congrArg (Grassmann.coeff ∅) w).trans f).symm)⟩

lemma isLifted_mul {u v} (p : L.IsLifted a b u) (q : L.IsLifted b d v) :
    L.IsLifted a d (v * u) := by
  obtain ⟨u, rfl⟩ := p
  obtain ⟨v, rfl⟩ := q
  exact ⟨v ⋄ u, by rw [pass_mul, Interpretation.arrow_mul]⟩

lemma isLifted_ff (h : DGCat.QuasiFullyFaithful (L.forgetfulMap c)) (u) :
    L.IsLifted a b (L.evaluation.interpretation.arrow a.markedLift.x b.markedLift.x u) := by
  obtain ⟨v, rfl⟩ := L.pass_surj a b h u
  exact ⟨v, rfl⟩

lemma isLifted_show {D : ContextAction L.evaluation.interpretation} (valid : L.opEvaluation.Valid D)
    (W : EnhancedOp x c) (a b : ∀ i, L.View (x i)) (i : W.used)
    (rest : ∀ j : Fin n, j ≠ i.val → a j = b j)
    {u} (p : L.IsLifted (a i) (b i) u) :
    L.IsLifted (L.showMarkedLift W a) (L.showMarkedLift W b)
      (D.applyContext (W.partialSubstitution (fun j => (a j).markedLift) i) u) := by
  obtain ⟨v, rfl⟩ := id p
  apply L.of_label
  · exact W.fill_partialSubstitution _ i
  · exact W.forgetWeights.partialContext_fill (fun j => (a j).markedLift.x)
      (fun j => (b j).markedLift.x) i
      (fun j ne => by rw [rest j ne])
  intro k
  let A := W.partialSubstitution (fun j => (a j).markedLift) i
  change L.Corresponds _ _ (L.bundleHom _ _ (Grassmann.monomial k (D.act A (L.pass (a i) (b i) v))))
  rw [← GrassmannH.map_monomial]
  exact L.showAt_move W valid _ _ i rest _ (L.isLifted_label _ _ _ p k)

end ComparisonSpan

namespace Model
variable (F : Model T)

def picked : F.Generators where
  basis {c} a := ∃ (z : Lift T c.boundary) (p : ∃ b, F.markedLift b = .seed z), a = p.choose
  elementary := by
    rintro c _ ⟨z, p, rfl⟩
    rw [p.choose_spec]; rfl
  unique := by
    rintro c _ _ ⟨z, p, rfl⟩ ⟨z', p', rfl⟩ e
    rw [p.choose_spec, p'.choose_spec] at e
    cases show z = z' from e
    exact F.equiv.refl _

lemma picked_covers (z : Lift T c.boundary) (p : ∃ b, F.markedLift b = .seed z) :
    ∃ a, F.picked.basis a ∧ F.markedLift a = .seed z :=
  ⟨_, ⟨z, p, rfl⟩, p.choose_spec⟩

end Model

namespace ComparisonSpan
variable (L : ComparisonSpan T S Y)

def emptyEntry : Y.LiftedObject (bundleInputs zero) :=
  (L.hasInputs (x := zero) (fun i => Fin.elim0 i)).choose

def nullary (w : DecoratedTangle c.boundary) : L.View c :=
  L.model.nullary w

lemma blank_markedLift (w : DecoratedTangle c.boundary) : (L.nullary w).markedLift = .actual T w :=
  form_nullaryOp w (fun i => (Fin.elim0 i : L.View (zero i)).markedLift)

def actual (w : DecoratedTangle c.boundary) : L.View c :=
  { L.nullary w with
    markedLift := .actual T w
    isIso := by rw [← L.blank_markedLift]; exact (L.nullary w).isIso }

lemma actual_eq (w : DecoratedTangle c.boundary) : L.actual w = L.nullary w :=
  View.ext L (L.blank_markedLift w).symm rfl rfl

lemma actual_comparison (w : DecoratedTangle c.boundary) :
    (L.actual w).comparison =
      L.opEvaluation.opIso (nullaryOp w).forgetWeights (fun i => Fin.elim0 i)
        (L.toBare L.emptyEntry) (fun i => Fin.elim0 i) := by
  change L.opEvaluation.opIso _ _ _ _ = _
  congr 1 <;> funext i <;> exact Fin.elim0 i

def HasReducingLifts (D : ForgetfulTheory G) : Prop :=
  ∀ {c : EnhancedBoundary} (z : Lift T c.boundary), D.FF c.boundary → z.ReducesToTangle →
    ∃ u, Nonempty ((categoryAt S c.profile).bundled.Iso
      ((L.forgetfulMap c).obj u) (L.evaluation.eval z.x))

def FullyFaithful (D : ForgetfulTheory G) : Prop :=
  ∀ (c : EnhancedBoundary), D.FF c.boundary → DGCat.QuasiFullyFaithful (L.forgetfulMap c)

end ComparisonSpan

structure EvaluationComparison (T : TwistedTheory A) (E : TermEvaluation S T.labels)
    (Wh : ContextAction E.interpretation) where
  map {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} {x y : ClosedTerm T.labels True s} :
    Morita.CohomologyMap (T.integral.complex x y) (E.interpretation.complex x y)
  map_one {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} (x : ClosedTerm T.labels True s) :
    map (T.integral.one x) = E.interpretation.one x
  map_mul {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} {x y z : ClosedTerm T.labels True s}
    (u : T.integral.homology y z) (v : T.integral.homology x y) : map (u ⋄ v) = map u ⋄ map v

  act {M N : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} {t : WeightedTangle.Site N} (B : Context T.labels True t s)
    {x y : ClosedTerm T.labels True t} (u : T.integral.homology x y) :
    map ((T.action false).act B u) = Wh.act B (map u)

namespace ComparisonSpan
variable (L : ComparisonSpan T S Y) {Wh : ContextAction L.evaluation.interpretation}
  (t : EvaluationComparison T L.evaluation Wh)
variable {D : ForgetfulTheory G} {H : LaurentExpansion R T}

def PreservesExpansion (D : ForgetfulTheory G) (H : LaurentExpansion R T) : Prop :=
  ∀ {c : EnhancedBoundary} {x y : DecoratedTangle c.boundary}
    (v : L.seedArrow (L.actual x) (L.actual y)) (f : T.integralHom x.forget y.forget),
    t.map f = L.pass (L.actual x) (L.actual y) v →
      ∀ n, H.expand (T.localizeHom f) n ∈ range (D.map (a := x) (b := y))

def overArrow {s : WeightedTangle.Site M} (u : Arrow T.integral s) :
    Arrow L.evaluation.interpretation s :=
  L.evaluation.interpretation.arrow u.src u.tgt (t.map u.val)

lemma route {a b : L.View c} {u} (p : L.IsLifted a b (L.overArrow t u)) :
    ∃ f, u = T.integral.arrow a.markedLift.x b.markedLift.x f := by
  obtain ⟨x, y, f⟩ := u
  obtain ⟨v, e⟩ := p
  obtain rfl : x = _ := congrArg Arrow.src e
  obtain rfl : y = _ := congrArg Arrow.tgt e
  exact ⟨_, rfl⟩

def enhancedRealization (valid : L.opEvaluation.Valid Wh) (anchors : L.HasReducingLifts D)
    (strong : L.FullyFaithful D)
    (peeks : L.PreservesExpansion t D H) :
    EnhancedRealization D H where
  model := L.model
  generators := L.model.picked
  anchor z ff fits := by
    obtain ⟨u, ⟨i⟩⟩ := anchors z ff fits
    exact L.model.picked_covers z ⟨⟨.seed z, u, _, IsoFromTo.of_iso i⟩, rfl⟩
  follow a b u := L.IsLifted a b (L.overArrow t u)
  route := L.route t
  ff a b h f := L.isLifted_ff a b (strong _ h) (t.map f)
  comp := by
    intro c a b d u v p q
    obtain ⟨f, rfl⟩ := L.route t p
    obtain ⟨g, rfl⟩ := L.route t q
    rw [← Interpretation.arrow_mul]
    change L.IsLifted a d (L.evaluation.interpretation.arrow _ _ (t.map (g ⋄ f)))
    rw [t.map_mul, Interpretation.arrow_mul]
    exact L.isLifted_mul a b d p q
  related := by
    intro c a b r
    change L.IsLifted a b (L.evaluation.interpretation.arrow _ _ (t.map (T.integral.one _)))
    rw [t.map_one]
    exact L.isLifted_related a b r
  slot W a b i rest u p := by
    change L.IsLifted _ _ (L.evaluation.interpretation.arrow _ _
        (t.map ((T.action false).act _ u.val)))
    rw [t.act]
    exact L.isLifted_show valid W a b i rest p
  reads := by
    intro c x y f p
    change L.IsLifted (L.nullary x) (L.nullary y) _ at p
    rw [← L.actual_eq, ← L.actual_eq] at p
    obtain ⟨v, e⟩ := p
    exact peeks v f (Interpretation.arrow_injective _ _ e)

end ComparisonSpan

end

end OAI.Geometry.Skein.WeightedTangle.LiftedTerms
