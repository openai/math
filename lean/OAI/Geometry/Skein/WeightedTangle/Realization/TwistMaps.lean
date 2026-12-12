import OAI.Geometry.Skein.WeightedTangle.Realization.Reduction

/-!
Maps of potential diagrams induce functors between their twists. Their comparison isomorphisms
respect reversal and scaling.
-/

namespace OAI.Geometry.Skein.WeightedTangle.Realization.Twisting

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.lazyProjDelta false

open Manifold.Gluing Set Function FramedFamily
open PhasedTangle hiding CompatibleAt ordinaryUnary

open _root_.CategoryTheory OAI.CategoryTheory.DG
open OAI.CategoryTheory.DG.BarGluing
open OAI.CategoryTheory.DG.CoherentSections hiding Component

set_option maxHeartbeats 10000

universe w w' w''
variable {P Q : Topology.Prism} {M N : Manifold.Collars.CollaredPiece 2} {s : Site M}
    {n : ℕ} {L : Fin n → Manifold.Collars.CollaredPiece 2} {t : ∀ i, Site (L i)}

open Category OAI.CategoryTheory.DG.SimplicialCurvature OAI.CategoryTheory.BigradedDG.Curved
  SpatialAlgebra
attribute [local instance] DGCat.relativeDK
variable {G H : GlobalDiagram .bare} {d : MoritaRealization G} {e : MoritaRealization H}

variable {K : TwistData d} {K' : TwistData e} {r : Bool}
    {u g : SiteTransformation} {w : LabelAction u d.labelFamily e.labelFamily}
      {v : LabelAction g K.labels K'.labels}

namespace TwistMaps

variable {J : WithPotential ⥤ WithPotential} {R : TwistComparison (variance r) J}
    (f : TwistedSystem.Map r g.move R K.twistDiagram K'.twistDiagram)

def send (x : K.labels s) : K'.labels (g.site s) where
  underlying := imageVal f.sourceMap x.underlying
  twisted := imageVal f.twistMap x.twisted
  eq := by
    have h₁ :=
      TwistTransformation.cross K.twistDiagram.reduction K'.twistDiagram.reduction f.twistMap
        f.baseMap f.reduction_square x.twisted
    have h₂ :=
      TwistTransformation.cross K.twistDiagram.lift K'.twistDiagram.lift f.sourceMap f.baseMap
        f.lift_square x.underlying
    exact h₁.symm.trans ((congrArg (imageVal f.baseMap) x.eq).trans h₂)

lemma twice (e : g.compose .forgetWeights = SiteTransformation.forgetWeights.compose u) :
    g.compose doubled = doubled.compose u := by
  unfold doubled; rw [SiteTransformation.forgetWeights_forgetWeights, e]

lemma compose_left_unit {A B : DGCat} (f : A ⟶ (variance r).obj B) :
    HEq (compVariance false r (𝟙 A) f) f := by
  cases r <;> exact HEq.rfl

lemma compose_right_unit {A B : DGCat} (f : A ⟶ (variance r).obj B) :
    HEq (compVariance r false f (𝟙 B)) f := by
  cases r <;> exact HEq.rfl

lemma labelActionEq {X Y : Labels} (p : LabelAction g X Y) (q : LabelAction u X Y)
    (e : g = u) (l : ∀ {M : Manifold.Collars.CollaredPiece 2} {s : Site M} (x : X s),
      HEq (p.label x) (q.label x)) :
    p.termMap = q.termMap := by
  cases e; rw [eq_of_heq (p.hext q rfl l)]

lemma sewing
    (a : SystemMap r g.move d.evaluator e.evaluator)
    (b : SystemMap r u.move d.evaluator e.evaluator)
    (n : PreservesSplitting a) (n' : PreservesSplitting b)
    (q : g.compose .forgetWeights = SiteTransformation.forgetWeights.compose u)
    (pair : ∀ x : SiteContexts, HEq (a.app x) (b.app (doubled.move.obj x))) :
    HEq (a.comp K'.forgetWeights) (K.forgetWeights.comp b) := by
  have z (x : SiteContexts) :
      HEq ((a.comp K'.forgetWeights).app x) ((K.forgetWeights.comp b).app x) :=
    (compose_right_unit (a.app x)).trans ((pair x).trans (compose_left_unit (b.app (doubled.move.obj x))).symm)
  have l : g.move ⋙ doubled.move = doubled.move ⋙ u.move :=
    by rw [← SiteTransformation.move_then,← SiteTransformation.move_then,twice q]
  cases r <;> exact PreservesSplitting.hExt (PreservesSplitting.comp n K'.respectsCuts) (PreservesSplitting.comp K.respectsCuts n') l z

def twistTransformation (A : UnderlyingTransformation d e r w)
    (n : PreservesSplitting f.sourceMap) (n' : PreservesSplitting A.c)
    (q : g.compose .forgetWeights = SiteTransformation.forgetWeights.compose u)
    (pair : ∀ x : SiteContexts, HEq (f.sourceMap.app x) (A.c.app (doubled.move.obj x)))
    (stamp : ∀ {M : Manifold.Collars.CollaredPiece 2} {s : Site M} (x : K.labels s), v.label x =
        send f x)
    (h : ∀ {M : Manifold.Collars.CollaredPiece 2} {s : Site M} (x : K.labels s),
      HEq (v.label x).underlying (w.label (s := s.forgetWeights) x.underlying)) :
    TwistTransformation A K K' v where
  underlying := f.sourceMap
  ambient := f.baseMap
  twisted := f.twistMap
  lift_square := f.lift_square
  red_square := f.reduction_square
  siteTransformation := twice q
  labelAction := LabelAction.hext _ _ (twice q) (fun x => h x)
  comp_reduction := sewing f.sourceMap A.c n n' q pair
  termMap := labelActionEq (v.compose K'.forgetfulLabels.labelAction) (K.forgetfulLabels.labelAction.compose w) q h
  nCompatibleLabels x := by rw [stamp]; rfl
  twistedCompatibleLabels x := by rw [stamp]; rfl

section

/-! Covariant horizontal arrows over no geometric change. -/

variable {u : G ⟶ H} {c : SystemMap false SiteTransformation.id.move d.evaluator e.evaluator}

def baseTransformation (l : OrdinaryComparison d e u c) :
    UnderlyingTransformation d e false (d.labels e.toRealizationHypotheses u).labelAction where
  c := c
  compatibleEvaluationMap := ⟨l.transformation, l.onAtom⟩
  unrestrictedTransport := l.transportMap.restrictedMap False
  shows {M s x y} z := by
    refine ⟨e.underlying.bundledHom (s := s) _ _ (GrassmannH.map (l.transportMap.map (x := x)
            (y := y)) z), ?_, HEq.rfl⟩
    unfold CompatibleEvaluationMap.Corresponds imageHom
    rw [l.aligned]
    exact l.naturality z

abbrev TwistedMap (K : TwistData d) (K' : TwistData e) :=
  TwistedSystem.Map false SiteTransformation.id.move .identity K.twistDiagram K'.twistDiagram

def labels (f : TwistedMap K K') : LabelMap K.labels K'.labels :=
  ⟨send f⟩

lemma labels_n (f : TwistedMap K K') (l : OrdinaryComparison d e u f.sourceMap) (x : K.labels s) :
    ((labels f).send x).underlying = (d.labels e.toRealizationHypotheses u).send
      (s := s.forgetWeights) x.underlying := by
  change (f.sourceMap.app (oneSite s)).obj x.underlying = _
  rw [l.aligned]; rfl

def mapTransformation (f : TwistedMap K K') (l : OrdinaryComparison d e u f.sourceMap)
    (n : PreservesSplitting f.sourceMap) :
    TwistTransformation (baseTransformation l) K K' (labels f).labelAction :=
  twistTransformation f (baseTransformation l) n n rfl
    (fun x => by
      change HEq _ (f.sourceMap.app _)
      rw [l.aligned, l.aligned]
      rfl)
    (fun _ => rfl)
    (fun x => heq_of_eq (labels_n f l x))

end

section

variable {m : Mirror G} {c : SystemMap true (SiteTransformation.minus.compose .forgetWeights).move
    d.evaluator d.evaluator}

def reflectionTransformation (l : OppositeEquivalence d m c) :
    UnderlyingTransformation d d true (d.reflectLabelAction m) where
  c := c
  compatibleEvaluationMap := ⟨l.transformation, l.onAtom⟩
  unrestrictedTransport := l.transportMap.restrictedMap False
  shows {M s x y} z := by
    refine ⟨d.underlying.chooseOppositeBundledHom true (a := s.minus.forgetWeights) _ _
      (GrassmannH.map (l.transportMap.map (x := x) (y := y)) z), ?_, HEq.rfl⟩
    unfold CompatibleEvaluationMap.Corresponds imageHom
    rw [l.aligned]
    exact l.naturality z

abbrev TwistedOpposite (K : TwistData d) :=
  TwistedSystem.Map true SiteTransformation.minus.move .opposite K.twistDiagram K.twistDiagram

def oppositeLabels (f : TwistedOpposite K) : OppositeLabels K.labels K.labels := ⟨send f⟩

def reflectionLift (l : OppositeEquivalence d m c) (n' : PreservesSplitting c)
    (f : TwistedOpposite K) (n : PreservesSplitting f.sourceMap)
    (i : ∀ x, f.sourceMap.app x = m.component (project.totalMap.obj x)) :
    TwistTransformation (reflectionTransformation l) K K (oppositeLabels f).labelAction :=
  twistTransformation f (reflectionTransformation l) n n'
    SiteTransformation.forgetWeights_minus_forgetWeights.symm
    (fun x => by
      change HEq _ (c.app _)
      rw [i, l.aligned]
      rfl)
    (fun _ => rfl)
    (by
      intro M s x
      change HEq ((f.sourceMap.app (oneSite s)).obj x.underlying) _
      rw [i]
      rfl)

end

def idTransformation (d : MoritaRealization G) :
    UnderlyingTransformation d d false (.id d.labelFamily) where
  c := .refl _
  compatibleEvaluationMap := .refl _
  unrestrictedTransport := (TransportMap.id d.theory.transport).restrictedMap False
  shows {M s x y} z := by
    refine ⟨d.underlying.bundledHom (s := s) x y (GrassmannH.map
          (CategoryTheory.BigradedDG.Morita.CohomologyMap.id _) z), ?_, HEq.rfl⟩
    unfold CompatibleEvaluationMap.Corresponds
    change CommSquare ((d.underlying.bundledHom (s := s) x y z).map (𝟙 _)) _ _ _
    rw [BundledGrassmannHom.map_id, GrassmannH.map_id]
    exact CommSquare.verticalId _

lemma reflectionLiftRespectsCuts (d : MoritaRealization G) :
    PreservesSplitting (idTransformation d).c := by
  exact @preservesSplitting_refl _ _ _ _ d.fuel

abbrev TwistedScaling (k : ℝ) (h : 0 < k) (ζ : ℂˣ) (K : TwistData d) :=
  TwistedSystem.Map false (SiteTransformation.reweighting (.scale k h)).move
    (.scale ζ) K.twistDiagram K.twistDiagram

variable {k : ℝ} {h : 0 < k} {ζ : ℂˣ}

def key (f : TwistedScaling k h ζ K) : (Reweighting.scale k h).LabelAction K.labels K.labels :=
  ⟨send f, Reweighting.scale_inj h⟩

def scaleTransformation (f : TwistedScaling k h ζ K) (n : PreservesSplitting f.sourceMap)
    (i : ∀ x, f.sourceMap.app x = 𝟙 _) :
    TwistTransformation (idTransformation d) K K (key f).labelAction :=
  twistTransformation f (idTransformation d) n (reflectionLiftRespectsCuts d)
    (SiteTransformation.reweighting_forgetWeights _)
    (fun _ => by rw [i]; rfl)
    (fun _ => rfl)
    (by
      intro M s x
      change HEq ((f.sourceMap.app (oneSite s)).obj x.underlying) _
      rw [i]
      rfl)

end TwistMaps

end

end OAI.Geometry.Skein.WeightedTangle.Realization.Twisting

namespace OAI.Geometry.Skein.WeightedTangle.Realization.Twisting

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.lazyProjDelta false

open Manifold.Gluing Set Function FramedFamily
open PhasedTangle hiding CompatibleAt ordinaryUnary

open _root_.CategoryTheory OAI.CategoryTheory.DG
open OAI.CategoryTheory.DG.BarGluing
open OAI.CategoryTheory.DG.CoherentSections hiding Component

set_option maxHeartbeats 10000

universe w w' w''
variable {P Q : Topology.Prism} {M N : Manifold.Collars.CollaredPiece 2} {s : Site M}
    {n : ℕ} {L : Fin n → Manifold.Collars.CollaredPiece 2} {t : ∀ i, Site (L i)}

open Category OAI.CategoryTheory.DG.SimplicialCurvature OAI.CategoryTheory.BigradedDG.Curved
  SpatialAlgebra
attribute [local instance] DGCat.relativeDK
variable {G H : GlobalDiagram .bare} {d : MoritaRealization G} {e : MoritaRealization H}

variable {K : TwistData d} {K' : TwistData e} {r : Bool}
    {u g : SiteTransformation} {w : LabelAction u d.labelFamily e.labelFamily}
      {v : LabelAction g K.labels K'.labels}

section
variable {X Y : Labels} {C : Interpretation X} {E : Interpretation Y}
    {F : TermMap X Y True} (p : InterpretationMap C E F)
    {x x' y y' : ClosedTerm X True s}

def carryIso (i : C.iso x y) :
    E.iso (F.mapRegular x) (F.mapRegular y) where
  val := p.map (x := x) (y := y) i.val
  inv := p.map (x := y) (y := x) i.inv
  degree := p.map.map_degree i.degree
  inv_degree := p.map.map_degree i.inv_degree
  inverse_laws := by
    rw [CategoryTheory.BigradedDG.Morita.AreInverses, ← p.map_mul, ← p.map_mul, i.inverse_laws.1,
        i.inverse_laws.2]
    exact ⟨p.map_one y, p.map_one x⟩

lemma bijective_on_terms (hit : LabelSurjective C)
    (ff : ∀ x y : ClosedTerm X True s, x.HasFiniteFibers True → y.HasFiniteFibers True →
      Bijective (p.map (x := x) (y := y)))
    (x y : ClosedTerm X True s) : Bijective (p.map (x := x) (y := y)) := by
  obtain ⟨m, ⟨i⟩⟩ := hit s (C.eval x)
  obtain ⟨n, ⟨j⟩⟩ := hit s (C.eval y)
  apply (Bijective.of_comp_iff _ (i.pre_bijective _)).mp
  apply ((carryIso p i).square_bijective (carryIso p j)
    (g := p.map (x := .atom X m) (y := .atom X n) ∘
      (fun h => j.val ⋄ h)) ?_).mpr
  · exact (ff _ _ (.atom m) (.atom n)).comp (j.post_bijective _)
  · intro h
    change p.map (x := y) (y := .atom X n) j.val ⋄
      p.map (x := x) (y := y) (h ⋄ i.val) = _ ⋄ p.map (x := x) (y := .atom X m) i.val
    rw [← p.map_mul, ← CategoryTheory.BigradedDG.Morita.cohomComp_assoc]
    exact p.map_mul (x := x) (y := .atom X m) (z := .atom X n) _ _

def Central (S : CategoryTheory.BigradedDG.Morita.BundledCategory) (b : ∀ x, S.cohomology x x) :
    Prop :=
  ∀ x y (u : S.cohomology x y), CategoryTheory.BigradedDG.Morita.Homogeneous 0 u → b y ⋄ u = u ⋄ b x

lemma map_power_on_finite (hit : LabelSurjective C) (a : ∀ x : ClosedTerm X True s, C.homology x x)
    (b : ∀ x, (E.category (F.site s)).cohomology x x)
    (src : ∀ x y (u : C.homology x y), a y ⋄ u = u ⋄ a x)
    (dst : Central _ b)
    (pay : ∀ x, x.HasFiniteFibers True → p.map (x := x) (y := x) (a x) =
        b (E.eval (F.mapRegular x)))
    (x : ClosedTerm X True s) : p.map (x := x) (y := x) (a x) = b (E.eval (F.mapRegular x)) := by
  obtain ⟨m, ⟨i⟩⟩ := hit s (C.eval x)
  apply ((carryIso p i).post_bijective _).injective
  symm
  exact (dst _ _ _ (carryIso p i).degree).symm.trans (by
    change _ ⋄ p.map (x := x) (y := .atom X m) i.val = _
    rw [← pay _ (.atom m), ← p.map_mul, src, p.map_mul (y := x)]
    rfl)

end

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

namespace LiftedTransformation
variable {a : EvaluationLift K} {b : EvaluationLift K'}
    {x y : ClosedTerm K.labels True s}

def Square {D : DGCat} {x x' y y' : D.Obj} {L : Cochain}
    (i : D.bundled.Iso x x') (j : D.bundled.Iso y y')
    (f : Morita.CohomologyMap L (D.bundled.homComplex x y)) (g : Morita.CohomologyMap L
        (D.bundled.homComplex x' y')) : Prop :=
  ∀ z, g z ⋄ i.val = j.val ⋄ f z

lemma square {A : UnderlyingTransformation d e false w}
    {c : SystemMap false g.move K.twistDiagram.twistSystem K'.twistDiagram.twistSystem}
    (p : LiftedTransformation A a b c v) (hx : x.HasFiniteFibers True)
      (hy : y.HasFiniteFibers True) :
    Square (p.compatibleEvaluationMap.isoFromTo hx).iso (p.compatibleEvaluationMap.isoFromTo hy).iso
      (mapOnHomology (c.app (oneSite s)) (x := a.twistedEvaluation.eval x)
          (y := a.twistedEvaluation.eval y)) (p.inducedMap.map (x := x) (y := y)) :=
  (square_iff_natural (p.compatibleEvaluationMap.isoFromTo hx)
      (p.compatibleEvaluationMap.isoFromTo hy)
    (mapOnHomology (c.app (oneSite s)) (x := a.twistedEvaluation.eval x) (y := a.twistedEvaluation.eval y)) (p.inducedMap.map (x := x) (y := y))).mp (p.conjugates hx hy)

lemma op_square {A : UnderlyingTransformation d e true w}
    {c : SystemMap true g.move K.twistDiagram.twistSystem K'.twistDiagram.twistSystem}
    (p : LiftedTransformation A a b c v) (hx : x.HasFiniteFibers True)
      (hy : y.HasFiniteFibers True) :
    Square (p.compatibleEvaluationMap.isoFromTo hy).iso (p.compatibleEvaluationMap.isoFromTo hx).iso
      (mapOnHomology (c.app (oneSite s)) (x := a.twistedEvaluation.eval x)
          (y := a.twistedEvaluation.eval y)) (p.inducedMap.map (x := x) (y := y)) :=
  (square_iff_natural (p.compatibleEvaluationMap.isoFromTo hy)
      (p.compatibleEvaluationMap.isoFromTo hx)
    (mapOnHomology (c.app (oneSite s)) (x := a.twistedEvaluation.eval x) (y := a.twistedEvaluation.eval y)) (p.inducedMap.map (x := x) (y := y))).mp (p.conjugates hx hy)

lemma Square.bij {D : DGCat} {x x' y y' : D.Obj} {L : Cochain}
    {i : D.bundled.Iso x x'} {j : D.bundled.Iso y y'}
    {f : Morita.CohomologyMap L (D.bundled.homComplex x y)} {g : Morita.CohomologyMap L
        (D.bundled.homComplex x' y')}
    (h : Square i j f g) : Bijective f → Bijective g :=
  (i.square_bijective j (fun z => (h z).symm)).mp

lemma bijective {A : UnderlyingTransformation d e r w}
    {c : SystemMap r g.move K.twistDiagram.twistSystem K'.twistDiagram.twistSystem}
    (p : LiftedTransformation A a b c v) (hit : LabelSurjective a.twistedEvaluation.interpretation)
    (ff : DGCat.QuasiFullyFaithful (c.app (oneSite s)))
    (x y : ClosedTerm K.labels True s) :
    Bijective (p.inducedMap.map (x := x) (y := y)) := by
  refine bijective_on_terms p.inducedMap.interpretationMap hit (fun x y hx hy => ?_) x y
  have h := (quasi_iff_total _).mp (ff (a.twistedEvaluation.eval x) (a.twistedEvaluation.eval y))
  cases r
  · have r := Square.bij (p.square hx hy) h
    exact r
  · have r := Square.bij (p.op_square hx hy) h
    exact r

lemma Square.image_eq_scaledPower {P₀ : WithPotential} {x x' : (twist.obj P₀).Obj} {L : Cochain}
    {i : (twist.obj P₀).bundled.Iso x x'}
    {f : Morita.CohomologyMap L ((twist.obj P₀).bundled.homComplex x x)}
      {g : Morita.CohomologyMap L ((twist.obj P₀).bundled.homComplex x' x')}
    (h : Square i i f g)
    {m} {hm : AllowedPole false m} {r : ℂ} {z}
    (p : f z = r • parameterClass x m hm) :
    g z = r • parameterClass x' m hm := by
  apply (i.pre_bijective _).injective
  dsimp only
  rw [h, p]
  erw [map_smul, map_smul, LinearMap.smul_apply]
  exact congrArg _ (parameterClass_comm i.val hm).symm

lemma op_power_comm {P₀ : WithPotential} {x y : (twist.obj P₀).Obj}
    (u : ((twist.obj P₀).bundled.op.cohomology x y)) (hu : Morita.Homogeneous 0 u)
    (m : ℤ) (hm : AllowedPole false m) :
    ((twist.obj P₀).bundled.underlying.op.mul (parameterClass y m hm)) u =
      ((twist.obj P₀).bundled.underlying.op.mul u) (parameterClass x m hm) := by
  rw [op_mul (S := (twist.obj P₀).bundled) hu (parameterClass_gr y hm),
    op_mul (S := (twist.obj P₀).bundled) (parameterClass_gr x hm) hu, koszulSign_comm]
  exact congrArg _ (parameterClass_comm u hm).symm

lemma power_comm {P₀ : WithPotential} {x y : (twist.obj P₀).Obj}
    (u : (twist.obj P₀).bundled.cohomology x y)
    (m : ℤ) (hm : AllowedPole false m) (r : ℂ) :
    (r • parameterClass y m hm) ⋄ u = u ⋄ (r • parameterClass x m hm) := by
  rw [map_smul, map_smul, LinearMap.smul_apply]
  exact congrArg _ (parameterClass_comm u hm)

lemma central_back (P : WithPotential) (m : ℤ) (hm : AllowedPole false m) :
    Central (twist.obj P).bundled.op (fun x => parameterClass x m hm) :=
  fun _ _ u h => op_power_comm u h m hm

lemma map_power {A : UnderlyingTransformation d e false w}
    {c : SystemMap false g.move K.twistDiagram.twistSystem K'.twistDiagram.twistSystem}
    (p : LiftedTransformation A a b c v) (hit : LabelSurjective a.twistedEvaluation.interpretation)
    (m) (hm : AllowedPole false m) (r : ℂ)
    (fee : ∀ x,
      mapOnHomology (c.app (oneSite s)) (parameterClass x m hm) = r • parameterClass (imageVal c x) m hm)
    (x : ClosedTerm K.labels True s) :
    p.inducedMap.map (x := x) (y := x) (parameterClass (a.twistedEvaluation.eval x) m hm) =
      r • parameterClass (b.twistedEvaluation.eval (v.termMap.mapRegular x)) m hm := by
  refine map_power_on_finite p.inducedMap.interpretationMap hit (fun x => parameterClass
      (a.twistedEvaluation.eval x) m hm)
    (fun x => r • parameterClass x m hm)
    (fun _ _ u => parameterClass_comm u hm) ?_ ?_ x
  · intro x y u _
    exact power_comm u m hm r
  intro x hx
  have h := Square.image_eq_scaledPower (p.square hx hx) (fee (a.twistedEvaluation.eval x))
  exact h

set_option maxHeartbeats 40000 in
lemma op_map_power {A : UnderlyingTransformation d e true w}
    {c : SystemMap true g.move K.twistDiagram.twistSystem K'.twistDiagram.twistSystem}
    (p : LiftedTransformation A a b c v) (hit : LabelSurjective a.twistedEvaluation.interpretation)
    (m) (hm : AllowedPole false m)
    (fee : ∀ x,
      mapOnHomology (c.app (oneSite s)) (parameterClass x m hm) = parameterClass (imageVal c x) m hm)
    (x : ClosedTerm K.labels True s) :
    p.inducedMap.map (x := x) (y := x) (parameterClass (a.twistedEvaluation.eval x) m hm) =
      parameterClass (b.twistedEvaluation.eval (v.termMap.mapRegular x)) m hm := by
  refine map_power_on_finite p.inducedMap.interpretationMap hit (fun x => parameterClass
      (a.twistedEvaluation.eval x) m hm)
    (fun x => parameterClass x m hm)
    (fun _ _ u => parameterClass_comm u hm) (@central_back (K'.twistDiagram.curvedFiber _) m hm) ?_ x
  intro x hx
  have h := Square.image_eq_scaledPower (p.op_square hx hx)
    ((fee (a.twistedEvaluation.eval x)).trans (one_smul ℂ _).symm)
  rw [one_smul] at h
  exact h

end LiftedTransformation

namespace TwistMaps

section
variable {S T S' T' : SectionSystem.{1} SiteContexts} {I : SiteContexts ⥤ SiteContexts}
    (l : SystemMap false (𝟭 _) S S') (r' : SystemMap false (𝟭 _) T T')
    (a : SystemMap r I S T) (b : SystemMap r I S' T')

lemma appSq (sq : HEq (l.comp b) (a.comp r'))
    (x : SiteContexts) :
    l.app x ≫ b.app x = a.app x ≫ (variance r).map (r'.app (I.obj x)) := by
  cases r
  · exact congrArg (fun c : SystemMap false I S T' => c.app x) (eq_of_heq sq)
  · exact congrArg (fun c : SystemMap true I S T' => c.app x) (eq_of_heq sq)

lemma opposite_ff {A B : DGCat} (r : Bool) {f : A ⟶ B} (h : DGCat.QuasiFullyFaithful f) :
    DGCat.QuasiFullyFaithful ((variance r).map f) := by
  cases r
  · exact h
  · exact fun x y => h y x

end

lemma clear {I : SiteContexts ⥤ SiteContexts} {J : WithPotential ⥤ WithPotential}
    {R : TwistComparison (variance r) J}
    (f : TwistedSystem.Map r I R K.twistDiagram K'.twistDiagram)
    (x : SiteContexts) (h : DGCat.QuasiFullyFaithful (f.sourceMap.app x))
    (low : DGCat.QuasiFullyFaithful (R.base.app (K'.twistDiagram.curvedFiber (I.obj x))))
    (high : DGCat.QuasiFullyFaithful (R.twisted.app (K'.twistDiagram.curvedFiber (I.obj x)))) :
    DGCat.QuasiFullyFaithful (f.twistMap.app x) := by
  have ht : DGCat.QuasiFullyFaithful (f.baseMap.app x) := by
    refine DGCat.QuasiFullyFaithful.right (f := K.twistDiagram.lift.app x) ?_
      ((K.validTwist.dk x).morita)
    rw [appSq _ _ _ _ f.lift_square]
    exact h.comp (opposite_ff r (K'.validTwist.dk _).1)
  have ff : DGCat.QuasiFullyFaithful (WithPotential.forget.map (f.app x)) :=
    DGCat.QuasiFullyFaithful.left ht low
  exact (SimplicialCurvature.twist_ff ff false).comp high

lemma twistedMap_clear (f : TwistedMap K K') (x : SiteContexts)
    (h : DGCat.QuasiFullyFaithful (f.sourceMap.app x)) :
    DGCat.QuasiFullyFaithful (f.twistMap.app x) :=
  clear f x h (DGCat.dk_iso (𝟙 _)).1 (DGCat.dk_iso (𝟙 _)).1

lemma mirror_clear (f : TwistedOpposite K) (x : SiteContexts)
    (h : DGCat.QuasiFullyFaithful (f.sourceMap.app x)) :
    DGCat.QuasiFullyFaithful (f.twistMap.app x) :=
  clear f x h (DGCat.dk_iso (𝟙 _)).1 (DGCat.dk_iso ((WithPotential.oppositeTw false).app _)).1

lemma walks {A B C : DGCat} (f : A ⟶ B) (g : B ⟶ C)
    {x y : A.Obj} (z : A.bundled.cohomology x y) :
    mapOnHomology (f ≫ g) z = mapOnHomology g (mapOnHomology f z) :=
  DFunLike.congr_fun (mapH_comp (g.map _ _) (f.map x y)) z

lemma twistedMapAllowedPole (f : TwistedMap K K') (x : SiteContexts) (m) (hm : AllowedPole false m)
    (z) :
    mapOnHomology (f.twistMap.app x) (parameterClass z m hm) = parameterClass
      (imageVal f.twistMap z) m hm :=
  WithPotential.Tw_parameterClass false (f.app x) z m hm

lemma mirrorAllowedPole (f : TwistedOpposite K) (x : SiteContexts) (m) (hm : AllowedPole false m)
    (z) :
    mapOnHomology (f.twistMap.app x) (parameterClass z m hm) = parameterClass
      (imageVal f.twistMap z) m hm := by
  let b := twist.map (f.app x)
  let c :=
    (WithPotential.oppositeTw false).app (K.twistDiagram.curvedFiber
        (SiteTransformation.minus.move.obj x))
  refine (walks b c _).trans ?_
  have e : mapOnHomology b (parameterClass z m hm) = parameterClass (b.obj z) m hm :=
    WithPotential.Tw_parameterClass false (f.app x) z m hm
  rw [e]
  exact WithPotential.oppositeTw_parameterClass false (b.obj z) m hm

variable {X Y : WithPotential} (m : ℤ) (hm : AllowedPole false m)

def ScalesPowers (c : ℂ) (b : twist.obj X ⟶ twist.obj Y) : Prop :=
  ∀ z, mapOnHomology b (parameterClass z m hm) = c • parameterClass (b.obj z) m hm

lemma scalesPowers_id : ScalesPowers m hm 1 (𝟙 (twist.obj X)) := by
  intro z; rw [one_smul]
  rfl

lemma scalesPowers_split {Z : WithPotential} (b : twist.obj X ⟶ twist.obj Y)
    (g : twist.obj Y ⟶ twist.obj Z) (c d : ℂ)
    (h : ScalesPowers m hm (c*d) (b ≫ g)) (hf : ScalesPowers m hm d g)
      (ff : DGCat.QuasiFullyFaithful g) :
    ScalesPowers m hm c b := by
  intro z
  have inj : Bijective (mapOnHomology g (x := b.obj z) (y := b.obj z)) :=
    (quasi_iff_total _).mp (ff _ _)
  apply inj.injective
  rw [← walks, h, map_smul, hf, smul_smul]
  rfl

local instance (ζ : ℂˣ) : IsIso (WithPotential.sigmaTw ζ false) :=
  (NatTrans.isIso_iff_isIso_app _).mpr fun _ => inferInstance

lemma scale_scalesPowers (ζ : ℂˣ) (X : WithPotential) :
    ScalesPowers m hm ((ζ : ℂ) ^ m) ((TwistComparison.scale ζ).twisted.app X) := by
  refine scalesPowers_split m hm _ ((WithPotential.sigmaTw ζ false).app X) _
    ((ζ : ℂ) ^ (-m)) ?_ (fun z => WithPotential.sigmaTw_parameterClass ..) (DGCat.dk_iso _).1
  have e : (TwistComparison.scale ζ).twisted.app X ≫ (WithPotential.sigmaTw ζ false).app X = 𝟙 _ :=
    (asIso (WithPotential.sigmaTw ζ false)).inv_hom_id_app X
  rw [e, ← zpow_add₀ ζ.ne_zero, add_neg_cancel, zpow_zero]
  exact scalesPowers_id m hm

lemma twistedScalingAllowedPole {k : ℝ} {h : 0 < k} {ζ : ℂˣ} (f : TwistedScaling k h ζ K)
    (x : SiteContexts) (z) :
    mapOnHomology (f.twistMap.app x) (parameterClass z m hm) = ((ζ : ℂ) ^ m) • parameterClass
      (imageVal f.twistMap z) m hm := by
  let b := twist.map (f.app x)
  let c :=
    (TwistComparison.scale ζ).twisted.app (K.twistDiagram.curvedFiber
        ((SiteTransformation.reweighting (.scale k h)).move.obj x))
  refine (walks b c _).trans ?_
  have e : mapOnHomology b (parameterClass z m hm) = parameterClass (b.obj z) m hm :=
    WithPotential.Tw_parameterClass false (f.app x) z m hm
  rw [e]
  exact scale_scalesPowers m hm _ _ (b.obj z)

end TwistMaps

end

end OAI.Geometry.Skein.WeightedTangle.Realization.Twisting
