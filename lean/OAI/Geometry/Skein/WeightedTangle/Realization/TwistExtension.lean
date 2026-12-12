import OAI.Geometry.Skein.WeightedTangle.PoleClearing
import OAI.Geometry.Skein.WeightedTangle.Realization.TwistSymmetries
import OAI.Geometry.Skein.WeightedTangle.SubdivisionTransport.ArcResolution
import OAI.Geometry.Skein.WeightedTangle.SubdivisionTransport.Extension

/-!
Arc resolutions and localization extend the twisted evaluation and its maps beyond the restricted
transport.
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

open SubdivisionTransport (Coherent ArcEquivalences Arcs Resolution ExtensionData ExtendedTransport)
open Subdivision (arcModels)

variable {K : TwistData d}

structure ArcLifts (K : TwistData d) extends BaseEvaluations K where
  arcsLiftable : ArcsLiftable K
  δ : Arcs arcModels K.labels
  finiteTransport (k) : (δ k).HasFiniteFibers True
  arcIso (k) : K.ambientEvaluation.interpretation.iso (δ k) (SubdivisionTransport.wire arcModels K.labels k)

lemma arcLifts [EvaluationPrinciple.{1}] [ExtensionPrinciple.{1, 1}] (h : ArcsLiftable K) :
    Nonempty (ArcLifts K) := by
  obtain ⟨L⟩ := K.baseEvaluations
  choose x f i using fun c => (h c).replace L
  exact ⟨⟨L, h, x, f, fun c => Classical.choice (i c)⟩⟩

namespace ArcLifts

variable (p : ArcLifts K)

abbrev arcEquivalences : SubdivisionTransport.ArcEquivalences arcModels p.δ (.id K.labels True) p.ambient.transport :=
  ArcEquivalences.ofIso (PlacementMap.id K.labels) p.arcIso

lemma hasFiniteFibers_shade {x : ClosedTerm K.labels True s}
    (r : SubdivisionTransport.Resolution arcModels x) :
    (r.resolvedTerm p.δ).HasFiniteFibers True :=
  r.hasFiniteFibers_resolvedTerm _ p.finiteTransport

lemma horizontal (k) :
    CategoryTheory.StrictBar.ConcentratedCohomology (K.ambientEvaluation.interpretation.complex
        (p.δ k) (p.δ k)) :=
  stayHorizontal (p.arcsLiftable k).1 (p.arcIso k).symm

variable {x : ClosedTerm K.labels True s}

def Corresponds {x y : (categoryAt K.twistDiagram.baseSystem s).Obj} (f : ObjectLift K s x)
    (g : ObjectLift K s y)
    (j : (categoryAt K.twistDiagram.baseSystem s).bundled.Iso x y) : Prop :=
  ∃ i : (categoryAt K.twistDiagram.twistSystem s).bundled.Iso f.seed g.seed,
    mapOnHomology (K.twistDiagram.reduction.app (oneSite s)) i.val = j.val

def CompatibleLifts (m : ∀ (x : ClosedTerm K.labels True s), ObjectLift K s
      (K.ambientEvaluation.eval x)) :
    Prop :=
  (∀ x, x.HasFiniteFibers True → ReducesToEvaluation p.toBaseEvaluations x (m x)) ∧
  ∀ x, ¬ x.HasFiniteFibers True → ∃ r : SubdivisionTransport.Resolution arcModels x,
    Corresponds (m (r.resolvedTerm p.δ)) (m x) (p.arcEquivalences.patchIso r)

lemma compatibleLifts (good : SubdivisionTransport.Coherent arcModels K.labels) :
    ∃ m, p.CompatibleLifts (s := s) m := by
  choose f t using reducesToEvaluation (s := s) p.toBaseEvaluations
  have h (x : ClosedTerm K.labels True s) :
      ∃ g : ObjectLift K s (K.ambientEvaluation.eval x),
        (∀ e : x.HasFiniteFibers True, g = f x e) ∧
        (¬ x.HasFiniteFibers True → ∃ r : SubdivisionTransport.Resolution arcModels x,
          Corresponds (f _ (p.hasFiniteFibers_shade r)) g (p.arcEquivalences.patchIso r)) := by
    by_cases hx : x.HasFiniteFibers True
    · exact ⟨f x hx, fun _ => rfl, fun h => (h hx).elim⟩
    obtain ⟨r⟩ := good.exists_resolution x
    obtain ⟨g, i, j⟩ :=
      exists_lift_up_to_iso K (f _ (p.hasFiniteFibers_shade r)).seed (p.arcEquivalences.patchIso r)
    exact ⟨g, fun e => (hx e).elim, fun _ => ⟨r, i, j⟩⟩
  choose g agree rel using h
  refine ⟨g, fun x e => (agree x e).symm ▸ t x e, fun x e => ?_⟩
  obtain ⟨r, j⟩ := rel x e
  exact ⟨r, by rw [agree _ (p.hasFiniteFibers_shade r)]; exact j⟩

end ArcLifts

structure RealizedArcLifts (p : ArcLifts K) extends TwistAssignment K where
  compatible {M : Manifold.Collars.CollaredPiece 2} (s : Site M) : p.CompatibleLifts (s := s) objectLift
  evaluationData : EvaluationData K.twistedLabels toTwistAssignment.twistedEvaluation
  finiteTransport : RestrictedTransport toTwistAssignment.twistedEvaluation.interpretation True
  flat : PreservesEvaluation evaluationData p.ambient.toEvaluationData K.twistDiagram.reduction (.id K.labels)
  apt : evaluationData.opIso.Apt finiteTransport
  reductionMap : PreservesRestrictedTransport (toTwistAssignment.reduce.restrictedHomMap True) finiteTransport p.ambient.transport

lemma realizedArcLifts [EvaluationPrinciple.{1}] [ExtensionPrinciple.{1, 1}] (p : ArcLifts K)
    (good : SubdivisionTransport.Coherent arcModels K.labels) : Nonempty (RealizedArcLifts p) := by
  let L : TwistAssignment K := ⟨(p.compatibleLifts good).choose⟩
  obtain ⟨a, b, j, c, i⟩ :=
    L.supper p.toBaseEvaluations fun x => (p.compatibleLifts good).choose_spec.1 x
  exact ⟨L, fun _ => (p.compatibleLifts good).choose_spec, a, b, j, c, i⟩

namespace RealizedArcLifts

variable {p : ArcLifts K} (r : RealizedArcLifts p)

lemma extensionData (good : SubdivisionTransport.Coherent arcModels K.labels) :
    ExtensionData r.finiteTransport r.reduce p.arcEquivalences where
  coherent := good
  compatible := r.reductionMap
  hasFiniteFibers := p.finiteTransport
  liftsLocalIsos k _ i :=
    let ⟨j, u, v⟩ := r.existsUnique_isoLift (p.horizontal k) i
    ⟨j, u, fun _ h => by rw [v _ h]⟩
  hasGlobalLift x := (r.compatible _).2 x

abbrev evaluationLift (w : SubdivisionTransport.ExtendedTransport r.finiteTransport r.reduce p.arcEquivalences) :
    EvaluationLift K where
  toTwistAssignment := r.toTwistAssignment
  toBaseEvaluations := p.toBaseEvaluations
  twisted := ⟨r.evaluationData, w.transport, restricted_compatible w.extendsRestricted r.apt⟩
  red := r.flat
  reduceLaw := w.compatible

end RealizedArcLifts

end

end OAI.Geometry.Skein.WeightedTangle.Realization.Twisting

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

universe w w' w''
variable {P Q : Topology.Prism} {M N : Manifold.Collars.CollaredPiece 2} {s : Site M}
    {n : ℕ} {L : Fin n → Manifold.Collars.CollaredPiece 2} {t : ∀ i, Site (L i)}

open Category OAI.CategoryTheory.DG.SimplicialCurvature OAI.CategoryTheory.BigradedDG.Curved
  SpatialAlgebra
attribute [local instance] DGCat.relativeDK
variable {G H : GlobalDiagram .bare} {d : MoritaRealization G} {e : MoritaRealization H}

section
open OAI.CategoryTheory.BigradedDG OAI.Algebra.BigradedComplex

variable {n : ℤ} (h : n ≤ 0)

lemma power_naturality {P : WithPotential} {x y : (twist.obj P).Obj} {u}
    (p : IsoFromTo u x y) :
    CommSquare (monomial n h x) (monomial n h y) u u where
  topLeft := p.src
  topRight := p.src
  bottomLeft := p.dst
  bottomRight := p.dst
  w := by rw [← p.src, ← p.dst]; exact (monomial_comm _ _ u p.mono).symm

variable {P Q : WithPotential} {x : (twist.obj P).Obj} {y : (twist.obj Q).Obj} {f :
    Morita.CohomologyMap ((twist.obj P).bundled.homComplex x x) ((twist.obj Q).bundled.homComplex y y)}

abbrev check (x : (twist.obj P).Obj) :
    GrassmannH ((twist.obj P).bundled.homComplex x x) :=
  GrassmannH.pure (parameterClass x n (fun _ => h))

lemma coeff_congr {A : DGCat} {x y : A.Obj} {u v : BundledGrassmannHom A} (e : u = v)
    (s : u.src = x) (t : u.dst = y) (s' : v.src = x) (t' : v.dst = y) :
    u.coeff s t = v.coeff s' t' := by cases e; rfl

lemma map_power {x' u} (p : IsoFromTo u x' y)
    (g : CommSquare (monomial n h x') (BundledGrassmannHom.put (GrassmannH.map f (check h x))) u
        u) :
    f (parameterClass x n (fun _ => h)) = parameterClass y n (fun _ => h) := by
  rw [check, GrassmannH.map_pure] at g
  have i := f.map_degree (parameterClass_gr (l := false) x (n := n) (fun _ => h))
  have e := g.unique_bottom (power_naturality h p) p.invertible
  have s := coeff_even i (sign_monomialDegree n)
  exact s.symm.trans ((coeff_congr e rfl rfl rfl rfl).trans (monomial_coeff _ _ y))

end

section
variable {S : SectionSystem.{w} SiteContexts} {B : TwistedSystem S} {r : ℤ}

lemma exists_slot_power (b : B.Compatible) (i : Fin n) (e : B.twistSystem.LiftedObject
      (inputContext t)) (h : r ≤ 0) :
    ∃ p : B.twistSystem.LiftedArrow (inputContext t), B.twistSystem.src p = e ∧
      B.twistSystem.dst p = e ∧
      slotHom B.twistSystem p i = monomial r h (slotVal B.twistSystem e i) ∧
      (∀ j, j ≠ i → slotHom B.twistSystem p j = .one (slotVal B.twistSystem e j)) ∧
      ∀ {x : SiteContexts} (f : inputContext t ⟶ x), Active f →
        B.twistSystem.arrowVal (B.twistSystem.send p f) = monomial r h
          (B.twistSystem.objectVal (B.twistSystem.push e f)) := by
  let c := fun j => if j = i then monomial r h (slotVal B.twistSystem e j) else
    BundledGrassmannHom.one (slotVal B.twistSystem e j)
  obtain ⟨p, s, d, n⟩ := lift_inputs B.twistSystem t e e c
    (by intro j; dsimp [c]; split <;> rfl) (by intro j; dsimp [c]; split <;> rfl)
  subst e
  have l := (n i).trans (ite_eq_left rfl)
  have t j (h : j ≠ i) := (n j).trans (ite_eq_right h)
  refine ⟨p, rfl, d, l, t, fun f a => ?_⟩
  rw [B.twistSystem.send_arrowVal p a, B.twistSystem.push_objectVal _ a,
      b.monomial_of_unary p d.symm (inputIndex _ i) _ h l]
  · exact map_monomial r h _ (B.activeMap a)
  intro q k
  obtain ⟨j, rfl⟩ := (inputIndex_bijective _).surjective q
  exact t j (fun e => k (congrArg _ e))

variable {X : Labels} {E : TermEvaluation B.twistSystem X}

lemma act_power (b : B.Compatible) {q : OperationEvaluation E False}
    {W : ContextAction E.interpretation} (v : q.Valid W)
    (A : StationaryOp t s) (all : ∀ i, i ∈ A.dom)
    (x : ∀ i, ClosedTerm X True (t i)) (i : A.dom) (h : r ≤ 0) :
    W.act (x := x i) (y := x i) (A.partialContext x i) (parameterClass (E.eval (x i)) r
        (fun _ => h)) =
      parameterClass _ r (fun _ => h) := by
  obtain ⟨e, u, hx⟩ := exists_up E x (fun _ => Term.hasFiniteFibers_false _)
  obtain ⟨p, s, d, l, n, o⟩ := exists_slot_power b i.val e h
  have k := v A (x := x) (y := x) i (fun _ _ => rfl) p (u := u) (v := u)
  rw [s, d, l, o A.arrow (A.active all)] at k
  have m := q.isoFromTo A hx
  rw [← A.partialContext_fill_self x i] at m
  apply map_power h m
  apply k hx hx
  · intro j t
    rw [n j t, ← (hx.leg j).src]
    exact CommutesAtSource.one _
  exact power_naturality h (hx.leg i)

lemma move_power {s : SiteFamily P} {l t : P} {x : ClosedPath X True s.s l t}
    {q : OperationEvaluation E True} {D : RestrictedTransport E.interpretation True} (apt : q.Apt D)
    (hx : x.HasFiniteFibers True) (h : r ≤ 0) :
    D.move x x (parameterClass _ r (fun _ => h)) = parameterClass _ r (fun _ => h) := by
  obtain ⟨a⟩ := has_movingPresentation E s x.plot hx
  have f (t : P) :
      (monomial r h a.value).map (face B.twistSystem s t) =
      monomial r h ((face B.twistSystem s t).obj a.value) :=
    map_monomial _ _ _ (B.activeMap (Families.active_here _ t))
  have g := apt.evaluationTransport x x a a (monomial r h a.value) rfl rfl
    (check h (E.eval x.lo))
  rw [f, f] at g
  exact map_power h (a.isoFromTo q t) (g (power_naturality h (a.isoFromTo q l)))

end

lemma exists_finite_presentation {I : Type} {L : I → Manifold.Collars.CollaredPiece 2} {X : Labels}
    {t : ∀ i, Site (L i)} (A : Term X True t s)
    (a : A.HasFiniteFibers True) (y : ∀ i, ClosedTerm X True (t i)) (i : I) :
    ∃ (n : ℕ) (R : Fin n → Manifold.Collars.CollaredPiece 2) (v : ∀ k, Site (R k))
      (z : ∀ k, ClosedTerm X True (v k))
      (B : StationaryOp (addSite (t i) v) s)
      (_ : ∀ k, k ∈ B.dom) (h : 0 ∈ B.dom),
      B.partialContext (addLine (y i) z) ⟨0, h⟩ = A.partialSubstitution y i := by
  let := A.finite
  obtain ⟨c, _, pp, say⟩ := TermPlot.const (P := Topology.Prism.unit) A
  let J := {k : I ⊕ c.slot // k ≠ .inl i}
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin J
  let f : Fin (n+1) → I ⊕ c.slot :=
    Fin.cases (.inl i) (fun k => (e.symm k).val)
  have hf : Bijective f := by
    constructor
    · intro j k g
      cases j using Fin.cases <;> cases k using Fin.cases
      · rfl
      · rename_i k
        exact ((e.symm k).prop g.symm).elim
      · rename_i j
        exact ((e.symm j).prop g).elim
      · exact congrArg Fin.succ (e.symm.injective (Subtype.ext g))
    · intro k
      by_cases h : k = .inl i
      · exact ⟨0, h.symm⟩
      exact ⟨(e ⟨k, h⟩).succ, congrArg Subtype.val (e.symm_apply_apply _)⟩
  let v := fun k => c.site t (e.symm k)
  let z := fun k => extendedInputs c y (e.symm k)
  let g := addSite (t i) v
  obtain ⟨D, all, join, peg⟩ :=
    layout (s := .const s) (t := fun k => .const (g k)) c pp say (fun _ => a) f hf
      (by intro p k; cases k using Fin.cases <;> rfl)
  let B : StationaryOp g s := D.spot Topology.Prism.unit.point
  refine ⟨n, _, v, z, B, all, all 0, A.test_partialSubstitution y i _ ?_ ?_⟩
  · rw [StationaryOp.partialContext, Term.partialSubstitution_placements]
    exact InputPlacement.same (peg Topology.Prism.unit.point 0 i rfl)
  · exact (B.partialContext_fill_self (addLine (y i) z) ⟨0, all 0⟩).trans
      (join Topology.Prism.unit.point y _ (by intro k; cases k using Fin.cases <;> rfl))

namespace ExtendedEvaluation

variable {K : TwistData d} (r : ExtendedEvaluation K) {m : ℤ}

lemma partialAction_power {I : Type} {L : I → Manifold.Collars.CollaredPiece 2}
    {t : ∀ i, Site (L i)} (A : Term K.labels True t s)
    (a : A.HasFiniteFibers True) (y : ∀ i, ClosedTerm K.labels True (t i)) (i : I)
    (h : AllowedPole false m) :
    r.twisted.transport.act (A.partialSubstitution y i) (r.twistModel.inversePower (y i) m h) =
      r.twistModel.inversePower _ m h := by
  obtain ⟨n, R, v, z, B, b, f, e⟩ := exists_finite_presentation A a y i
  rw [← e]
  exact act_power K.validTwist r.valid B b (addLine (y i) z) ⟨0, f⟩ (h rfl)

variable {p q : P} {s : P → Site M}

lemma finite_transport_power (x : ClosedPath K.labels True s p q) (a : x.HasFiniteFibers True)
    (h : AllowedPole false m) :
    r.twisted.transport.move x x (r.twistModel.inversePower x.lo m h) =
      r.twistModel.inversePower _ m h :=
  move_power (s := ⟨_, s, x.plot.cod⟩) r.twisted.apt a (h rfl)

end ExtendedEvaluation

end

end OAI.Geometry.Skein.WeightedTangle.Realization.Twisting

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

open SubdivisionTransport (ArcResolution CentralOperation)
open Subdivision (arcModels)

variable {K : TwistData d} {K' : TwistData e}

namespace ExtendedEvaluation

variable (r : ExtendedEvaluation K)

lemma nonempty_arcResolution (g : SubdivisionTransport.Coherent arcModels K.labels) :
    Nonempty (ArcResolution arcModels r.twistedEvaluation.interpretation) := by
  choose b c using fun k => r.dense (SubdivisionTransport.wire arcModels K.labels k)
  exact ⟨⟨g, b, fun k => (c k).1, fun k => Classical.choice (c k).2⟩⟩

variable {m : ℤ}

abbrev inversePower (h : AllowedPole false m) :
    CentralOperation r.twistedEvaluation.interpretation where
  component x := r.twistModel.inversePower x m h
  comm u := parameterClass_comm u h

lemma kept (g : SubdivisionTransport.Coherent arcModels K.labels) (h : AllowedPole false m) :
    (r.inversePower h).Preserved r.twisted.transport False := by
  obtain ⟨s⟩ := r.nonempty_arcResolution g
  apply s.kept
  constructor
  · intro _ _ _ _ A x f _
    rw [A.test_partialSubstitution (fun _ => x) () A rfl rfl]
    exact r.partialAction_power A f (fun _ => x) () h
  · exact fun x hx => r.finite_transport_power x hx h

abbrev localizedEvaluation (g : SubdivisionTransport.Coherent arcModels K.labels) :
    LocalizedEvaluation K where
  toExtendedEvaluation := r
  localizationAtW := r.twistModel.localizationAtW
  liftingAxioms := r.twistModel.liftingAxioms
  act_inversePower P x _ h := (r.kept g h).act P x P.hasFiniteFibers_false x.hasFiniteFibers_false
  move_inversePower x _ h := (r.kept g h).move x x.hasFiniteFibers_false

end ExtendedEvaluation

abbrev evaluationLiftExtendedEvaluation (r : EvaluationLift K) : ExtendedEvaluation K :=
  let h :=
    ExtendEvaluation.unrestrictedEvaluation (W := r.twisted.transport.functorialAction) r.dense
      r.twisted.apt.valid
  ⟨r, r.labelSurjective, h.choose, h.choose_spec.2, h.choose_spec.1⟩

def arcRealization [EvaluationPrinciple.{1}] [ExtensionPrinciple.{1, 1}]
    (g : SubdivisionTransport.Coherent arcModels K.labels)
    (h : ArcsLiftable K) : ArcTheory K :=
  let p := Classical.choice (arcLifts h)
  let r := Classical.choice (realizedArcLifts p g)
  let a := r.evaluationLift (r.extensionData g).extension
  ⟨(evaluationLiftExtendedEvaluation a).localizedEvaluation g, h⟩

lemma HorizontalEnd.clear (r : Bool) (a : EvaluationLift K) {x y : ClosedTerm K.labels True s}
    (h : HorizontalEnd K y) : SubdivisionTransport.LiftsIsomorphisms
      (reductionAt a r).interpretationMap x y :=
  fun i => let ⟨j, u, v⟩ := h.liftsIsosUniquely r a i; ⟨j, u, fun _ k => by rw [v _ k]⟩

namespace TwistTransformation

variable {r : Bool} {u g : SiteTransformation}
    {w : LabelAction u d.labelFamily e.labelFamily} {v : LabelAction g K.labels K'.labels}
      {A : UnderlyingTransformation d e r w}

lemma nonempty_liftedTransformation [ExtensionPrinciple.{1, 1}] (p : TwistTransformation A K K' v)
    (a : EvaluationLift K) (b : EvaluationLift K')
    (S : ArcResolution arcModels a.twistedEvaluation.interpretation)
    (h : ∀ c, HorizontalEnd K' (v.closedTerm (.of _ (Subdivision.arc c)))) :
    Nonempty (LiftedTransformation A a b p.twisted v) := by
  obtain ⟨d, R, k⟩ := p.sampler a b
  obtain ⟨T, e, spills⟩ := S.extend v.placementMap K'.forgetfulLabels.placementMap p.termMap
    (PullbackAction.set (reduction a) A.unrestrictedTransport) (reductionAt b r)
    (fun c => (h c).clear r b)
    (SubdivisionTransport.give _ R) (p.square d R.toRestrictedHomMap k)
  refine ⟨⟨d, T, ?_, spills⟩⟩
  intro _ _ x y hx hy z
  have eq :
      (T.interpretationMap.restrictedHomMap True).map (x := x) (y := y) = R.map (x := x) (y := y) :=
    DFunLike.ext _ _ fun t =>
      Interpretation.arrow_injective _ _ (e (a.twistedEvaluation.interpretation.arrow x y t) ⟨hx, hy⟩)
  rw [eq]; exact k hx hy z

end TwistTransformation

def unitRestrictedMap {X : Labels} {C : Interpretation X} (D : RestrictedTransport C False) :
    RestrictedMap D D (.id X True) where
  toRestrictedHomMap := .id C False
  sets := ⟨fun h => h, fun h => h, fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

open TwistMaps

lemma InducedMap.extendedMap_leftInverse {a : EvaluationLift K} {b : EvaluationLift K'} {u : G ⟶ H}
    {v : H ⟶ G}
    {f : TwistedMap K K'} {g : TwistedMap K' K}
    (p : InducedMap a b u f) (q : InducedMap b a v g) (i : SplitsMap f g)
    (S : ArcResolution arcModels a.twistedEvaluation.interpretation) (h : ArcsLiftable K)
    (z : WeightedTangle.Arrow a.twistedEvaluation.interpretation s) :
    q.twisted.inducedMap.mapArrow (p.twisted.inducedMap.mapArrow z) = z :=
  eq_of_heq (S.detect (PlacementMap.id K.labels)
    (unitRestrictedMap a.twisted.transport) (PullbackAction.set p.twisted.inducedMap
        q.twisted.inducedMap) i.termMap.symm
    (fun x hx => heq_of_eq (p.finiteTransport q i x hx).symm)
    (fun k => heq_of_eq (p.pin q i (h k).horizontalEnd (S.arcIso k)).symm)
    z).symm

@[implicit_reducible] def extendTwist [EvaluationPrinciple.{1}] [ExtensionPrinciple.{1, 1}]
    (good : ∀ X, SubdivisionTransport.Coherent arcModels X) : TwistRealizationPrinciple where
  arcRealization _ := Twisting.arcRealization (good _)
  across p a b h := Classical.choice <|
    p.nonempty_liftedTransformation a.toEvaluationLift b.toEvaluationLift (Classical.choice (a.nonempty_arcResolution (good _))) h
  flip {_ _ _ _ _ _ a _ _ _ _ _} p q i := p.extendedMap_leftInverse q i (Classical.choice (a.nonempty_arcResolution (good _))) a.regular

end

end OAI.Geometry.Skein.WeightedTangle.Realization.Twisting
