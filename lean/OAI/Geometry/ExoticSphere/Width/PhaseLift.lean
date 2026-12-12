import OAI.CategoryTheory.BigradedDG.Morita.DirectSumAction
import OAI.Geometry.ExoticSphere.Sweep.ForgettingLifts
import OAI.Geometry.ExoticSphere.VertexCharge.BandSuspension
import OAI.Geometry.ExoticSphere.VertexCharge.PhaseShift
import OAI.Geometry.Skein.Cylinder.PhaseLifting
import OAI.Geometry.Skein.GaugeShifts

/-!
Lifts of a framed label differ by phase shifts. The resulting direct sum decomposition transfers
vanishing and leading-term bijectivity to phased stacks.
-/

/-! Half-stack lifting lemma. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Width.PhaseLift
open Manifold.Gluing Skein.EnhancedSewing Skein.PhasedTangle Skein.Cylinder Skein.CylinderReparam
  Skein.FramedFamily Skein.TangleCategory LittleDisks

variable {Y : Manifold.Collars.OrientedManifold 2} {h : PhaseMode} {e : Skein.Cylinder.Boundary h Y}

abbrev frame (x : DecoratedTangle e.signature) := x.flat.field.frame

lemma frame_forget (x : DecoratedTangle e.signature) :
    frame (e := e.forget) x.forget = frame x := by
  unfold frame
  rw [← extendedDecoration_forget, ExtendedDecoration.forget_field]
  rfl

lemma frame_injective {e : Skein.Cylinder.Boundary .bare Y} {x y : DecoratedTangle e.signature}
    (h : frame x = frame y) : x = y := by
  rw [← DecoratedTangle.flat_decoratedTangle x, ← DecoratedTangle.flat_decoratedTangle y]
  apply DecoratedTangle.unphased_ext
  exact tangle_ext (congrArg (pullFrame (cylinder _) bandIncl) h)

lemma frame_changePhase {e' : Skein.Cylinder.Boundary h Y} {K : LogField Y} (w : PhaseShift e e' K)
    (x : DecoratedTangle e.signature) :
    frame (w.op.insert (fun _ => x)) = frame x := by
  unfold frame
  rw [w.realizes.act, w.formula]

lemma frame_cast (e' : Skein.Cylinder.Boundary h Y) (g : e = e') (x : DecoratedTangle e.signature) :
    ∃ y : DecoratedTangle e'.signature, frame y = frame x := by subst e'; exact ⟨x,rfl⟩

lemma exists_lift (p : SurfacePoints .lifted Y) {b : Skein.Cylinder.Boundary .bare Y}
    (x : DecoratedTangle b.signature) (s : b.s = p.points) :
    ∃ q : SurfacePoints .lifted Y, q.points = b.t ∧ ∃ y : DecoratedTangle (label p q).signature,
      frame y = frame x := by
  obtain ⟨e, G, ge, gx⟩ := x.flat.extend
  subst b
  let e' := e.anchor (boundaryOfBeads p) s
  let q := labelOf e'.tgt e'.same
  have eq : e' = label p q := Skein.Cylinder.Boundary.ext rfl (color_labelOf ..).symm
  have w := PhaseShift.anchor e (boundaryOfBeads p) s
  obtain ⟨y, h⟩ := frame_cast _ eq (w.op.insert (fun _ => G.act))
  refine ⟨q, rfl, y, h.trans ((frame_changePhase w _).trans ?_)⟩
  unfold frame
  rw [ExtendedDecoration.act_extendedDecoration]
  exact gx

lemma exists_phaseChange {a b : Skein.Cylinder.Boundary .lifted Y} {x : DecoratedTangle a.signature}
    {y : DecoratedTangle b.signature}
    (s : a.src = b.src) (t : a.t = b.t) (h : frame x = frame y) :
    ∃ K, PhaseShift a b K := by
  let v :
      Skein.SpatialAlgebra.ObjectFamily (BoundaryPrism.stationary Topology.Prism.unit a).color :=
    ⟨fun _ => x, .const _⟩
  let w :
      Skein.SpatialAlgebra.ObjectFamily (BoundaryPrism.stationary Topology.Prism.unit b).color :=
    ⟨fun _ => y, .const _⟩
  obtain ⟨K, m, -⟩ := BoundaryPrism.phaseAdjustment_mark v w (EndpointFamily.ext (fun _ => s))
    (EndpointFamily.bare_ext (funext fun _ => t)) (fun _ => h)
  exact ⟨_, m.phaseShift Topology.Prism.unit.point⟩

lemma phaseChange_repeat {p q q' : SurfacePoints .lifted Y} {K : LogField Y}
    (w : PhaseShift (label p q) (label p q') K) (r : SurfacePoints .lifted Y) :
    PhaseShift (label r q) (label r q') K := by
  refine ⟨w.good, rfl, w.t, ?_⟩
  have h : q'.phase / p.phase = q.phase / p.phase * K.endPhase := w.phase
  have h' : q'.phase = q.phase * K.endPhase := by
    apply mul_right_cancel (b := p.phase⁻¹)
    rw [mul_right_comm q.phase]
    exact h
  change q'.phase / r.phase = q.phase / r.phase * K.endPhase
  rw [h', div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]

private lemma frame_congr {x y : Field (infiniteCylinder Y)} (h : x.frame = y.frame)
    (g : Interval) :
    (g.pushMark x).frame = (g.pushMark y).frame := by
  rw [Interval.pushMark_def, Interval.pushMark_def]
  exact congrArg (pullFrame _ _) h

variable [IntervalOperations]

lemma frame_stack {a b : Skein.Cylinder.Boundary .lifted Y} {x : DecoratedTangle a.signature}
    {y : DecoratedTangle b.signature}
    {a' b' : Skein.Cylinder.Boundary .bare Y} {x' : DecoratedTangle a'.signature}
      {y' : DecoratedTangle b'.signature}
    (hx : frame x = frame x') (hy : frame y = frame y')
    (h : b.s = b'.s) (t : a.tgt = b.src) (t' : a'.tgt = b'.src) (g : OrderedPair) :
    frame (concat x y t g) = frame (concat x' y' t' g) := by
  unfold frame
  simp only [concat_flat, Field.frame_sub, Field.frame_add]
  rw [frame_congr hx, frame_congr hy]
  exact congrArg (fun p : Configuration Y => _ - pullFrame (infiniteCylinder Y) Prod.fst p.w) h

theorem exists_stack_lift (p r : SurfacePoints .lifted Y) (d : Configuration Y)
    (x : DecoratedTangle (Boundary.bare p.points d).signature) (y : DecoratedTangle
        (Boundary.bare d r.points).signature)
    (g : OrderedPair) (z : DecoratedTangle (label p r).signature) (h : z.forget =
        concat x y rfl g) :
    ∃ q : SurfacePoints .lifted Y, q.points = d ∧
      ∃ (a : DecoratedTangle (label p q).signature) (b : DecoratedTangle (label q r).signature),
        (concat a b rfl g).forget = concat x y rfl g := by
  obtain ⟨q, q', a, ha⟩ := exists_lift p x rfl
  obtain ⟨r', t, b, hb⟩ := exists_lift q y q'.symm
  have hz : frame z = frame (concat x y rfl g) :=
    (frame_forget z).symm.trans (congrArg (frame (e := (label p r).forget)) h)
  obtain ⟨K, w⟩ := exists_phaseChange (a := label p r') (b := label p r) (x := concat a b rfl g)
    (y := z) rfl t ((frame_stack ha hb q' rfl rfl g).trans hz.symm)
  have v := phaseChange_repeat w q
  refine ⟨q, q', a, v.op.insert (fun _ => b), frame_injective (e := (label p r).forget) ?_⟩
  exact (frame_forget _).trans (frame_stack ha ((frame_changePhase v b).trans hb) q' rfl rfl g)

end Width.PhaseLift

end

end OAI.Geometry.ExoticSphere

/-! Orbit extension along `Skein.SpatialAlgebra` erasure. On each chosen family of positions,
sum decomposition of the bar extension. -/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Width.PhaseLift
open Skein.SpatialAlgebra Skein.EnhancedSewing Skein.PhasedTangle Function OAI.CategoryTheory.DG
  OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {S : PhasePair} (l : S.PhaseDecomposition)
  {M : Manifold.Collars.CollaredPiece 2} {b : Background .lifted M}
    (v : NoCompactInteriorComponent M)
  (N : Morita.RightModule (S.on b)) {K : Type} (r : K → GaugeShift M)
  (hr : Bijective (fun k => (r k).cohomologyClass))

abbrev forgetPhase (S : PhasePair) (b : Background .lifted M) :
    Morita.QuasiFunctor (S.on b) (S.on b.forget) DecoratedTangle.forget :=
  Morita.toQuasiFunctor (show Morita.DGFunctor (S.on b) (S.on b.forget) from S.forgetPhaseBackground
      b)

lemma forgetPhase_apply (S : PhasePair) {x y : DecoratedTangle b} (f : (S.on b).cohomHom x y) :
    (forgetPhase S b).mapCohomology f = S.forgetPhaseH x y f :=
  Morita.toQuasiFunctor_cohomology (show Morita.DGFunctor (S.on b)
      (S.on b.forget) from S.forgetPhaseBackground b) x y f

/-- Extension of modules along erasure. -/
abbrev extendScalars : Morita.RightModule (S.on b.forget) :=
  N ⊚ (forgetPhase S b).bimodule

private lemma range_shift (S : PhasePair) (x y : DecoratedTangle b) (r : GaugeShift M) :
    Set.range (S.forgetPhaseH (gaugeShift r x) (gaugeShift r y)) =
      Set.range (S.forgetPhaseH x y) := by
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    obtain ⟨w, rfl⟩ := (S.shiftH_bijective r x y).surjective w
    exact ⟨w, (S.shiftH_forgetPhaseH _ x y w).symm⟩
  · rintro ⟨w, rfl⟩
    exact ⟨_, S.shiftH_forgetPhaseH _ x y w⟩

private lemma range_recenter (S : PhasePair) (x y : DecoratedTangle b) (r : GaugeShift M) :
    Set.range (S.forgetPhaseH (gaugeShift r x) y) =
      Set.range (S.forgetPhaseH x (gaugeShift r⁻¹ y)) := by
  refine Eq.trans ?_ (range_shift S x (gaugeShift r⁻¹ y) r)
  let test := fun z : DecoratedTangle b => fun e : z.forget = y.forget =>
    Set.range (S.forgetPhaseAt (gaugeShift r x) z rfl e)
  have h (z : DecoratedTangle b) (hz : z = y) (e) : test y rfl = test z e := by subst z; rfl
  exact h _ (by rw [← gaugeShift_mul, mul_inv_cancel, gaugeShift_one]) _

include l v hr in
theorem directSum_over_shifts (x y : DecoratedTangle b) :
    LinearAlgebra.DirectSumPresentation (K := ℂ) (V := fun k => (S.on b).cohomHom
        (gaugeShift (r k) x) y)
      (Y := (S.on b.forget).cohomHom x.forget y.forget) (fun k => S.forgetPhaseAt
          (gaugeShift (r k) x) y (show _ = x.forget from rfl) rfl) := by
  have neg : Bijective (fun k => ((r k)⁻¹).cohomologyClass) := by
    simp only [GaugeShift.cohomologyClass_inv]
    exact neg_bijective.comp hr
  exact (l.orbit v x y _ neg).change id bijective_id (fun _ => l.faithful v ..)
    (fun _ => range_recenter S ..)

include l v hr in
def orbitBasis (x : DecoratedTangle b) :
    Morita.CohomologySum.RepresentableBasis (forgetPhase S b).bimodule
      (fun k => gaugeShift (r k) x) x.forget where
  generator k := (forgetPhase S b).mark (gaugeShift (r k) x)
  homogeneous k := (forgetPhase S b).degree_mark _
  directSum y :=
    (directSum_over_shifts l v r hr x y).post _ ((forgetPhase S b).universal y x.forget) fun _ z => by
      erw [← forgetPhase_apply S z]
      exact (forgetPhase S b).lift_mark z

include l v hr in
theorem subsingleton_extendScalars (x : DecoratedTangle b)
    (h : ∀ k, Subsingleton (N.cohomology () (gaugeShift (r k) x))) :
    Subsingleton ((extendScalars N).cohomology () x.forget) :=
  Morita.CohomologySum.subsingleton_of_directSum ((orbitBasis l v r hr x).directSum_bar N ()) h

include l v in
theorem bijective_of_extendScalars (x : DecoratedTangle b) (f : (S.on b).cohomHom x x)
    (h : Bijective ((extendScalars N).rightEndAction () (S.forgetPhaseH _ _ f))) :
    Bijective (N.rightEndAction () f) := by
  have bpick : Bijective (fun g => (GaugeShift.representative (M := M) g).cohomologyClass) := by
    simp only [GaugeShift.representative_cohomologyClass]; exact bijective_id
  let ok (F : Morita.DGFunctor (S.on b) (S.on b)) :=
    Bijective (N.rightEndAction () (mapH (F.map x x) f))
  have yes (g) : ok (S.pushShift b (GaugeShift.representative g)) := by
    refine (orbitBasis l v _ bpick x).bijective_action N () (S.forgetPhaseH x x f)
      (fun k => S.shiftH (GaugeShift.representative k) x x f) ?_ h g
    intro k
    let u := S.shiftH (GaugeShift.representative k) x x f
    exact (congrArg ((forgetPhase S b).bimodule.rightAction ((forgetPhase S b).mark
            (gaugeShift (GaugeShift.representative k) x)))
      ((forgetPhase_apply S u).trans (S.shiftH_forgetPhaseH _ x x f)).symm).trans
        ((forgetPhase S b).lift_mark u)
  have z := yes 0
  rw [GaugeShift.representative_zero, S.pushShift_one] at z
  change Bijective (N.rightEndAction () (mapH ((S.on b).homComplex x x).id f)) at z
  rw [mapH_id] at z
  exact z

include l in
theorem subsingleton_of_no_lift (y : DecoratedTangle b.forget) (hy : y ∉ PhasePair.lifts b) :
    Subsingleton ((extendScalars N).cohomology () y) := by
  let lamps : Morita.CohomologySum.RepresentableBasis (forgetPhase S b).bimodule (Empty.elim) y := {
    generator := fun e => e.elim
    homogeneous := fun e => e.elim
    directSum := fun z => {
      spans := fun _ => ⟨∅, fun e => e.elim,
        (l.orthogonal b y z.forget (fun h => hy (h.mpr ⟨z, rfl⟩))).allEq _ _⟩
      independent := fun _ _ _ e => e.elim
    }
  }
  exact (lamps.directSum_bar N ()).subsingleton inferInstance

end Width.PhaseLift

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.lazyProjDelta false
namespace Width.PhaseLift
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG
  _root_.CategoryTheory Category Function
open Skein.TangleCategory Skein.EnhancedSewing Skein.PhasedTangle Skein.SpatialAlgebra
  OAI.CategoryTheory.BigradedDG.MarkedRepresentation Skein.Cylinder Skein.SweepTrace
open Sweep.Graph Sweep.Graph.FramedRing Sweep.Graph.PosedTrace Sweep.Graph.WidthReduction

variable {S : PhasePair}

section Pay
open Manifold.Gluing OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc Skein.FramedFamily
variable (R : S.Reflection) {Y : Manifold.Collars.OrientedManifold 2}
  {p q : SurfacePoints .lifted Y}

private lemma push_compression {f : Y.X × Band → Y.X × Band} {hf : Topology.IsOpenEmbedding f}
    (e : f = Prod.map id leftHalf) (u : Hc (Y.X × Band) 1) :
    Hc.push hf 1 u = u := by
  subst f
  have align : VertexCharge.OrientedBandEmbedding leftHalf 1 := by
    apply VertexCharge.orientedBandEmbedding_pos
    · unfold leftHalf; fun_prop
    · intro a b h
      exact div_lt_div_of_pos_right (sub_lt_sub_right (show a.val < b.val from h) _) (by norm_num)
  let := locallyCompact_interior Y
  exact (VertexCharge.band_push align u).trans (one_smul ℤ _)

lemma shift_stack (a : labelOperations.cylinderTangle p q) (b : labelOperations.cylinderTangle q p)
    (u : Hc Y.cylinder.inside.X 1) :
    ∃ r : GaugeShift Y.cylinder, r.cohomologyClass = u ∧ ∃ a' : labelOperations.cylinderTangle p q,
      gaugeShift r ((MarkedRepresentation.enter R p p).obj
          ((labelOperations.stack p q p).obj a b)) =
        (MarkedRepresentation.enter R p p).obj ((labelOperations.stack p q p).obj a' b) := by
  obtain ⟨d, h⟩ := VertexCharge.PhaseShift.dipping a u
  let op := labelOperations.stack p q p
  have hs : VertexCharge.PhaseShift (op.obj a b) (op.obj d.toTangle b) u :=
    push_compression (labelOperations.stack_maps p q p).1 u ▸ h.left op b
  let v t := (MarkedRepresentation.enter R p p).obj (op.obj t b)
  have e : (v a).forget = (v d.toTangle).forget :=
    DecoratedTangle.unphased_ext (tangle_ext (without_expected_type congrArg Tangle.w hs.same))
  let r := delta _ _ e
  exact ⟨r, r.cohomologyClass_rep.uniq hs.value, d.toTangle, gaugeShift_delta ..⟩

lemma subsingleton_on_stack (l : S.PhaseDecomposition)
    (N : Morita.RightModule (S.on (label p p).signature))
    (a : labelOperations.cylinderTangle p q) (b : labelOperations.cylinderTangle q p)
    (zero : ∀ c, Subsingleton
      (N.cohomology () ((MarkedRepresentation.enter R p p).obj ((labelOperations.stack p q p).obj c b)))) :
    Subsingleton ((extendScalars N).cohomology ()
      ((MarkedRepresentation.enter R p p).obj ((labelOperations.stack p q p).obj a b)).forget) := by
  choose r hr hc using shift_stack R a b
  refine subsingleton_extendScalars l (strip_noncompactComponents Y) N r ?_ _ (fun u => ?_)
  · rw [show (fun u => (r u).cohomologyClass) = id from funext hr]
    exact bijective_id
  · obtain ⟨c, e⟩ := hc u
    rw [e]
    exact zero _

end Pay

variable [Skein.CylinderReparam.IntervalOperations] (R : S.Reflection)

def VanishesBelow (p : Sweep.MarkedTorus AnnularWords.models)
    (N : Morita.RightModule (S.on (label p p).signature)) : Prop :=
  ∀ q : Sweep.MarkedTorus AnnularWords.models, Sweep.width q < Sweep.width p →
    ∀ a b, Subsingleton (N.cohomology ()
      ((MarkedRepresentation.enter R p p).obj ((labelOperations.stack p q p).obj a b)))

variable {R}

theorem vanishesBelow_extendScalars (l : S.PhaseDecomposition)
    {p : Sweep.MarkedTorus AnnularWords.models}
    (N : Morita.RightModule (S.on (label p p).signature)) (h : VanishesBelow R p N) :
    KillsLowerWidth p.points (extendScalars N) := by
  intro d wt x y
  by_cases e : Skein.CylinderReparam.concat x y rfl .half ∈ PhasePair.lifts (label p p).signature
  · obtain ⟨z, hz⟩ := e
    obtain ⟨q, f, a, b, E⟩ := exists_stack_lift p p d x y .half z hz

    obtain ⟨a, rfl⟩ := (DGCat.obj_bijective (MarkedRepresentation.enter R p q)).surjective a
    obtain ⟨b, rfl⟩ := (DGCat.obj_bijective (MarkedRepresentation.enter R q p)).surjective b
    rw [← enter_stack] at E
    rw [← E]
    exact subsingleton_on_stack R l N a b (fun c => h q (show width q.points < _ by rw [f]; exact wt) c b)
  · exact subsingleton_of_no_lift l N _ e

section
omit [Skein.CylinderReparam.IntervalOperations]
variable {A B : DGCat}

private abbrev ActsBijectively {I : Type} {D : Morita.IndexedCategory I} (N : Morita.RightModule D)
    {i} (x : D.cohomHom i i) :=
  Bijective (N.rightEndAction () x)

private lemma actsBijectively_cast (N : Morita.RightModule A.bundled.underlying) {i j} (e : i = j)
    (x : A.bundled.underlying.cohomHom i i) :
    ActsBijectively N (Morita.castEnd (A := A.bundled.underlying) e x) → ActsBijectively N x := by subst j; exact id

private lemma action_endMap (f : A ⟶ B) {i j} (e : f.obj i = j) (x) :
    ((fieldGraph f).toEnd i j e).mapCohomology (i := ()) (i' := ()) x = inducedEndMap f e x := by
  subst j
  exact Morita.toQuasiFunctor_cohomology (toFun f) i i x

private lemma action_restriction (N : Morita.RightModule B.bundled.underlying) (f : A ⟶ B) {i j}
    (e : f.obj i = j)
    (x : A.bundled.underlying.cohomHom i i) :
    ActsBijectively (N.resR (toFun f)) x → ActsBijectively N (inducedEndMap f e x) := by
  subst j
  have h :
      (N.resR (toFun f)).rightEndAction () x = N.rightEndAction () (inducedEndMap f rfl x) := by
    funext y
    obtain ⟨_, _, rfl⟩ := (A.bundled.underlying.homComplex i i).surj x
    obtain ⟨_, _, rfl⟩ := ((N.resR (toFun f)).c () i).surj y
    rfl
  unfold ActsBijectively
  rw [h]
  exact id

private theorem actsBijectively_of_transfer {C : DGCat} (f : A ⟶ C) [IsIso f] (g : A ⟶ B)
    {i j} (e : g.obj i = j) (x : A.bundled.underlying.cohomHom i i)
    (N : Morita.RightModule B.bundled.underlying)
    (test : ∀ M : Morita.RightModule C.bundled.underlying,
      (∀ y, Subsingleton (N.cohomology () (g.obj y)) → Subsingleton (M.cohomology () (f.obj y))) →
      ActsBijectively M (inducedEndMap f rfl x)) :
    ActsBijectively N (((fieldGraph g).toEnd i j e).mapCohomology (i := ()) (i' := ()) x) := by
  let k := inv f ≫ g
  have hk : f ≫ k = g := IsIso.hom_inv_id_assoc f g
  have et : k.obj (f.obj i) = j := (DGCat.obj_congr hk i).trans e
  rw [action_endMap, inducedEndMap_congr hk.symm e et, inducedEndMap_comp f k rfl et]
  refine action_restriction N k et _ (test _ (fun y h => ?_))
  change Subsingleton (N.cohomology () ((f ≫ k).obj y))
  rw [hk]
  exact h

end

variable {v : R.GaugeDecomposition} {F : Skein.SweepTrace.Sweep S.places}
  {T : Sweep.SweepSystem R.diskAction labelOperations AnnularWords.models}

private theorem actsBijectively_leadingTerm (l : S.PhaseDecomposition)
    (r : LiftsTorusTrace (R.reflectionData v) F T) (h : BareLeadingCoeffBijective F)
    (p : Sweep.MarkedTorus AnnularWords.models) (pos : 0 < Sweep.width p)
    (N : Morita.RightModule (S.on (label p p).signature)) (hz : VanishesBelow R p N) :
    ActsBijectively N (inducedEndMap (MarkedRepresentation.enter R p p) rfl
        (T.mode p (Sweep.width p))) := by
  let unit := (MarkedRepresentation.enter R p p).obj (labelOperations.unit p)
  let w := T.mode p (Sweep.width p)
  let c := inducedEndMap (MarkedRepresentation.enter R p p) rfl w
  have e : (S.forgetPhaseBackground (label p p).signature).obj unit = throughWire p.points :=
    route_unit R p
  have fee :
      inducedEndMap (S.forgetPhaseBackground (label p p).signature) e c =
        (pairedSeries F p.points (Sweep.width p)).val :=
    (inducedEndMap_comp (MarkedRepresentation.enter R p p) (S.forgetPhaseBackground (label p p).signature) rfl e w).symm.trans
      (route_pairedSeries r p _)
  have g :
      ActsBijectively (extendScalars N) (inducedEndMap (S.forgetPhaseBackground
            (label p p).signature) e c) := by
    rw [fee]
    exact h p pos (extendScalars N) (vanishesBelow_extendScalars l N hz)
  exact bijective_of_extendScalars l (strip_noncompactComponents _) N unit c
    (actsBijectively_cast (A := (S.on (label p p).signature.forget).toCategory) (extendScalars N) e _ g)

theorem leadingTerm_bijective (l : S.PhaseDecomposition)
    (r : LiftsTorusTrace (R.reflectionData v) F T) (h : BareLeadingCoeffBijective F) :
    Sweep.WidthBound T := by
  intro s e x a N pos thin
  let p := a.p
  let f := MarkedRepresentation.enter R p p
  let g :
      (labelOperations.cylinderCategory R.diskAction p p).toCategory ⟶
        (R.diskAction.C s).toCategory :=
    Skein.SpatialAlgebra.phasedUnary (S.globalDiagram .lifted) a.placement
  refine actsBijectively_of_transfer f g (i := labelOperations.unit p) (j := x) a.image_unit
    (T.mode p (Sweep.width p)) N
    (fun M t => actsBijectively_leadingTerm l r h p pos M ?_)
  exact fun q wt b c => t _ (thin _ ⟨q, wt, b, c, rfl⟩)

end Width.PhaseLift

end

end OAI.Geometry.ExoticSphere
