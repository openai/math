import OAI.CategoryTheory.StrictBar.ClassTransport
import OAI.Geometry.Skein.CylinderReflection
import OAI.Geometry.Skein.SpatialAlgebra.Reflection
import OAI.Geometry.Skein.WeightedTangle.DiskCuts

/-!
Inserting a dot at a port gives a signed action. Distinct strand weights yield a nonzero weighted
sum for the two-strand configuration.
-/

namespace OAI.Geometry.Skein.WeightedTangle.PortAction

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily
open PhasedTangle hiding ordinaryUnary
open TangleCategory (Frame support pullFrame)
open PortShape OAI.CategoryTheory.DG _root_.CategoryTheory Category

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

open SpatialAlgebra OAI.CategoryTheory.StrictBar OAI.CategoryTheory.DG.DGCat
  OAI.Algebra.BigradedComplex

section micro
variable {h : EnhancedSewing.PhaseMode} {F G K : GlobalDiagram h} {b : Background h M}
  {c : Background h N}

lemma headwise_mic (u : Mirror F) (a : Color (allSignatures h) P) :
    u.headwise a ≫ opp.map (fiberInclusion F a.minus) = fiberInclusion F a ≫
      u.component (singleton a) := by
  unfold fiberInclusion
  rw [opp.map_comp, u.fiber_enter_assoc, assoc]
  exact congrArg (_ ≫ ·) (InvolutionData.Equivariant.component_labelInclusion u (renameMinus h)
      (singleton a))

def actualInclusion (F : GlobalDiagram h) (b : Background h M) :
    (actual F b).toCategory ⟶ F.obj (singleton (vertex b)) :=
  toVertexFiber F b ≫ fiberInclusion F (vertex b)

lemma ff_actualInclusion (F : GlobalDiagram h) (b : Background h M) :
    QuasiFullyFaithful (actualInclusion F b) :=
  qff_inducedInclusion fun a : DecoratedTangle b => mark F (ofObject a).singleton

@[reassoc] lemma push_actualInclusion (F : GlobalDiagram h) (f : PhasedTangle.Unary b c) :
    push F f ≫ actualInclusion F c = actualInclusion F b ≫
      F.map (vertexUnary f).active_toArrow := by
  unfold actualInclusion
  rw [push_enter_assoc, fiberUnary_fiberInclusion, assoc]

@[reassoc] lemma flip_actualInclusion (u : Mirror F) (b : Background h M) :
    u.flip b ≫ opp.map (actualInclusion F b.opposite) = actualInclusion F b ≫
      u.component (singleton (vertex b)) := by
  unfold actualInclusion
  erw [opp.map_comp, u.flip_enter_assoc, headwise_mic]
  exact (assoc ..).symm

def inducedFunctor (f : F ⟶ G) (b : Background h M) :
    (actual F b).toCategory ⟶ (actual G b).toCategory :=
  liftToInduced (A := (fiber G (vertex b)).toCategory) ofObject
    (toVertexFiber F b ≫ fiberMap f (vertex b)) id (fun _ => rfl)

@[reassoc] lemma inducedFunctor_enter (f : F ⟶ G) (b : Background h M) :
    inducedFunctor f b ≫ toVertexFiber G b = toVertexFiber F b ≫ fiberMap f (vertex b) := rfl

@[reassoc] lemma inducedFunctor_actualInclusion (f : F ⟶ G) (b : Background h M) :
    inducedFunctor f b ≫ actualInclusion G b = actualInclusion F b ≫ f.app _ := by
  unfold actualInclusion; rw [inducedFunctor_enter_assoc, fiberMap_fiberInclusion, assoc]

@[reassoc] lemma inducedFunctor_comp (f : F ⟶ G) (g : G ⟶ K) (b : Background h M) :
    inducedFunctor (f ≫ g) b = inducedFunctor f b ≫ inducedFunctor g b := by
  rw [← cancel_mono (toVertexFiber K b), assoc, inducedFunctor_enter, inducedFunctor_enter,
      inducedFunctor_enter_assoc,
    fiberMap_comp]

@[reassoc] lemma inducedFunctor_push (f : F ⟶ G) (p : PhasedTangle.Unary b c) :
    push F p ≫ inducedFunctor f c = inducedFunctor f b ≫ push G p := by
  rw [← cancel_mono (toVertexFiber G c), assoc, assoc, inducedFunctor_enter, push_enter_assoc,
      push_enter,
    inducedFunctor_enter_assoc, fiberMap_unary]

lemma inducedFunctor_ff (f : F ⟶ G) (b : Background h M)
    (w : QuasiFullyFaithful (f.app (singleton (vertex b)))) :
    QuasiFullyFaithful (inducedFunctor f b) :=
  QuasiFullyFaithful.left (by rw [inducedFunctor_actualInclusion]; exact (ff_actualInclusion F b).comp w) (ff_actualInclusion G b)

@[reassoc] lemma inducedFunctor_flip (u : Mirror F) (v : Mirror G)
    (f : F ⟶ G) (w : u.Intertwines v f) (b : Background h M) :
    inducedFunctor f b ≫ v.flip b = u.flip b ≫ opp.map (inducedFunctor f b.opposite) := by
  suffices (inducedFunctor f b ≫ v.flip b) ≫ opp.map (actualInclusion G b.opposite) =
      (u.flip b ≫ opp.map (inducedFunctor f b.opposite)) ≫ opp.map (actualInclusion G b.opposite) from
    inducedInclusion_ext (A := opp.obj (G.obj _)) (fun a : DecoratedTangle b.opposite => mark G (ofObject a).singleton)
      (fun _ => rfl) this
  rw [assoc, assoc, flip_actualInclusion, inducedFunctor_actualInclusion_assoc, ← opp.map_comp,
      inducedFunctor_actualInclusion, opp.map_comp,
    flip_actualInclusion_assoc]
  exact congrArg (_ ≫ ·) ((u.equivariant_component_iff v f).mp w _)

end micro

namespace ThroughStrand

abbrev discFlip : PhasedTangle.Unary unitBoundary.signature.opposite unitBoundary.signature :=
  unitBoundary.flip

lemma discFlip_verticalArc : discFlip.insert (fun _ => verticalArc.opposite) = verticalArc :=
  (Cylinder.mirror_act _).trans (congrArg Cylinder.ExtendedDecoration.act
      (Cylinder.ExtendedDecoration.mirror_through _))

abbrev category (F : GlobalDiagram .bare) := (actual F unitBoundary.signature).toCategory

abbrev End (F : GlobalDiagram .bare) := EndClass (category F) verticalArc

def turn {F : GlobalDiagram .bare} (u : Mirror F) : category F ⟶ opp.obj (category F) :=
  u.flip unitBoundary.signature ≫ opp.map (push F discFlip)

lemma turn_verticalArc {F : GlobalDiagram .bare} (u : Mirror F) :
    (turn u).obj verticalArc = verticalArc := discFlip_verticalArc

@[reassoc] lemma inducedFunctor_turn {F G : GlobalDiagram .bare} (u : Mirror F) (v : Mirror G)
    (f : F ⟶ G) (w : u.Intertwines v f) :
   inducedFunctor f unitBoundary.signature ≫ turn v = turn u ≫
     opp.map (inducedFunctor f unitBoundary.signature) := by
  unfold turn
  rw [inducedFunctor_flip_assoc u v f w, assoc, ← opp.map_comp, ← opp.map_comp, inducedFunctor_push]

end ThroughStrand

structure StrandDot (F : GlobalDiagram .bare) where
  dot : ThroughStrand.End F
  gr : CategoryTheory.BigradedDG.Morita.Homogeneous (0, 2) dot
  concentrated : ConcentratedCohomology ((ThroughStrand.category F).homComplex ThroughStrand.verticalArc ThroughStrand.verticalArc)

namespace StrandDot

variable {F G K : GlobalDiagram .bare} (a : StrandDot F) (b : StrandDot G) (c : StrandDot K)

def Symmetric (u : Mirror F) : Prop :=
  MapsClass (ThroughStrand.turn u) (y := ThroughStrand.verticalArc) a.dot a.dot

def PreservesDot (f : F ⟶ G) : Prop :=
  MapsClass (inducedFunctor f ThroughStrand.unitBoundary.signature) a.dot b.dot

variable {a b c}

lemma PreservesDot.right {f : F ⟶ G} {g : G ⟶ K} (s : a.PreservesDot b f)
    (t : a.PreservesDot c (f ≫ g)) :
    b.PreservesDot c g :=
  MapsClass.right s (by rw [← inducedFunctor_comp]; exact t)

end StrandDot

section

variable {A B : DGCat} {f : A ⟶ B} {x : A.Obj} {y : B.Obj}

/-- Opposite of a signal on endomorphisms. -/
lemma sendOpp {u : EndClass A x} {v : EndClass B y} (h : MapsClass f u v) :
    MapsClass (opp.map f) (x := x) (y := y) u v := by
  obtain ⟨rfl, p⟩ := h
  exact ⟨rfl, p⟩

lemma concentratedCohomology_iff (e : f.obj x = y) (h : Bijective (mapClass f e)) :
    ConcentratedCohomology (A.homComplex x x) ↔ ConcentratedCohomology (B.homComplex y y) := by
  constructor
  · intro p d hd b hb
    obtain ⟨a, rfl⟩ := h.2 b
    rw [p d hd _ ((mapClass f e).reflects_degree h.1 hb), map_zero]
  · intro p d hd a ha
    exact h.1 (by rw [p d hd _ ((mapClass f e).map_degree ha), map_zero])

end

namespace ThroughStrand

def BijectiveOnArc {F G : GlobalDiagram .bare} (f : F ⟶ G) : Prop :=
  Bijective (mapClass (inducedFunctor f unitBoundary.signature) (x := verticalArc) rfl)

lemma bijectiveOnArc {F G : GlobalDiagram .bare} (f : F ⟶ G)
    (w : QuasiFullyFaithful (inducedFunctor f unitBoundary.signature)) :
    BijectiveOnArc f :=
  MapsClass.bij w rfl

end ThroughStrand

namespace StrandDot

variable {F G K : GlobalDiagram .bare} {a : StrandDot F} {b : StrandDot G} {c : StrandDot K}

lemma PreservesDot.symmetric {u : Mirror F} {v : Mirror G} {f : F ⟶ G}
    (t : a.PreservesDot b f) (w : u.Intertwines v f) (h : a.Symmetric u) : b.Symmetric v :=
  MapsClass.right t (by rw [ThroughStrand.inducedFunctor_turn u v f w]; exact MapsClass.comp h (sendOpp t))

def post (a : StrandDot F) (f : F ⟶ G) (w : ThroughStrand.BijectiveOnArc f) : StrandDot G where
  dot := mapClass (inducedFunctor f ThroughStrand.unitBoundary.signature) rfl a.dot
  gr := CategoryTheory.BigradedDG.Morita.CohomologyMap.map_degree _ a.gr
  concentrated := (concentratedCohomology_iff rfl w).mp a.concentrated

lemma preservesDot_post (a : StrandDot F) (f : F ⟶ G) (w : ThroughStrand.BijectiveOnArc f) :
    a.PreservesDot (a.post f w) f := ⟨rfl, rfl⟩

end StrandDot

structure NearPort (p : Port M) (ε : ℝ) (e : Manifold.Collars.planeCylinder.inside.X → M.inside.X) :
    Prop where
  inside (x) : ∃ (y : Plane) (t : OpenUnit), ‖y‖ < ε ∧ t.val < ε ∧ e x = p.half (y, t)

  axis (t : Band) : ∃ d : OpenUnit, d.val < ε ∧ e (ThroughStrand.centralFrame.pt, t) = p.half (0, d)

structure DotInsertion (p : Port M) (ε : ℝ) {s : WeightedTangle.Boundary M}
    (x : DecoratedTangle s) where
  op : PhasedTangle.Unary ThroughStrand.unitBoundary.signature s
  localized : NearPort p ε (op.placements ()).f
  exact : op.insert (fun _ => ThroughStrand.verticalArc) = x

namespace DotInsertion
variable {F G : GlobalDiagram .bare} {p : Port M} {ε : ℝ} {s : WeightedTangle.Boundary M}
  {x : DecoratedTangle s}

def dotAction (k : DotInsertion p ε x) (a : StrandDot F) : EndClass (actual F s).toCategory x :=
  mapClass (push F k.op) k.exact a.dot

lemma signal (k : DotInsertion p ε x) (a : StrandDot F) :
    MapsClass (push F k.op) a.dot (k.dotAction a) := ⟨k.exact, rfl⟩

lemma naturality (k : DotInsertion p ε x) {a : StrandDot F} {b : StrandDot G}
    {f : F ⟶ G} (w : a.PreservesDot b f) :
    MapsClass (inducedFunctor f s) (k.dotAction a) (k.dotAction b) :=
  (k.signal a).right (by rw [inducedFunctor_push]; exact MapsClass.comp w (k.signal b))

end DotInsertion

abbrev PortInsertions (s : WeightedTangle.Site M) (ε : ℝ) (x : DecoratedTangle s.boundary) :=
  ∀ n : s.ports, DotInsertion (s.port n) ε x

def signedWeight (s : WeightedTangle.Site M) (price : ℕ → ℝ) (n : s.ports) : ℝ :=
  if (s.port n).out then price n else -price n

def PortInsertions.weightedAction {s : WeightedTangle.Site M} {ε : ℝ}
    {x : DecoratedTangle s.boundary} {F : GlobalDiagram .bare}
    (u : PortInsertions s ε x) (a : StrandDot F) (price : ℕ → ℝ) :
    EndClass (actual F s.boundary).toCategory x :=
  ∑ n : s.ports, (signedWeight s price n : ℂ) • (u n).dotAction a

end

end OAI.Geometry.Skein.WeightedTangle.PortAction

namespace OAI.Geometry.Skein.WeightedTangle.PortAction

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily PhasedTangle
open Crossing SpatialAlgebra

open Subdivision OAI.CategoryTheory.StrictBar

variable {F : GlobalDiagram .bare}

namespace StrandDot

structure EvaluatesGenerators (a : StrandDot F) : Prop where
  arc (c : NonzeroWeight) (ε : ℝ) (u : PortInsertions (arcSite c) ε ThroughStrand.verticalArc) (price : ℕ → ℝ)
    (h : ∀ i : (arcSite c).ports, price i = ((arcSite c).port i).weight) :
      u.weightedAction a price = 0
  nonzero_on_pair (k : Bool → ℝ) (hne : k false ≠ k true)
    (ε : ℝ) (u : PortInsertions (crossingSite k standardFraming) ε straight) (price : ℕ → ℝ)
    (h : ∀ i : (crossingSite k standardFraming).ports, price i = ((crossingSite k standardFraming).port i).weight) :
      u.weightedAction a price ≠ 0

end StrandDot

namespace DotEvaluation

structure ArcInsertion {s : WeightedTangle.Boundary Manifold.Collars.planeCylinder}
    (x : DecoratedTangle s) where
  op : PhasedTangle.Unary ThroughStrand.unitBoundary.signature s
  exact : op.insert (fun _ => ThroughStrand.verticalArc) = x

variable {s : WeightedTangle.Boundary Manifold.Collars.planeCylinder} {x : DecoratedTangle s}

abbrev TangleEndClass (F : GlobalDiagram .bare) (a : DecoratedTangle s) := EndClass (actual F s).toCategory a

def ArcInsertion.dotImage (f : ArcInsertion x) (d : ThroughStrand.End F) : TangleEndClass F x :=
  mapClass (push F f.op) f.exact d

open ThroughStrand (centralFrame verticalArc)

def root (t : Band) : Manifold.Collars.DiskPoint × Band := (centralFrame.pt, t)

def ArcInsertion.top (f : ArcInsertion x) (t : Band) : Manifold.Collars.DiskPoint × Band :=
  (f.op.placements ()).f (root t)

def SeparatesStrands (d : ThroughStrand.End F) : Prop :=
  (∀ f : ArcInsertion verticalArc, (f.top 0).1 = centralFrame.pt → f.dotImage d = d) ∧
  ∃ leg : Bool → TangleEndClass F straight, leg false ≠ leg true ∧
    ∀ (f : ArcInsertion straight) (i : Bool), (f.top 0).1 = straightEnds.pt i → f.dotImage d = leg i

variable {ε : ℝ}

def dotEvaluation {p : Port Manifold.Collars.planeCylinder} (k : DotInsertion p ε x) :
    ArcInsertion x :=
  ⟨k.op, k.exact⟩

lemma top_dotEvaluation {b : FramedPoint} {i : Bool} {c : ℝ} {nc : c ≠ 0}
    (k : DotInsertion (b.port i c nc) ε x) :
    ((dotEvaluation k).top 0).1 = b.pt := by
  obtain ⟨t, _, eq⟩ := k.localized.axis 0
  change ((k.op.placements ()).f (centralFrame.pt, 0)).1 = _
  rw [eq, Port.half, FramedPoint.port_chart, comp_apply, FramedPoint.chart_zero]
  cases i
  · erw [Cylinder.cylinder_rise_inl]
  · erw [Cylinder.cylinder_rise_inr]

variable {a : StrandDot F}

lemma arc' {M : Type} [AddCommGroup M] [Module ℂ M] (c : ℝ) (d : M) :
    ∑ i : Fin 2, ((if side i then c else -c : ℝ) : ℂ) • d = 0 := by
  rw [← side.symm.sum_comp]
  simp

lemma arc (d : SeparatesStrands a.dot) (c : NonzeroWeight)
    (u : PortInsertions (arcSite c) ε verticalArc) (price : ℕ → ℝ)
    (h : ∀ i : (arcSite c).ports, price i = ((arcSite c).port i).weight) :
    u.weightedAction a price = 0 := by
  have w (i : (arcSite c).ports) :
      (u i).dotAction a = a.dot :=
    d.1 (dotEvaluation (u i)) (top_dotEvaluation (b := centralFrame) (i := side i) (c := c.val) (nc := c.prop) (u i))
  rw [PortInsertions.weightedAction]
  simp_rw [w, signedWeight, h, arcSite_wt, arcSite_out]
  exact arc' c.val a.dot

variable {k : Bool → ℝ}

def sign (b : Bool) (z : ℝ) : ℝ :=
  if b then z else -z

lemma signed_sum {M : Type} [AddCommGroup M] [Module ℂ M] (leg : Bool → M)
    [Fintype {i // k i ≠ 0}] :
    ∑ p : PortIndices k, ((sign p.1 (k p.2) : ℂ)) • leg (xor p.1 p.2) =
      ((k true - k false : ℂ)) • (leg false - leg true) := by
  classical
  rw [Fintype.sum_prod_type]
  have sub (b) :
      ∑ i : {i // k i ≠ 0}, (sign b (k i) : ℂ) • leg (xor b i) =
        ∑ i, (sign b (k i) : ℂ) • leg (xor b i) := by
    apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
    · intro i ni
      have hz : k i = 0 := by_contra fun hh => ni ⟨⟨i, hh⟩, rfl⟩
      simp [hz, sign]
    · exact fun _ => rfl
  simp_rw [sub]
  simp [sign, sub_smul, smul_sub]
  abel

lemma signed_sum' {M : Type} [AddCommGroup M] [Module ℂ M] (leg : Bool → M)
    (n : leg false ≠ leg true)
    (hne : k false ≠ k true) :
    ∑ i : Fin (count k), (sign (portIndex k i).1 (k (portIndex k i).2) : ℂ) • leg
      (xor (portIndex k i).1 (portIndex k i).2) ≠ 0 := by
  classical
  rw [← (portIndex k).symm.sum_comp]
  simp_rw [Equiv.apply_symm_apply]
  rw [signed_sum]
  exact smul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hne.symm)) (sub_ne_zero.mpr n)

lemma equivariantModels (k : Bool → ℝ) (i) :
    ((crossingSite k standardFraming).port i).out = (portIndex k i).1 ∧
      ((crossingSite k standardFraming).port i).weight = k (portIndex k i).2 := by
  have p :
      (crossingSite k standardFraming).port i =
        ((endpoints standardFraming (portIndex k i).1).points (portIndex k i).2).port
    (portIndex k i).1 (k (portIndex k i).2) (portIndex k i).2.property := rfl
  rw [p, FramedPoint.out_port, FramedPoint.wt_port]
  exact ⟨rfl, rfl⟩

lemma dotAction_eq {p : Port Manifold.Collars.planeCylinder} (v : DotInsertion p ε x)
    (a : StrandDot F) :
    v.dotAction a = (dotEvaluation v).dotImage a.dot := rfl

lemma weighted_sum_ne_zero (d : SeparatesStrands a.dot) (hne : k false ≠ k true)
    (u : PortInsertions (crossingSite k standardFraming) ε straight) (price : ℕ → ℝ)
    (h : ∀ i : (crossingSite k standardFraming).ports, price i =
        ((crossingSite k standardFraming).port i).weight) :
    u.weightedAction a price ≠ 0 := by
  classical
  obtain ⟨leg, n, hit⟩ := d.2
  have sw (b i : Bool) :
      (endpoints standardFraming b).pt i = straightEnds.pt (xor b i) := by
    cases b
    · cases i <;> rfl
    · simpa [EndpointConfig.pt, straightEnds] using congrArg FramedPoint.pt (endpoints_swap (!i))
  have where_ (i : (crossingSite k standardFraming).ports) :
      (u i).dotAction a = leg (xor (portIndex k i).1 (portIndex k i).2.val) :=
    (dotAction_eq _ _).trans <| hit (dotEvaluation (u i)) _ ((top_dotEvaluation (b:=(endpoints standardFraming (portIndex k i).1).points (portIndex k i).2)
      (i := (portIndex k i).1) (c := k (portIndex k i).2) (nc := (portIndex k i).2.property) (u i)).trans
      (sw _ _))
  have ratio (i : (crossingSite k standardFraming).ports) :
      signedWeight _ price i = sign (portIndex k i).1 (k (portIndex k i).2) := by
    rw [signedWeight, h, (equivariantModels k i).1, (equivariantModels k i).2]
    rfl
  rw [PortInsertions.weightedAction]
  simp_rw [where_, ratio]
  exact signed_sum' leg n hne

theorem counts (d : SeparatesStrands a.dot) : a.EvaluatesGenerators where
  arc c _ u := DotEvaluation.arc d c u
  nonzero_on_pair _ ne _ := weighted_sum_ne_zero d ne

end DotEvaluation

end

end OAI.Geometry.Skein.WeightedTangle.PortAction
