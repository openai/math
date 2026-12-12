import OAI.Geometry.ExoticSphere.Sweep.ForgettingLifts
import OAI.Geometry.Skein.SpatialAlgebra.CylinderAlgebraOfDiagram
import OAI.Geometry.Tangle.FramedIsotopy
import OAI.Geometry.Tangle.TorusCharge

/-!
Transport the degree bound, chart calculation and reflection identity from the standard sweep to
arbitrary admissible coordinates.
-/

/-!
## Reparametrizing both sweep factors

Positive *total* product charts carrying one through to another.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.lazyProjDelta false
set_option genInjectivity false

namespace Sweep.Graph.Reparametrization
open Manifold.Gluing Manifold.Cutting Function
open Skein Skein.TangleCategory Skein.FramedFamily Skein.PhasedTangle Skein.Cylinder
  Skein.SpatialAlgebra Skein.EnhancedSewing
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open FramedRing (tor)
open PosedTrace
open Skein.CylinderMovie (applyUnary nest selfOp)
private local instance : T2Space tor.X := tor.hausdorff

def time : Bool → (Band → Band)
  | false => reverseBand
  | true => id

lemma time_invol (hand : Bool) : Involutive (time hand) := by
  cases hand
  · exact FramedRing.invol_bounce
  · exact fun _ => rfl

open CrossingBounds (TangentMap) in
lemma switch_time (hand : Bool) :
    switch (time hand) true = hand := by
  cases hand
  · have j :=
      TangentMap.of (v := (1 : ℝ)) (LocalDiffeoAt.smoothAt (FramedRing.negative_bounce.regular 0))

    have e : derivAt openBand openBand reverseBand 0 (1 : ℝ) = (-1 : ℝ) :=
      j.scalar.uniq (TangentMap.band 0 1).neg
    suffices ¬ (0 : ℝ) < derivAt openBand openBand reverseBand 0 (1 : ℝ) by
      unfold switch; exact ite_eq_right this
    rw [e]; norm_num
  · suffices (0 : ℝ) < derivAt openBand openBand id 0 (1 : ℝ) by
      unfold switch; exact ite_eq_left this
    rw [d_id]; exact (zero_lt_one : (0 : ℝ) < 1)

/-- Sheet diffeomorphism of sign `hand`, carrying the framed points. -/
structure ConfigurationChange (p q : Configuration tor) (hand : Bool) where
  f : tor.X → tor.X
  pos : Manifold.Orientation.PreservesOrientation tor.orientation (cond hand tor.orientation tor.orientation.neg) f
  bi : Bijective f
  frames : pullFrame tor.toOpenManifold (B := tor.toOpenManifold) f q.w = p.w

namespace ConfigurationChange

variable {p q : Configuration tor} {hand : Bool} (w : ConfigurationChange p q hand)

lemma here (z) : LocalDiffeoAt tor.toOpenManifold tor.toOpenManifold w.f z :=
  w.pos.regular _

def equiv : tor.X ≃ tor.X := Equiv.ofBijective w.f w.bi

def symm : ConfigurationChange q p hand where
  f := w.equiv.symm
  pos := by
    have e := w.pos.inverse (g := w.equiv.symm) w.equiv.left_inv w.bi.2
    cases hand
    · exact e.negR
    · exact e
  bi := w.equiv.symm.bijective
  frames := by
    funext y
    obtain ⟨x, rfl⟩ := w.bi.2 y
    exact ((w.here x).pullFrame_inverse (g := w.equiv.symm)
      (.of_forall w.equiv.left_inv)).mp (congrFun w.frames _)

lemma left_inv : LeftInverse w.symm.f w.f :=
  w.equiv.left_inv

lemma prod_bi : Bijective (Prod.map w.f (time hand)) :=
  ⟨w.bi.1.prodMap (time_invol hand).injective, w.bi.2.prodMap (time_invol hand).surjective⟩

def place : Manifold.Collars.OrientedEmbedding tor.cylinder.inside tor.cylinder.inside where
  f := Prod.map w.f (time hand)
  inj := w.prod_bi.1
  preservesOrientation := by
    have e :
        tor.cylinder.inside.orientation = Manifold.Orientation.rightFirst tor.orientation
          Manifold.Orientation.bandOrientation :=
      Manifold.Orientation.withBand_eq _
    rw [e]
    cases hand
    · have hf :
          Manifold.Orientation.PreservesOrientation tor.orientation tor.orientation.neg w.f := w.pos
      have h := hf.prod FramedRing.negative_bounce
      rw [Manifold.Orientation.rightFirst_neg_right, Manifold.Orientation.rightFirst_neg_left,
          Manifold.TangentOrientation.AtlasOrientation.neg_neg] at h
      exact h
    · exact w.pos.prod (Manifold.Orientation.PreservesOrientation.identity _)

lemma rod_w (p : Configuration tor) :
    (throughWire p).tangle.w = pullFrame (TangleCategory.cylinder tor)
      (B := tor.toOpenManifold) Prod.fst p.w :=
  through_w (Y := tor) (unphasedBoundary p)

lemma frames_rod :
    pullFrame (TangleCategory.cylinder tor) w.place.f (throughWire q).tangle.w =
      (throughWire p).tangle.w := by
  rw [rod_w, rod_w, ← w.frames]
  funext z
  have h : LocalDiffeoAt (TangleCategory.cylinder tor) (TangleCategory.cylinder tor) w.place.f z :=
    w.place.preservesOrientation.regular z
  exact (h.smoothAt.pullFrame_comp smoothAt_fst q.w).trans
    (smoothAt_fst.pullFrame_comp (A := TangleCategory.cylinder tor) (x := z) (w.here _).smoothAt q.w).symm

def seed : InsertionSample (fun _ : Unit => (edge p).signature) (edge q).signature where
  placements _ := w.place
  disjoint_ranges _ _ h := (h rfl).elim
  inputs _ := throughWire p
  output := throughWire q
  frame _ := w.frames_rod

def op : PhasedTangle.Unary (edge p).signature (edge q).signature :=
  w.seed.insertion

lemma footprint : (w.op.placements ()).f = Prod.map w.f (time hand) :=
  rfl

lemma bijective : Bijective (w.op.placements ()).f :=
  w.prod_bi

lemma hit : applyUnary w.op (throughWire p) = throughWire q :=
  w.seed.insert_inputs

lemma nest_eq : nest w.symm.op w.op = selfOp (edge p).signature := by
  refine Insertion.insertionSample_ext ?_ (fun _ => throughWire p) ?_
  · funext i; cases i
    rw [Skein.CylinderMovie.nest_e]
    exact Manifold.Collars.OrientedEmbedding.ext_fun (funext fun z => Prod.ext (w.left_inv z.1)
        (time_invol hand z.2))
  · change applyUnary w.symm.op (applyUnary w.op (throughWire p)) = throughWire p
    rw [w.hit, w.symm.hit]

lemma send_injective (A : Skein.CylinderMovie.CylinderAlgebra .bare) {x y : DecoratedTangle (edge p).signature} :
    Injective (A.send w.op (x := x) (y := y)) := by
  intro a b e
  have h : A.send (nest w.symm.op w.op) a = A.send (nest w.symm.op w.op) b := by
    rw [A.nested, A.nested, e]
  rw [w.nest_eq, A.self, A.self] at h
  exact h

end ConfigurationChange

lemma carryEnd_injective {I : Type} (A : Morita.IndexedCategory I) {i j : I} (e : i = j) :
    Injective (Morita.castEnd (A := A) e) := by
  subst j
  exact fun _ _ h => h

lemma port_send {p q : Configuration tor} {S : PhasePair} (P : PhasedTangle.Unary (edge p).signature
      (edge q).signature)
    (h : applyUnary P (throughWire p) = throughWire q) (x : throughWireEnd S p) :
    (port S P h x).val =
      Morita.castEnd (A := actual (S.globalDiagram .bare) (edge q).signature) h
        ((S.cylinderAlgebra .bare).send P x.val) :=
  port_apply P h x

namespace ConfigurationChange

variable {p q : Configuration tor} {hand : Bool} (w : ConfigurationChange p q hand)

lemma port_injective (S : PhasePair) :
    Injective (port S w.op w.hit) := by
  intro a b e
  have e' : (port S w.op w.hit a).val = (port S w.op w.hit b).val := e
  rw [port_send, port_send] at e'
  exact w.send_injective (S.cylinderAlgebra .bare) (x := throughWire p) (y := throughWire p)
    (carryEnd_injective _ _ e')

lemma port_theta {S : PhasePair} {F : SweepTrace.Sweep S.places} (chart : Chart F)
    (i : ℤ) :
    port S w.op w.hit (theta F p true i) = theta F q hand i := by
  rw [chart w.op w.hit w.f (time hand) w.footprint w.bijective, switch_time]

end ConfigurationChange

/-- Push along any positive sheet diffeomorphism. -/
def forward (p : Configuration tor) (e : Manifold.Collars.OrientedEmbedding tor tor) :
    Configuration tor :=
  (DisjointPlacements.single e).conf fun _ => p

def reparametrizeSweep (p : Configuration tor) (e : Manifold.Collars.OrientedEmbedding tor tor)
    (surj : Surjective e.f) :
    ConfigurationChange p (forward p e) true where
  f := e.f
  bi := ⟨e.inj, surj⟩
  pos := e.preservesOrientation
  frames := ((DisjointPlacements.single e).sets (fun _ => p)).read ()

lemma half_inv :
    Involutive (Prod.map Inv.inv Inv.inv : tor.X → tor.X) :=
  fun z => Prod.ext (inv_inv z.1) (inv_inv z.2)

def halfTurn : Manifold.Collars.OrientedEmbedding tor tor where
  f := Prod.map Inv.inv Inv.inv
  inj := half_inv.injective
  preservesOrientation := by
    have h :=
      Manifold.Orientation.negative_reflect_circ.prod Manifold.Orientation.negative_reflect_circ
    rw [Manifold.Orientation.rightFirst_neg_right, Manifold.Orientation.rightFirst_neg_left,
        Manifold.TangentOrientation.AtlasOrientation.neg_neg] at h
    exact h

def gammaTarget (p : Configuration tor) : Configuration tor := forward p halfTurn

def gamma (p : Configuration tor) : ConfigurationChange p (gammaTarget p) true :=
  reparametrizeSweep p halfTurn half_inv.surjective

lemma gamma_f (p : Configuration tor) (z : tor.X) :
    (gamma p).f z = (z.1⁻¹, z.2⁻¹) :=
  rfl

end Sweep.Graph.Reparametrization

end

end OAI.Geometry.ExoticSphere

/-! ## Extending the sweep computation from standard feet and direction -/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Sweep.Graph.WidthReduction

open Function Manifold.Gluing
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Skein.TangleCategory Skein.PhasedTangle Skein.SpatialAlgebra Skein.SweepTrace
open PosedTrace Reparametrization
open FramedRing (tor)

lemma width_even (p : Configuration tor) (balanced : charge p = 0) :
    Even (WidthReduction.width p) := by
  have e := Tangle.FramedPoints.count_sign p true true
  rw [balanced, ite_eq_left rfl, add_zero] at e
  unfold WidthReduction.width
  refine ⟨Fintype.card {i : ↥p.sites // Tangle.FramedPoints.sign p true i = true}, ?_⟩
  omega

lemma dress (q : Configuration tor) (balanced : charge q = 0) :
    ∃ p, StandardFeet p ∧ WidthReduction.width p = WidthReduction.width q ∧
      ∀ hand, Nonempty (ConfigurationChange p q hand) := by
  have h :
      ∃ p, StandardFeet p ∧ WidthReduction.width p = WidthReduction.width q ∧ charge p = 0 := by
    rcases Nat.eq_zero_or_pos (WidthReduction.width q) with e|e
    · exact ⟨_, .vac, e.symm, Finset.sum_empty⟩
    · let : CrossingBounds.EvenSize (WidthReduction.width q) := ⟨e, width_even q balanced⟩
      exact ⟨_, .pos (WidthReduction.width q), CrossingBounds.feet_card ..,
          CrossingBounds.feet_charge ..⟩
  obtain ⟨p, hc, hw, hp⟩ := h
  refine ⟨p, hc, hw, fun hand => ?_⟩
  obtain ⟨f, a, b, c⟩ :=
    Tangle.FramedPoints.exists_torus_diffeomorphism AnnularWords.models p q hand hw (by
    rw [hp, balanced, neg_zero]
    cases hand <;> rfl)
  exact ⟨⟨f, a, b, c⟩⟩

variable {S : PhasePair} {F : Skein.SweepTrace.Sweep S.places}

lemma Bounded.both (bd : Bounded F) (chart : Chart F)
    (q : Configuration tor) (balanced : charge q = 0) (hand : Bool) :
    (theta F q hand).Bound ((WidthReduction.width q : ℤ)/2) := by
  obtain ⟨p, hc, hw, h⟩ := dress q balanced
  obtain ⟨w⟩ := h hand
  rw [← hw]
  intro i hi
  rw [← w.port_theta chart, bd p hc hi, map_zero]

lemma Bounded.product (bd : Bounded F) (chart : Chart F)
    (q : Configuration tor) (balanced : charge q = 0) :
    (pairedSeries F q).Bound (WidthReduction.width q) :=
  let h := bd.both chart q balanced
  ((h true).mul (h false)).weaken (by omega)

open Skein.CupCap Skein.CupCap.CyclicTrace

section beta

variable (r : Mirror (S.globalDiagram .bare))

def beta (p : Configuration tor) (x : throughWireEnd S p) : throughWireEnd S p :=
  Morita.toEnd (A := actual (S.globalDiagram .bare) (edge p).signature) (i := throughWire p)
    (CyclicTrace.rev (p := (edge p).src) r x.val)

lemma beta_cls (p : Configuration tor) (x : throughWireEnd S p) :
    (beta r p x).val = CyclicTrace.rev (p := (edge p).src) r x.val := rfl

lemma beta_add (p : Configuration tor) (x y : throughWireEnd S p) :
    beta r p (x+y) = beta r p x + beta r p y :=
  rev_add (p := (edge p).src) r _ _

lemma beta_smul (p : Configuration tor) (c : ℂ) (x : throughWireEnd S p) :
    beta r p (c • x) = c • beta r p x :=
  rev_smul (p := (edge p).src) r _ _

lemma beta_beta (p : Configuration tor) (x : throughWireEnd S p) :
    beta r p (beta r p x) = x := by
  change (beta r p (beta r p x)).val = x.val
  rw [beta_cls, beta_cls, rev_rev]

private theorem lifts_mul {I : Type} (A : Morita.IndexedCategory I) (i : I)
    (f : Morita.CohomologyEnd A i → Morita.CohomologyEnd A i) (g : A.cohomHom i i → A.cohomHom i i)
    (e : ∀ x, (f x).val = g x.val)
    {x y : Morita.CohomologyEnd A i}
    (h : g (x.val ⋄ y.val) = g y.val ⋄ g x.val) :
    f (x*y) = f y * f x := by
  change (f (x*y)).val = (f y).val ⋄ (f x).val
  rw [e, e, e]
  exact h

lemma beta_mul (p : Configuration tor) {x y : throughWireEnd S p} {i j : ℤ}
    (hx : Morita.Homogeneous (Morita.denominatorDegree i) x.val) (hy : Morita.Homogeneous
        (Morita.denominatorDegree j) y.val) :
    beta r p (x*y) = beta r p y * beta r p x := by
  have ev : Even (Morita.denominatorDegree j).1 := ⟨_, two_mul j⟩
  have e : koszulSign (Morita.denominatorDegree j) (Morita.denominatorDegree i) = 1 :=
    (ev.mul_right (Morita.denominatorDegree i).1).neg_one_zpow
  exact lifts_mul (actual (S.globalDiagram .bare) (edge p).signature) (throughWire p)
    (beta r p) (CyclicTrace.rev (p := (edge p).src) r) (beta_cls r p)
    (rev_mul (p := (edge p).src) r hx hy e)

lemma carry_reclip {h : Skein.EnhancedSewing.PhaseMode} {M : Manifold.Collars.CollaredPiece 2}
    {b : Background h M}
    {G : GlobalDiagram h} {x y : DecoratedTangle b} (e : x = y) (f : CupSystem.Hom G x x) :
    Morita.castEnd (A := actual G b) e f = CupSystem.castEndpoints e e f := by
  subst y
  rfl

variable {p q : Configuration tor} {hand : Bool}

lemma port_reclip (P : Skein.PhasedTangle.Unary (edge p).signature (edge q).signature)
    (h : Skein.CylinderMovie.applyUnary P (throughWire p) = throughWire q)
      (x : throughWireEnd S p) :
    (port S P h x).val =
      CupSystem.castEndpoints (F := S.globalDiagram .bare) h h (CupSystem.mapHom P x.val) := by
  rw [port_apply, carry_reclip]

lemma beta_port (w : ConfigurationChange p q hand) (x : throughWireEnd S p) :
    beta r q (port S w.op w.hit x) = port S w.op w.hit (beta r p x) := by
  change (beta r q (port S w.op w.hit x)).val =
    (port S w.op w.hit (beta r p x)).val
  rw [beta_cls, port_reclip, port_reclip, beta_cls]
  refine rev_send (p := (edge p).src) (q := (edge q).src) r w.op ?_ w.hit _
  cases hand <;> exact funext fun _ => rfl

end beta

variable {r : Mirror (S.globalDiagram .bare)}

lemma MirrorInvariant.both (turn : MirrorInvariant F (beta r)) (chart : Chart F)
    (q : Configuration tor) (balanced : charge q = 0) :
    ∃ c : ℂ, ∀ hand i,
      beta r q (theta F q hand i) = c • theta F q hand i := by
  obtain ⟨p, hc, _, h⟩ := dress q balanced
  obtain ⟨c, k⟩ := turn p hc
  refine ⟨c, fun hand i => ?_⟩
  obtain ⟨w⟩ := h hand
  rw [← w.port_theta chart, beta_port, k, map_smul]

private lemma invariant {A : Type} [Ring A] [_root_.Algebra ℂ A]
    (f : A → A) (add : ∀ a b, f (a+b) = f a + f b)
    (smul : ∀ (c : ℂ) a, f (c • a) = c • f a) (iv : Involutive f)
    (x y : Algebra.LaurentSeriesAtInfinity A)
    (mul : ∀ i j, f (x i * y j) = f (y j) * f (x i))
    (comm : ∀ i j, Commute (x i) (y j))
    (c : ℂ) (hx : ∀ i, f (x i) = c • x i)
    (hy : ∀ j, f (y j) = c • y j) (k : ℤ) :
    f ((x*y) k) = (x*y) k := by
  obtain ⟨_, bx⟩ := x.bound
  obtain ⟨_, by'⟩ := y.bound
  let f' : A →ₗ[ℂ] A := { toFun := f, map_add' := add, map_smul' := smul }
  have sum (s : Finset ℤ) (g : ℤ → A) : f (∑ i ∈ s, g i) = ∑ i ∈ s, f (g i) :=
    map_sum f' g s
  rw [bx.mul_eq by', sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul, hy, smul_mul_assoc, ← mul_smul_comm, ← smul,
    ← hx, iv, (comm _ _).eq]

theorem MirrorInvariant.product (turn : MirrorInvariant F (beta r)) (chart : Chart F)
    (q : Configuration tor) (balanced : charge q = 0) (i : ℤ) :
    beta r q (pairedSeries F q i) = pairedSeries F q i := by
  rw [pairedSeries]
  obtain ⟨c, eq⟩ := turn.both chart q balanced
  exact invariant (beta r q) (beta_add r q) (beta_smul r q) (beta_beta r q)
    (theta F q true) (theta F q false)
    (fun i j => beta_mul r q (theta_graded F q true i) (theta_graded F q false j))
    (theta_comm F q true false) c (eq true) (eq false) i

end Sweep.Graph.WidthReduction

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.lazyProjDelta false

namespace Sweep.Graph.WidthReduction

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG _root_.CategoryTheory Category
  OAI.CategoryTheory.DG OAI.CategoryTheory.DG.DGCat
open Skein.EnhancedSewing Skein.PhasedTangle Skein.SpatialAlgebra Skein.SweepTrace Skein.Cylinder
  OAI.CategoryTheory.BigradedDG.MarkedRepresentation Skein.CupCap
open PosedTrace
open FramedRing (tor)

section

variable {A B C D : DGCat}

/-- Transport equality along a square, back along an H-injective side. -/
private lemma transport
    (f : A ⟶ B) {σ : A.Obj → B.Obj}
    (P : Morita.QuasiFunctor A.bundled.underlying B.bundled.underlying σ)
    (named : P.markedMap = MarkedDG.strict f)
    (u : A ⟶ C) (v : B ⟶ D)
    (g : C ⟶ D)
    (square : f ≫ v = u ≫ g)
    {a : A.Obj} {b : B.Obj} {c : C.Obj} {d : D.Obj}
    (ha : u.obj a = c) (hb : v.obj b = d)
    (inj : Function.Injective (inducedEndMap v hb))
    (top : σ a = b)
    {x : A.bundled.underlying.cohomHom a a} {y : B.bundled.underlying.cohomHom b b}
    {z : C.bundled.underlying.cohomHom c c} {w : D.bundled.underlying.cohomHom d d}
    (hx : inducedEndMap u ha x = z)
    (hy : inducedEndMap v hb y = w)
    (bottom : ∀ bot : g.obj c = d, inducedEndMap g bot z = w) :
    Morita.castEnd (A := B.bundled.underlying) top (P.mapCohomology x) = y := by
  have obj : σ = f.obj := congrArg MarkedDG.Hom.obj named
  subst σ
  have path : Nonempty (P.MarkedIso (Morita.toQuasiFunctor (toFun f))) :=
    MarkedDG.marked_eq.mp named
  obtain ⟨k⟩ := path
  have h : P.mapCohomology x = mapH (f.map _ _) x :=
    (k.map _).trans (Morita.toQuasiFunctor_cohomology _ _ _ _)
  rw [h]
  change inducedEndMap f top x = y
  have join : (f ≫ v).obj a = d := (congrArg v.obj top).trans hb
  have join' := (DGCat.obj_congr square.symm a).trans join
  have bot : g.obj c = d := (congrArg g.obj ha.symm).trans join'
  apply inj
  rw [← inducedEndMap_comp f v top hb, inducedEndMap_congr square join join',
    inducedEndMap_comp u g ha bot, hx, bottom, hy]

private lemma routed_opp (u : A ⟶ C)
    {a : A.Obj} {c : C.Obj} (e : u.obj a = c) (x : A.bundled.underlying.cohomHom a a) :
    inducedEndMap (A := opp.obj A) (B := opp.obj C) (opp.map u) (i := a) (j := c) e x =
      inducedEndMap u e x := by
  subst c
  rfl

private def Crossing (g : C ⟶ opp.obj C)
    {c d : C.Obj} (z : C.bundled.underlying.cohomHom c c) (w : C.bundled.underlying.cohomHom d d) :
      Prop :=
  ∀ e : g.obj c = d, inducedEndMap g e z = w

private lemma cross (g : C ⟶ opp.obj C) {c : C.Obj} (z : C.bundled.underlying.cohomHom c c) :
    Crossing g (d := g.obj c) z (mapH (g.map c c) z) :=
  fun _ => rfl

private lemma transportMirror
    (f : A ⟶ opp.obj A)
    {σ : A.Obj → A.Obj}
    (P : Morita.QuasiFunctor A.bundled.underlying A.bundled.underlying.op σ)
    (named : P.markedMap = MarkedDG.strict f)
    (u : A ⟶ C) (g : C ⟶ opp.obj C)
    (square : f ≫ opp.map u = u ≫ g)
    {a : A.Obj} {c : C.Obj} (e : u.obj a = c)
    (inj : Function.Injective (inducedEndMap u e))
    (top : σ a = a)
    {x : A.bundled.underlying.cohomHom a a} {z : C.bundled.underlying.cohomHom c c}
    (hx : inducedEndMap u e x = z)
    (bottom : Crossing g z z) :
    Morita.castEnd (A := A.bundled.underlying.op) top (P.mapCohomology x) = x := by
  refine transport f P named u (opp.map u) g square e e ?_ top hx
    ((routed_opp u e x).trans hx) bottom
  intro y w h
  exact inj (((routed_opp u e y).symm.trans h).trans (routed_opp u e w))

end

section
variable {A B C D E F : DGCat}

private lemma twoSquares
    {f : A ⟶ B} {g : C ⟶ D} {h : E ⟶ F}
    {u : A ⟶ C} {v : B ⟶ D} {x : C ⟶ E} {y : D ⟶ F}
    (a : f ≫ v = u ≫ g) (b : g ≫ y = x ≫ h) :
    f ≫ v ≫ y = (u ≫ x) ≫ h := by rw [← assoc,a,assoc,b,assoc]

private lemma verticalOpp
    {f : A ⟶ opp.obj B} {g : C ⟶ opp.obj D} {h : E ⟶ opp.obj F}
    {u : A ⟶ C} {v : B ⟶ D} {x : C ⟶ E} {y : D ⟶ F}
    (a : f ≫ opp.map v = u ≫ g) (b : g ≫ opp.map y = x ≫ h) :
    f ≫ opp.map (v ≫ y) = (u ≫ x) ≫ h := by
  rw [opp.map_comp]
  exact twoSquares a b

private lemma horizontalOpp
    {f : A ⟶ opp.obj B} {g : D ⟶ opp.obj E}
    {p : B ⟶ C} {q r : E ⟶ F}
    {u : A ⟶ D} {v : B ⟶ E} {w : C ⟶ F}
    (a : u ≫ g = f ≫ opp.map v)
    (b : p ≫ w = v ≫ q) (e : q = r) :
    (f ≫ opp.map p) ≫ opp.map w = u ≫ g ≫ opp.map r := by
  rw [assoc, ← opp.map_comp, b, e, opp.map_comp, ←assoc u, a, assoc]

end

variable {S : PhasePair} (R : S.Reflection)

/-! ## Chart square -/

private lemma retieUnary {h : PhaseMode} {M N : Manifold.Collars.CollaredPiece 2}
    (F : GlobalDiagram h)
    {a b : Background h M} {c d : Background h N}
    (e : a = b) (e' : c = d)
    (p : Skein.PhasedTangle.Unary a c) :
    push F p ≫ reindex F e' = reindex F e ≫ push F (p.retag (fun _ => e) e') := by
  subst b d
  exact (comp_id _).trans (id_comp _).symm

private def unaryOfBoundary {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2}
    (p q : SurfacePoints h Y)
    (u : UnaryOp (labelOperations.atQ p p) (labelOperations.atQ q q)) :
    Skein.PhasedTangle.Unary (label p p).signature (label q q).signature :=
  (Skein.PhasedTangle.phasedUnary u).retag (fun _ => (label_signature p p).symm)
    (label_signature q q).symm

private lemma enterUno {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2}
    (p q : SurfacePoints h Y)
    (u : UnaryOp (labelOperations.atQ p p) (labelOperations.atQ q q)) :
    Skein.SpatialAlgebra.phasedUnary (S.globalDiagram h) u ≫ MarkedRepresentation.enter R q q =
      MarkedRepresentation.enter R p p ≫ push (S.globalDiagram h) (unaryOfBoundary p q u) := by
  exact twoSquares (phasedUnary_enter (S.globalDiagram h) u)
    (retieUnary _ (label_signature p p).symm (label_signature q q).symm (Skein.PhasedTangle.phasedUnary u))

private def black (p q : MarkedTorus AnnularWords.models)
    (u : UnaryOp (labelOperations.atQ p p) (labelOperations.atQ q q)) :
    Skein.PhasedTangle.Unary (edge p.points).signature (edge q.points).signature :=
  (unaryOfBoundary p q u).forget

private lemma routeUno (p q : MarkedTorus AnnularWords.models)
    (u : UnaryOp (labelOperations.atQ p p) (labelOperations.atQ q q)) :
    Skein.SpatialAlgebra.phasedUnary (S.globalDiagram .lifted) u ≫ route R q =
      route R p ≫ push (S.globalDiagram .bare) (black p q u) := by
  exact twoSquares (enterUno R p q u) (S.forgetPhaseBackground_push (unaryOfBoundary p q u))

private lemma routed_port {p q : Skein.TangleCategory.Configuration tor}
    (u : Skein.PhasedTangle.Unary (edge p).signature (edge q).signature)
    (e : Skein.CylinderMovie.applyUnary u (throughWire p) = throughWire q)
      (x : throughWireEnd S p) :
    inducedEndMap (push (S.globalDiagram .bare) u) e x.val =
      (port S u e x).val :=
  (port_apply u e x).symm

/-! ## Mirror square -/

private lemma mirrorErase {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2}
    (e : Skein.Cylinder.Boundary h Y) :
    CupSystem.reflectFun (R.mirror h) e ≫ opp.map (S.forgetPhaseBackground e.rev.signature) =
      S.forgetPhaseBackground e.signature ≫ CupSystem.reflectFun (R.mirror .bare) e.forget := by
  exact horizontalOpp (R.flip_forgetPhase e.signature) (S.forgetPhaseBackground_push e.flip)
    (congrArg (push (S.globalDiagram .bare)) e.forget_flip)

private abbrev mirrorFunctor (r : Mirror (S.globalDiagram .bare))
    (p : Skein.TangleCategory.Configuration tor) :
    (raw S p).toCategory ⟶ opp.obj (raw S p).toCategory :=
  CupSystem.reflectFun r (edge p)

private lemma routeMirror (p : MarkedTorus AnnularWords.models) :
    MarkedRepresentation.reflection R p p ≫ opp.map (route R p) =
      route R p ≫ mirrorFunctor (R.mirror .bare) p.points := by
  exact verticalOpp (reflection_enter R p p) (mirrorErase R (label p p))

private lemma clip {h : PhaseMode} {M : Manifold.Collars.CollaredPiece 2} {b : Background h M}
    (F : GlobalDiagram h) (g : (actual F b).toCategory ⟶ opp.obj (actual F b).toCategory)
    {c d d' : DecoratedTangle b} (x : CupSystem.Hom F c c) (y : CupSystem.Hom F d d) (e : d = d') :
    Crossing g x y → Crossing g x (CupSystem.castEndpoints (F := F) e e y) := by
  subst d'
  exact id

private lemma cross_beta (r : Mirror (S.globalDiagram .bare))
    (p : Skein.TangleCategory.Configuration tor)
    (x : throughWireEnd S p) :
    Crossing (mirrorFunctor r p) x.val (beta r p x).val := by
  rw [beta_cls, CyclicTrace.rev]
  exact clip _ _ _ _ _ (cross _ _)

variable {R} {v : R.GaugeDecomposition} {F : Skein.SweepTrace.Sweep S.places}
    {T : SweepSystem R.diskAction labelOperations AnnularWords.models}
    (roll : LiftsTorusTrace (R.reflectionData v) F T)
    (chart : Chart F)

include roll

private lemma traceRoute (p : MarkedTorus AnnularWords.models) (i : ℤ) :
    inducedEndMap (route R p) (route_unit R p) (T.mode p i) =
      (pairedSeries F p.points i).val :=
  route_pairedSeries roll p i

include chart

theorem graphDescent_bound (h : Bounded F) (p : MarkedTorus AnnularWords.models) (i : ℤ)
    (hi : Sweep.width p < i) : T.mode p i = 0 := by
  apply route_inj v p (route_unit R p)
  rw [traceRoute roll, h.product chart p.points (Tangle.FramedPoints.torus_charge_eq_zero
        AnnularWords.models p) hi]
  exact (inducedEndMap (route R p) (route_unit R p)).toLinearMap.map_zero.symm

theorem graphDescent_chart (p q : MarkedTorus AnnularWords.models)
    (e : UnaryOp (labelOperations.atQ p p) (labelOperations.atQ q q))
    (u : e.obj (labelOperations.unit p) = labelOperations.unit q)
    (f : tor.X → tor.X) (g : Manifold.Gluing.Band → Manifold.Gluing.Band)
    (data : e.embedding.f = Prod.map f g ∧ Function.Bijective e.embedding.f)
    (i : ℤ) :
    Morita.castEnd (A := labelOperations.cylinderCategory R.diskAction q q) u
      ((R.diskAction.one e).mapCohomology (T.mode p i)) =
      T.mode q i := by
  refine transport (Skein.SpatialAlgebra.phasedUnary (S.globalDiagram .lifted) e)
    (R.diskAction.one e) (R.diskAction_unary_markedMap e)
    (route R p) (route R q)
    (push (S.globalDiagram .bare) (black p q e)) (routeUno R p q e)
    (route_unit R p) (route_unit R q) (route_inj v q _) u
    (traceRoute roll p i) (traceRoute roll q i) ?_
  intro w
  rw [routed_port, chart.port_pairedSeries _ _ f g data.1 data.2]

theorem graphDescent_turn (h : MirrorInvariant F (beta (R.mirror .bare)))
    (p : MarkedTorus AnnularWords.models) (u : labelOperations.bar (labelOperations.unit p) =
        labelOperations.unit p)
    (i : ℤ) :
    Morita.castEnd (A := (labelOperations.cylinderCategory R.diskAction p p).op) u
      ((labelOperations.mirror R.diskAction p p).mapCohomology (T.mode p i)) = T.mode p i := by
  refine transportMirror (MarkedRepresentation.reflection R p p)
    (labelOperations.mirror R.diskAction p p)
    (mirror R p p) (route R p) (mirrorFunctor (R.mirror .bare) p.points)
    (routeMirror R p) (route_unit R p) (route_inj v p _) u (traceRoute roll p i) ?_
  have fact := cross_beta (R.mirror .bare) p.points (pairedSeries F p.points i)
  rw [h.product chart p.points (Tangle.FramedPoints.torus_charge_eq_zero AnnularWords.models p)
      i] at fact
  exact fact

end Sweep.Graph.WidthReduction

end

end OAI.Geometry.ExoticSphere
