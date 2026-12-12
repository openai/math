import OAI.Geometry.Skein.SpatialAlgebra.PrismModel
import OAI.Topology.LocalCocycle

/-!
Color transport propagates across a piecewise cover of a compact convex parameter cell.
-/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Geometry.Skein.SpatialAlgebra
open _root_.CategoryTheory Category OAI.CategoryTheory.DG
open EnhancedSewing PhasedTangle CylinderMovie OAI.Topology.AffinePlot
open OAI.CategoryTheory.DG.ArrowUnit OAI.CategoryTheory.DG.ArrowMonoid OAI.Algebra.BigradedComplex
  OAI.CategoryTheory.BigradedDG
open CylinderAlgebraAction

open Set Filter FramedFamily Manifold.Gluing

variable {h : PhaseMode} {M N : Manifold.Collars.CollaredPiece 2} {b : Background h M}
  {c : Background h N} {P Q : Topology.Prism}

local notation "I" => Topology.Prism.interval

/-! ## Linear runs on a piece -/

def Transport.line (p q : P) : I ⟶ P :=
  ⟨fun t => ⟨_, P.cell.convex.mapsTo_lineMap p.prop q.prop t.prop⟩,
    IsPLMap.affine Topology.Prism.interval.cell (AffineMap.lineMap _ _) (fun _ => rfl)⟩

lemma Transport.line_zero (p q : P) : Transport.line p q 0 = p :=
  Subtype.ext (AffineMap.lineMap_apply_zero ..)

lemma Transport.line_one (p q : P) : Transport.line p q 1 = q :=
  Subtype.ext (AffineMap.lineMap_apply_one ..)

section

variable (k : Piece P.s)

def Transport.retraction : P.E → k.v := (exists_retract k.cell.nonempty).choose

lemma Transport.retracts : Retracts (retraction k) := (exists_retract k.cell.nonempty).choose_spec

/-- Line with parameter extended to all ℝ by retraction. -/
def Transport.projectedSegment (x y : k.v) (t : ℝ) : k.v :=
  retraction k (AffineMap.lineMap x.val y.val t)

def Transport.segment (x y : k.v) (t : ℝ) : P := k.i (projectedSegment k x y t)

variable (x y : k.v)

lemma Transport.segment_on (t : I) :
    segment k x y t.val = Transport.line (k.i x) (k.i y) t :=
  congrArg k.i (retracts k ⟨_, k.cell.convex.mapsTo_lineMap x.prop y.prop t.prop⟩)

lemma Transport.segment_zero : segment k x y 0 = k.i x := (segment_on k x y 0).trans (line_zero ..)

lemma Transport.segment_one : segment k x y 1 = k.i y :=
  (segment_on k x y 1).trans (Transport.line_one ..)

private lemma Transport.calibrationOfLift_line {i : ℕ} {A : OpenManifold i} {t : A.X → ℝ} {p : A.X}
    (ht : SmoothAt A R t p) {f g : A.X → P.E}
    (hf : SmoothAt A (vec P.E) f p) (hg : SmoothAt A (vec P.E) g p) :
    SmoothAt A (vec P.E) (fun x => AffineMap.lineMap (f x) (g x) (t x)) p := by
  simp only [AffineMap.lineMap_apply_module]
  exact (((smoothAt_const (B := R) (1 : ℝ)).sub ht).smul hf).add (ht.smul hg)

lemma Transport.line_change :
    SmoothChangeOn R (vec P.E) unitIntervalSet k.v (AffineMap.lineMap (k := ℝ) x.val y.val) :=
  ⟨k.cell.convex.mapsTo_lineMap x.prop y.prop,
    fun _ _ => (calibrationOfLift_line smoothAt_id (smoothAt_const _) (smoothAt_const _)).smoothGermWithin⟩

lemma Transport.projectedSegment_act {b : k.v → Background h M} {a : ∀ z, DecoratedTangle (b z)}
    (ha : DecoratedTangleFamily (vec P.E) a) :
    DecoratedTangleFamilyOn R unitIntervalSet (fun t => a (projectedSegment k x y t)) :=
  (ha _ (retracts k)).reparam (line_change k x y)

lemma Transport.projectedSegment_unary {b : k.v → Background h M} {c : k.v → Background h N}
    {f : ∀ z, PhasedTangle.Unary (b z) (c z)}
    (hf : InsertionFamily (vec P.E) f) :
    InsertionFamilyOn R unitIntervalSet (fun t => f (projectedSegment k x y t)) :=
  (hf _ (retracts k)).reparam (line_change k x y)

abbrev Transport.SmoothFamily (n : ObjectFamily (constantColor b P)) :=
  DecoratedTangleFamily (vec P.E) (fun z => n.get (k.i z))

def Transport.objectPath {n : ObjectFamily (constantColor b P)} (h : SmoothFamily k n) :
    ObjectPath (n.get (k.i x)) (n.get (k.i y)) where
  curve t := n.get (segment k x y t)
  start := congrArg _ (segment_zero ..)
  finish := congrArg _ (segment_one ..)
  smoothFamily := projectedSegment_act k x y h

def Transport.operationPath {f : SpatialAlgebra.Unary (constantColor b P) (constantColor c P)}
    (hf : InsertionFamily (vec P.E) (fun z => f.op (k.i z))) :
    OperationPath (f.op (k.i x)) (f.op (k.i y)) where
  curve t := f.op (segment k x y t)
  start := congrArg _ (segment_zero ..)
  finish := congrArg _ (segment_one ..)
  smoothFamily := projectedSegment_unary k x y hf

private lemma Transport.square_change (z : k.v) :
    SmoothChangeOn (R.prod R) (vec P.E) unitSquareSet k.v
      (fun (t : ℝ × ℝ) => AffineMap.lineMap x.val (AffineMap.lineMap y.val z.val t.2) t.1) :=
  ⟨fun _ h => k.cell.convex.mapsTo_lineMap x.prop (k.cell.convex.mapsTo_lineMap y.prop z.prop h.2)
      h.1,
   fun _ _ => (calibrationOfLift_line smoothAt_fst (smoothAt_const _)
      (calibrationOfLift_line smoothAt_snd (smoothAt_const _) (smoothAt_const _))).smoothGermWithin⟩

private lemma Transport.triangle (z : k.v) {n : ObjectFamily (constantColor b P)}
    (good : SmoothFamily k n) :
    Square (objectPath k x y good) (objectPath k y z good) (.constant _)
      (objectPath k x z good) := by
  refine ⟨_, (good _ (retracts k)).reparam (square_change k x y z), ?_, ?_, ?_, ?_⟩
  · intro _ _; dsimp only; rw [AffineMap.lineMap_apply_zero]; rfl
  · intro _ _; dsimp only; rw [AffineMap.lineMap_apply_one]; rfl
  · intro _ _; dsimp only; rw [AffineMap.lineMap_apply_zero, retracts k x]; rfl
  · intro _ _; dsimp only; rw [AffineMap.lineMap_apply_one]; rfl

end

abbrev Transport.evaluateObject (n : ObjectFamily (constantColor b P)) (p : P) :
    DecoratedTangle b := n.get p

lemma Transport.smoothFamily_often (n : ObjectFamily (constantColor b P)) :
    ∀ᶠ k in cover P.s, SmoothFamily k n := n.pp

lemma PrismExtension.interval_chain_induction
    (n : ObjectFamily (constantColor b P)) (R : P → P → Prop)
    (comp : ∀ p q r, R p q → R q r → R p r)
    (hj : ∀ (f : I ⟶ P) {x y : DecoratedTangle b} (j : ObjectPath x y)
      (_ : ∀ t : I, n.get (f t) = j.curve t.val), R (f 0) (f 1)) :
    ∀ p q, R p q := by
  apply propagate P.cell R comp
  filter_upwards [Transport.smoothFamily_often n] with k hk x y
  have h := hj (Transport.line (k.i x) (k.i y)) (Transport.objectPath k x y hk) (fun t =>
    congrArg (Transport.evaluateObject n) (Transport.segment_on k x y t).symm)
  rwa [Transport.line_zero, Transport.line_one] at h

variable (A : CylinderAlgebra h)

lemma Transport.ofIso_eq_of_eqOn {x y x' y' : DecoratedTangle b} {j : ObjectPath x y}
    {j' : ObjectPath x' y'}
    (e : EqOn j.curve j'.curve unitIntervalSet) :
    ofIso (A.iso j) = ofIso (A.iso j') := by
  obtain rfl := j.start.symm.trans ((e zero01).trans j'.start)
  obtain rfl := j.finish.symm.trans ((e one01).trans j'.finish)
  exact Units.ext (congrArg tag (A.agrees e))

open OAI.Topology.AffinePlot.LocalCocycle

open Classical in
private def Transport.localTransport (n : ObjectFamily (constantColor b P)) (p q : P) :
    ArrowUnit (A.cat b) :=
  if h : ∃ j : ObjectPath (n.get p) (n.get q),
      ∀ t : I, j.curve t.val = n.get (Transport.line p q t)
    then ofIso (A.iso h.choose) else 1

variable {n : ObjectFamily (constantColor b P)} (k : Piece P.s)

private lemma Transport.localTransport_smoothFamily (x y : k.v) (good : SmoothFamily k n) :
    localTransport A n (k.i x) (k.i y) = ofIso (A.iso (objectPath k x y good)) := by
  unfold localTransport
  have e (t : I) := congrArg (evaluateObject n) (segment_on k x y t)
  split
  next h => exact ofIso_eq_of_eqOn A (fun _ ht =>
    (h.choose_spec ⟨_, ht⟩).trans (e ⟨_, ht⟩).symm)
  next h => exact (h ⟨objectPath k x y good, e⟩).elim

private lemma Transport.flat_localTransport (good : SmoothFamily k n) :
    FlatOn (localTransport A n) (region k) := by
  suffices ∀ x y z : k.v, localTransport A n (k.i x) (k.i y) * localTransport A n (k.i y) (k.i z) =
      localTransport A n (k.i x) (k.i z) from
    fun _ hx _ hy _ hz => this ⟨_, hx⟩ ⟨_, hy⟩ ⟨_, hz⟩
  intro x y z
  have h := A.square (triangle k x y z good)
  rw [A.constant, Morita.cohomComp_id] at h
  rw [localTransport_smoothFamily A k x y good, localTransport_smoothFamily A k y z good,
      localTransport_smoothFamily A k x z good, ← ofIso_trans]
  exact Units.ext (congrArg tag h)

variable (n)

private def Transport.transportSystem : LocalCocycle.Transport (localTransport A n) :=
  (exists_transport (localTransport A n) P.cell ((smoothFamily_often n).mono
        fun k => flat_localTransport A k)).some

def Transport.γ (p q : P) : ArrowUnit (A.cat b) := (transportSystem A n).atPair p q

lemma Transport.γ_comp (p q r : P) : γ A n p q * γ A n q r = γ A n p r :=
  (transportSystem A n).comp p q r

variable {n}

lemma Transport.γ_smoothFamily (x y : k.v) (good : SmoothFamily k n) :
    γ A n (k.i x) (k.i y) = ofIso (A.iso (objectPath k x y good)) :=
  ((transportSystem A n).agree k (flat_localTransport A k good) x y).trans
    (localTransport_smoothFamily A k x y good)

variable (n)

lemma Transport.says_γ : ∀ p q, RepresentsIso (n.get p) (n.get q) (γ A n p q) := by
  refine propagate P.cell _ (fun p q r u v => by rw [← γ_comp A n p q]; exact u.mul v) ?_
  filter_upwards [smoothFamily_often n] with k g x y
  rw [γ_smoothFamily A k x y g]; exact representsIso_ofIso _

lemma Transport.γ_pull (f : Q ⟶ P) :
    ∀ p q, γ A (n.pull f) p q = γ A n (f p) (f q) := by
  refine propagate Q.cell _ ?_ ?_
  · intro p q r e d
    rw [← γ_comp _ _ p q, e, d, γ_comp]
  filter_upwards [smoothFamily_often (n.pull f), (Topology.Prism.piecewiseLinear f).base_change
      (smoothFamily_often n)] with k g fac x y
  obtain ⟨l, a, h, m, u⟩ := fac
  let z : k.v → l.v := fun v => ⟨_, m v⟩
  rw [γ_smoothFamily A k x y g]
  refine Eq.trans ?_ (γ_smoothFamily A l (z x) (z y) h).symm
  apply ofIso_eq_of_eqOn
  rintro t ht
  apply congrArg (evaluateObject n)
  rw [segment_on k x y ⟨_, ht⟩, segment_on l (z x) (z y) ⟨_, ht⟩]
  apply Subtype.ext
  refine (u ⟨_, k.cell.convex.mapsTo_lineMap x.prop y.prop ht⟩).trans ?_
  change a (AffineMap.lineMap x.val y.val t) = AffineMap.lineMap (f (k.i x)).val (f (k.i y)).val t
  rw [u, u]
  exact a.apply_lineMap ..

lemma Transport.γ_eq_ofIso {x y : DecoratedTangle b} (j : ObjectPath x y)
    (n : ObjectFamily (constantColor b I))
    (agree : ∀ t : I, n.get t = j.curve t.val) :
    γ A n 0 1 = ofIso (A.iso j) := by
  have c : SmoothChangeOn (vec ℝ) R unitIntervalSet unitIntervalSet id :=
    ⟨fun _ => id, fun _ _ => (smoothAt_of_global contDiff_id.contMDiff _).smoothGermWithin⟩
  have w : DecoratedTangleFamily (vec ℝ) n.get := by
    rw [funext agree]
    exact (j.smoothFamily.reparam c).family
  refine (γ_smoothFamily A Topology.Prism.interval.cell.piece (0 : I) (1 : I) w).trans
    (ofIso_eq_of_eqOn A ?_)
  intro t ht
  refine Eq.trans ?_ (agree ⟨_, ht⟩)
  apply congrArg (evaluateObject n)
  refine (segment_on _ _ _ ⟨_, ht⟩).trans (Subtype.ext ?_)
  change AffineMap.lineMap 0 1 t = t
  simp [AffineMap.lineMap_apply_module]

lemma Transport.γ_constantObject (x : DecoratedTangle b) (p q : P) :
    γ A (constantObject x P) p q = 1 := by
  refine (γ_smoothFamily A (n := constantObject x P) P.cell.piece p q (.const x)).trans
    (Units.ext ?_)
  change tag (A.trace (.constant x)) = 1
  rw [A.constant, tag_one]

lemma Transport.γ_interval (o : PrismExtension A) :
    ∀ p q, γ A n p q = o.interval p q n := by
  apply PrismExtension.interval_chain_induction n
  · intro p q r e d
    rw [← γ_comp _ _ p q, e, d, o.triangle]
  · intro f _ _ j e
    rw [← γ_pull, ← o.interval_pull, o.interval_eq_ofIso j (n.pull f) e]
    exact γ_eq_ofIso A j (n.pull f) e

end Geometry.Skein.SpatialAlgebra

end

end OAI
