import OAI.Geometry.Skein.ArityExtension.KunnethProduct

/-!
Nullary and unary evaluations, graded reparametrizations and split products supply the initial data
for ball operations.
-/

/-! Only zero or one hole. -/

namespace OAI.Geometry.Skein.BallOperations

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Skein DiskReading
open EulerShift
open OAI.Geometry.Skein.ArityExtension (negativeLink AvoidsEquator)

noncomputable section

/-- Whole-disk coordinates. -/
abbrev UnaryDrawing (L K : FramedLink) := BallDiagram (fun _ : Fin 1 => L) K

abbrev NullaryDrawing (K : FramedLink) := BallDiagram Diagram.vacuumLinks K

abbrev BallChart := EmbeddedBall ℬ

namespace BallChart
variable (b : BallChart)

/-- A positive chart taking the unit disk and its interior *onto themselves*. -/
structure Extends (b : BallChart) (f : SphereDiffeomorph) : Prop where
  body : b.body = closedDisk 4
  inside : b.inside = disk 4
  restriction (x : ThreeSphere) : b.chart x.val = (f x).val

abbrev pushInputBall {n : ℕ} {l : Fin n → FramedLink} {K : FramedLink}
    (d : BallDiagram l K) (i : Fin n) : EmbeddedBall ℬ :=
  (d.ball i).place b.chart b.preserves_orientation
    (((d.interior i).trans Metric.ball_subset_closedBall).trans b.disk_subset_source)

variable {n : ℕ} {l l' : Fin n → FramedLink} {K K' : FramedLink}

structure TransportsDrawing (b : BallChart) (outer : LinkEquiv K K')
    (inner : ∀ i, LinkEquiv (l i) (l' i))
    (d : BallDiagram l K) (e : BallDiagram l' K') : Prop where
  boundary : b.Extends outer.map
  inputs (i) : EmbeddedBall.Reparametrization (b.pushInputBall d i) (e.ball i) (inner i).map
  frame (x) : x ∈ closedDisk 4 → (∀ i, x ∉ (d.ball i).inside) →
    (e.surface.frame (b.chart x)).comp (b.chart.tangent x) = d.surface.frame x

end BallChart

def IsPositiveReparametrization (f : SphereDiffeomorph) := ∃ b : BallChart, b.Extends f

/-- Composition with a unary movie. Actual order-preserving graft, allowing any chart extensions
equal in neighborhoods of the input **bodies**. -/
structure IsComposite {K L : FramedLink} {n : ℕ} {l : Fin n → FramedLink}
    (d : UnaryDrawing K L) (p : BallDiagram l K) (r : BallDiagram l L) : Prop where
  slot (i) : (BallChart.pushInputBall (d.ball 0) p i).SameGerm (r.ball i)
  outside : Set.EqOn d.surface.frame r.surface.frame (d.ball 0).insideᶜ
  inside : Set.EqOn (p.surface.pushforward (d.ball 0).chart).frame r.surface.frame (d.ball 0).inside

abbrev GradedSpaces := FramedLink → Bidegree → ModuleCat.{0} ℂ

namespace GradedSpaces

abbrev Component (V : GradedSpaces) (L : FramedLink) (j : Bidegree) : Type := V L j

abbrev Total (V : GradedSpaces) (L : FramedLink) := ⨁ j, V.Component L j

abbrev includeComponent (V : GradedSpaces) (L : FramedLink) (j : Bidegree) :=
  DirectSum.lof ℂ Bidegree (V.Component L) j

abbrev HasDegree (V : GradedSpaces) (j : Bidegree) {L : FramedLink} (x : V.Total L) :=
  x ∈ LinearMap.range (V.includeComponent L j)

def cast (V : GradedSpaces) {L K : FramedLink} (h : L = K) (x : V.Total L) : V.Total K := h ▸ x

end GradedSpaces

namespace Axioms

abbrev Normal := AmbientSpace →L[ℝ] ℝ

/-! ## Action on rims -/

structure RimMaps (V : GradedSpaces) where
  reparam {L R} (r : LinkEquiv L R) : V.Total L →ₗ[ℂ] V.Total R
  preservesDegree {L R j} (r : LinkEquiv L R) {x} :
    V.HasDegree j x → V.HasDegree j (reparam r x)
  reparam_id L : reparam (.refl L) = LinearMap.id
  reparam_comp {L R K} (a : LinkEquiv L R) (b : LinkEquiv R K) (c : LinkEquiv L K) :
    IsPositiveReparametrization a.map → IsPositiveReparametrization b.map →
    (∀ x, b.map (a.map x) = c.map x) → reparam c = (reparam b).comp (reparam a)

/-! ## Monoidal data on split links -/

structure SplitProduct (V : GradedSpaces) where
  product (q : Axioms.Normal) (L : FramedLink) :
    V.Total (negativeLink q L) →ₗ[ℂ] V.Total (negativeLink (-q) L) →ₗ[ℂ] V.Total L
  graded {q L i j x y} : AvoidsEquator q L → q ≠ 0 →
    V.HasDegree i x → V.HasDegree j y → V.HasDegree (i+j) (product q L x y)
  graded_swap {q L i j x y} : AvoidsEquator q L → q ≠ 0 →
    V.HasDegree i x → V.HasDegree j y →
    product q L x y =
      SeparatingCut.koszulSign i.1 j.1 • product (-q) L y (V.cast (by rw [neg_neg]) x)

  interchange {q t L i j}
      (h : AvoidsEquator q L) (s : AvoidsEquator t L) :
    q ≠ 0 → t ≠ 0 →
    ∀ (x : V.Total (negativeLink t    (negativeLink q    L)))
    {y : V.Total (negativeLink (-t) (negativeLink q    L))}
    {z : V.Total (negativeLink t    (negativeLink (-q) L))}
    (w : V.Total (negativeLink (-t) (negativeLink (-q) L))),
    V.HasDegree i y → V.HasDegree j z →
    product q L (product t _ x y) (product t _ z w) =
      SeparatingCut.koszulSign i.1 j.1 • product t L
        (product q _ (V.cast (ArityExtension.negativeLink_comm s h) x)
               (V.cast (ArityExtension.negativeLink_comm s (ArityExtension.avoidsEquator_neg h)) z))
        (product q _ (V.cast (ArityExtension.negativeLink_comm (ArityExtension.avoidsEquator_neg s) h) y)
               (V.cast (ArityExtension.negativeLink_comm (ArityExtension.avoidsEquator_neg s) (ArityExtension.avoidsEquator_neg h)) w))
  spans {q L} (t : V.Total L) : AvoidsEquator q L → q ≠ 0 →
    t ∈ Submodule.span ℂ
      {v | ∃ i j x y, v = product q L (V.includeComponent _ i x) (V.includeComponent _ j y)}
  ne_zero {q L x y} : AvoidsEquator q L → q ≠ 0 →
    x ≠ 0 → y ≠ 0 → product q L x y ≠ 0

/-! ## Disjoint locality with annuli -/

def OnOneSide (q : Axioms.Normal) (b : EmbeddedBall ℬ) := ∀ x ∈ b.body, q x < 0

def OnBothSides (q : Axioms.Normal) (b : EmbeddedBall ℬ) :=
  ∀ x ∈ closedDisk 4, (q x < 0 ↔ q (b.chart x) < 0) ∧
    (0 < q x ↔ 0 < q (b.chart x))

section
variable {K L R : FramedLink}
variable {n : ℕ} {l : Fin n → FramedLink}
         {m : ℕ} {p : Fin m → FramedLink}

/-- Check on the punctured closed ball. -/
def AvoidsPlane (q : Axioms.Normal) (d : BallDiagram l L) :=
  ∀ x ∈ closedDisk 4,
    (∀ i, x ∉ (d.ball i).inside) → x ∈ d.surface.support → q x ≠ 0

/-- `left` has exactly the strictly-q-negative part of the surface of `d`, on its exterior. -/
def SideRestriction (q : Axioms.Normal) (d : BallDiagram l L) (left : BallDiagram p R) :=
  ∀ x ∈ closedDisk 4, (∀ i, x ∉ (d.ball i).inside) →
    left.surface.frame x = if q x < 0 then d.surface.frame x else 0

/-- Right side of movie that has one port on the left. -/
structure OppositeSide (q : Axioms.Normal) (e : UnaryDrawing L R) (p : NullaryDrawing K) :
    Prop where
  side : SideRestriction (-q) e p
  avoid : Disjoint (e.ball 0).inside p.surface.support

end

structure LowArityOperations (V : GradedSpaces) extends RimMaps V, SplitProduct V where

  /-- `UnaryDrawing` from the given (possibly empty) link to the outer link. -/
  unaryMap {L R} (d : UnaryDrawing L R) : V.Total L →ₗ[ℂ] V.Total R
  /-- `UnaryDrawing` from no inputs to the outer link. -/
  nullaryValue {R} (d : NullaryDrawing R) : V.Total R

  unary_graded {L R} (d : UnaryDrawing L R) {j x} :
    V.HasDegree j x → V.HasDegree (j+(0, ballShift d)) (unaryMap d x)
  nullary_graded {R} (d : NullaryDrawing R) : V.HasDegree (0, ballShift d) (nullaryValue d)

  unary_natural {L L' R R'} (d : UnaryDrawing L R) (e : UnaryDrawing L' R')
      (a : LinkEquiv L L') (b : LinkEquiv R R') (c : BallChart) :
    c.TransportsDrawing b (show ∀ _ : Fin 1, LinkEquiv L L' from fun _ => a) d e →
    (reparam b).comp (unaryMap d) = (unaryMap e).comp (reparam a)

  nullary_natural {L R} (d : NullaryDrawing L) (e : NullaryDrawing R)
      (b : LinkEquiv L R) (c : BallChart)
      (z : ∀ i, LinkEquiv (Diagram.vacuumLinks i) (Diagram.vacuumLinks i)) :
    c.TransportsDrawing b z d e → reparam b (nullaryValue d) = nullaryValue e

  unit {L} (d : UnaryDrawing L L) (t) :
    t < 0 → d.ball 0 = roundPort t → d.surface = L.cone →
    unaryMap d = LinearMap.id

  unary_comp {P L R} (d : UnaryDrawing L R) (p : UnaryDrawing P L) (e : UnaryDrawing P R) :
    IsComposite d p e → unaryMap e = (unaryMap d).comp (unaryMap p)
  unary_nullary_comp {L R} (d : UnaryDrawing L R) (p : NullaryDrawing L) (e : NullaryDrawing R) :
    IsComposite d p e → nullaryValue e = unaryMap d (nullaryValue p)

  /-- Locality in a bisected movie. -/
  split_unary {L R} (q) (d : UnaryDrawing L R)
      (a : UnaryDrawing (negativeLink q L) (negativeLink q R))
      (b : UnaryDrawing (negativeLink (-q) L) (negativeLink (-q) R)) :
    q ≠ 0 → AvoidsEquator q R → AvoidsEquator q L →
    AvoidsPlane q d → OnBothSides q (d.ball 0) →
    SideRestriction q d a → SideRestriction (-q) d b →
    d.ball 0 = a.ball 0 → d.ball 0 = b.ball 0 →
    ∀ x y, unaryMap d (product q L x y) = product q R (unaryMap a x) (unaryMap b y)

  /-- Locality when the one input is on the indicated side. -/
  split_left {L R} (q) (d : UnaryDrawing L R)
      (a : UnaryDrawing L (negativeLink q R))
      (b : NullaryDrawing (negativeLink (-q) R)) :
    q ≠ 0 → AvoidsEquator q R → AvoidsPlane q d → OnOneSide q (d.ball 0) →
    SideRestriction q d a → OppositeSide q d b → d.ball 0 = a.ball 0 →
    ∀ x, unaryMap d x = product q R (unaryMap a x) (nullaryValue b)

  split_right {L R} (q) (d : UnaryDrawing L R)
      (a : NullaryDrawing (negativeLink q R)) (b : UnaryDrawing L (negativeLink (-q) R)) :
    q ≠ 0 → AvoidsEquator q R → AvoidsPlane (-q) d → OnOneSide (-q) (d.ball 0) →
    OppositeSide (-q) d a → SideRestriction (-q) d b → d.ball 0 = b.ball 0 →
    ∀ x, unaryMap d x = product q R (nullaryValue a) (unaryMap b x)

  split_nullary {R} (q) (d : NullaryDrawing R) (a : NullaryDrawing (negativeLink q R))
      (b : NullaryDrawing (negativeLink (-q) R)) :
    q ≠ 0 → AvoidsEquator q R → AvoidsPlane q d → SideRestriction q d a → SideRestriction (-q) d b →
    nullaryValue d = product q R (nullaryValue a) (nullaryValue b)

end Axioms

end

end OAI.Geometry.Skein.BallOperations

/-! ## Restriction to homogeneous labels, with the signed maps at arity 0 and 1 -/

namespace OAI.Geometry.Skein.BallOperations

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein DiskReading
open EulerShift

noncomputable section

variable {V : GradedSpaces} {L R : FramedLink}

namespace GradedSpaces

abbrev project (V : GradedSpaces) (L : FramedLink) :=
  DirectSum.component ℂ Bidegree (V.Component L)

lemma project_include (V : GradedSpaces) (L j x) :
    V.project L j (V.includeComponent L j x) = x :=
  DirectSum.component.lof_self ℂ j x

lemma include_injective (V : GradedSpaces) (L : FramedLink) (j : Bidegree) :
    Injective ⇑(V.includeComponent L j) :=
  LeftInverse.injective (g := (V.project L j)) (V.project_include L j)

lemma include_project {j} {x : V.Total L} (g : V.HasDegree j x) :
    V.includeComponent L j (V.project L j x) = x := by
  obtain ⟨a, rfl⟩ := g; exact congrArg _ (project_include _ _ _ _)

lemma hasDegree_include (V : GradedSpaces) (L j x) : V.HasDegree j (V.includeComponent L j x) :=
  LinearMap.mem_range_self _ _

end GradedSpaces

namespace Axioms.RimMaps
variable (m : RimMaps V)

def gradedReparam (r : LinkEquiv L R) (j : Bidegree) : V.Component L j →ₗ[ℂ] V.Component R j :=
  (V.project R j).comp ((m.reparam r).comp (V.includeComponent L j))

lemma include_gradedReparam (r : LinkEquiv L R) (j : Bidegree) (x) :
    V.includeComponent R j (m.gradedReparam r j x) = m.reparam r (V.includeComponent L j x) :=
  GradedSpaces.include_project (m.preservesDegree r (V.hasDegree_include L j x))

lemma gradedReparam_id L j : m.gradedReparam (.refl L) j = LinearMap.id :=
  LinearMap.ext fun _ => by
    apply V.include_injective L j
    rw [include_gradedReparam, m.reparam_id]
    rfl

end Axioms.RimMaps
namespace Axioms.LowArityOperations

variable (m : LowArityOperations V)

def asNullary {l : Fin 0 → FramedLink} (d : BallDiagram l R) : NullaryDrawing R :=
  cast (congrArg (BallDiagram (out := R)) (Subsingleton.elim l Diagram.vacuumLinks)) d

lemma fin_one_const (l : Fin 1 → FramedLink) : l = fun _ => l 0 :=
  funext fun i => congrArg l (Subsingleton.elim i _)

def asUnary {l : Fin 1 → FramedLink} (d : BallDiagram l R) : UnaryDrawing (l 0) R :=
  cast (congrArg (BallDiagram (out := R)) (fin_one_const l)) d

def unaryData : BallOperations where
  group := V
  qShift := ballShift
  reparam r j := m.toRimMaps.gradedReparam r j
  enclose {n _ R} := match n with
    | 0 => fun d j =>
      { toFun := fun _ => V.project R _ (m.nullaryValue (asNullary d))
        map_update_add' := fun _ i => i.elim0
        map_update_smul' := fun _ i => i.elim0 }
    | 1 => fun d j =>
      { toFun := fun x => V.project R _ (m.unaryMap (asUnary d) (V.includeComponent _ _ (x 0)))
        map_update_add' := by
          intro dec x i a b
          cases (Subsingleton.elim (0 : Fin 1) i)
          simp
        map_update_smul' := by
          intro dec x i a b
          cases (Subsingleton.elim (0 : Fin 1) i)
          simp }
    | (_+2) => fun _ _ => 0

lemma nullary_apply (d : NullaryDrawing R) j (x : m.unaryData.Labels Diagram.vacuumLinks j) :
    V.includeComponent R _ (m.unaryData.enclose d j x) = m.nullaryValue d := by
  change V.includeComponent R (outputDegree j (ballShift d)) (V.project _ _ _) = _
  have h : V.HasDegree (outputDegree j (ballShift d)) (m.nullaryValue d) := by
    simpa only [outputDegree, Fintype.sum_empty, zero_add] using m.nullary_graded d
  exact GradedSpaces.include_project h

lemma unary_apply (d : UnaryDrawing L R) j (x : m.unaryData.Labels _ j) :
    V.includeComponent R _ (m.unaryData.enclose d j x) = m.unaryMap d
      (V.includeComponent L _ (x 0)) := by
  change V.includeComponent R (outputDegree j (ballShift d)) (V.project _ _ _) = _
  apply GradedSpaces.include_project
  rw [outputDegree, Fintype.sum_unique]
  exact m.unary_graded d (V.hasDegree_include ..)

lemma reparam_apply (r : LinkEquiv L R) j (x : m.unaryData.Label _ j) :
    V.includeComponent R _ (m.unaryData.reparam r j x) = m.reparam r (V.includeComponent L _ x) :=
  m.toRimMaps.include_gradedReparam _ _ _

lemma unary_hasEulerShift : HasEulerShift m.unaryData := fun _ => rfl

lemma unary_reparam_id : Reparametrization.PreservesIdentity m.unaryData :=
  m.toRimMaps.gradedReparam_id

end Axioms.LowArityOperations

namespace LowArityDrawing
variable {H : BallOperations} (s : DiskReading.Filling H R)

def nullary (h : s.holes = []) : NullaryDrawing R where
  ball := Fin.elim0
  disjoint_balls {i} := i.elim0
  center_not_mem i := i.elim0
  collar i := i.elim0
  interior i := i.elim0
  surface := s.sheet
  outer_collar := s.valid.outerCollar
  compact_exterior := by
    have c := s.valid.compact; rw [h] at c
    simpa [slotInteriors, PuncturedSurface.exteriorSurface, PuncturedSurface.outside,
        PuncturedSurface.ballInteriors] using c

def unary (t : Slot H) (h : s.holes = [t]) : UnaryDrawing t.link R :=
  (IndexedFilling.ofList (L := R) (fun _ : Fin 1 => t) s.sheet
      (by simpa [List.ofFn_succ] using show IsFilling R [t] s.sheet from h ▸ s.valid)).ball

def labeledNullary (d : NullaryDrawing R) (H : BallOperations) : IndexedFilling H R :=
  ⟨_, _, Fin.elim0, d, fun i => i.elim0⟩

lemma reconstruct_nullary (h : s.holes = []) : s = (labeledNullary (nullary s h) H).list :=
  Filling.ext h rfl

def labeledUnary (d : UnaryDrawing L R) (H : BallOperations) (i) (x : H.Label L i) :
    IndexedFilling H R :=
  ⟨_, _, fun _ => i, d, fun _ => x⟩

lemma reconstruct_unary {t : Slot H} (h : s.holes = [t]) :
    s = (labeledUnary (unary s t h) H t.deg t.label).list :=
  Filling.ext h rfl

end LowArityDrawing

namespace Axioms.LowArityOperations
variable (m : LowArityOperations V) (s : DiskReading.Filling m.unaryData R)

lemma nullary_evaluation (d : NullaryDrawing R) :
    (LowArityDrawing.labeledNullary d m.unaryData).list.evaluation = m.nullaryValue d :=
  (Filling.evaluation_list _).trans (m.nullary_apply d _ _)

lemma unary_evaluation (d : UnaryDrawing L R) (j : Bidegree) (x : m.unaryData.Label L j) :
    (LowArityDrawing.labeledUnary d m.unaryData j x).list.evaluation =
      m.unaryMap d (V.includeComponent _ _ x) :=
  (Filling.evaluation_list _).trans (m.unary_apply d (fun _ => j) (fun _ => x))

lemma evaluation_nil (h : s.holes = []) :
    s.evaluation = m.nullaryValue (LowArityDrawing.nullary s h) :=
  (congrArg Filling.evaluation (LowArityDrawing.reconstruct_nullary _ h)).trans
    (m.nullary_evaluation _)

lemma evaluation_singleton {t : Slot m.unaryData} (h : s.holes = [t]) :
    s.evaluation = m.unaryMap (LowArityDrawing.unary s t h)
      (includeLabel m.unaryData _ _ t.label) :=
  (congrArg Filling.evaluation (LowArityDrawing.reconstruct_unary _ h)).trans
    (m.unary_evaluation _ _ _)

lemma evaluation_cylinder {s : DiskReading.Filling m.unaryData R} (t : ℝ) (a : t < 0)
    (j) (x : m.unaryData.Label R j)
    (h : s.holes=[⟨roundPort t, R, j, x⟩]) (e : s.sheet = R.cone) :
    s.evaluation = includeLabel m.unaryData R j x := by
  exact (m.evaluation_singleton s h).trans (DFunLike.congr_fun
      (m.unit (LowArityDrawing.unary s _ h) t a rfl e) _)

end Axioms.LowArityOperations

end

end OAI.Geometry.Skein.BallOperations

/-! ## Chart invariance, list notation -/

namespace OAI.Geometry.Skein.BallOperations

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein DiskReading
open EulerShift

noncomputable section

variable {V : GradedSpaces} {L R : FramedLink} {H : BallOperations}
namespace BallChart

structure InputMatch (b : BallChart) (p q : Slot H) where
  reparam : LinkEquiv p.link q.link
  subset_source : p.port.body ⊆ b.chart.source
  compatible : (p.port.place b.chart b.preserves_orientation subset_source).Reparametrization q.port reparam.map
  label_eq : q = ⟨q.port, q.link, p.deg, H.reparam reparam p.deg p.label⟩

def RelatesInputs (b : BallChart) (p q : Slot H) := Nonempty (b.InputMatch p q)

/-- The two presentations are related by a positive whole-disk change. -/
structure TransportsScript (b : BallChart) (c : LinkEquiv L R)
    (s : DiskReading.Filling H L) (t : DiskReading.Filling H R) : Prop where
  boundary : b.Extends c.map
  inputs : List.Forall₂ b.RelatesInputs s.holes t.holes
  frame (x) : x ∈ closedDisk 4 \ slotInteriors s.holes →
    (t.sheet.frame (b.chart x)).comp (b.chart.tangent x) = s.sheet.frame x

def identity : BallChart where
  chart := .refl _ _
  disk_subset_source := subset_univ _
  preserves_orientation := by
    intro q x h g
    exact Manifold.ChartOrientation.positive_congr ℬ ⟨h, g⟩ g (EventuallyEq.refl _ _)

lemma transports_of_switch {s t : DiskReading.Filling H L} (h : s.Reparam t) :
    identity.TransportsScript (.refl L) s t where
  boundary := ⟨image_id' _, image_id' _, fun _ => rfl⟩

  inputs := h.1.imp fun p q ⟨w⟩ =>
    ⟨⟨w.f, subset_univ _, ⟨w.reparam.body, w.reparam.inside, w.reparam.boundary_eq⟩, w.label⟩⟩
  frame x hx := by
    rw [identity, tangent_refl, h.2 hx.2]
    rfl

section Rolls
variable {s t : DiskReading.Filling H L} (u : s.Isotopy t)

def ofMotion : BallChart :=
  ⟨u.e.toPartialDiffeomorph, subset_univ _, u.positive⟩

lemma motion_eq_id (x : AmbientSpace) (h : x ∉ disk 4) : u.e x = x := by
  rw [← u.move.ends]
  exact (u.fixed_off_disk x h).self_of_nhds _

lemma motion_image {S : Set AmbientSpace} (k : disk 4 ⊆ S) : u.e '' S = S := by
  have a : EqOn u.e id Sᶜ := fun x h => motion_eq_id u x fun w => h (k w)
  -- Fixes complement pointwise.
  ext x; obtain ⟨x, rfl⟩ := u.e.surjective x
  change u.e x ∈ u.e '' S ↔ u.e x ∈ S
  rw [(show Injective u.e from u.e.injective).mem_set_image]
  by_cases h : u.e x ∈ S
  · exact iff_of_true (of_not_not fun d => d ((show u.e x = x from a d) ▸ h)) h
  · exact iff_of_false ((show x = u.e x from u.e.injective (a h).symm) ▸ h) h

lemma transports_of_motion (r : Reparametrization.PreservesIdentity H) :
    (ofMotion u).TransportsScript (.refl L) s t where
  boundary := ⟨motion_image u Metric.ball_subset_closedBall, motion_image u (Subset.refl _),
    fun x => motion_eq_id u x (disjoint_left.mp Metric.sphere_disjoint_ball x.prop)⟩
  inputs := (List.forall₂_map_left_iff.mp u.slots).imp fun _ _ h => by
    obtain ⟨i⟩ := Slot.reparam_of_same r h
    exact ⟨⟨i.f, subset_univ _, i.reparam, i.label⟩⟩
  frame x _ := by
    rw [← u.transportsSheet]
    exact DFunLike.ext _ _ (s.sheet.pushforward_frame_apply _ trivial)

end Rolls

def gradedLabel (v : Slot H) : Fiber H v.link := includeLabel H _ _ v.label

lemma gradedLabel_eq {b : BallChart} {v w : Slot H} (u : b.InputMatch v w) :
    gradedLabel w = includeLabel H _ _ (H.reparam u.reparam v.deg v.label) := by
  have a : HEq (gradedLabel w)
      (gradedLabel ⟨w.port, w.link, v.deg, H.reparam u.reparam v.deg v.label⟩) :=
    (by
      have h (s t : Slot H) (h : s = t) : HEq (gradedLabel s) (gradedLabel t) :=
        h ▸ HEq.rfl
      exact h _ _ u.label_eq)
  exact eq_of_heq a

end BallChart

lemma nil_or_singleton {T : Type*} {l : List T} (n : l.length ≤ 1) :
    l = [] ∨ ∃ t, l = [t] := by
  cases l with
  | nil => exact .inl rfl
  | cons t l =>
    cases l with
    | nil => exact .inr ⟨t,rfl⟩
    | cons => simp at n

namespace Axioms.LowArityOperations
variable (m : LowArityOperations V)

/-- Equality in the direct sum. -/
theorem reparam_unary {b : BallChart} {c : LinkEquiv L R}
    {s : DiskReading.Filling m.unaryData L} {t : DiskReading.Filling m.unaryData R}
    (p : b.TransportsScript c s t) (n : s.holes.length ≤ 1) :
    m.reparam c s.evaluation = t.evaluation := by
  rcases nil_or_singleton n with e | ⟨v,e⟩
  · have h : t.holes = [] := by simpa [e] using p.inputs.length_eq.symm
    rw [m.evaluation_nil _ e, m.evaluation_nil _ h]
    exact m.nullary_natural _ _ _ b (fun i => i.elim0)
      ⟨p.boundary, fun i => i.elim0,
        fun x g _ => p.frame x ⟨g, by simp [e,slotInteriors]⟩⟩
  obtain ⟨w, h⟩ : ∃ w, t.holes = [w] := by
    have a : t.holes.length = 1 := by simpa [e] using p.inputs.length_eq.symm
    exact (nil_or_singleton a.le).resolve_left (fun u => by simp [u] at a)
  have d := p.inputs
  rw [e, h] at d
  obtain ⟨u⟩ := (List.forall₂_cons.mp d).1

  rw [m.evaluation_singleton _ e, m.evaluation_singleton _ h]
  change (m.reparam c).comp (m.unaryMap (LowArityDrawing.unary s v e)) (BallChart.gradedLabel v) =
    m.unaryMap (LowArityDrawing.unary t w h) (BallChart.gradedLabel w)
  rw [m.unary_natural (LowArityDrawing.unary s v e) (LowArityDrawing.unary t w h) u.reparam c b
      ⟨p.boundary, fun _ => u.compatible, ?_⟩, BallChart.gradedLabel_eq u]
  · exact congrArg ⇑(m.unaryMap (LowArityDrawing.unary t w h))
      (m.reparam_apply u.reparam v.deg v.label).symm
  intro x g q
  refine p.frame x ⟨g, ?_⟩
  rw [e, slotInteriors_one]
  exact q 0

end Axioms.LowArityOperations

end

end OAI.Geometry.Skein.BallOperations

/-! ## Combining surfaces across a hemisphere partition -/

namespace OAI.Geometry.Skein.BallOperations

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein DiskReading
open EulerShift
open OAI.Geometry.Skein.ArityExtension (negativeLink avoidsEquator_neg AvoidsEquator)

noncomputable section

open Axioms
variable {L K A B R : FramedLink} {q : Axioms.Normal}

structure RimSplit (q : Axioms.Normal) (K A B : FramedLink) : Prop where
  normal_ne_zero : q ≠ 0
  separated : AvoidsEquator q K
  left : negativeLink q K = A
  right : negativeLink (-q) K = B

namespace RimSplit
variable (e : RimSplit q K A B)
include e

theorem swap : RimSplit (-q) K B A :=
  ⟨neg_ne_zero.mpr e.normal_ne_zero, avoidsEquator_neg e.separated, e.right,
    (by rw [neg_neg,e.left])⟩

lemma sheet_add : A.sheet.frame + B.sheet.frame = K.sheet.frame := by
  funext x; rw [←e.left, ←e.right, Pi.add_apply,
    ArityExtension.frame_negativeLink e.separated, ArityExtension.frame_negativeLink (avoidsEquator_neg e.separated)]
  simp only [ArityExtension.boundaryHeight, neg_apply]
  rcases lt_trichotomy (q x.val) 0 with h|h|h
  · erw [ite_eq_left h, ite_eq_right (not_lt.mpr (neg_nonneg.mpr h.le)), add_zero]
  · erw [ite_eq_right (not_lt.mpr h.ge), ite_eq_right (not_lt.mpr (neg_nonneg.mpr h.le)), zero_add]
    exact (K.sheet.frame_zero_off_support _ (fun m => e.separated _ m h)).symm
  · erw [ite_eq_right (not_lt.mpr h.le), ite_eq_left (neg_neg_of_pos h), zero_add]

lemma cone_add :
    A.cone.frame + B.cone.frame = K.cone.frame := by
  funext x
  rcases eq_or_ne x 0 with rfl|nz
  · simp only [Pi.add_apply,
      A.cone.frame_zero_off_support _ A.zero_not_mem_cone, B.cone.frame_zero_off_support _ B.zero_not_mem_cone,
      K.cone.frame_zero_off_support _ K.zero_not_mem_cone, add_zero]
  obtain ⟨⟨t, z⟩, rfl⟩ : ∃ p, RadialCoordinates.radial p = x :=
    ⟨_, RadialCoordinates.radial.apply_symm_apply nz⟩
  ext v : 1
  obtain ⟨y, d⟩ := (RadialCoordinates.radial.tangentIso (x := (t, z)) trivial).surjective v
  rw [← d]
  change A.cone.frame (RadialCoordinates.radial (t, z)) (RadialCoordinates.radial.tangent
      (t, z) y) +
    B.cone.frame (RadialCoordinates.radial (t, z)) (RadialCoordinates.radial.tangent (t, z) y) =
    K.cone.frame (RadialCoordinates.radial (t, z)) (RadialCoordinates.radial.tangent (t, z) y)
  rw [A.cone_frame, B.cone_frame, K.cone_frame]
  exact DFunLike.congr_fun (congrFun e.sheet_add z) y.2

end RimSplit

abbrev Surface := FramedSubmanifold AmbientSpace AmbientSpace 2

def Separated (q : Axioms.Normal) (a : Surface) := ∀ x ∈ a.support, q x < 0

structure SupportedOnSide (q : Axioms.Normal) {n : ℕ} {l : Fin n → FramedLink}
    {L : FramedLink} (v : BallDiagram l L) : Prop where
  inputs : ∀ i, OnOneSide q (v.ball i)
  sheet : Separated q v.surface

lemma not_both_negative {x : AmbientSpace} (a : q x < 0) (b : (-q) x < 0) : False :=
  not_lt_of_ge (neg_nonneg.mpr a.le) b

namespace Separated
variable {x : AmbientSpace} {a b : Surface}
    (m : Separated q a) (n : Separated (-q) b)

include m in
lemma by_right (e : (-q) x < 0) :
    a.frame + b.frame =ᶠ[𝓝 x] b.frame :=
  ((-q).continuous.continuousAt.eventually (Iio_mem_nhds e)).mono fun y h =>
    (congrArg (fun t => t + b.frame y)
      (a.frame_zero_off_support y (fun w => not_both_negative (m y w) h))).trans (zero_add _)

include n in
lemma by_left (e : q x < 0) :
    a.frame + b.frame =ᶠ[𝓝 x] a.frame :=
  (q.continuous.continuousAt.eventually (Iio_mem_nhds e)).mono fun y h =>
    (congrArg (fun t => a.frame y + t)
      (b.frame_zero_off_support y (fun w => not_both_negative h (n y w)))).trans (add_zero _)

def union : Surface :=
  FramedSubmanifold.ofLocalFrames (a.frame + b.frame) fun y p => by
    by_cases h : y ∈ a.support
    · exact ⟨a, by_left n (m y h)⟩
    rw [Pi.add_apply, a.frame_zero_off_support _ h, zero_add] at p
    exact ⟨b, by_right m (n y (b.frame_ne.mp p))⟩

include m n in
lemma support (p : Surface) (e : p.frame = a.frame + b.frame) :
    p.support = a.support ∪ b.support := by
  ext y; rw [←FramedSubmanifold.frame_ne, e]
  by_cases w : y ∈ a.support
  · exact iff_of_true (fun z => a.frame_ne.mpr w
        ((by_left (a := a) n (m y w)).self_of_nhds.symm.trans z)) (.inl w)
  rw [Pi.add_apply, a.frame_zero_off_support _ w, zero_add, FramedSubmanifold.frame_ne, mem_union,
      or_iff_right w]

end Separated

end

end OAI.Geometry.Skein.BallOperations
