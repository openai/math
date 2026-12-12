import OAI.Geometry.Skein.Cylinder.HeightInterpolation
import OAI.Geometry.Skein.Cylinder.OperationFamilies
import OAI.Geometry.Skein.SpatialAlgebra.Unary

/-!
Horizontal placement, stacking, phase adjustment and identity operations generate active planar
operations up to deformation with fixed source.
-/

namespace OAI.Geometry.Skein.Cylinder

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open TangleCategory EnhancedSewing FramedFamily PhasedTangle

open OAI.CategoryTheory.DG SpatialAlgebra _root_.CategoryTheory CylinderReparam

variable {ι : Type} {P : Topology.Prism} {h : PhaseMode}
variable {Y U : Manifold.Collars.OrientedManifold 2} {X : ι → Manifold.Collars.OrientedManifold 2}

section
variable {a : BoundaryPrism h U P} {b : BoundaryPrism h Y P}

def PlacementPrism.unary (s : PlacementPrism P U Y) (e : s.boundaryPrism a = b) :
    SpatialAlgebra.Unary a.color b.color :=
  plainOperationFamily
    (fun p => (s.cast a p).retag (fun _ => rfl) (congrArg (fun x => x.signature p) e))
    (by subst b; exact s.cast_piecewiseSmooth a)

lemma PlacementPrism.realizedOn (s : PlacementPrism P U Y) (e : s.boundaryPrism a = b) (p : P) :
    RealizedOn p (fun _ => ⟨s.atPt p, 1⟩) 0 (s.unary e) := by
  subst b
  exact s.realizes a p

end

namespace Composition

def horizontal (a : ∀ i, BoundaryPrism h (X i) P) (i : ι)
    (s : PlacementPrism P (X i) Y) {b} (e : s.boundaryPrism (a i) = b) :
    Composition .spaced a b :=
  tight [⟨i, s, 1⟩]
    ⟨by simp [InputRect.order], fun _ => by simp, by intro h; cases h⟩
    (by subst b; exact ⟨rfl, rfl⟩)

lemma operation_horizontal [Finite ι] (a : ∀ i, BoundaryPrism h (X i) P) (i : ι)
    (s : PlacementPrism P (X i) Y) {b} (e : s.boundaryPrism (a i) = b) :
    (horizontal a i s e).operation = (s.unary e).atInput (fun j => (a j).color) i := by
  have hs : (horizontal a i s e).InputList (fun _ : Unit => i) (fun _ => ⟨s, 1⟩) [()] :=
    ⟨by simp, rfl⟩
  apply hs.operation_of
  intro p
  rw [show (horizontal ..).phaseLog p = 0 from rfl, map_zero]
  exact s.realizedOn e p

def through (a : ∀ i, BoundaryPrism h (X i) P) (p : EndpointFamily h Y P) :
    Composition .spaced a (.unit p) :=
  tight [] ⟨by simp [InputRect.order], fun _ => by simp, by intro h; cases h⟩ rfl

def path (p : EndpointFamily h Y P) : ObjectFamily (BoundaryPrism.unit p).color :=
  ⟨fun z => constantDecoration (p.get z), (ExtendedDecorationPiecewiseSmooth.through
        p.piecewiseSmooth).act⟩

lemma operation_through (a : ∀ i, BoundaryPrism h (X i) P) (p : EndpointFamily h Y P) :
    (through a p).operation = Operation.null _ (path p) := by
  let t := through a p
  let : IsEmpty t.used := ⟨fun i => List.not_mem_nil i.prop⟩
  have act (z) (x) : (t.pointwise z).insert x = constantDecoration _ := by
    refine (ExtendedDecoration.equiv _).symm.injective (ExtendedDecoration.ext ?_)
    erw [show (ExtendedDecoration.equiv _).symm (constantDecoration _) =
        _ from constantDecoration_flat _]
    refine ((t.realizes z).act x).trans ?_
    rw [glueMarks, show t.phaseLog z = 0 from rfl, map_zero, finsum_of_isEmpty, zero_add, add_zero]
    exact (gaugePull_one ..).symm
  apply Operation.ext
  · exact Set.ext fun i => ⟨fun h => isEmptyElim (⟨i, h⟩ : t.used), False.elim⟩
  · intro z x y _
    let u := fun i : t.used => (isEmptyElim i : DecoratedTangle ((a i).signature z))
    refine (congrArg (t.pointwise z).insertRaw (show x = fun i => (u i).tangle
      from funext fun i => isEmptyElim (show t.used from i))).trans ?_
    exact ((t.pointwise z).underlying_insert u).symm.trans (congrArg DecoratedTangle.tangle
        (act z u))
  · intro z x y _; exact act z x
  · intro _ i _ hi; exact False.elim hi

end Composition

structure PhaseAdjustment (a b : BoundaryPrism h Y P) (K : P → LogField Y) : Prop where
  valid : PhaseLogPiecewiseSmooth h .spaced P K
  s : b.s = a.s
  t : b.t = a.t
  phase (p : P) : b.phase p = a.phase p * (K p).endPhase

namespace PhaseAdjustment
variable {a b : BoundaryPrism h Y P} {K : P → LogField Y}

lemma reanchor (hs : b.s = a.s) (ht : b.t = a.t) (he : b.phase = a.phase) :
    PhaseAdjustment a b 0 :=
  ⟨.zero, hs, ht, fun p => by rw [he, Pi.zero_apply, LogField.endPhase_zero, mul_one]⟩

variable (w : PhaseAdjustment a b K)
include w

def term (i : ι) : Composition .spaced (fun _ : ι => a) b where
  tiles := [InputRect.arg _ i]
  phaseLog := K
  fit := .arg i
  valid := w.valid
  composableAlong := by rw [w.s,w.t]; exact ⟨(InputRect.endpointFamily_arg _ _).symm,InputRect.endpointFamily_arg _ _⟩
  phase_eq p y := by
    simp only [w.phase, InputRect.phases, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil,
      mul_one, InputRect.boundaryPrism_arg]; rfl

lemma phaseShift (p : P) : PhaseShift (a.get p) (b.get p) (K p) :=
  ⟨w.valid.point p, congrArg (fun pth => pth.p p) w.s.symm,
    congrArg (fun pth => pth.p p) w.t.symm, w.phase p⟩

def unary : SpatialAlgebra.Unary a.color b.color :=
  plainOperationFamily _ (PhaseShift.op_piecewiseSmooth w.phaseShift a.piecewiseSmooth
      b.piecewiseSmooth w.valid)

lemma operation [Finite ι] (i : ι) :
    (w.term i).operation = w.unary.atInput (fun _ : ι => a.color) i :=
  have hs : (w.term i).InputList (fun _ : Unit => i) (fun _ => .refl ..) [()] :=
    ⟨by simp, rfl⟩
  hs.operation_of w.unary fun p => (w.phaseShift p).realizes

end PhaseAdjustment

/-- Pure vertical stack data. -/
structure StackFamily (a : ι → BoundaryPrism h Y P) (b : BoundaryPrism h Y P) (l : List ι)
    (g : ι → CouponArray.Height P) : Prop where
  full : ∀ i, i ∈ l
  nodup : l.Nodup
  space : l.Pairwise fun i j => CouponArray.away (g i) (g j)
  pairs : composableBoundaries a b.src l b.tgt

namespace StackFamily
variable {a : ι → BoundaryPrism h Y P} {b : BoundaryPrism h Y P} {l : List ι}
  {g : ι → CouponArray.Height P}
variable (w : StackFamily a b l g)

abbrev slot (g : ι → CouponArray.Height P) (i : ι) : InputRect P (fun _ : ι => Y) Y :=
  ⟨i, .refl .., g i⟩

include w

def term : Composition .spaced a b :=
  Composition.tight (l.map (slot g)) {
    distinct := by
      rw [InputRect.order, List.map_map]
      change (l.map id).Nodup
      rw [List.map_id]
      exact w.nodup
    spaced _ := List.pairwise_map.mpr w.space
    unspaced := by intro h; cases h
  } (w.pairs.map id _ (fun _ _ => PlacementPrism.endpointFamily_refl _) (fun _ _ => PlacementPrism.endpointFamily_refl _))

lemma fullInputList : w.term.InputList id (fun i => ⟨.refl .., g i⟩) l :=
  ⟨w.full, rfl⟩

lemma orderedStack (p : P) :
    OrderedStack (fun i => (a i).get p) (b.get p) l (fun i => (g i).get p) :=
  orderedStack_of_composableBoundaries w.full w.space w.pairs p

def operationFamily [Finite ι] : Cylinder.OperationFamily a b :=
  plainOperationFamily _ (OrderedStack.op_piecewiseSmooth g w.orderedStack
      (fun i => (a i).piecewiseSmooth) b.piecewiseSmooth)

lemma operation [Finite ι] :
    w.term.operation = w.operationFamily.operation _ id injective_id := by
  apply w.fullInputList.operation_of
  intro p
  rw [show w.term.phaseLog p = 0 from rfl, map_zero]
  exact (w.orderedStack p).realizes

end StackFamily

def couple {α : Type*} (x y : α) : Fin 2 → α
  | 0 => x
  | 1 => y

namespace StackFamily
variable {a b : BoundaryPrism h Y P}

abbrev heights (P : Topology.Prism) (g : OrderedPair) :=
  couple (CouponArray.PlacementFamily.stationary P g.l) (CouponArray.PlacementFamily.stationary P
      g.r)

lemma join (e : a.tgt = b.src) (g : OrderedPair) :
    StackFamily (couple a b) (a.seq b e) [0, 1] (heights P g) :=
  ⟨by decide, by decide,
   by simp only [List.pairwise_cons]; simp [couple,heights]; exact fun _ => g.le,
   ⟨rfl, e, rfl⟩⟩

end StackFamily

end

end OAI.Geometry.Skein.Cylinder

namespace OAI.Geometry.Skein.Cylinder

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open TangleCategory EnhancedSewing FramedFamily PhasedTangle

namespace Generation
open OAI.CategoryTheory.DG _root_.CategoryTheory CylinderReparam
universe u
variable {I : Type u}

abbrev Color (h : PhaseMode) (S : I → Manifold.Collars.OrientedManifold 2) (P : Topology.Prism) :=
  IndexedBoundary h .spaced S (.op P)

abbrev CylinderTerms (h : PhaseMode) (S : I → Manifold.Collars.OrientedManifold 2)
    (P : Topology.Prism) :=
  OrderedContext (Color h S P)

variable {h : PhaseMode} {S : I → Manifold.Collars.OrientedManifold 2} {P R : Topology.Prism}

abbrev pull (r : R ⟶ P) : CylinderTerms h S P ⥤ CylinderTerms h S R :=
  (preservesOrderedContexts (IndexedBoundary h .spaced S)).restriction.act r.op

abbrev line {n : ℕ} (c : Fin n → Color h S P) : CylinderTerms h S P :=
  ⟨⟨n, c⟩, trivial⟩

abbrev one (b : Color h S P) := Generation.line (fun _ : Fin 1 => b)

abbrev unary (S : I → Manifold.Collars.OrientedManifold 2) (i : I) (b : BoundaryPrism h (S i) P) :
    CylinderTerms h S P :=
  one ⟨i, b⟩

abbrev pair (S : I → Manifold.Collars.OrientedManifold 2) (i : I) (a b : BoundaryPrism h (S i) P) :
    CylinderTerms h S P :=
  Generation.line (fun k => ⟨i, couple a b k⟩)

abbrev empty (h : PhaseMode) (S : I → Manifold.Collars.OrientedManifold 2) (P : Topology.Prism) :=
  Generation.line (Fin.elim0 : Fin 0 → Color h S P)

abbrev inputs (x : CylinderTerms h S P) (k : x.obj.Pos) := (x.obj.color k).x

variable {n : ℕ} {x : CylinderTerms h S P}

abbrev restrictInputs (x : CylinderTerms h S P) {r : Fin n → x.obj.Pos} (hr : StrictMono r) :
    x ⟶ Generation.line (x.obj.color ∘ r) :=
  ⟨x.obj.pick r hr.injective, InputOrder.proj (TermContext.projects_pick _ hr)⟩

lemma projects_restrictInputs {r : Fin n → x.obj.Pos} (hr : StrictMono r) :
    Projects (restrictInputs x hr) := TermContext.projects_pick _ hr

lemma one_strict (k : x.obj.Pos) : StrictMono (fun _ : Fin 1 => k) :=
  fun _ _ h => (h.ne (Subsingleton.elim ..)).elim

abbrev cut (x : CylinderTerms h S P) (k : x.obj.Pos) : x ⟶ one (x.obj.color k) :=
  restrictInputs x (r := fun _ => k) (one_strict k)

lemma projects_cut (k : x.obj.Pos) :
    Projects (cut x k) := projects_restrictInputs (one_strict k)

lemma live_cut (k : x.obj.Pos) :
    live (cut x k) = {k} :=
  (TermContext.pick_live (x := x.obj) _ (one_strict k).injective).trans (range_const ..)

section
variable {i : I} {b : BoundaryPrism h (S i) P}

/-- Term with full support, in planar order. -/
def UsesAll (x : CylinderTerms h S P) (i : I) {b : BoundaryPrism h (S i) P}
    (t : Composition .spaced (Generation.inputs x) b) :=
  t.order = List.finRange x.obj.len

lemma UsesAll.used {t : Composition .spaced (Generation.inputs x) b} (ht : UsesAll x i t)
    (k : x.obj.Pos) :
    k ∈ t.used := by change k ∈ t.order; rw [ht]; exact List.mem_finRange _

def arrow {t : Composition .spaced (Generation.inputs x) b} (ht : UsesAll x i t) :
    x ⟶ unary S i b where
  hom :=
    { term := fun _ => t
      apart := fun _ _ _ _ _ => Subsingleton.elim (α := Fin 1) _ _ }
  permit := {
    localOrder := fun _ => by
      change t.order.Pairwise _
      rw [ht]
      exact (List.sortedLT_finRange _).pairwise
    across := fun h => (h.ne (Subsingleton.elim (α := Fin 1) ..)).elim }

lemma UsesAll.active {t : Composition .spaced (Generation.inputs x) b} (ht : UsesAll x i t) :
    Active (arrow ht) :=
  (TermContext.active_iff (arrow ht).hom).mpr (fun k => ⟨(0 : Fin 1), ht.used k⟩)

abbrev term (f : x ⟶ unary S i b) : Composition .spaced (Generation.inputs x) b :=
  f.hom.term (0 : Fin 1)

lemma unary_ext {f g : x ⟶ unary S i b} (e : term f = term g) :
    f = g :=
  ProjectionSubcategory.Mor.ext (TermContext.hom_ext fun k => by
    rw [Subsingleton.elim (α := Fin 1) k 0]; exact e)

lemma usesAll_term (f : x ⟶ unary S i b) (ha : Active f) :
    UsesAll x i (term f) := by
  have hf : InputOrder.Ordered f.hom := f.permit
  have lt : (term f).order.Pairwise (· < ·) := hf.localOrder (0 : Fin 1)
  refine lt.eq_of_mem_iff (List.sortedLT_finRange _).pairwise fun k => ?_
  obtain ⟨j, h⟩ := (TermContext.active_iff f.hom).mp ha k
  obtain rfl := Subsingleton.elim (α := Fin 1) j 0
  exact iff_of_true h (List.mem_finRange _)

end

section
variable (S)

abbrev through (i : I) (p : EndpointFamily h (S i) P) : empty h S P ⟶ unary S i (.unit p) :=
  arrow (t := Composition.through _ p) rfl

abbrev horizontal (i j : I) (a : BoundaryPrism h (S i) P) (s : PlacementPrism P (S i) (S j)) :
    unary S i a ⟶ unary S j (s.boundaryPrism a) :=
  arrow (t := Composition.horizontal _ (0 : Fin 1) s rfl) rfl

abbrev phaseAdjustment (i : I) {a b : BoundaryPrism h (S i) P} {K} (w : PhaseAdjustment a b K) :
    unary S i a ⟶ unary S i b :=
  arrow (t := w.term (0 : Fin 1)) rfl

abbrev stackFamily (i : I) {a b : BoundaryPrism h (S i) P} (e : a.tgt = b.src) :
    Generation.pair S i a b ⟶ unary S i (a.seq b e) :=
  arrow (t := (StackFamily.join e OrderedPair.half).term) rfl

lemma active_through (i : I) (p : EndpointFamily h (S i) P) : Active (through S i p) := by
  apply UsesAll.active

lemma active_horizontal (i j : I) (a : BoundaryPrism h (S i) P) (s : PlacementPrism P (S i) (S j)) :
    Active (horizontal S i j a s) := by apply UsesAll.active

lemma active_phaseAdjustment (i : I) {a b : BoundaryPrism h (S i) P} {K}
    (w : PhaseAdjustment a b K) :
    Active (phaseAdjustment S i w) :=
  by apply UsesAll.active

lemma active_stackFamily (i : I) {a b : BoundaryPrism h (S i) P} (e : a.tgt = b.src) :
    Active (stackFamily S i e) := by apply UsesAll.active

end

abbrev cyl (P : Topology.Prism) := P.prod Topology.Prism.interval

abbrev project (P : Topology.Prism) : cyl P ⟶ P := Topology.Prism.fst _ _

abbrev time (P : Topology.Prism) : cyl P ⟶ Topology.Prism.interval := Topology.Prism.snd _ _

abbrev boundary (P : Topology.Prism) (t : Topology.Prism.interval) : P ⟶ cyl P :=
  Topology.Prism.onLeft _ t

structure GenerationRules (Q : MorphismProperty (CylinderTerms h S P)) : Prop where
  comp {x y z} (f : x ⟶ y) (g : y ⟶ z) : Active f → Active g → Q f → Q g → Q (f ≫ g)
  split {x y} (f : x ⟶ y) : Active f →
    (∀ k, ∃ (z : CylinderTerms h S P) (p : x ⟶ z) (g : z ⟶ _), Projects p ∧ Active g ∧
      p ≫ g = f ≫ cut y k ∧ Q g) → Q f
  through (i : I) (p) : Q (through S i p)
  horizontal (i j : I) (a s) : Q (horizontal S i j a s)
  reanchor (i : I) {a b} (w : PhaseAdjustment a b 0) : Q (phaseAdjustment S i w)
  stackFamily (i : I) {a b : BoundaryPrism h (S i) P} (e : a.tgt = b.src) : Q (stackFamily S i e)
  deform (x : CylinderTerms h S P) {y : CylinderTerms h S (cyl P)}
      (f : (Generation.pull (project P)).obj x ⟶ y) : Active f →
    (Q ((Generation.pull (boundary P 0)).map f) ↔ Q ((Generation.pull (boundary P 1)).map f))

end Generation

end

end OAI.Geometry.Skein.Cylinder

namespace OAI.Geometry.Skein.Cylinder

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open TangleCategory EnhancedSewing FramedFamily PhasedTangle

namespace Generation
open OAI.CategoryTheory.DG _root_.CategoryTheory CylinderReparam
universe u
variable {I : Type u} {h : PhaseMode} {S : I → Manifold.Collars.OrientedManifold 2}
  {P : Topology.Prism}
variable {x : CylinderTerms h S P} {Q : MorphismProperty (CylinderTerms h S P)}
  {i : I} {a b : BoundaryPrism h (S i) P}

lemma transfer (e : a = b) (f : x ⟶ unary S i a) (g : x ⟶ unary S i b)
    (ht : (term f).tiles = (term g).tiles)
    (hs : (term f).phaseLog = (term g).phaseLog)
    (hf : Q f) : Q g := by
  subst b
  rwa [← show f = g from unary_ext (Composition.ext ht hs)]

section
variable {c : BoundaryPrism h (S i) (cyl P)}
variable {t : Composition .spaced (Generation.inputs ((Generation.pull (project P)).obj x)) c}

lemma UsesAll.face (ht : UsesAll ((Generation.pull (project P)).obj x) i t)
    (u : Topology.Prism.interval) : UsesAll x i (t.pull (boundary P u)) :=
  (t.order_pull _).trans ht

lemma GenerationRules.passage (hf : GenerationRules Q)
    (ht : UsesAll ((Generation.pull (project P)).obj x) i t) :
    Q (arrow (ht.face 0)) ↔ Q (arrow (ht.face 1)) :=
  hf.deform x (arrow ht) ht.active

end

lemma face_project {t : Composition .spaced (Generation.inputs x) b} (u : Topology.Prism.interval) :
    (t.pull (project P)).pull (boundary P u) = t :=
  (t.pull_comp ..).symm.trans t.pull_id

lemma GenerationRules.interpolateHeight (hf : GenerationRules Q) (f : x ⟶ unary S i b)
    (ha : Active f) :
    ∃ g : x ⟶ unary S i b, (Q f ↔ Q g) ∧ term g = (term f).erase.standardHeight := by
  let t := term f
  let s := (t.pull (project P)).interpolateHeight (time P)
  have hs : UsesAll ((Generation.pull (project P)).obj x) i s := by
    unfold UsesAll
    rw [← s.order_erase, Composition.erase_interpolateHeight, Composition.order_erase,
        Composition.order_pull]
    exact usesAll_term f ha
  have hs' (u) :
      s.pull (boundary P u) = t.interpolateHeight (Topology.Prism.const _ u) :=
    ((t.pull _).pull_interpolateHeight ..).trans
      (congrArg (fun v => v.interpolateHeight (Topology.Prism.const _ u)) (face_project (t := t) u))
  have he : arrow (hs.face 0) = f :=
    unary_ext ((hs' _).trans t.interpolateHeight_zero)
  exact ⟨arrow (hs.face 1), he ▸ hf.passage hs, (hs' _).trans t.interpolateHeight_one⟩

lemma GenerationRules.erased (hf : GenerationRules Q) (f g : x ⟶ unary S i b)
    (af : Active f) (ag : Active g)
    (e : (term f).erase = (term g).erase) (hp : Q f) : Q g := by
  obtain ⟨u, hu, eu⟩ := hf.interpolateHeight f af
  obtain ⟨v, hv, ev⟩ := hf.interpolateHeight g ag
  obtain rfl : u = v := unary_ext (by rw [eu, ev, e])
  exact hv.mpr (hu.mp hp)

lemma GenerationRules.of_blank (hf : GenerationRules Q)
    (hb : ∀ c (g : x ⟶ unary S i c), Active g → (term g).phaseLog = 0 → Q g)
    (f : x ⟶ unary S i b) (ha : Active f) :
    Q f := by
  let t := (term f).pull (project P)
  have hk := t.valid.level (time P)
  let s := t.replaceLog hk
  have hs : UsesAll ((Generation.pull (project P)).obj x) i s :=
    ((term f).order_pull _).trans (usesAll_term f ha)
  have hzero : Q (arrow (hs.face 0)) :=
    hb _ _ (hs.face 0).active (funext fun _ => zero_smul ℝ _)
  refine transfer ?_ _ f ?_ ?_ ((hf.passage hs).mp hzero)
  · exact b.shift_zero ((hk.sub t.valid).pull (boundary P 1))
      (funext fun _ => sub_eq_zero.mpr (one_smul ℝ _))
  · exact congrArg Composition.tiles (face_project (t := term f) 1)
  · exact funext fun _ => one_smul ℝ _

variable {n : ℕ}

abbrev EndpointData (x : CylinderTerms h S P) (k : x.obj.Pos) := S (x.obj.color k).i

section
variable {r : Fin n → x.obj.Pos} (hr : StrictMono r)
  (f : Generation.line (x.obj.color ∘ r) ⟶ unary S i b)

lemma tiles_restrictInputs :
    (term (restrictInputs x hr ≫ f)).tiles =
    (term f).tiles.map (InputRect.pre (EndpointData x) r) :=
  Composition.tiles_pre (a := Generation.inputs x) (b := b) r (term f)
    (restrictInputs x hr).hom.apart

lemma erase_restrictInputs :
    (term (restrictInputs x hr ≫ f)).erase.tiles =
    (term f).erase.tiles.map (InputRect.pre (EndpointData x) r) := by
  simp only [Composition.erase, tiles_restrictInputs, List.map_map]; rfl

lemma phaseLog_restrictInputs :
    (term (restrictInputs x hr ≫ f)).phaseLog = (term f).phaseLog :=
  Composition.phaseLog_pre (a := Generation.inputs x) (b := b) r (term f)
    (restrictInputs x hr).hom.apart

lemma used_restrictInputs (ha : Active f) :
    (term (restrictInputs x hr ≫ f)).used = range r := by
  have e : (term (restrictInputs x hr ≫ f)).order = (term f).order.map r := by
    rw [Composition.order, Composition.order, InputRect.order, InputRect.order,
        tiles_restrictInputs, List.map_map, List.map_map]
    rfl
  ext k
  change k ∈ (term _).order ↔ _
  rw [e, usesAll_term f ha, List.mem_map]
  simp [mem_range]

end

lemma sorted_term (f : x ⟶ unary S i b) : (term f).order.Pairwise (· < ·) :=
  (show InputOrder.Ordered f.hom from f.permit).localOrder (0 : Fin 1)

section
variable (c : Fin (n+1) → Color h S P)
  (f : one (c 0) ⟶ unary S i a)
  (g : Generation.line (c ∘ Fin.succ) ⟶ unary S i b)

abbrev first : Generation.line c ⟶ one (c 0) := cut (Generation.line c) (0 : Fin (_+1))

abbrev fixedEnds : Generation.line c ⟶ Generation.line (c ∘ Fin.succ) :=
  restrictInputs _ (fun _ _ h => Fin.succ_lt_succ_iff.mpr h)

def rows (j : Fin 2) : Composition .spaced (Generation.inputs (Generation.line c)) (couple a b j) :=
  match j with
  | 0 => term (first c ≫ f)
  | 1 => term (fixedEnds c ≫ g)

variable (af : Active f) (ag : Active g)
include af ag

lemma pushEndpoint : ∀ j k : Fin 2, j < k → ∀ v ∈ (rows c f g j).used, ∀ w ∈ (rows c f g k).used,
    v < w := by
  intro j k
  match j, k with
  | 0, 0 => exact fun h => (lt_irrefl _ h).elim
  | 0, 1 =>
    intro _
    dsimp only [rows,first,cut,fixedEnds]
    rw [used_restrictInputs _ _ af, used_restrictInputs _ _ ag]
    rintro _ ⟨_, rfl⟩ _ ⟨w, rfl⟩
    exact Fin.succ_pos _
  | 1, 0 => exact fun h => ((by decide : ¬ (1:Fin 2)<0) h).elim
  | 1, 1 => exact fun h => (lt_irrefl _ h).elim

def sortedTerms : Generation.line c ⟶ Generation.pair S i a b where
  hom := {
    term := rows c f g
    apart := fun j k v h h' => by
      rcases lt_trichotomy j k with e|e|e
      · exact (lt_irrefl _ (Generation.pushEndpoint c f g af ag j k e _ h _ h')).elim
      · exact e
      · exact (lt_irrefl _ (Generation.pushEndpoint c f g af ag k j e _ h' _ h)).elim }
  permit := {
    localOrder := by
      intro (k : Fin 2)
      match k with
      | 0 => exact sorted_term (first c ≫ f)
      | 1 => exact sorted_term (fixedEnds c ≫ g)
    across := Generation.pushEndpoint c f g af ag _ _ }

lemma active_sortedTerms : Active (sortedTerms c f g af ag) := by
  apply (TermContext.active_iff (sortedTerms c f g af ag).hom).mpr
  intro (j : Fin (n+1))
  cases j using Fin.cases with
  | zero =>
    refine ⟨(0 : Fin 2), ?_⟩
    change _ ∈ (term (first c ≫ f)).used
    rw [first, cut, used_restrictInputs _ _ af]
    exact ⟨0, rfl⟩
  | succ j =>
    refine ⟨(1 : Fin 2), ?_⟩
    change _ ∈ (term (fixedEnds c ≫ g)).used
    rw [fixedEnds, used_restrictInputs _ _ ag]
    exact ⟨j, rfl⟩

lemma good_sortedTerms (hQ : GenerationRules Q) (hf : Q f) (hg : Q g) :
    Q (sortedTerms c f g af ag) := by
  apply hQ.split _ (active_sortedTerms c f g af ag)
  intro (j : Fin 2)
  match j with
  | 0 =>
    refine ⟨_,first c,f,projects_cut _,af,unary_ext ?_,hf⟩
    exact (SubstitutionSystem.var_sub (0 : Fin 2) _ (sortedTerms c f g af ag).hom.apart).symm
  | 1 =>
    refine ⟨_, fixedEnds c, g, projects_restrictInputs (fun _ _ h => Fin.succ_lt_succ_iff.mpr h),
        ag, unary_ext ?_, hg⟩
    exact (SubstitutionSystem.var_sub (1 : Fin 2) _ (sortedTerms c f g af ag).hom.apart).symm

variable (e : a.tgt = b.src)

abbrev headTail : Generation.line c ⟶ unary S i (a.seq b e) :=
  sortedTerms c f g af ag ≫ stackFamily S i e

lemma active_headTail : Active (headTail c f g af ag e) :=
  (active_sortedTerms c f g af ag).comp (active_stackFamily S i e)

lemma good_headTail (hQ : GenerationRules Q) (hf : Q f) (hg : Q g) :
    Q (headTail c f g af ag e) :=
  hQ.comp _ _ (active_sortedTerms c f g af ag) (active_stackFamily S i e)
    (good_sortedTerms c f g af ag hQ hf hg) (hQ.stackFamily i e)

lemma headTail_phaseLog (sf : (term f).phaseLog = 0) (sg : (term g).phaseLog = 0) :
    (term (headTail c f g af ag e)).phaseLog = 0 := by
  have h : (fun j => (rows c f g j).phaseLog) = (fun _ => 0) := by
    funext j
    match j with
    | 0 => rw [rows,first,cut,phaseLog_restrictInputs,sf]
    | 1 => rw [rows,fixedEnds,phaseLog_restrictInputs,sg]
  change 0 + InputRect.sumLogs _ (fun j => (rows c f g j).phaseLog) = _
  rw [h, InputRect.sumLogs_zero, zero_add]

lemma headTail_tiles :
    (term (headTail c f g af ag e)).erase.tiles =
     (term (first c ≫ f)).erase.tiles ++ (term (fixedEnds c ≫ g)).erase.tiles := by
  refine (InputRect.erase_sub (term (stackFamily S i e)).tiles
      (fun j => (rows c f g j).tiles)).trans ?_
  change (_ : List _).map (InputRect.post (.refl P (S i))) ++
    ((_ : List _).map (InputRect.post (.refl P (S i))) ++ []) = _
  simp only [show @InputRect.post _ P (EndpointData (Generation.line c)) _ _ (.refl P (S i)) =
      id from
    funext InputRect.post_refl, List.map_id, List.append_nil]
  rfl

end

lemma routed_one (hQ : GenerationRules Q) (c : Color h S P) (s : PlacementPrism P (S c.i) (S i))
    (w : PhaseAdjustment (s.boundaryPrism c.x) b 0) :
    ∃ f : one c ⟶ unary S i b, Active f ∧ Q f ∧
      (term f).phaseLog = 0 ∧ (term f).erase.tiles = [⟨(0 : Fin 1), s, 1⟩] := by
  let g := horizontal S _ i c.x s
  have ag := active_horizontal S _ i c.x s
  have aw := active_phaseAdjustment S i w
  refine ⟨g ≫ _, ag.comp aw, hQ.comp _ _ ag aw (hQ.horizontal _ _ _ _) (hQ.reanchor i w), ?_, ?_⟩
  · change 0 + InputRect.sumLogs _ (fun _ => 0) = _
    rw [InputRect.sumLogs_zero, zero_add]
  · refine (congrArg (List.map InputRect.erase) (InputRect.arg_sub (0 : Fin 1)
      (fun _ => (term g).tiles))).trans ?_
    rfl

lemma endpoint_ext (a b : BoundaryPrism h (S i) P) (hs : a.src = b.src) (ht : a.tgt = b.tgt) :
    a = b :=
  BoundaryPrism.ext fun p => Cylinder.Boundary.ext (congrArg (fun x => x.get p) hs)
    (congrArg (fun x => x.get p) ht)

lemma routed (hQ : GenerationRules Q) (c : Fin n → Color h S P)
    (s : ∀ k, PlacementPrism P (S (c k).i) (S i))
    (d : Fin n → BoundaryPrism h (S i) P)
    (w : ∀ k, PhaseAdjustment ((s k).boundaryPrism (c k).x) (d k) 0)
    (hw : composableBoundaries d b.src (List.finRange n) b.tgt) :
    ∃ f : Generation.line c ⟶ unary S i b, Active f ∧ Q f ∧
      (term f).phaseLog = 0 ∧
      (term f).erase.tiles = (List.finRange n).map fun k => ⟨k, s k, 1⟩ := by
  induction n generalizing b with
  | zero =>
    obtain rfl : c = Fin.elim0 := funext (fun k => k.elim0)
    rw [endpoint_ext b (.unit b.tgt) hw rfl]
    exact ⟨through S i b.tgt, active_through _ _ _, hQ.through _ _, rfl, rfl⟩
  | succ n ih =>
    rw [List.finRange_succ] at hw
    obtain ⟨he, hw⟩ := hw
    let r := BoundaryPrism.band (d 0).tgt b.tgt (by rw [b.same, (d 0).same, he])
    have e : (d 0).tgt = r.src := rfl
    obtain ⟨f, af, hf, sf, tf⟩ := routed_one hQ (c 0) (s 0) (w 0)
    obtain ⟨g, ag, hg, sg, tg⟩ := ih (b := r) (c ∘ Fin.succ) (fun k => s k.succ)
      (d ∘ Fin.succ) (fun k => w k.succ) ((ComposableAlong.map_iff ..).mp hw)
    rw [endpoint_ext b ((d 0).seq r e) he rfl]
    refine ⟨headTail c f g af ag e, active_headTail c f g af ag e,
      good_headTail _ _ _ _ _ _ hQ hf hg, headTail_phaseLog _ _ _ _ _ _ sf sg, ?_⟩
    rw [headTail_tiles,first,cut,fixedEnds,erase_restrictInputs,erase_restrictInputs,tf,tg,List.finRange_succ]
    simp only [List.map_cons, List.map_map]
    rfl

lemma UsesAll.fullInputList {t : Composition .spaced (Generation.inputs x) b} (ht : UsesAll x i t) :
    ∃ r, t.InputList id r (List.finRange x.obj.len) := by
  refine ⟨fun k => t.box ⟨k, ht.used k⟩, ⟨List.mem_finRange, ?_⟩⟩
  rw [← ht, Composition.order, InputRect.order, List.map_map]
  refine (List.map_id _).symm.trans (List.map_congr_left fun w hw => ?_)
  exact t.label_unique hw (t.box_mem ⟨w.i, ht.used _⟩) rfl

lemma of_zeroLog (hQ : GenerationRules Q) (f : x ⟶ unary S i b)
    (af : Active f) (sf : (term f).phaseLog = 0) : Q f := by
  obtain ⟨r, hs⟩ := (usesAll_term f af).fullInputList
  obtain ⟨d, c, w, es, et, hw, ep⟩ := hs.anchor
  have e : c = b := BoundaryPrism.anchor_ext es et (funext fun p => by
    rw [ep, sf, Pi.zero_apply, LogField.endPhase_zero, mul_one])
  subst c
  obtain ⟨g, ag, hg, sg, tg⟩ := routed hQ x.obj.color (fun k => (r k).placementPrism) d
    (fun k => PhaseAdjustment.reanchor (w k).1 (w k).2.1 (w k).2.2) hw
  refine hQ.erased g f ag af (Composition.ext ?_ ?_) hg
  · rw [tg]
    simp only [Composition.erase, hs.tiles, List.map_map]
    rfl
  · simp only [Composition.erase, sf, sg]

lemma GenerationRules.single (hQ : GenerationRules Q) (f : x ⟶ unary S i b) (af : Active f) :
    Q f :=
  hQ.of_blank (fun _ => of_zeroLog hQ) f af

/-- Planar generation, up to deformation with fixed source. -/
theorem GenerationRules.all (hQ : GenerationRules Q) {x y} (f : x ⟶ y) (af : Active f) : Q f := by
  refine hQ.split f af fun k => ?_
  obtain ⟨z, p, g, hp, ag, e⟩ := HasProjections.factor (f ≫ cut y k)
  exact ⟨z, p, g, hp, ag, e, hQ.single g ag⟩

end Generation

end

end OAI.Geometry.Skein.Cylinder
