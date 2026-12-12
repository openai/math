import OAI.Geometry.Skein.Collar.ExpressionFamilies
import OAI.Geometry.Skein.Cylinder.Gluing
import OAI.Geometry.Skein.Cylinder.LabeledStacks
import OAI.Geometry.Skein.SeamAction.MarkingTransport

/-!
A labeled composition determines the rectangles and paths of a family of cylinder operations. The
realization preserves the used inputs and substitution.
-/

/-! `LabeledBoundary.InputRect` moves on bands, horizontal route then vertical positive affine
placement. -/

namespace OAI.Geometry.Skein

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open EnhancedSewing PhasedTangle FramedFamily Collar

namespace Collar.FiberLabels
open Cylinder

variable {L X : Type} (r : FiberLabels L X)

abbrev left (i : L) := r.inputLabel i false

abbrev right (i : L) := r.inputLabel i true

/-- A covering center-increasing list of lanes forming a walk suffices. -/
theorem consistent_of_binaryPath (l : List L) (all : ∀ i, i ∈ l)
    (inc : l.Pairwise (fun x y => r.height x < r.height y))
    (walk : ComposableAlong r.left r.right (r.outerLabel false) l (r.outerLabel true)) :
    r.Consistent := by
  classical
  have key (i) (s) :
      ComposableAlong r.left r.right (r.outerLabel false) (l.filter (· ∈ r.cut i s)) (r.labelAt i s) := by
    cases i with
    | none =>
      cases s
      · simp [cut, labelAt, ComposableAlong]
      · simpa [cut, labelAt] using walk
    | some i =>
      obtain ⟨a, b, rfl⟩ := List.append_of_mem (all i)
      rw [List.pairwise_append, List.pairwise_cons] at inc
      have left : ∀ x ∈ a, r.height x < r.height i :=
        fun _ hx => inc.2.2 _ hx _ List.mem_cons_self
      have right : ∀ x ∈ b, r.height i < r.height x := inc.2.1.1
      obtain ⟨v, wa, rfl, wb⟩ := ComposableAlong.append_iff.mp walk
      rw [List.filter_append, List.filter_cons]
      have A : a.filter (· ∈ r.cut (some i) s) = a := by
        apply List.filter_eq_self.mpr
        intro x hx
        cases s <;> rw [decide_eq_true_eq]
        · exact left x hx
        · exact (left x hx).le
      have B : b.filter (· ∈ r.cut (some i) s) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro x hx
        cases s <;> rw [decide_eq_true_eq]
        · exact not_lt_of_ge (right x hx).le
        · exact not_le_of_gt (right x hx)
      rw [A, B]
      cases s
      · rw [ite_eq_right (by simp [cut]), List.append_nil]
        exact wa
      · rw [ite_eq_left (by simp [cut])]
        exact wa.append (ComposableAlong.singleton _)
  intro i s j t e
  have a := key i s
  rw [e] at a
  exact a.right_unique (key j t)

end Collar.FiberLabels

section
namespace SeamAction
open Cylinder

variable {h : PhaseMode} {X Y : Manifold.Collars.OrientedManifold 2} {p : SurfacePoints h X}
  {p' q' : SurfacePoints h Y}
variable {f : Manifold.Collars.OrientedEmbedding X Y}

theorem PushesMarking.carryEye (f : Manifold.Collars.OrientedEmbedding X Y)
    (p : SurfacePoints h X) :
    PushesMarking f p (pushLabel f p) where
  enter x := by
    symm
    apply (send_eq ..).mpr
    apply Fiber.ext
    · exact congrFun (pushConfig_read f p.points) x
    · change (pushEndpoint f (boundaryOfBeads p)).phase (f.f x) / 1 = p.phase x
      rw [div_one, pushEndpoint_u, extendAlong_on]
      rfl
  outside x hx := by
    apply Fiber.ext
    · exact pushConfig_off hx p.points
    · change (pushEndpoint f (boundaryOfBeads p)).phase x = 1
      rw [pushEndpoint_u, extendAlong_off hx]

theorem PushesMarking.unique (r : PushesMarking f p p') (s : PushesMarking f p q') : p' = q' := by
  apply color_inj
  refine PhasedTangle.Boundary.ext ?_ rfl
  funext y
  by_cases h : y ∈ range f.f
  · obtain ⟨x, rfl⟩ := h
    exact (r.enter x).trans (s.enter x).symm
  · exact (r.outside y h).trans (s.outside y h).symm

theorem pushesMarking_iff : PushesMarking f p p' ↔ p' = pushLabel f p :=
  ⟨fun h => h.unique (.carryEye ..), fun e => e.symm ▸ PushesMarking.carryEye ..⟩

end SeamAction
end

namespace Cylinder
open SeamAction
open CylinderReparam (Interval)
open CouponArray (away)

namespace Rect
variable {X Y Z : Manifold.Collars.OrientedManifold 2}

def stroke (r : Rect X Y) : Embedding (bandRegion X) (bandRegion Y) where
  ambient := r.placement
  core := fun _ h => (h ⟨_, rfl⟩).elim
  base := r.map.f
  localDiffeo := r.map.preservesOrientation.regular
  profile _ :=
    { mapBand := r.interval.bandMap
      localDiffeo := (positive_endpoint _).regular
      rev := false
      strict := fun _ _ h => r.interval.mono h }
  fin := finite_range_const
  slot _ _ := rfl
  anchor _ _ h := h.elim

theorem stroke_refl : (refl X).stroke = Collar.Embedding.refl _ :=
  Collar.Embedding.ext (congrArg Manifold.Collars.OrientedEmbedding.f placement_refl)

theorem stroke_seq (r : Rect X Y) (t : Rect Y Z) :
    (r.seq t).stroke = r.stroke.seq t.stroke :=
  Embedding.ext (congrArg Manifold.Collars.OrientedEmbedding.f (placement_seq ..))

theorem stroke_same {r t : Rect X Y} (e : r.map = t.map) :
    r.stroke.Equivalent t.stroke :=
  ⟨congrArg Manifold.Collars.OrientedEmbedding.f e, fun _ h => (h ⟨_, rfl⟩).elim, fun _ => rfl,
      fun _ _ h => h.elim⟩

theorem endpoint_lt {r t : Interval} (h : away r t) (s u : Band) :
    r.bandMap s < t.bandMap u :=
  (r.mono s.property.2).trans ((show r.hi ≤ t.lo from h).trans_lt (t.mono u.property.1))

end Rect

namespace LabeledBoundary

variable {h : PhaseMode} {ι : Type} {X : ι → Manifold.Collars.OrientedManifold 2}
  {Y : Manifold.Collars.OrientedManifold 2}
variable {p q : ∀ i, SurfacePoints h (X i)} {s t : SurfacePoints h Y}

private theorem fromPair {L : List ι} {r : ι → ι → Prop} {i j}
    (h : L.Pairwise r) (hi : i ∈ L) (hj : j ∈ L) (ne : i ≠ j) :
    r i j ∨ r j i := by
  induction L with
  | nil => cases hi
  | cons x L ih =>
    rcases List.pairwise_cons.mp h with ⟨hx, h⟩
    rcases List.mem_cons.mp hi with e|hi'
    · subst i
      exact .inl (hx j ((List.mem_cons.mp hj).resolve_left (Ne.symm ne)))
    rcases List.mem_cons.mp hj with e|hj'
    · subst j; exact .inr (hx i hi')
    · exact ih h hi' hj'

def InputRect.rect (v : LabeledBoundary.InputRect Interval X Y) : Rect (X v.i) Y := ⟨v.f, v.height⟩

namespace Composition
variable (a : LabeledBoundary.Composition Interval p q s t)

private theorem exists_part (i) (hi : i ∈ a.used) :
    ∃ r : Rect (X i) Y, (⟨i, r.map, r.interval⟩ : LabeledBoundary.InputRect Interval X Y) ∈
      a.tiles := by
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hi
  exact ⟨v.rect, hv⟩

def part (i) (hi : i ∈ a.used) : Rect (X i) Y := (a.exists_part i hi).choose

def inputRect (i) (hi : i ∈ a.used) : LabeledBoundary.InputRect Interval X Y :=
  ⟨i, (a.part i hi).map, (a.part i hi).interval⟩

theorem inputRect_mem (i) (hi) : a.inputRect i hi ∈ a.tiles := (a.exists_part i hi).choose_spec

theorem in_used {v} (hv : v ∈ a.tiles) : v.i ∈ a.used := List.mem_map_of_mem hv

theorem part_eq {v} (hv : v ∈ a.tiles) : a.part v.i (a.in_used hv) = v.rect := by
  have e : a.inputRect v.i (a.in_used hv) = v :=
    List.inj_on_of_nodup_map a.distinct (a.inputRect_mem ..) hv rfl
  obtain ⟨i, f, d⟩ := v
  change a.part i _ = ⟨f, d⟩
  change InputRect.mk i (a.part i _).map (a.part i _).interval = InputRect.mk i f d at e
  generalize a.part i _ = r at *
  cases r; cases e; rfl

theorem part_order :
    a.order.Pairwise fun i j => ∀ hi hj, away (a.part i hi).interval (a.part j hj).interval := by
  refine List.pairwise_map.mpr ?_
  have h := List.Pairwise.and_mem.mp a.pairwiseSeparated
  refine h.imp ?_
  rintro v w ⟨hv, hw, e⟩ _ _
  rw [a.part_eq hv, a.part_eq hw]
  exact e

abbrev rectPlacement (i : a.used) := (a.part i i.prop).stroke

theorem rectPlacement_apart :
    Pairwise fun i j => Disjoint (range (a.rectPlacement i).ambient.f)
      (range (a.rectPlacement j).ambient.f) := by
  intro i j hij
  have h := fromPair a.part_order i.prop j.prop (Subtype.coe_injective.ne hij)
  apply disjoint_left.mpr
  rintro y ⟨x, rfl⟩ ⟨x', e⟩
  have E : (a.part i i.prop).interval.bandMap x.2 = (a.part j j.prop).interval.bandMap x'.2 :=
    congrArg Prod.snd e.symm
  rcases h with h|h
  · exact (Rect.endpoint_lt (h _ _) _ _).ne E
  · exact (Rect.endpoint_lt (h _ _) _ _).ne E.symm

abbrev cylinderOperations (y : Y.X) := Preimage a.rectPlacement y

abbrev inducedPath (y : Y.X) :=
  fiberLabels (fun i : a.used => intervalLabels (p i) (q i)) (intervalLabels s t) a.rectPlacement y

private theorem segment (y : Y.X) (v) (hv : v ∈ a.tiles) :
    ∃ w : List (a.cylinderOperations y),
      ComposableAlong (a.inducedPath y).left (a.inducedPath y).right
        (labelField (v.endpointFamily p) y) w (labelField (v.endpointFamily q) y) ∧
      w.Pairwise (fun x y' => (a.inducedPath y).height x < (a.inducedPath y).height y') ∧
      (∀ l, l ∈ w ↔ l.i.val = v.i) := by
  have hi := a.in_used hv
  suffices aux : ∃ w : List (a.cylinderOperations y),
      ComposableAlong (a.inducedPath y).left (a.inducedPath y).right
        (labelField (pushLabel (a.part v.i hi).map (p v.i)) y) w
        (labelField (pushLabel (a.part v.i hi).map (q v.i)) y) ∧
      w.Pairwise (fun x y' => (a.inducedPath y).height x < (a.inducedPath y).height y') ∧
      (∀ l, l ∈ w ↔ l.i.val = v.i) by
    rw [a.part_eq hv] at aux
    exact aux
  let f := (a.part v.i hi).map
  have hp := PushesMarking.carryEye f (p v.i)
  have hq := PushesMarking.carryEye f (q v.i)
  by_cases h : y ∈ range f.f
  · obtain ⟨x, rfl⟩ := h
    refine ⟨[⟨⟨v.i, hi⟩, x, rfl⟩], ⟨hp.enter x, (hq.enter x).symm⟩, by simp, ?_⟩
    intro l
    rw [List.mem_singleton]
    constructor
    · rintro rfl; rfl
    rcases l with ⟨⟨i, hi'⟩, x', e⟩
    intro e'
    change i = v.i at e'
    subst i
    obtain rfl := f.inj e
    rfl
  · refine ⟨[], (hp.outside _ h).trans (hq.outside _ h).symm, .nil, ?_⟩
    rintro ⟨⟨i, hi'⟩, x, e⟩
    simp only [List.not_mem_nil, false_iff]
    change i ≠ v.i
    intro he
    subst i
    exact h ⟨x, e⟩

theorem flows (y : Y.X) : (a.inducedPath y).Consistent := by
  choose! w walk inc lanes using a.segment y
  refine (a.inducedPath y).consistent_of_binaryPath (a.tiles.flatMap w) ?_ ?_ ?_
  · intro l
    apply List.mem_flatMap.mpr
    exact ⟨_, a.inputRect_mem l.i l.i.prop, (lanes _ (a.inputRect_mem l.i l.i.prop) l).mpr rfl⟩
  · apply List.pairwise_flatMap.mpr
    refine ⟨inc, ?_⟩
    refine (List.Pairwise.and_mem.mp a.pairwiseSeparated).imp ?_
    rintro v t ⟨hv, ht, e⟩ l hl m hm
    obtain ⟨⟨i, hi⟩, _⟩ := l
    obtain ⟨⟨j, hj⟩, _⟩ := m
    obtain rfl : i = v.i := (lanes v hv _).mp hl
    obtain rfl : j = t.i := (lanes t ht _).mp hm
    apply Rect.endpoint_lt (r := (a.part v.i hi).interval) (t := (a.part t.i hj).interval)
    rw [a.part_eq hv, a.part_eq ht]
    exact e
  · exact a.composableAlong.extendedDecorationMap (fun x => labelField x y) w walk

def operationAt : Placement (fun i => intervalColor (p i) (q i)) (intervalColor s t) where
  used := a.used
  active := ⟨a.rectPlacement, a.rectPlacement_apart, a.flows⟩

theorem operationAt_used : a.operationAt.used = a.used := rfl

theorem operationAt_band {v} (hv : v ∈ a.tiles) :
    a.operationAt.leg (a.in_used hv) = v.rect.stroke :=
  congrArg Rect.stroke (a.part_eq hv)

theorem operationAt_var (p q : ∀ i, SurfacePoints h (X i)) (i : ι) :
    (var p q i).operationAt = Placement.var (fun j => intervalColor (p j) (q j)) i := by
  apply Placement.ext (used_var ..)
  intro j hj hj'
  obtain rfl : j = i := hj'
  exact (operationAt_band _ (v := LabeledBoundary.InputRect.arg X j) List.mem_cons_self).trans
    Rect.stroke_refl

variable {κ : Type} {Z : κ → Manifold.Collars.OrientedManifold 2} {r u : ∀ i, SurfacePoints h (Z i)}

theorem operationAt_sub [Finite ι] (b : ∀ i, LabeledBoundary.Composition Interval r u (p i) (q i))
    (hb) :
    (a.sub b hb).operationAt = a.operationAt.sub (fun i => (b i).operationAt) hb := by
  apply Placement.ext
  · rw [operationAt_used, used_sub, Placement.used_sub]
    rfl
  intro j hj hj'
  obtain ⟨⟨i, hi⟩, hij⟩ := hj'
  let v := a.inputRect i hi
  let z := (b i).inputRect j hij
  have h : z.post v.f v.height ∈ (a.sub b hb).tiles :=
    List.mem_flatMap.mpr ⟨v, a.inputRect_mem i hi, List.mem_map_of_mem ((b i).inputRect_mem ..)⟩
  refine (operationAt_band _ h).trans ?_
  symm
  refine (Placement.leg_sub _ _ _ hi hij).trans ?_
  exact (Rect.stroke_seq ((b i).part j hij) (a.part i hi)).symm

theorem part_map_erase {a b : LabeledBoundary.Composition Interval p q s t} (e : a.erase = b.erase)
    (i : ι) (hi hi') :
    (a.part i hi).map = (b.part i hi').map := by
  let v := (a.inputRect i hi).map (down _).act
  let w := (b.inputRect i hi').map (down _).act
  have hv : v ∈ a.erase.tiles := List.mem_map_of_mem (a.inputRect_mem ..)
  have hw : w ∈ b.erase.tiles := List.mem_map_of_mem (b.inputRect_mem ..)
  rw [e] at hv
  have eq : v = w := List.inj_on_of_nodup_map b.erase.distinct hv hw rfl
  injection eq

private theorem pair {l : List ι} {r s : ι → ι → Prop} (a : l.Pairwise r) (b : l.Pairwise s) :
    l.Pairwise fun i j => r i j ∧ s i j := by
  induction l with
  | nil => exact .nil
  | cons _ _ ih =>
    rw [List.pairwise_cons] at a b ⊢
    exact ⟨fun _ h => ⟨a.1 _ h, b.1 _ h⟩, ih a.2 b.2⟩

theorem operationAt_same {a b : LabeledBoundary.Composition Interval p q s t}
    (e : a.erase = b.erase) :
    a.operationAt.Equivalent b.operationAt := by
  have eo : b.order = a.order := by
    rw [← order_map (down _) b, ← order_map (down _) a]
    exact congrArg order e.symm
  constructor
  · exact congrArg (fun l => {i | i ∈ l}) eo.symm
  · intro i hi hi'
    exact Rect.stroke_same (part_map_erase e i hi hi')
  · intro i hi hi' j hj hj' x y _
    by_cases ne : i = j
    · subst j
      exact iff_of_false (lt_irrefl _) (lt_irrefl _)
    have bp := b.part_order

    have bp' := Eq.mp (congrArg (fun l => l.Pairwise fun i j =>
      ∀ hi hj, away (b.part i hi).interval (b.part j hj).interval) eo) bp
    rcases fromPair (Composition.pair a.part_order bp') hi hj ne with ⟨lt,lt'⟩|⟨lt,lt'⟩
    · exact iff_of_true (Rect.endpoint_lt (lt hi hj) _ _) (Rect.endpoint_lt (lt' hi' hj') _ _)
    · exact iff_of_false (not_lt_of_gt (Rect.endpoint_lt (lt hj hi) _ _))
        (not_lt_of_gt (Rect.endpoint_lt (lt' hj' hi') _ _))

end Composition
end LabeledBoundary
end Cylinder

end

end OAI.Geometry.Skein

namespace OAI.Geometry.Skein.Cylinder

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open EnhancedSewing PhasedTangle FramedFamily Collar
open CylinderReparam (Interval)
open CouponArray (Height away)
open OAI.CategoryTheory.DG _root_.CategoryTheory

namespace Rect
variable {X Y : Manifold.Collars.OrientedManifold 2}

private theorem family_stroke (f : Manifold.Collars.OrientedEmbedding X Y)
    {k : ℕ} {P : OpenManifold k} {s : Set P.X} {b : P.X → Interval}
    (hb : HeightFamily P s b) :
    SmoothEmbedding P s (fun p => (mk f (b p)).stroke) where
  equivalent _ _ _ _ := stroke_same rfl
  fin := by simp only [stroke]; exact finite_range_const
  germ _ _ h := h.elim
  smooth x z hz := by
    have h : RectFamily P s (fun p => mk f (b p)) := ⟨.const _, hb⟩
    have hm : z ∈ Prod.fst ⁻¹' s := hz
    exact (SmoothGermWithin.comp (A := P.prod openBand) (B :=
          P.prod (X.cylinder.inside.toOpenManifold)) (C := Y.cylinder.inside.toOpenManifold)
      (x := z) (f := fun p => (p.1, (x, p.2)))
      (g := fun w => (mk f (b w.1)).placement.f w.2) (t := Prod.fst ⁻¹' s)
      (h.placement (z.1, (x, z.2)) hz)
      ((smoothAt_fst.pair ((smoothAt_const x).pair smoothAt_snd)).smoothGermWithin) hm self_mem_nhdsWithin).snd

theorem piecewiseSmooth_stroke (f : Manifold.Collars.OrientedEmbedding X Y) {P : Topology.Prism}
    (b : Height P) :
    PiecewiseEmbedding fun p => (mk f (b.get p)).stroke := by
  unfold PiecewiseEmbedding
  filter_upwards [b.pp.cover] with a ha
  intro ρ hρ
  have hb : HeightFamily (vec _) a.v (b.get ∘ a.i ∘ ρ) :=
    ha.admissible fun x => by simp only [Function.comp_apply,hρ x]
  exact family_stroke f hb

end Rect

namespace LabeledBoundary

variable {h : PhaseMode} {ι κ : Type} {X : ι → Manifold.Collars.OrientedManifold 2}
  {Z : κ → Manifold.Collars.OrientedManifold 2} {Y : Manifold.Collars.OrientedManifold 2}
variable {p q : ∀ i, SurfacePoints h (X i)} {s t : SurfacePoints h Y}
  {r u : ∀ i, SurfacePoints h (Z i)}

namespace Composition

private theorem fit (l : List (LabeledBoundary.InputRect TrivialHeight X Y)) :
    ∃ z : List (LabeledBoundary.InputRect Interval X Y),
      z.map (InputRect.map (down Interval).act) = l ∧
      z.Pairwise (fun v w => away v.height w.height) := by
  let d := CylinderReparam.OrderedPair.half
  induction l with
  | nil => exact ⟨[],rfl,.nil⟩
  | cons x l ih =>
    obtain ⟨z, rfl, hz⟩ := ih
    refine ⟨⟨x.i, x.f, d.l⟩ :: z.map (InputRect.map (d.r * ·)), ?_, List.pairwise_cons.mpr ⟨?_, ?_⟩⟩
    · cases x with
      | mk _ _ h =>
        cases h
        rw [List.map_cons, List.map_map]; rfl
    · intro _ hv
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hv
      change away d.l (d.r * v.height)
      simpa using CouponArray.Separation.away_before (1 : Interval) v.height (show away d.l d.r from d.le)
    · exact List.pairwise_map.mpr (hz.imp (CouponArray.Separation.away_after _))

theorem exists_interval_lift (a : LabeledBoundary.Composition TrivialHeight p q s t) :
    ∃ z : LabeledBoundary.Composition Interval p q s t, z.erase = a := by
  obtain ⟨z, e, hz⟩ := fit a.tiles
  refine ⟨⟨z, ?_, hz, ?_⟩, ext e⟩
  · have := a.distinct; rw [← e, List.map_map] at this
    exact this
  · have := a.composableAlong; rw [← e, ComposableAlong.map_iff] at this
    exact this

theorem used_erase {H : Type} [Monoid H] [CouponArray.Separation H]
    (a : LabeledBoundary.Composition H p q s t) :
    a.erase.used = a.used := used_map _ _

variable [Finite ι] [Finite κ]

def raise (a : LabeledBoundary.Composition TrivialHeight p q s t) :
    PlacementClass (fun i => intervalColor (p i) (q i)) (intervalColor s t) :=
  a.exists_interval_lift.choose.operationAt.erase

theorem raise_erase (z : LabeledBoundary.Composition Interval p q s t) :
    z.erase.raise = z.operationAt.erase :=
  (operationAt_same z.erase.exists_interval_lift.choose_spec).erase_eq

theorem used_raise (a : LabeledBoundary.Composition TrivialHeight p q s t) :
    a.raise.used = a.used := by
  obtain ⟨z, rfl⟩ := a.exists_interval_lift
  rw [raise_erase, Placement.used_erase, operationAt_used, used_erase]

theorem raise_var (p q : ∀ i, SurfacePoints h (X i)) (i) :
    (var p q i).raise = PlacementClass.var (fun j => intervalColor (p j) (q j)) i := by
  rw [← map_var (down Interval)]
  rw [show (var p q i).map (down Interval) = (var p q i).erase from rfl,
      raise_erase, operationAt_var, Placement.erase_var]

theorem raise_sub (a : LabeledBoundary.Composition TrivialHeight p q s t)
    (b : ∀ i, LabeledBoundary.Composition TrivialHeight r u (p i) (q i))
    (hb hb') :
    (a.sub b hb).raise = a.raise.sub (fun i => (b i).raise) hb' := by
  obtain ⟨z, rfl⟩ := a.exists_interval_lift
  obtain ⟨w, rfl⟩ : ∃ w : ∀ i, LabeledBoundary.Composition Interval r u (p i) (q i),
      (fun i => (w i).erase) = b := by
    choose w e using fun i => (b i).exists_interval_lift
    exact ⟨w, funext e⟩
  have hw : DisjointSupports fun i => (w i).used := by simpa only [used_erase] using hb
  rw [show z.erase.sub (fun i => (w i).erase) hb =
    (z.sub w hw).erase from (map_sub _ _ _ hw _).symm, raise_erase, raise_erase, operationAt_sub]
  have he : (fun i => (w i).erase.raise) = (fun i => (w i).operationAt.erase) :=
    funext fun i => raise_erase _
  simp only [he]
  exact Placement.erase_sub ..

end Composition

universe u
variable {I : Type u} {S : I → Manifold.Collars.OrientedManifold 2}

def operationMap {H : Type} (a : LabeledBoundary h S H) : BoundaryColor h :=
  intervalColor a.s a.t

variable (h S) in
def raiseTrivialHeight : SubstitutionMap (fun a : UnspacedBoundary h S => a.operationMap) where
  term t := (read t).raise
  support t := (read t).used_raise
  variable_eq _ _ := Composition.raise_var ..
  substitution t v := (read t).raise_sub (fun i => read (v i))

variable {P Q : Topology.Prism}

namespace Composition

abbrev sample (a : LabeledBoundary.Composition (Height P) p q s t) (x : P) :
    LabeledBoundary.Composition Interval p q s t :=
  a.map (CouponArray.PlacementFamily.eval x)

theorem sample_pull (a : LabeledBoundary.Composition (Height P) p q s t) (f : Q ⟶ P) (x : Q) :
    (a.pull f).sample x = a.sample (f x) :=
  ext List.map_map

theorem erase_sample (a : LabeledBoundary.Composition (Height P) p q s t) (x : P) :
    (a.sample x).erase = a.erase :=
  ext List.map_map

theorem used_sample (a : LabeledBoundary.Composition (Height P) p q s t) (x : P) :
    (a.sample x).used = a.used := used_map _ _

variable [Finite ι] [Finite κ]

def operationFamily (a : LabeledBoundary.Composition (Height P) p q s t) :
    ExpressionFamily P (fun i => intervalColor (p i) (q i)) (intervalColor s t) where
  erase := a.erase.raise
  expressionAt x := (a.sample x).operationAt.expression
  erase_at x := by rw [← erase_sample a x, raise_erase]; rfl
  smoothlyRealizable := by
    apply Expression.SmoothlyRealizable.placement
    · intro x y
      apply operationAt_same
      rw [erase_sample, erase_sample]
    intro i hi
    have hi' := hi P.point
    rw [operationAt_used, used_sample] at hi'
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hi'
    have e (x : P) : (a.sample x).operationAt.leg (hi x) = (Rect.mk v.f (v.height.get x)).stroke :=
      operationAt_band (a.sample x) (v := v.map (CouponArray.PlacementFamily.eval x).act) (List.mem_map_of_mem hv)
    simpa only [e] using Rect.piecewiseSmooth_stroke v.f v.height

theorem used_operationFamily (a : LabeledBoundary.Composition (Height P) p q s t) :
    a.operationFamily.used = a.used :=
  (used_raise a.erase).trans (used_erase _)

theorem operationFamily_pull (a : LabeledBoundary.Composition (Height P) p q s t) (f : Q ⟶ P) :
    (a.pull f).operationFamily = a.operationFamily.pull f := by
  apply ExpressionFamily.ext
  intro x
  change ((a.pull f).sample x).operationAt.expression = _
  rw [sample_pull]; rfl

theorem operationFamily_var (p q : ∀ i, SurfacePoints h (X i)) (i) :
    (var p q i).operationFamily = ExpressionFamily.var P (fun j => intervalColor (p j) (q j))
      i := by
  apply ExpressionFamily.ext
  intro x
  change ((var p q i).map (CouponArray.PlacementFamily.eval x)).operationAt.expression = _
  rw [map_var, operationAt_var, Placement.expression_var]; rfl

theorem operationFamily_sub (a : LabeledBoundary.Composition (Height P) p q s t)
    (b : ∀ i, LabeledBoundary.Composition (Height P) r u (p i) (q i))
    (hb hb') :
    (a.sub b hb).operationFamily = a.operationFamily.sub (fun i => (b i).operationFamily) hb' := by
  apply ExpressionFamily.ext
  intro x
  change ((a.sub b hb).map (CouponArray.PlacementFamily.eval x)).operationAt.expression = _
  have hw : DisjointSupports fun i => ((b i).sample x).used := by simpa only [used_sample]
  rw [map_sub _ _ _ _ hw, operationAt_sub]
  exact Placement.expression_sub _ _ hw (ExpressionFamily.disjointUses_at hb' x)

end Composition

variable (h S) in
def raiseParameterHeight : IndexedSubstitution.Map (SpacedBoundary h S) (FamilyColor h) (𝟭 _) where
  send _ a := ⟨a.operationMap⟩
  map _ := {
    term t := (read t).operationFamily
    support t := (read t).used_operationFamily
    variable_eq _ _ := Composition.operationFamily_var ..
    substitution t v := (read t).operationFamily_sub (fun i => read (v i))
  }
  nat m := by
    refine CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f => ?_
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact TermContext.hom_ext fun i => ((read (f.term i)).operationFamily_pull m.unop).symm

end LabeledBoundary

end

end OAI.Geometry.Skein.Cylinder
