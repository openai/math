import OAI.Geometry.Skein.Cylinder.BoundaryLabels
import OAI.Geometry.Skein.CylinderSubstitution

/-!
Cylinder composition acts on labeled boundaries. Parameter-dependent and constant choices of heights
realize the same underlying unspaced composition.
-/

open OAI.Geometry.Skein.CouponArray (Height)

namespace OAI.Geometry.Skein.Cylinder

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open TangleCategory EnhancedSewing FramedFamily PhasedTangle

section
variable {h : PhaseMode} {X Y Z : Manifold.Collars.OrientedManifold 2}

/-- A foot with trivial background gives an `SurfacePoints` back. -/
def labelOf (d : Endpoint h X) (e : d.phases = 1) : SurfacePoints h X where
  points := d.points
  phase := d.phase
  compatiblePhase := (compatibleField_one_iff (regularFrameAt_spot d.points)).mp (e ▸ d.compatible)
  compactSupport := by
    obtain ⟨_, hk, hi⟩ := mem_cocompact.mp d.trivialAtInfinity
    exact hk.of_isClosed_subset isClosed_closure (closure_minimal
      (fun _ hx => by_contradiction fun ho => hx (congrArg Fiber.phase (hi ho).2)) hk.isClosed)
  emptyDecidable := Classical.propDecidable _

theorem color_labelOf (d : Endpoint h X) (e : d.phases = 1) :
    boundaryOfBeads (labelOf d e) = d := PhasedTangle.Boundary.ext rfl e.symm

theorem color_inj {p q : SurfacePoints h X} (e : boundaryOfBeads p = boundaryOfBeads q) : p = q :=
  PhasedPoints.ext (congrArg Boundary.points e) (congrArg PhasedTangle.Boundary.phase e)

def pushLabel (f : Manifold.Collars.OrientedEmbedding X Y) (p : SurfacePoints h X) :
    SurfacePoints h Y :=
  labelOf (pushEndpoint f (boundaryOfBeads p))
    ((pushEndpoint_L _ _).trans (extendAlong_const _ _))

theorem color_pushLabel (f : Manifold.Collars.OrientedEmbedding X Y) (p : SurfacePoints h X) :
    boundaryOfBeads (pushLabel f p) = pushEndpoint f (boundaryOfBeads p) :=
  color_labelOf ..

theorem pushLabel_refl (p : SurfacePoints h X) : pushLabel (.refl X) p = p :=
  color_inj ((color_pushLabel ..).trans (pushEndpoint_refl _))

theorem pushLabel_seq (f : Manifold.Collars.OrientedEmbedding X Y)
    (g : Manifold.Collars.OrientedEmbedding Y Z) (p : SurfacePoints h X) :
    pushLabel (f.comp g) p = pushLabel g (pushLabel f p) := by
  apply color_inj
  rw [color_pushLabel, color_pushLabel, color_pushLabel, pushEndpoint_seq]

def Boundary.labels (p q : SurfacePoints h Y) : Cylinder.Boundary h Y :=
  ⟨boundaryOfBeads p, boundaryOfBeads q, rfl⟩

theorem Boundary.labels_signature (p q : SurfacePoints h Y) :
    (labels p q).signature = site (ends.atQ p q) :=
  haveI : T1Space (Y.toOpenManifold.sum Y.toOpenManifold).X :=
    inferInstanceAs (T1Space (Y.X ⊕ Y.X))
  Background.ext (ends_disjointUnion p q).symm rfl

end

open OAI.CategoryTheory.DG _root_.CategoryTheory
open CouponArray (Separation away)

universe u

structure LabeledBoundary (h : PhaseMode) {I : Type u} (S : I → Manifold.Collars.OrientedManifold 2)
    (H : Type) where
  i : I
  s : SurfacePoints h (S i)
  t : SurfacePoints h (S i)

section
variable {m : Mode} {P : Topology.Prism} {ι : Type} {X : ι → Manifold.Collars.OrientedManifold 2}
  {Y : Manifold.Collars.OrientedManifold 2} {h : PhaseMode}
variable {a : ∀ i, BoundaryPrism h (X i) P} {b : BoundaryPrism h Y P}

def BoundaryPrism.labels (P : Topology.Prism) (p q : SurfacePoints h Y) :=
  BoundaryPrism.stationary P (.labels p q)

abbrev InputRect.Tight (a : ∀ i, BoundaryPrism h (X i) P)
    (s : EndpointFamily h Y P) (l : List (InputRect P X Y)) (t : EndpointFamily h Y P) :=
  ComposableAlong (InputRect.endpointFamily (fun i => (a i).src)) (InputRect.endpointFamily
      (fun i => (a i).tgt)) s l t

theorem InputRect.tight_phases {s t : EndpointFamily h Y P} {l : List (InputRect P X Y)}
    (hw : InputRect.Tight a s l t) (p : P) (y : Y.X) :
    InputRect.phases a l p y = (t.get p).phase y / (s.get p).phase y := by
  induction l generalizing s with
  | nil =>
    obtain rfl : s = t := hw
    exact (div_self' _).symm
  | cons x l ih =>
    obtain ⟨rfl, h⟩ := hw
    rw [InputRect.phases_cons, ih h, mul_comm]
    exact div_mul_div_cancel ..

def Composition.tight (l : List (InputRect P X Y)) (hf : InputRect.Fit m l)
    (hw : InputRect.Tight a b.src l b.tgt) : Composition m a b where
  tiles := l
  phaseLog := 0
  fit := hf
  composableAlong := by
    rw [← List.map_id l]
    exact hw.map EndpointFamily.forget id (fun _ _ => rfl) (fun _ _ => rfl)
  valid := .zero
  phase_eq p y := by
    rw [InputRect.tight_phases hw]
    simp
    rfl

end

namespace LabeledBoundary
variable {H K : Type} {h : PhaseMode} {I : Type u} {S : I → Manifold.Collars.OrientedManifold 2}
variable {ι κ η : Type} {X : ι → Manifold.Collars.OrientedManifold 2}
  {Z : κ → Manifold.Collars.OrientedManifold 2} {U V Y : Manifold.Collars.OrientedManifold 2}

structure InputRect (H : Type) {ι : Type} (X : ι → Manifold.Collars.OrientedManifold 2)
    (Y : Manifold.Collars.OrientedManifold 2) where
  i : ι
  f : Manifold.Collars.OrientedEmbedding (X i) Y
  height : H

namespace InputRect

def endpointFamily (p : ∀ i, SurfacePoints h (X i)) (t : LabeledBoundary.InputRect H X Y) :
    SurfacePoints h Y :=
  pushLabel t.f (p t.i)

def pre (X : ι → Manifold.Collars.OrientedManifold 2) (r : κ → ι)
    (t : LabeledBoundary.InputRect H (X ∘ r) Y) :
    LabeledBoundary.InputRect H X Y :=
  ⟨r t.i, t.f, t.height⟩

theorem pre_injective (r : κ → ι) (hr : Injective r) :
    Injective (pre (H := H) (Y := Y) X r) := by
  rintro ⟨j, _⟩ ⟨j', _⟩ e
  obtain rfl : j = j' := hr (congrArg i e)
  cases e
  rfl

def map (φ : H → K) (t : LabeledBoundary.InputRect H X Y) : LabeledBoundary.InputRect K X Y :=
  ⟨t.i, t.f, φ t.height⟩

variable [Monoid H]

def arg (X : ι → Manifold.Collars.OrientedManifold 2) (i : ι) :
    LabeledBoundary.InputRect H X (X i) :=
  ⟨i, .refl _, 1⟩

def post (g : Manifold.Collars.OrientedEmbedding U Y) (b : H)
    (t : LabeledBoundary.InputRect H X U) :
    LabeledBoundary.InputRect H X Y :=
  ⟨t.i, t.f.comp g, b * t.height⟩

theorem post_refl (t : LabeledBoundary.InputRect H X Y) : post (.refl _) 1 t = t :=
  congrArg (mk _ _) (one_mul _)

theorem post_arg (i : ι) (g : Manifold.Collars.OrientedEmbedding (X i) Y) (b : H) :
    post g b (arg X i) = ⟨i, g, b⟩ :=
  congrArg (mk _ _) (mul_one _)

theorem post_post (g : Manifold.Collars.OrientedEmbedding V Y) (c : H)
    (f : Manifold.Collars.OrientedEmbedding U V) (b : H) (t : LabeledBoundary.InputRect H X U) :
    post g c (post f b t) = post (f.comp g) (c * b) t :=
  congrArg (mk _ _) (mul_assoc ..).symm

theorem map_post [Monoid K] (φ : H → K) (hm : ∀ x y, φ (x*y) = φ x * φ y)
    (g : Manifold.Collars.OrientedEmbedding U Y) (b : H) (t : LabeledBoundary.InputRect H X U) :
    map φ (post g b t) = post g (φ b) (map φ t) :=
  congrArg (mk _ _) (hm _ _)

end InputRect

structure Composition (H : Type) [Monoid H] [Separation H]
    (p q : ∀ i, SurfacePoints h (X i)) (s t : SurfacePoints h Y) where
  tiles : List (LabeledBoundary.InputRect H X Y)
  distinct : (tiles.map InputRect.i).Nodup
  pairwiseSeparated : tiles.Pairwise (fun a b => away a.height b.height)
  composableAlong : ComposableAlong (LabeledBoundary.InputRect.endpointFamily p) (LabeledBoundary.InputRect.endpointFamily q) s tiles t

variable [Monoid H] [Separation H] [Monoid K] [Separation K]
variable {p q : ∀ i, SurfacePoints h (X i)} {r u : ∀ j, SurfacePoints h (Z j)}
  {s t : SurfacePoints h Y}

namespace Composition

def order (a : LabeledBoundary.Composition H p q s t) : List ι := a.tiles.map InputRect.i

def used (a : LabeledBoundary.Composition H p q s t) : Set ι := {i | i ∈ a.order}

theorem ext {a b : LabeledBoundary.Composition H p q s t} (e : a.tiles = b.tiles) : a = b := by
  cases a; cases b; cases e; rfl

def horizontal (H : Type) [Monoid H] [Separation H] (p q : ∀ i, SurfacePoints h (X i))
    (i : ι) (f : Manifold.Collars.OrientedEmbedding (X i) Y) :
    LabeledBoundary.Composition H p q (pushLabel f (p i)) (pushLabel f (q i)) where
  tiles := [⟨i, f, 1⟩]
  distinct := by simp
  pairwiseSeparated := by simp
  composableAlong := ⟨rfl, rfl⟩

def var (p q : ∀ i, SurfacePoints h (X i)) (i : ι) :
    LabeledBoundary.Composition H p q (p i) (q i) where
  tiles := [LabeledBoundary.InputRect.arg X i]
  distinct := by simp
  pairwiseSeparated := by simp
  composableAlong := ⟨(pushLabel_refl _).symm, pushLabel_refl _⟩

theorem used_var (p q : ∀ i, SurfacePoints h (X i)) (i : ι) :
    (var (H := H) p q i).used = {i} := by
  ext; simp [used, order, var, LabeledBoundary.InputRect.arg]

def blocks (b : ∀ i, LabeledBoundary.Composition H r u (p i) (q i))
    (v : LabeledBoundary.InputRect H X Y) :
    List (LabeledBoundary.InputRect H Z Y) :=
  (b v.i).tiles.map (LabeledBoundary.InputRect.post v.f v.height)

theorem order_blocks (a : LabeledBoundary.Composition H p q s t)
    (b : ∀ i, LabeledBoundary.Composition H r u (p i) (q i)) :
    ((a.tiles.flatMap (blocks b)).map InputRect.i) = a.order.flatMap (fun i => (b i).order) := by
  simp only [order, List.map_flatMap, blocks, List.map_map, List.flatMap_map]
  rfl

def sub (a : LabeledBoundary.Composition H p q s t) (b : ∀ i, LabeledBoundary.Composition H r u
      (p i) (q i))
    (hb : DisjointSupports fun i => (b i).used) : LabeledBoundary.Composition H r u s t where
  tiles := a.tiles.flatMap (blocks b)
  distinct := by
    rw [order_blocks, List.nodup_flatMap]
    exact ⟨fun i _ => (b i).distinct,
      List.Pairwise.imp (fun hn _ hu hv => hn (hb hu hv)) a.distinct⟩
  pairwiseSeparated := by
    rw [List.pairwise_flatMap]
    refine ⟨fun v _ => List.pairwise_map.mpr ?_, List.Pairwise.imp ?_ a.pairwiseSeparated⟩
    · exact List.Pairwise.imp (Separation.away_after _) (b _).pairwiseSeparated
    · intro v w hvw i hi j hj
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hi
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hj
      exact Separation.away_before _ _ hvw
  composableAlong := a.composableAlong.extendedDecorationMap id (blocks b) (fun v _ =>
    (b v.i).composableAlong.map (pushLabel v.f) (LabeledBoundary.InputRect.post _ _)
      (fun _ _ => pushLabel_seq ..) (fun _ _ => pushLabel_seq ..))

theorem used_sub (a : LabeledBoundary.Composition H p q s t)
    (b : ∀ i, LabeledBoundary.Composition H r u (p i) (q i)) (hb) :
    (a.sub b hb).used = {j | ∃ i ∈ a.used, j ∈ (b i).used} := by
  ext j
  change j ∈ (a.tiles.flatMap _).map _ ↔ _
  rw [order_blocks]
  exact List.mem_flatMap

theorem var_sub (i : ι) (b : ∀ i, LabeledBoundary.Composition H r u (p i) (q i)) (hb) :
    (var p q i).sub b hb = b i := by
  apply ext
  simp [var, LabeledBoundary.InputRect.arg, sub, blocks,
    show LabeledBoundary.InputRect.post (.refl (X i)) 1 = (id : LabeledBoundary.InputRect H Z _ → _) from funext LabeledBoundary.InputRect.post_refl]

theorem pre (j : κ → ι)
    (a : LabeledBoundary.Composition H (fun k => p (j k)) (fun k => q (j k)) s t) (hj) :
    (a.sub (var p q <| j ·) hj).tiles = a.tiles.map (LabeledBoundary.InputRect.pre X j) := by
  delta sub blocks
  simp only [var, List.map_cons, List.map_nil, LabeledBoundary.InputRect.post_arg]
  exact ComposableAlong.extendedDecoration_singleton _ (LabeledBoundary.InputRect.pre X j)

theorem sub_vars (a : LabeledBoundary.Composition H p q s t) (hb) : a.sub (var p q) hb = a :=
  ext ((pre (p := p) (q := q) id a hb).trans (List.map_id _))

theorem sub_sub {W : η → Manifold.Collars.OrientedManifold 2} {r' u' : ∀ k, SurfacePoints h (W k)}
    (a : LabeledBoundary.Composition H p q s t) (b : ∀ i, LabeledBoundary.Composition H r u (p i)
        (q i)) (hb)
    (c : ∀ j, LabeledBoundary.Composition H r' u' (r j) (u j)) (hc hbc) :
    (a.sub b hb).sub c hc = a.sub (fun i => (b i).sub c hc) hbc := by
  apply ext
  delta sub blocks
  simp only [List.flatMap_assoc, List.map_flatMap, List.flatMap_map, List.map_map,
    Function.comp_def, LabeledBoundary.InputRect.post_post]
  rfl

theorem focused (j : κ → ι) (hi : Injective j)
    (a : LabeledBoundary.Composition H p q s t) (hu : a.used ⊆ range j) (hj) :
    ∃! a' : LabeledBoundary.Composition H (fun k => p (j k)) (fun k => q (j k)) s t, a'.sub (var p q <| j ·) hj = a := by
  have keys : ∀ v ∈ a.tiles, v ∈ range (LabeledBoundary.InputRect.pre X j) := by
    rintro ⟨i, f, b⟩ hv
    obtain ⟨k, rfl⟩ := hu (List.mem_map_of_mem hv)
    exact ⟨⟨k, f, b⟩, rfl⟩
  have ex : a.tiles ∈ range (List.map (LabeledBoundary.InputRect.pre X j)) := by
    generalize a.tiles = l at keys ⊢
    induction l with
    | nil => exact ⟨[],rfl⟩
    | cons v l ih =>
      obtain ⟨w, rfl⟩ := keys _ List.mem_cons_self
      obtain ⟨m, rfl⟩ := ih (fun v h => keys v (List.mem_cons_of_mem _ h))
      exact ⟨w::m, rfl⟩
  obtain ⟨l, e⟩ := ex
  let b : LabeledBoundary.Composition H (fun k => p (j k)) (fun k => q (j k)) s t := {
    tiles := l
    distinct := by
      have := a.distinct
      apply List.Nodup.of_map j
      rw [List.map_map]
      rw [← e, List.map_map] at this
      exact this
    pairwiseSeparated := by
      have := a.pairwiseSeparated
      rw [← e, List.pairwise_map] at this
      exact this
    composableAlong := by
      have := a.composableAlong
      rw [← e, ComposableAlong.map_iff] at this
      exact this }
  have eb := (pre j b hj).trans e
  refine ⟨b, ext eb, fun c hc => ext ?_⟩
  exact (List.map_injective_iff.mpr (LabeledBoundary.InputRect.pre_injective j hi))
    (((pre j c hj).symm.trans (congrArg tiles hc)).trans e.symm)

end Composition

instance : SubstitutionSystem (LabeledBoundary h S H) where
  Term y c := LabeledBoundary.Composition H (fun k => (y.color k).s) (fun k => (y.color k).t) c.s c.t
  used := LabeledBoundary.Composition.used
  var _ := LabeledBoundary.Composition.var _ _
  sub := LabeledBoundary.Composition.sub
  used_var _ _ := LabeledBoundary.Composition.used_var _ _ _
  used_sub := LabeledBoundary.Composition.used_sub
  var_sub := LabeledBoundary.Composition.var_sub
  sub_vars := LabeledBoundary.Composition.sub_vars
  sub_sub := LabeledBoundary.Composition.sub_sub
  restrictSupport _ _ j hj _ := LabeledBoundary.Composition.focused j hj

abbrev read {y : TermContext (LabeledBoundary h S H)} {c : LabeledBoundary h S H}
    (a : SubstitutionSystem.Term y c) :
    LabeledBoundary.Composition H (fun k => (y.color k).s) (fun k => (y.color k).t) c.s c.t := a

instance : InputOrder (LabeledBoundary h S H) where
  order a := (read a).order
  mem_order _ _ := Iff.rfl
  nodup a := (read a).distinct
  order_sub a b _ := (read a).order_blocks (fun i => read (b i))

/-- Trivial `Separation` monoid (erased). -/
inductive TrivialHeight where
  | one

instance : Monoid TrivialHeight where
  mul _ _ := .one
  one := .one
  mul_assoc _ _ _ := rfl
  one_mul := by intro x; cases x; rfl
  mul_one := by intro x; cases x; rfl

instance : Separation TrivialHeight where
  away _ _ := True
  away_after := by intros; trivial
  away_before := by intros; trivial

instance : Subsingleton TrivialHeight := ⟨by intro a b; cases a; cases b; rfl⟩

def down (H : Type) [Monoid H] [Separation H] : CouponArray.PlacementHom H TrivialHeight :=
  ⟨fun _ => 1, rfl, fun _ _ => rfl, fun _ => trivial⟩

abbrev SpacedBoundary (h : PhaseMode) (S : I → Manifold.Collars.OrientedManifold 2)
    (P : Topology.Prismᵒᵖ) :=
  LabeledBoundary h S (Height P.unop)

abbrev UnspacedBoundary (h : PhaseMode) (S : I → Manifold.Collars.OrientedManifold 2) :=
  LabeledBoundary h S TrivialHeight

section
variable (φ : CouponArray.PlacementHom H K)

namespace Composition

def map (a : LabeledBoundary.Composition H p q s t) : LabeledBoundary.Composition K p q s t where
  tiles := a.tiles.map (InputRect.map φ.act)
  distinct := by rw [List.map_map]; exact a.distinct
  pairwiseSeparated := List.pairwise_map.mpr (a.pairwiseSeparated.imp φ.away')
  composableAlong := (ComposableAlong.map_iff ..).mpr a.composableAlong

theorem order_map (a : LabeledBoundary.Composition H p q s t) : (a.map φ).order = a.order :=
  List.map_map

theorem used_map (a : LabeledBoundary.Composition H p q s t) : (a.map φ).used = a.used :=
  congrArg (fun l => {i | i ∈ l}) (a.order_map φ)

theorem map_var (p q : ∀ i, SurfacePoints h (X i)) (i : ι) :
    (var p q i).map φ = var p q i :=
  ext (congrArg (fun k => [InputRect.mk _ _ k]) φ.one)

theorem map_sub (a : LabeledBoundary.Composition H p q s t)
    (b : ∀ i, LabeledBoundary.Composition H r u (p i) (q i)) (hb hb') :
    (a.sub b hb).map φ = (a.map φ).sub (fun i => (b i).map φ) hb' := by
  apply ext
  delta sub blocks map
  simp only [List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def,
    InputRect.map_post φ.act φ.mult]
  rfl

end Composition

def changeHeight (K : Type) (a : LabeledBoundary h S H) : LabeledBoundary h S K := ⟨a.i, a.s, a.t⟩

def mapHeight (φ : CouponArray.PlacementHom H K) :
    SubstitutionMap (changeHeight (H := H) (S := S) (h := h) K) where
  term a := (read a).map φ
  support a := (read a).used_map φ
  variable_eq _ _ := Composition.map_var _ _ _ _
  substitution a b := (read a).map_sub φ (fun i => read (b i))

theorem keeps_mapHeight : (mapHeight (S := S) (h := h) φ).PreservesOrder :=
  fun a => (read a).order_map φ

end

class HeightReflection (H : Type) [Monoid H] [Separation H] where
  roll : H → H
  unit : roll 1 = 1
  mult : ∀ a b, roll (a*b) = roll a * roll b
  switch : ∀ {a b}, away a b → away (roll b) (roll a)
  twice : ∀ a, roll (roll a) = a

export HeightReflection (roll)

instance : HeightReflection TrivialHeight :=
  ⟨id, rfl, fun _ _ => rfl, fun _ => trivial, fun _ => rfl⟩

variable {P Q R : Topology.Prism}

instance : HeightReflection (Height P) :=
  ⟨flipHeight, flipHeight_one, flipHeight_mul, fun h => flipHeight_away h, flipHeight_flip⟩

section
variable [HeightReflection H]

namespace Composition

def rev (a : LabeledBoundary.Composition H p q s t) : LabeledBoundary.Composition H q p t s where
  tiles := a.tiles.reverse.map (InputRect.map roll)
  distinct := by rw [List.map_map,List.map_reverse,List.nodup_reverse]; exact a.distinct
  pairwiseSeparated := by
    rw [List.pairwise_map, List.pairwise_reverse]
    exact a.pairwiseSeparated.imp fun h => HeightReflection.switch h
  composableAlong := (ComposableAlong.map_iff ..).mpr a.composableAlong.reverse

theorem order_rev (a : LabeledBoundary.Composition H p q s t) : a.rev.order = a.order.reverse := by
  simp only [LabeledBoundary.Composition.rev, order, List.map_map, List.map_reverse]
  rfl

theorem used_rev (a : LabeledBoundary.Composition H p q s t) : a.rev.used = a.used := by
  ext
  simp only [used, mem_ofPred_eq, order_rev, List.mem_reverse]

theorem rev_var (p q : ∀ i, SurfacePoints h (X i)) (i : ι) :
    (var (H := H) p q i).rev = var q p i :=
  ext (congrArg (fun k => [InputRect.mk _ _ k]) HeightReflection.unit)

theorem rev_sub (a : LabeledBoundary.Composition H p q s t)
    (b : ∀ i, LabeledBoundary.Composition H r u (p i) (q i)) (hb hb') :
    (a.sub b hb).rev = a.rev.sub (fun i => (b i).rev) hb' := by
  apply ext
  delta sub blocks LabeledBoundary.Composition.rev
  simp only [List.reverse_flatMap, List.map_flatMap, ← List.map_reverse, List.flatMap_map,
    List.map_map, Function.comp_def, InputRect.map_post roll HeightReflection.mult]
  rfl

theorem map_rev [HeightReflection K] (φ : CouponArray.PlacementHom H K) (e : ∀ x, φ.act (roll x) =
      roll (φ.act x))
    (a : LabeledBoundary.Composition H p q s t) :
    a.rev.map φ = (a.map φ).rev := by
  apply ext
  simp only [LabeledBoundary.Composition.rev, map, ← List.map_reverse, List.map_map]
  exact List.map_congr_left fun w _ => congrArg (InputRect.mk w.i w.f) (e w.height)

end Composition

def rev (a : LabeledBoundary h S H) : LabeledBoundary h S H := ⟨a.i, a.t, a.s⟩

def mirror : SubstitutionMap (rev (H := H) (S := S) (h := h)) where
  term a := (read a).rev
  support a := (read a).used_rev
  variable_eq _ _ := LabeledBoundary.Composition.rev_var _ _ _
  substitution a b := (read a).rev_sub (fun i => read (b i))

end

namespace Composition

abbrev pull (a : LabeledBoundary.Composition (Height P) p q s t) (m : Q ⟶ P) :=
  a.map (CouponArray.PlacementFamily.shift m)

theorem pull_id (a : LabeledBoundary.Composition (Height P) p q s t) : a.pull (𝟙 P) = a :=
  ext (List.map_id _)

theorem pull_comp (a : LabeledBoundary.Composition (Height P) p q s t) (n : R ⟶ Q) (m : Q ⟶ P) :
    a.pull (n ≫ m) = (a.pull m).pull n :=
  (ext List.map_map : ((a.pull m).pull n) = a.pull (n ≫ m)).symm

abbrev erase (a : LabeledBoundary.Composition H p q s t) :
    LabeledBoundary.Composition TrivialHeight p q s t :=
  a.map (down H)

theorem erase_pull (a : LabeledBoundary.Composition (Height P) p q s t) (m : Q ⟶ P) :
    (a.pull m).erase = a.erase :=
  ext List.map_map

end Composition

instance : IndexedSubstitution (SpacedBoundary h S) where
  carry _ := changeHeight _
  rename m := mapHeight (CouponArray.PlacementFamily.shift m.unop)
  id_act _ := by
    refine CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f => ?_
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact TermContext.hom_ext fun i => (read (f.term i)).pull_id
  comp_act m n := by
    refine CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f => ?_
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact TermContext.hom_ext fun i => (read (f.term i)).pull_comp n.unop m.unop

instance : OrderPreservingFamily (SpacedBoundary h S) where
  preservesOrder m := keeps_mapHeight (CouponArray.PlacementFamily.shift m.unop)

abbrev ConstantBoundary (h : PhaseMode) (S : I → Manifold.Collars.OrientedManifold 2)
    (_ : Topology.Prismᵒᵖ) :=
  UnspacedBoundary h S

instance : IndexedSubstitution (ConstantBoundary h S) where
  carry _ := id
  rename _ := {
    term a := a
    support _ := rfl
    variable_eq _ _ := rfl
    substitution _ _ _ _ := rfl }
  id_act _ := rfl
  comp_act _ _ := rfl

instance : OrderPreservingFamily (ConstantBoundary h S) where
  preservesOrder _ _ _ _ := rfl

section
variable (h S)

def forgetHeights : IndexedSubstitution.Map (SpacedBoundary h S) (ConstantBoundary h S) (𝟭 _) where
  send _ := changeHeight _
  map _ := mapHeight (down _)
  nat m := by
    refine CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f => ?_
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact TermContext.hom_ext fun i => ((read (f.term i)).erase_pull m.unop).symm

theorem keeps_forgetHeights (P : Topology.Prismᵒᵖ) : ((forgetHeights h S).map P).PreservesOrder :=
  keeps_mapHeight (down _)

def mirrorParameterHeight :
    IndexedSubstitution.Map (SpacedBoundary h S) (SpacedBoundary h S) (𝟭 _) where
  send _ := rev
  map _ := mirror
  nat m := by
    refine CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f => ?_
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact TermContext.hom_ext fun i => (read (f.term i)).map_rev (CouponArray.PlacementFamily.shift m.unop)
      (fun _ => rfl)

def mirrorTrivialHeight :
    IndexedSubstitution.Map (ConstantBoundary h S) (ConstantBoundary h S) (𝟭 _) where
  send _ := rev
  map _ := mirror
  nat _ := rfl

end

structure HeightMap (m : Mode) (P : Topology.Prism) (H : Type) [Monoid H] [Separation H] where
  ht : H → Height P
  one : ht 1 = 1
  mult : ∀ x y, ht (x*y) = ht x * ht y
  spaced : m = .spaced → ∀ {x y}, away x y → away (ht x) (ht y)
  unspaced : m = .unspaced → ∀ x, ht x = 1

def up (P : Topology.Prism) : HeightMap .spaced P (Height P) :=
  ⟨id, rfl, fun _ _ => rfl, fun _ _ _ e => e, by intro e; cases e⟩

def trivialHeight (P : Topology.Prism) : HeightMap .unspaced P TrivialHeight :=
  ⟨fun _ => 1, rfl, fun _ _ => (one_mul _).symm, (by intro e; cases e), fun _ _ => rfl⟩

variable {m : Mode}

def InputRect.realizeHeights (τ : HeightMap m P H) (v : LabeledBoundary.InputRect H X Y) :
    Cylinder.InputRect P X Y :=
  ⟨v.i, .stationary P v.f, τ.ht v.height⟩

theorem InputRect.realizeHeights_post (τ : HeightMap m P H)
    (g : Manifold.Collars.OrientedEmbedding U Y) (b : H) (v : LabeledBoundary.InputRect H X U) :
    (v.post g b).realizeHeights τ = (v.realizeHeights τ).post ⟨.stationary P g, τ.ht b⟩ :=
  congrArg (Cylinder.InputRect.mk _) (RectPrism.ext rfl (τ.mult ..))

namespace Composition

theorem realizeHeights_tight (τ : HeightMap m P H) (a : LabeledBoundary.Composition H p q s t) :
    InputRect.Tight (fun i => BoundaryPrism.labels P (p i) (q i)) (BoundaryPrism.labels P s t).src
      (a.tiles.map (InputRect.realizeHeights τ)) (BoundaryPrism.labels P s t).tgt :=
  a.composableAlong.map (fun v => EndpointFamily.stationary P (boundaryOfBeads v)) _
    (fun _ _ => EndpointFamily.ext fun _ => (color_pushLabel ..).symm)
    (fun _ _ => EndpointFamily.ext fun _ => (color_pushLabel ..).symm)

def realizeHeights (τ : HeightMap m P H) (a : LabeledBoundary.Composition H p q s t) :
    Cylinder.Composition m (fun i => BoundaryPrism.labels P (p i) (q i))
      (BoundaryPrism.labels P s t) :=
  Composition.tight (a.tiles.map (InputRect.realizeHeights τ)) {
    distinct := by rw [InputRect.order,List.map_map]; exact a.distinct
    spaced e := List.pairwise_map.mpr (a.pairwiseSeparated.imp (τ.spaced e))
    unspaced e := by
      rintro _ hv
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hv
      exact τ.unspaced e v.height
  } (a.realizeHeights_tight τ)

theorem order_realizeHeights (τ : HeightMap m P H) (a : LabeledBoundary.Composition H p q s t) :
    (a.realizeHeights τ).order = a.order :=
  List.map_map

theorem used_realizeHeights (τ : HeightMap m P H) (a : LabeledBoundary.Composition H p q s t) :
    (a.realizeHeights τ).used = a.used :=
  congrArg (fun l => {i | i ∈ l}) (a.order_realizeHeights τ)

theorem realizeHeights_var (τ : HeightMap m P H) (p q : ∀ i, SurfacePoints h (X i)) (i : ι) :
    (var p q i).realizeHeights τ = Cylinder.Composition.var (fun k => BoundaryPrism.labels P (p k)
        (q k)) i :=
  Cylinder.Composition.ext (congrArg (fun b => [Cylinder.InputRect.mk i b]) (RectPrism.ext rfl τ.one)) rfl

theorem realizeHeights_sub (τ : HeightMap m P H) (a : LabeledBoundary.Composition H p q s t)
    (b : ∀ i, LabeledBoundary.Composition H r u (p i) (q i))
    (hb hb') :
    (a.sub b hb).realizeHeights τ = (a.realizeHeights τ).sub (fun i => (b i).realizeHeights τ)
      hb' := by
  apply Cylinder.Composition.ext
  · delta sub blocks Composition.realizeHeights Composition.tight Cylinder.Composition.sub InputRect.sub InputRect.expand
    simp only [List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def,
        InputRect.realizeHeights_post]
    rfl
  · change 0 = 0 + InputRect.sumLogs _ (fun _ => 0)
    rw [InputRect.sumLogs_zero, add_zero]

theorem realizeHeights_rev [HeightReflection H] (τ : HeightMap m P H)
    (e : ∀ x, τ.ht (roll x) = flipHeight (τ.ht x)) (a : LabeledBoundary.Composition H p q s t) :
    a.rev.realizeHeights τ = (a.realizeHeights τ).rev := by
  apply Cylinder.Composition.ext
  · simp only [Composition.realizeHeights, Composition.tight, LabeledBoundary.Composition.rev,
        Cylinder.Composition.rev, InputRect.turn,
      ← List.map_reverse, List.map_map]
    exact List.map_congr_left (fun _ _ =>
      congrArg (Cylinder.InputRect.mk _) (RectPrism.ext rfl (e _)))
  · exact (map_zero reverseLog).symm

theorem realizeHeights_erase (a : LabeledBoundary.Composition (Height P) p q s t) :
    (a.realizeHeights (up P)).erase = a.erase.realizeHeights (trivialHeight P) := by
  refine Cylinder.Composition.ext ?_ rfl
  simp only [Cylinder.Composition.erase, Composition.realizeHeights, Composition.tight, erase, map,
      List.map_map]
  rfl

theorem pull_realizeHeights_parameterHeight (a : LabeledBoundary.Composition (Height P) p q s t)
    (n : Q ⟶ P) :
    (a.realizeHeights (up P)).pull n = (a.pull n).realizeHeights (up Q) := by
  refine Cylinder.Composition.ext ?_ rfl
  simp only [Cylinder.Composition.pull, Composition.realizeHeights, Composition.tight, pull, map,
      List.map_map]
  rfl

theorem pull_realizeHeights_trivialHeight (a : LabeledBoundary.Composition TrivialHeight p q s t)
    (n : Q ⟶ P) :
    (a.realizeHeights (trivialHeight P)).pull n = a.realizeHeights (trivialHeight Q) :=
  Cylinder.Composition.ext List.map_map rfl

end Composition

def into (m : Mode) (P : Topology.Prism) (a : LabeledBoundary h S H) :
    IndexedBoundary h m S (.op P) :=
  ⟨a.i, BoundaryPrism.labels P a.s a.t⟩

def realizeHeights (τ : HeightMap m P H) :
    SubstitutionMap (into (H := H) (h := h) (S := S) m P) where
  term a := (read a).realizeHeights τ
  support a := (read a).used_realizeHeights τ
  variable_eq _ _ := Composition.realizeHeights_var _ _ _ _
  substitution a b := (read a).realizeHeights_sub τ (fun i => read (b i))

theorem keeps_realizeHeights (τ : HeightMap m P H) :
    (realizeHeights (h := h) (S := S) τ).PreservesOrder :=
  fun a => (read a).order_realizeHeights τ

section
variable (h S)

def realizeHeightsParameterHeight :
    IndexedSubstitution.Map (SpacedBoundary h S) (IndexedBoundary h .spaced S) (𝟭 _) where
  send _ := into .spaced _
  map _ := realizeHeights (up _)
  nat n := by
    refine CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f => ?_
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact TermContext.hom_ext fun i => (read (f.term i)).pull_realizeHeights_parameterHeight n.unop

def realizeHeightsTrivialHeight :
    IndexedSubstitution.Map (ConstantBoundary h S) (IndexedBoundary h .unspaced S) (𝟭 _) where
  send _ := into .unspaced _
  map _ := realizeHeights (trivialHeight _)
  nat n := by
    refine CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f => ?_
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact TermContext.hom_ext fun i => (read (f.term i)).pull_realizeHeights_trivialHeight n.unop

end

namespace Composition

theorem used_horizontal (H : Type) [Monoid H] [Separation H] (p q : ∀ i, SurfacePoints h (X i))
    (i : ι) (f : Manifold.Collars.OrientedEmbedding (X i) Y) :
    (horizontal H p q i f).used = {i} := by
  ext; simp [used, order, horizontal]

def stackFamily (p q : ι → SurfacePoints h Y) (l : List ι)
    (hd : l.Nodup) (hw : ComposableAlong p q s l t)
    (b : ι → H) (ha : l.Pairwise (fun i j => away (b i) (b j))) :
    LabeledBoundary.Composition H p q s t where
  tiles := l.map (fun i => ⟨i, .refl _, b i⟩)
  distinct := by rw [List.map_map]; exact (List.map_id _).symm ▸ hd
  pairwiseSeparated := List.pairwise_map.mpr ha
  composableAlong := hw.map id _ (fun _ _ => pushLabel_refl _) (fun _ _ => pushLabel_refl _)

end Composition
end LabeledBoundary

end

end OAI.Geometry.Skein.Cylinder
