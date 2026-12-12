import OAI.Geometry.Skein.Cylinder.BinaryInputs
import OAI.Geometry.Skein.Cylinder.BoundaryLabels
import OAI.Geometry.Skein.CylinderReflection
import OAI.Geometry.Skein.OrderedCylinders

/-!
Horizontal composition and stacking determine unary and binary cylinder operations uniquely from
their support and their values on the input pieces.
-/

/-! Tracks and `CylinderOps` from the band placements. -/

namespace OAI.Geometry.Skein.Cylinder

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open TangleCategory EnhancedSewing FramedFamily PhasedTangle

open CylinderReparam LittleDisks

variable {h : PhaseMode} {X Y Z : Manifold.Collars.OrientedManifold 2}

theorem ComposableAlong.vertices {E V V' : Type*} {s t : E → V} {a b : V} {l : List E}
    (h : ComposableAlong s t a l b) (v : V → V') :
    ComposableAlong (v ∘ s) (v ∘ t) (v a) l (v b) := by
  simpa only [List.map_id] using h.map (s' := v ∘ s) (t' := v ∘ t) v id
    (fun _ _ => rfl) (fun _ _ => rfl)

theorem through_field (p : PhasedTangle.Boundary h Y.toOpenManifold) :
    (constantDecoration p).field = pull (cylinder Y) Prod.fst p.field :=
  (ExtendedDecoration.act_through _).trans (gaugePull_one ..)

theorem through_w (p : PhasedTangle.Boundary h Y.toOpenManifold) :
    (constantDecoration p).tangle.w = pullFrame (cylinder Y) (B := Y.toOpenManifold) Prod.fst
      p.points.w :=
  congrArg Field.frame (through_field p)

theorem through_u (p : PhasedTangle.Boundary h Y.toOpenManifold) :
    (constantDecoration p).phase = p.phase ∘ Prod.fst :=
  congrArg Field.phase (through_field p)

namespace OrderedStack

variable {ι : Type} [Finite ι]
variable {a : ι → Cylinder.Boundary h Y} {b : Cylinder.Boundary h Y} {l : List ι} {g : ι → Interval}

lemma gap_act (m : OrderedStack a b l g) {s t} (e : l = s ++ t)
    {p} (walk : ExactComposableAlong a b.src s p)
    {z : (cylinder Y).X}
    (L : ∀ j ∈ s, (g j).hi ≤ z.2.val)
    (R : ∀ j ∈ t, z.2.val ≤ (g j).lo)
    (x) : (m.op.insert x).field z = (constantDecoration p).field z := by
  rw [← restrictBand_act, m.act_fold, ← restrictBand_act, constantDecoration_flat]
  apply pull_mono
  exact (m.gap_at e walk (fun i => (x i).flat.fixedEnds) L R).trans
    (congrFun (gaugePull_one ..).symm _)

lemma gap_raw (m : OrderedStack a b l g) {s t} (e : l = s ++ t)
    {p} (walk : ExactComposableAlong a b.src s p)
    {z : (cylinder Y).X}
    (L : ∀ j ∈ s, (g j).hi ≤ z.2.val)
    (R : ∀ j ∈ t, z.2.val ≤ (g j).lo)
    (x) : (m.op.insertRaw x).w z = pullFrame (cylinder Y) (B := Y.toOpenManifold) Prod.fst
      p.points.w z := by
  let x' := fun i => unphasedDecoratedTangle (a i).forget.signature (x i)
  change (m.op.forget.insert x').tangle.w z = _
  rw [op_forget]
  exact (congrArg Fiber.frame (m.forget.gap_act e (walk.vertices PhasedTangle.Boundary.forget) L R
        x')).trans
    (congrFun (through_w p.forget) _)

end OrderedStack

lemma half_l_endpoint : OrderedPair.half.l.bandMap = leftHalf :=
  funext fun _ => Subtype.ext (OrderedPair.half_l _)

lemma half_r_endpoint : OrderedPair.half.r.bandMap = rightHalf :=
  funext fun _ => Subtype.ext (OrderedPair.half_r _)

variable {a b : Cylinder.Boundary h Y}

lemma half_l_map (e : a.tgt = b.src) :
    ((OrderedStack.join e .half).op.placements false).f = Prod.map id leftHalf := by
  rw [← half_l_endpoint]
  rfl

lemma half_r_map (e : a.tgt = b.src) :
    ((OrderedStack.join e .half).op.placements true).f = Prod.map id rightHalf := by
  rw [← half_r_endpoint]
  rfl

lemma half_mid (e : a.tgt = b.src) (x) (y : Y.X) :
    ((OrderedStack.join e .half).op.insertRaw x).w (y, 0) =
      pullFrame (cylinder Y) (B := Y.toOpenManifold) Prod.fst a.t.w (y, 0) := by
  apply (OrderedStack.join e .half).gap_raw (s := [false]) (t := [true]) rfl (p := a.tgt)
    ⟨rfl, rfl⟩
  · intro j hj
    obtain rfl := List.mem_singleton.mp hj
    change OrderedPair.half.l.f 1 ≤ 0
    rw [OrderedPair.half_l]
    norm_num
  · intro j hj
    obtain rfl := List.mem_singleton.mp hj
    change 0 ≤ OrderedPair.half.r.f (-1)
    rw [OrderedPair.half_r]
    norm_num

abbrev composableLabels (p q r : SurfacePoints h Y) (i : Bool) : PhasedSite h :=
  ends.atQ (Cylinder.both p q i) (Cylinder.both q r i)

lemma composableLabels_signature (p q r : SurfacePoints h Y) (i : Bool) :
    (Cylinder.both (label p q) (label q r) i).signature = site (composableLabels p q r i) := by
  cases i <;> exact label_signature _ _

abbrev composeLabels (p q r : SurfacePoints h Y) (g : OrderedPair) :
    Insertion (fun i => site (composableLabels p q r i)) (site (ends.atQ p r)) :=
  (OrderedStack.join (a := label p q) (b := label q r) rfl g).op.retag
    (composableLabels_signature p q r) (label_signature p r)

abbrev reverseLabels (p q : SurfacePoints h Y) :
    Unary (site (ends.atQ p q)) (site (ends.atQ q p).minus) :=
  (label p q).unflip.retag (fun _ => label_signature ..)
    (congrArg Background.opposite (label_signature q p))

def labelOperations : CylinderOps where
  toPointUnion := ends
  straight p := basedTangle _ (ofLabel (constantDecoration (boundaryOfBeads p)))
  through p := ⟨through_w (boundaryOfBeads p), through_u (boundaryOfBeads p)⟩
  stack p q r := asTwoAt (composableLabels p q r) _ (composeLabels p q r .half) rfl
  stack_maps p q r := ⟨half_l_map (a := label p q) (b := label q r) rfl,
    half_r_map (a := label p q) (b := label q r) rfl⟩
  mid p q r _ _ x :=
    (half_mid (a := label p q) (b := label q r) rfl _ x).trans
      (congrFun (through_w (boundaryOfBeads q)).symm _)
  backtrack p q := asPhasedUnary _ _ (reverseLabels p q) rfl
  bounce_map _ _ := rfl

lemma labelOperations_stackFamily (p q r : SurfacePoints h Y) :
    twoAt (composableLabels p q r) (labelOperations.stack p q r) = composeLabels p q r .half :=
  twoAt_as _ _ _ rfl

lemma labelOperations_backtrack (p q : SurfacePoints h Y) :
    phasedUnary (labelOperations.backtrack p q) = reverseLabels p q :=
  phasedUnary_asPhasedUnary _ _ _ rfl

theorem pushEndpoint_field (f : Manifold.Collars.OrientedEmbedding X Y) (p : Endpoint h X) :
    (pushEndpoint f p).field = (OpenInclusion.place f).push p.field := by
  rw [pushEndpoint, DisjointPlacements.markedPoint_field, finsum_eq_sum_of_fintype,
      Fintype.sum_unique]
  rfl

abbrev pairOfSpaces {n : ℕ} (A B : Manifold.Collars.OrientedManifold n) :
    Bool → Manifold.Collars.OrientedManifold n :=
  PhasedTangle.both A B

def DisjointPlacements.split {n : ℕ} {A B C : Manifold.Collars.OrientedManifold n}
    (e : SplitPlace A B C) :
    DisjointPlacements (pairOfSpaces A B) C where
  e := PhasedTangle.both e.l e.r
  disjointImages := by
    rintro (_|_) (_|_) h
    · exact (h rfl).elim
    · exact e.disjointRanges
    · exact e.disjointRanges.symm
    · exact (h rfl).elim

lemma DisjointPlacements.field_two {S : Bool → Manifold.Collars.OrientedManifold 2}
    (f : DisjointPlacements S Y) (p : ∀ i, Endpoint h (S i)) :
    (f.markedPoint p).field =
    (pushEndpoint (f.e false) (p false)).field + (pushEndpoint (f.e true) (p true)).field := by
  rw [f.markedPoint_field, finsum_eq_sum_of_fintype, Fintype.sum_bool, pushEndpoint_field,
      pushEndpoint_field, add_comm]

lemma DisjointPlacements.conf_two {S : Bool → Manifold.Collars.OrientedManifold 2}
    (f : DisjointPlacements S Y) (p : ∀ i, Configuration (S i)) :
    (f.conf p).w = (pushConfig (f.e false) (p false)).w + (pushConfig (f.e true) (p true)).w :=
  congrArg Field.frame (f.field_two (fun i => unphasedBoundary (p i)))

lemma DisjointPlacements.raw_supp {ι : Type} [Finite ι]
    {S : ι → Manifold.Collars.OrientedManifold 2}
    (f : DisjointPlacements S Y) (a : ∀ i, Cylinder.Boundary h (S i))
    (x) : TangleCategory.support ((f.op a).insertRaw x).w ⊆ ⋃ i, range ((f.op a).placements i).f := by
  rintro ⟨y, t⟩ hy
  obtain ⟨i, z, rfl⟩ := mem_iUnion.mp
    (show y ∈ f.images from by_contradiction fun h => hy (f.raw_off a x (y, t) h))
  refine mem_iUnion.mpr ⟨i, (z, t), ?_⟩
  rw [f.op_placement]
  rfl

namespace BasicOperations

def «over» (e : Manifold.Collars.OrientedEmbedding X Y) (p q : Configuration X) :
    UnaryPlacement (spanSite X p q) (spanSite Y (pushConfig e p) (pushConfig e q)) :=
  asOrdinaryUnary _ _ ((DisjointPlacements.single e).op (fun _ => Boundary.bare p q))

lemma over_bare (e : Manifold.Collars.OrientedEmbedding X Y) (p q : Configuration X) :
    (BasicOperations.over e p q).bare := by
  intro x
  apply ((DisjointPlacements.single e).raw_supp (fun _ => Boundary.bare p q) _).trans
  exact iUnion_subset fun _ => Subset.rfl

abbrev splitPt (p : Configuration X) (q : Configuration Y) :
    ∀ i, Configuration (pairOfSpaces X Y i) :=
  PhasedTangle.both p q

def interpolate (e : SplitPlace X Y Z) (p : Configuration X) (q : Configuration Y) :=
  (DisjointPlacements.split e).conf (splitPt p q)

abbrev sites {S : Bool → Manifold.Collars.OrientedManifold 2} (a : ∀ i, Cylinder.Boundary h (S i))
    (i : Bool) :=
  spanSite (S i) (a i).s (a i).t

abbrev splitLegs (p p' : Configuration X) (q q' : Configuration Y) (i : Bool) :=
  Boundary.bare (splitPt p q i) (splitPt p' q' i)

def beside (e : SplitPlace X Y Z) (p p' : Configuration X) (q q' : Configuration Y) :
    BinaryPlacement (spanSite X p p') (spanSite Y q q') (spanSite Z (interpolate e p q)
        (interpolate e p' q')) :=
  asBinaryAt (sites (splitLegs p p' q q')) _
    ((DisjointPlacements.split e).op (splitLegs p p' q q'))

lemma beside_bare (e : SplitPlace X Y Z) (p p' : Configuration X) (q q' : Configuration Y) :
    (beside e p p' q q').bare := by
  intro x y
  apply ((DisjointPlacements.split e).raw_supp (splitLegs p p' q q') _).trans
  refine iUnion_subset ?_
  rintro (_|_)
  · exact subset_union_left
  · exact subset_union_right

abbrev stackFamilyLegs (p q r : Configuration Y) :=
  Cylinder.both (Boundary.bare p q) (Boundary.bare q r)

theorem stackFamilyOrderedStack (p q r : Configuration Y) :
    OrderedStack (stackFamilyLegs p q r) (.bare p r) [false, true]
      (Cylinder.both OrderedPair.half.l OrderedPair.half.r) :=
  OrderedStack.join (a := Boundary.bare p q) (b := Boundary.bare q r) rfl .half

def stackFamily (p q r : Configuration Y) :
    BinaryPlacement (spanSite Y p q) (spanSite Y q r) (spanSite Y p r) :=
  asBinaryAt (sites (stackFamilyLegs p q r)) _ (stackFamilyOrderedStack p q r).op.forget

lemma stackFamily_eq (p q r : Configuration Y) :
    (stackFamily p q r).l.f = Prod.map id leftHalf ∧
    (stackFamily p q r).r.f = Prod.map id rightHalf ∧
    ∀ a b, Stacked (p := p) (q := q) (r := r) a b ((stackFamily p q r).obj a b) := by
  have l : (stackFamily p q r).l.f = Prod.map id leftHalf :=
    half_l_map (a := Boundary.bare p q) (b := Boundary.bare q r) rfl
  have r' : (stackFamily p q r).r.f = Prod.map id rightHalf :=
    half_r_map (a := Boundary.bare p q) (b := Boundary.bare q r) rfl
  refine ⟨l, r', fun a b => ⟨?_, ?_, ?_⟩⟩
  · rw [← l]
    exact (stackFamily p q r).innerL ..
  · rw [← r']
    exact (stackFamily p q r).innerR ..
  · exact half_mid (a := Boundary.bare p q) (b := Boundary.bare q r) rfl _

end BasicOperations

open BasicOperations

def cylinderOperations : TangleOperations where
  unit p := (constantDecoration (unphasedBoundary p)).tangle
  isUnit p := through_w (unphasedBoundary p)
  stack := BasicOperations.stackFamily
  stack_eq := BasicOperations.stackFamily_eq
  send := pushConfig
  sends e p := ⟨pushConfig_read e p, fun _ h => by_contradiction fun he => h (pushConfig_off he p)⟩
  «over» := BasicOperations.over
  over_eq e p q :=
    ⟨(DisjointPlacements.single e).op_placement (fun _ => Boundary.bare p q) (), over_bare e p q⟩
  union := interpolate
  union_eq e p q := (DisjointPlacements.split e).conf_two (splitPt p q)
  beside := beside
  beside_eq e p p' q q' :=
    ⟨(DisjointPlacements.split e).op_placement (splitLegs p p' q q') false,
     (DisjointPlacements.split e).op_placement (splitLegs p p' q q') true, beside_bare e p p' q q'⟩
  inOne e := (emptyInsertions.one .bare _ _ e).underlying
  inOne_eq e := ⟨(emptyInsertions.unary_supported .bare _ _ e).1, (emptyInsertions.unary_supported .bare _ _ e).2.1⟩
  inTwo e := (emptyInsertions.binaryOp .bare _ _ _ e).underlying
  inTwo_eq e := let h := emptyInsertions.binary_supported .bare _ _ _ e; ⟨h.1, h.2.1, h.2.2.1⟩

lemma cylinderOperations_beside (e : SplitPlace X Y Z) (p p' : Configuration X)
    (q q' : Configuration Y) :
    binaryAt (sites (splitLegs p p' q q')) (cylinderOperations.beside e p p' q q') =
      (DisjointPlacements.split e).op (splitLegs p p' q q') :=
  binaryAt_as _ _ _

lemma cylinderOperations_stackFamily (p q r : Configuration Y) :
    binaryAt (sites (stackFamilyLegs p q r)) (cylinderOperations.stack p q r) =
      (stackFamilyOrderedStack p q r).op.forget :=
  binaryAt_as _ _ _

/-! ## Uniqueness -/

variable {A B C : Site}

lemma unary_ext {u v : UnaryPlacement A B} (he : u.s.f = v.s.f)
    (ho : u.obj = v.obj) : u = v := by
  cases u; cases v; cases Manifold.Collars.OrientedEmbedding.ext_fun he; cases ho; rfl

lemma binary_ext {u v : BinaryPlacement A B C} (hl : u.l.f = v.l.f) (hr : u.r.f = v.r.f)
    (ho : u.obj = v.obj) : u = v := by
  cases u; cases v; cases Manifold.Collars.OrientedEmbedding.ext_fun hl; cases Manifold.Collars.OrientedEmbedding.ext_fun hr; cases ho; rfl

section
variable {n : ℕ} {G H : Manifold.Collars.OrientedManifold n}

lemma range_ext (f : Manifold.Collars.OrientedEmbedding G H) {a b : Frame H.toOpenManifold}
    (h : pullFrame G.toOpenManifold f.f a = pullFrame G.toOpenManifold f.f b) :
    EqOn a b (range f.f) := by
  rintro _ ⟨x, rfl⟩
  exact (place_here f x).cancel.mp (congrFun h _)

lemma on_support {K : OpenManifold n} {s : Set K.X} {a b : Frame K} (ha : TangleCategory.support a ⊆ s)
    (hb : TangleCategory.support b ⊆ s)
    (h : EqOn a b s) : a = b := by
  funext x
  by_cases hx : x ∈ s
  · exact h hx
  · have A : a x = 0 := by_contradiction fun hn => hx (ha hn)
    have B : b x = 0 := by_contradiction fun hn => hx (hb hn)
    exact A.trans B.symm

end

lemma unary_bare_unique {u v : UnaryPlacement A B} (he : u.s.f = v.s.f)
    (hu : u.bare) (hv : v.bare) : u = v :=
  unary_ext he (funext fun x => tangle_ext <|
    on_support (hu x) (by rw [he]; exact hv x) (range_ext _ <| by rw [u.inner,he,v.inner]))

lemma binary_bare_unique {u v : BinaryPlacement A B C} (hl : u.l.f = v.l.f) (hr : u.r.f = v.r.f)
    (hu : u.bare) (hv : v.bare) : u = v :=
  binary_ext hl hr (funext fun x => funext fun y => tangle_ext <|
    on_support (hu x y) (by rw [hl, hr]; exact hv x y) (EqOn.union
      (range_ext _ <| by rw [u.innerL,hl,v.innerL])
      (range_ext _ <| by rw [u.innerR,hr,v.innerR])))

lemma trichotomy_band (z : Band) : z ∈ range leftHalf ∨ z = 0 ∨ z ∈ range rightHalf := by
  rcases z with ⟨t, h, k⟩
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · left
    exact ⟨⟨2*t+1, by constructor <;> linarith⟩, Subtype.ext (by dsimp [leftHalf]; ring)⟩
  · exact .inr (.inl rfl)
  · right; right
    exact ⟨⟨2*t-1, by constructor <;> linarith⟩, Subtype.ext (by dsimp [rightHalf]; ring)⟩

lemma pushEndpoint_unique {p q r : Configuration Y} {x : CylinderTangle p q}
    {y : CylinderTangle q r} {z z' : CylinderTangle p r}
    (h : Stacked x y z) (k : Stacked x y z') : z = z' := by
  let w := cylinderOperations.stack p q r
  obtain ⟨l, r, _⟩ := cylinderOperations.stack_eq p q r
  refine tangle_ext (funext ?_)
  rintro ⟨a, b⟩
  rcases trichotomy_band b with ⟨t,rfl⟩ | rfl | ⟨t,rfl⟩
  · exact range_ext w.l (a := z.w) (b := z'.w)
      (by rw [l]; exact h.1.trans k.1.symm)
      ⟨(a, t), by rw [l]; rfl⟩
  · exact (h.2.2 a).trans (k.2.2 a).symm
  · exact range_ext w.r (a := z.w) (b := z'.w)
      (by rw [r]; exact h.2.1.trans k.2.1.symm)
      ⟨(a, t), by rw [r]; rfl⟩

lemma cylinderOperations_unique (T T' : TangleOperations) : T = T' := by
  rcases T with
    ⟨u, hu, v, hv, s, hs, o, ho, m, hm, b, hb, i, hi, j, hj⟩
  rcases T' with
    ⟨u', hu', v', hv', s', hs', o', ho', m', hm', b', hb', i', hi', j', hj'⟩
  obtain rfl : @u = @u' := by
    funext _ p
    exact tangle_ext (Eq.trans (hu p) (Eq.symm (hu' p)))
  obtain rfl : @v = @v' := by
    funext _ p q r
    obtain ⟨l, r₁, c⟩ := hv p q r
    obtain ⟨l', r₂, c'⟩ := hv' p q r
    exact binary_ext (l.trans l'.symm) (r₁.trans r₂.symm)
      (funext fun x => funext fun y => pushEndpoint_unique (c x y) (c' x y))
  obtain rfl : @s = @s' := by
    funext _ _ e p
    exact spot_ext (on_support (hs e p).2 (hs' e p).2
      (range_ext _ ((hs e p).1.trans (hs' e p).1.symm)))
  obtain rfl : @m = @m' := by
    funext _ _ _ e p q
    exact spot_ext ((hm e p q).trans (hm' e p q).symm)
  obtain rfl : @o = @o' := by
    funext _ _ e p q
    exact unary_bare_unique ((ho e p q).1.trans (ho' e p q).1.symm)
      (ho e p q).2 (ho' e p q).2
  obtain rfl : @b = @b' := by
    funext _ _ _ e x y z w
    obtain ⟨l, r, k⟩ := hb e x y z w
    obtain ⟨l', r', k'⟩ := hb' e x y z w
    exact binary_bare_unique (l.trans l'.symm) (r.trans r'.symm) k k'
  obtain rfl : @i = @i' := by
    funext _ _ e
    exact unary_bare_unique (by rw [(hi e).1, (hi' e).1]) (hi e).2 (hi' e).2
  obtain rfl : @j = @j' := by
    funext _ _ _ e
    exact binary_bare_unique (by rw [(hj e).1, (hj' e).1])
      (by rw [(hj e).2.1, (hj' e).2.1]) (hj e).2.2 (hj' e).2.2
  rfl

end

end OAI.Geometry.Skein.Cylinder
