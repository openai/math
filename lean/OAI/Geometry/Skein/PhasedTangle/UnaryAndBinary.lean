import OAI.Geometry.Skein.PhasedTangle.Insertion

/-!
Unary and binary phased operations and their behavior at infinity.
-/

/-! Compact tail and realization criteria. -/

namespace OAI.Geometry.Skein.PhasedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing OAI.Topology.HermitianLine FramedFamily

variable {k l m n : ℕ} {h : PhaseMode}

theorem atInfinity_le (M : Manifold.Collars.CollaredPiece n) :
    atInfinity M ≤ cocompact M.inside.X := by
  rintro _ hp
  obtain ⟨_, hk, hi⟩ := mem_cocompact.mp hp
  exact (eventually_atInfinity M _).mpr
    ⟨_, hk.image M.interiorInclusion_embedding.continuous,
      fun _ hx => hi (mt (mem_image_of_mem M.interiorInclusion) hx)⟩

theorem nearBoundary_tends (M : Manifold.Collars.CollaredPiece n) :
    Tendsto M.body.innerCollar (nearBoundary M) (cocompact M.inside.X) := by
  rintro _ hp
  obtain ⟨_, hk, hi⟩ := mem_cocompact.mp hp
  obtain ⟨d, hd⟩ := M.avoid hk
  refine ⟨d, ?_⟩
  rintro ⟨x, y⟩ hy
  exact hi (fun he => not_lt_of_ge ((M.interiorDepth_innerCollar x y).trans_le hy.le) (hd _ he))

theorem off_compact (M : Manifold.Collars.CollaredPiece n) {p : M.inside.X → Prop}
    (hf : ∀ᶠ x in atInfinity M, p x)
    (he : ∀ᶠ z in nearBoundary M, p (M.body.innerCollar z)) :
    ∀ᶠ x in cocompact M.inside.X, p x := by
  obtain ⟨_, hk, hi⟩ := (eventually_atInfinity M p).mp hf
  obtain ⟨d, hd⟩ := he
  refine mem_of_superset (M.compact_deep hk d.property.1).compl_mem_cocompact ?_
  intro x hx
  rcases le_or_gt d.val (M.interiorDepth x) with h|h
  · exact hi x (fun he => hx ⟨he, h⟩)
  · obtain ⟨y, t, rfl⟩ := M.interiorDepth_low (h.trans d.property.2)
    rw [M.interiorDepth_innerCollar] at h
    exact hd _ h

theorem strip_here (M : Manifold.Collars.CollaredPiece n) (x) :
    LocalDiffeoAt (CollarDomain M) (Inner M) M.body.innerCollar x := M.body.innerCollar_local x

variable {N : Manifold.Collars.CollaredPiece 2} {c : Background h N} {P : OpenManifold k}
  {s : Set P.X}

theorem DecoratedTangleFamilyOn.agree {b : P.X → Background h N} {a a' : ∀ p, DecoratedTangle (b p)}
    (ha : DecoratedTangleFamilyOn P s a) (ha' : DecoratedTangleFamilyOn P s a') :
    ∀ᶠ x in cocompact N.inside.X, ∀ p ∈ s, (a p).field x = (a' p).field x :=
  off_compact N
    ((ha.trivialAtInfinity.and ha'.trivialAtInfinity).mono fun _ hx _ hp =>
      (hx.1 _ hp).trans (hx.2 _ hp).symm)
    ((ha.collar.and ha'.collar).mono fun _ hx _ hp =>
      (gaugePull_cancel (strip_here N _).bij.2).mp
        ((hx.1 _ hp).trans (hx.2 _ hp).symm))

theorem DecoratedTangle.agree (a a' : DecoratedTangle c) :
    a.field =ᶠ[cocompact N.inside.X] a'.field :=
  off_compact N
    ((a.trivialAtInfinity.and a'.trivialAtInfinity).mono fun _ hx => hx.1.trans hx.2.symm)
    ((a.collar.and a'.collar).mono fun _ hx =>
      (gaugePull_cancel (strip_here N _).bij.2).mp (hx.1.trans hx.2.symm))

def realize {a : Field (Inner N)}
    (ha : CompatibleField h (Inner N) c.phases a)
    (hs : ∀ᶠ x in atInfinity N, a x = 0)
    (hc : ∀ᶠ x in nearBoundary N, MatchesBoundary N c.boundary.field a x) :
    DecoratedTangle c where
  tangle := ofRegularFrameAt (w := a.frame) (fun x => (ha x).regularFrame)
    ((hc.mono fun _ hx => (MatchesBoundary.sep.mp hx).1))
    (by
      obtain ⟨_, hk, hi⟩ := (eventually_atInfinity _ _).mp hs
      exact ⟨_, hk, by
        rintro _ ⟨_, hx, rfl⟩
        exact by_contradiction fun he => hx (congrArg Fiber.frame (hi _ he))⟩)
  phase := a.phase
  compatible := ha
  trivialAtInfinity := hs
  collar := hc

def realizeNear {a : Field (Inner N)}
    (ha : CompatibleField h (Inner N) c.phases a)
    (a₀ : DecoratedTangle c) (he : a =ᶠ[cocompact N.inside.X] a₀.field) :
    DecoratedTangle c :=
  realize ha ((he.filter_mono (atInfinity_le N)).trans a₀.trivialAtInfinity)
    (((nearBoundary_tends N).eventually he).mp (a₀.collar.mono fun _ hx e =>
      (gaugePull_mono e).trans hx))

theorem DecoratedTangleFamilyOn.of_near
    {b : P.X → Background h N} {a a' : ∀ p, DecoratedTangle (b p)}
    (ha : DecoratedTangleFamilyOn P s a)
    (he : ∀ᶠ x in cocompact N.inside.X, ∀ p ∈ s, (a' p).field x = (a p).field x)
    (ha' : CompatibleFamily h P (Inner N) s (fun p => (b p).phases) (fun p => (a' p).field)) :
    DecoratedTangleFamilyOn P s a' :=
  ⟨ha.background, ha',
    ((he.filter_mono (atInfinity_le N)).and ha.trivialAtInfinity).mono fun _ hx _ hp =>
      (hx.1 _ hp).trans (hx.2 _ hp),
    (((nearBoundary_tends N).eventually he).and ha.collar).mono fun _ hx _ hp =>
      (gaugePull_mono (hx.1 _ hp)).trans (hx.2 _ hp)⟩

end

end OAI.Geometry.Skein.PhasedTangle

namespace OAI.Geometry.Skein.PhasedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing OAI.Topology.HermitianLine FramedFamily

variable {k l m n : ℕ} {h : PhaseMode}

theorem compatibleField_one_iff {A : OpenManifold n} {w : Frame A} {u : A.X → Circle}
    (hw : ∀ x, RegularFrameAt A w x) :
    CompatibleField h A 1 (makeField w u) ↔ CompatiblePhase h w univ u := by
  rw [compatiblePhase_iff (fun x _ _ => hw x)]
  constructor
  · intro ha
    refine ⟨fun p => funext fun x => (ha x).unphased p, fun p x _ => ?_⟩
    have e := (ha x).phased p
    rwa [line_one, one_mul] at e
  · rintro ⟨hb, hl⟩ x
    exact ⟨hw x, fun p => congrFun (hb p) x, fun p => by rw [line_one, one_mul]; exact hl p x trivial⟩

def boundaryOfBeads {A : OpenManifold 2} [T1Space A.X] (p : PhasedPoints h A) : Boundary h A where
  points := p.points
  phase := p.phase
  phases := 1
  regularBackground := .one
  compatible := (compatibleField_one_iff (regularFrameAt_spot p.points)).mpr p.compatiblePhase
  trivialAtInfinity := by
    filter_upwards [(spot_compact p.points).compl_mem_cocompact,
      p.compactSupport.compl_mem_cocompact] with x hx hu
    exact ⟨rfl, Fiber.ext (not_not.mp hx) (by_contradiction fun he => hu (subset_closure he))⟩

def site (s : PhasedSite h) : Background h s.piece :=
  haveI : T2Space s.piece.bd.X := s.piece.orientedBoundary.hausdorff
  ⟨boundaryOfBeads s.ends, 1, .one, .of_forall fun _ => rfl, .of_forall fun _ => rfl⟩

variable {s t u : PhasedSite h}

def decoratedTangle (x : EnhancedSewing.PhasedTangle s) : DecoratedTangle (site s) where
  tangle := x.tangle
  phase := x.phase
  compatible := (compatibleField_one_iff (regularFrameAt_tangle x.tangle)).mpr x.compatiblePhase
  trivialAtInfinity := by
    have hu : ∀ᶠ y in atInfinity s.piece, x.phase y = 1 :=
      (eventually_atInfinity _ _).mpr ⟨_, x.compactSupport, fun _ hy =>
        by_contradiction fun he => hy (subset_closure (mem_image_of_mem _ he))⟩
    exact ((tangle_trivialAtInfinity x.tangle).and hu).mono fun _ hy => Fiber.ext hy.1 hy.2
  collar :=
    let ⟨d, hd⟩ := x.tangle.collar
    let ⟨e, he⟩ := x.collar
    ⟨min d e, fun y hy => MatchesBoundary.sep.mpr
      ⟨hd y (lt_min_iff.mp hy).1, he y (lt_min_iff.mp hy).2⟩⟩

def basedTangle (s : PhasedSite h) (x : DecoratedTangle (site s)) :
    EnhancedSewing.PhasedTangle s where
  tangle := x.tangle
  phase := x.phase
  compatiblePhase := (compatibleField_one_iff (regularFrameAt_tangle x.tangle)).mp x.compatible
  collar :=
    let ⟨_, hd⟩ := x.collar
    ⟨_, fun y hy => (MatchesBoundary.sep.mp (hd y hy)).2⟩
  compactSupport := by
    obtain ⟨_, hk, hi⟩ := (eventually_atInfinity _ _).mp x.trivialAtInfinity
    refine hk.of_isClosed_subset isClosed_closure (closure_minimal ?_ hk.isClosed)
    rintro _ ⟨_, hy, rfl⟩
    exact by_contradiction fun he => hy (congrArg Fiber.phase (hi _ he))

def basedTangleEquiv (s : PhasedSite h) :
    EnhancedSewing.PhasedTangle s ≃ DecoratedTangle (site s) :=
  ⟨decoratedTangle, basedTangle s, fun _ => rfl, fun _ => rfl⟩

universe v

/-- Join two branches (dependent). -/
abbrev both {X : Bool → Sort v} (a : X false) (b : X true) : ∀ i, X i :=
  Bool.rec a b

variable {L M N : Manifold.Collars.CollaredPiece 2}

abbrev PairedChambers (L M : Manifold.Collars.CollaredPiece 2) :
    Bool → Manifold.Collars.CollaredPiece 2 :=
  both (X := fun _ => Manifold.Collars.CollaredPiece 2) L M

abbrev Unary (b : Background h M) (c : Background h N) := Insertion (fun _ : Unit => b) c

abbrev unphased (A : Site) := unphasedBackground A.m A.p

abbrev pairedSites (A B : Site) (i : Bool) : Site where
  m := PairedChambers A.m B.m i
  p := both (X := fun j => BoundaryPoints (PairedChambers A.m B.m j)) A.p B.p i

abbrev unphasedPair (A B : Site) (i : Bool) : Background .bare (PairedChambers A.m B.m i) :=
  unphased (pairedSites A B i)

def pairAt (s t : PhasedSite h) : Bool → PhasedSite h := by
  intro i
  refine ⟨PairedChambers s.piece t.piece i, ⟨(pairedSites s.site t.site i).p,
    both (X := fun j => (PairedChambers s.piece t.piece j).bd.X → Circle)
      s.ends.phase t.ends.phase i, ?_, ?_, ?_⟩⟩
  · cases i; exact s.ends.compatiblePhase; exact t.ends.compatiblePhase
  · cases i; exact s.ends.compactSupport; exact t.ends.compactSupport
  · cases i; exact s.ends.emptyDecidable; exact t.ends.emptyDecidable

abbrev paired (s t : PhasedSite h) (i : Bool) : Background h (PairedChambers s.piece t.piece i) :=
  site (pairAt s t i)

variable {A B C : Site}

def ordinaryUnary (f : UnaryPlacement A B) : Unary (unphased A) (unphased B) :=
  unphasedInsertion (fun _ => f.s)
    (fun _ _ h => (h (Subsingleton.elim ..)).elim)
    (fun a => f.obj (a ())) (fun a () => f.inner (a ()))
    (fun _ _ _ hy => f.outside _ _ (fun hm => hy (mem_iUnion.mpr ⟨(), hm⟩)))

private theorem out_two {X : Type} (R : Bool → Set X) :
    (⋃ i, R i)ᶜ ⊆ (R false ∪ R true)ᶜ :=
  compl_subset_compl.mpr (union_subset (subset_iUnion _ false) (subset_iUnion _ true))

def ordinaryBinary (f : BinaryPlacement A B C) : Insertion (unphasedPair A B) (unphased C) := by
  refine unphasedInsertion (both f.l f.r) ?_ (fun a => f.obj (a false) (a true)) ?_ ?_
  · rintro (_|_) (_|_) h
    · exact (h rfl).elim
    · exact f.disjointRanges
    · exact f.disjointRanges.symm
    · exact (h rfl).elim
  · exact fun a => both (f.innerL _ _) (f.innerR _ _)
  · exact fun _ _ => (f.outside _ _ _ _).mono (out_two _)

def phasedUnary (f : UnaryOp s t) : Unary (site s) (site t) where
  placements := (ordinaryUnary f.underlying).placements
  disjoint_ranges := (ordinaryUnary f.underlying).disjoint_ranges
  insertRaw := (ordinaryUnary f.underlying).insertRaw
  pull_insertRaw := (ordinaryUnary f.underlying).pull_insertRaw
  insertRaw_eq_off := (ordinaryUnary f.underlying).insertRaw_eq_off
  gauges _ := 1
  gaugeOn _ := .refl
  insert a := decoratedTangle (f.obj (basedTangle s (a ())))
  underlying_insert _ := rfl
  pull_insert a := fun
    | () => Field.ext (f.underlying.inner _) ((div_one _).trans (f.over _))
  insert_eq_off a b _ hx := by
    have h : _ := fun hm => hx (mem_iUnion.mpr ⟨(), hm⟩)
    exact Fiber.ext (f.underlying.outside _ _ h) (f.out (basedTangle s (a ()))
        (basedTangle s (b ())) h)

def phasedBinary (f : BinaryOp s t u) : Insertion (paired s t) (site u) where
  placements := (ordinaryBinary f.underlying).placements
  disjoint_ranges := (ordinaryBinary f.underlying).disjoint_ranges
  insertRaw := (ordinaryBinary f.underlying).insertRaw
  pull_insertRaw := (ordinaryBinary f.underlying).pull_insertRaw
  insertRaw_eq_off := (ordinaryBinary f.underlying).insertRaw_eq_off
  gauges _ := 1
  gaugeOn i := by cases i <;> exact .refl
  insert a := decoratedTangle (f.obj (basedTangle s (a false)) (basedTangle t (a true)))
  underlying_insert _ := rfl
  pull_insert a := both
    (Field.ext (f.underlying.innerL _ _) ((div_one _).trans (f.overL _ _)))
    (Field.ext (f.underlying.innerR _ _) ((div_one _).trans (f.overR _ _)))
  insert_eq_off a b _ hx :=
    let h := out_two _ hx
    Fiber.ext (f.underlying.outside _ _ _ _ h) (f.out _ _ _ _ h)

private theorem all_one {X : Type} (R : Unit → Set X) : (⋃ i, R i) ⊆ R () :=
  iUnion_subset fun | () => Subset.rfl

private theorem all_two {X : Type} (R : Bool → Set X) :
    (⋃ i, R i) ⊆ R false ∪ R true :=
  iUnion_subset (both subset_union_left subset_union_right)

def asOrdinaryUnary (A B : Site) (F : Unary (unphased A) (unphased B)) : UnaryPlacement A B where
  s := F.placements ()
  obj a := F.insertRaw (fun _ => a)
  inner a := F.pull_insertRaw (fun _ => a) ()
  outside a b := (F.insertRaw_eq_off (fun _ => a) (fun _ => b)).mono (compl_subset_compl.mpr (all_one _))

def asOrdinaryBinary (A B C : Site) (F : Insertion (unphasedPair A B) (unphased C)) :
    BinaryPlacement A B C where
  l := F.placements false
  r := F.placements true
  disjointRanges := F.disjoint_ranges (by decide)
  obj a b := F.insertRaw (both a b)
  innerL a b := F.pull_insertRaw (both a b) false
  innerR a b := F.pull_insertRaw (both a b) true
  outside a b c d := (F.insertRaw_eq_off (both a b) (both c d)).mono (compl_subset_compl.mpr (all_two _))

theorem both_eta {X : Bool → Sort v} (a : ∀ i, X i) :
    both (X := X) (a false) (a true) = a :=
  funext (both rfl rfl)

theorem ordinaryUnary_asOrdinaryUnary (A B : Site) (F : Unary (unphased A) (unphased B)) :
    ordinaryUnary (asOrdinaryUnary A B F) = F :=
  Insertion.unphased_ext (fun _ => rfl) rfl

theorem ordinaryBinary_asOrdinaryBinary (A B C : Site) (F : Insertion (unphasedPair A B)
      (unphased C)) :
    ordinaryBinary (asOrdinaryBinary A B C F) = F :=
  Insertion.unphased_ext (both rfl rfl)
    (funext fun a => congrArg F.insertRaw (both_eta a))

def transportPhase (s : PhasedSite h) (x : DecoratedTangle (site s)) (a : s.site.obj)
    (e : x.tangle = a) :
    PhaseData (s := s) a :=
  ⟨x.phase, e ▸ (basedTangle s x).compatiblePhase, (basedTangle s x).collar,
      (basedTangle s x).compactSupport⟩

def asPhasedUnary (s t : PhasedSite h) (F : Unary (site s) (site t)) (hg : F.gauges = 1) :
    UnaryOp s t where
  underlying := asOrdinaryUnary _ _ F.forget
  phaseData a := transportPhase t (F.insert (fun _ => decoratedTangle a)) _ (F.underlying_insert (fun _ => decoratedTangle a))
  «over» a := by
    have e := congrArg Field.phase (F.pull_insert (fun _ => decoratedTangle a) ())
    rw [hg] at e
    exact (div_one _).symm.trans e
  out a b _ hy := congrArg Fiber.phase (F.insert_eq_off (fun _ => decoratedTangle a) (fun _ => decoratedTangle b)
    ((compl_subset_compl.mpr (all_one _)) hy))

def asPhasedBinary (s t u : PhasedSite h) (F : Insertion (paired s t) (site u))
    (hg : F.gauges = 1) :
    BinaryOp s t u where
  underlying := asOrdinaryBinary _ _ _ F.forget
  phaseData a b := transportPhase u (F.insert (both (decoratedTangle a) (decoratedTangle b))) _
    ((F.underlying_insert (both (decoratedTangle a) (decoratedTangle b))).trans (congrArg F.insertRaw
      (show (fun i => (both (X := fun j => DecoratedTangle (paired s t j)) (decoratedTangle a) (decoratedTangle b) i).tangle) =
          both a.tangle b.tangle by funext i; cases i <;> rfl)))
  overL a b := by
    have e :=
      congrArg Field.phase (F.pull_insert (both (decoratedTangle a) (decoratedTangle b)) false)
    rw [hg] at e
    exact (div_one _).symm.trans e
  overR a b := by
    have e :=
      congrArg Field.phase (F.pull_insert (both (decoratedTangle a) (decoratedTangle b)) true)
    rw [hg] at e
    exact (div_one _).symm.trans e
  out a b c d _ hy := congrArg Fiber.phase (F.insert_eq_off (both (decoratedTangle a) (decoratedTangle b)) (both (decoratedTangle c) (decoratedTangle d))
    ((compl_subset_compl.mpr (all_two _)) hy))

theorem Insertion.cover_ext {ι : Type} {M : ι → Manifold.Collars.CollaredPiece 2}
    {b : ∀ i, Background h (M i)} {c : Background h N}
    {F G : Insertion b c} (he : F.forget = G.forget) (hg : F.gauges = G.gauges)
    (hu : ∀ a, (F.insert a).phase = (G.insert a).phase) : F = G := by
  have hr : F.insertRaw = G.insertRaw := by
    change F.forget.insertRaw = G.forget.insertRaw
    rw [he]
  refine Insertion.ext (fun i => congrArg (fun Z => (Z.placements i).f) he) hg hr
    (funext fun a => DecoratedTangle.ext (Field.ext ?_ (hu a)))
  change (F.insert a).tangle.w = (G.insert a).tangle.w
  rw [F.underlying_insert, G.underlying_insert, hr]

theorem phasedUnary_asPhasedUnary (s t : PhasedSite h) (F : Unary (site s) (site t))
    (hg : F.gauges = 1) :
    phasedUnary (asPhasedUnary s t F hg) = F :=
  Insertion.cover_ext (ordinaryUnary_asOrdinaryUnary _ _ _) hg.symm (fun _ => rfl)

theorem phasedBinary_asPhasedBinary (s t u : PhasedSite h) (F : Insertion (paired s t) (site u))
    (hg : F.gauges = 1) :
    phasedBinary (asPhasedBinary s t u F hg) = F :=
  Insertion.cover_ext (ordinaryBinary_asOrdinaryBinary s.site t.site u.site F.forget) hg.symm
    (fun a => congrArg (fun x => (F.insert x).phase) (both_eta a))

end

end OAI.Geometry.Skein.PhasedTangle
