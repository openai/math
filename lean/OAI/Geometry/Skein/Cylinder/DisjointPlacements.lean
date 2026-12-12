import OAI.Geometry.Skein.IntervalRescaling

/-!
A disjoint family of placements pushes marks and extends their phases to the ambient space. The
extended data agree with the background away from the images.
-/

namespace OAI.Geometry.Skein.Cylinder

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle

variable {k l m n : ℕ} {h : PhaseMode} {P : OpenManifold k} {Q : OpenManifold l} {s : Set P.X}
  {t : Set Q.X}
variable {ι : Type} {X : ι → Manifold.Collars.OrientedManifold 2}
  {Y Z : Manifold.Collars.OrientedManifold 2}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {D : Set E} {D' : Set F}

def PlacementFamily (P : OpenManifold k) (s : Set P.X) {G H : Manifold.Collars.OrientedManifold n}
    (f : P.X → Manifold.Collars.OrientedEmbedding G H) :=
  ∀ z : P.X × G.X, z.1 ∈ s →
    SmoothGermWithin (P.prod G.toOpenManifold) H.toOpenManifold (fun y => (f y.1).f y.2)
      (Prod.fst ⁻¹' s) z

def PlacementPiecewiseSmooth {G H : Manifold.Collars.OrientedManifold n}
    (f : D → Manifold.Collars.OrientedEmbedding G H) :=
  ∀ᶠ p in plotFilter D, PlacementFamily p.P p.s (fun x => f (p.r x))

section
variable {G H I : Manifold.Collars.OrientedManifold n}

theorem PlacementFamily.const (f : Manifold.Collars.OrientedEmbedding G H) :
    PlacementFamily P s (fun _ => f) :=
  fun z _ => (SmoothAt.comp (A := P.prod G.toOpenManifold) (B := G.toOpenManifold)
    (C := H.toOpenManifold) (f := Prod.snd) (g := f.f) (place_here f z.2).smoothAt smoothAt_snd).smoothGermWithin

theorem PlacementPiecewiseSmooth.const (f : Manifold.Collars.OrientedEmbedding G H) :
    PlacementPiecewiseSmooth (fun _ : D => f) :=
  .of_forall fun _ => .const f

theorem PlacementPiecewiseSmooth.reindex {f : D → Manifold.Collars.OrientedEmbedding G H}
    (hf : PlacementPiecewiseSmooth f)
    {r : D' → D} (hr : Topology.AffinePlot.IsPLMap r) : PlacementPiecewiseSmooth
      (fun x => f (r x)) :=
  (plotFilter_reindex hr).eventually hf

theorem PlacementFamily.split {f : P.X → Manifold.Collars.OrientedEmbedding G H}
    (hf : PlacementFamily P s f) :
    SmoothChangeOn (P.prod G.toOpenManifold) (P.prod H.toOpenManifold) (Prod.fst ⁻¹' s)
      (Prod.fst ⁻¹' s)
      (fun y => (y.1, (f y.1).f y.2)) :=
  ⟨fun _ => id, fun z hz => smoothAt_fst.smoothGermWithin.pair (hf z hz)⟩

theorem PlacementFamily.reparam {f : P.X → Manifold.Collars.OrientedEmbedding G H}
    (hf : PlacementFamily P s f)
    {r : Q.X → P.X} (hr : SmoothChangeOn Q P t s r) :
    PlacementFamily Q t (fun x => f (r x)) :=
  fun z hz =>
    let hp := hr.crossing G.toOpenManifold
    SmoothGermWithin.comp (A := Q.prod G.toOpenManifold) (B := P.prod G.toOpenManifold)
      (C := H.toOpenManifold) (f := prodMapLeft r) (g := fun y => (f y.1).f y.2) (x := z)
      (hf (prodMapLeft r z) (hp.maps hz)) (hp.smooth z hz) hz (hp.near _)

theorem PlacementFamily.thenP {f : P.X → Manifold.Collars.OrientedEmbedding G H}
    {g : P.X → Manifold.Collars.OrientedEmbedding H I}
    (hf : PlacementFamily P s f) (hg : PlacementFamily P s g) :
    PlacementFamily P s (fun x => (f x).comp (g x)) :=
  fun z hz =>
    SmoothGermWithin.comp (A := P.prod G.toOpenManifold) (B := P.prod H.toOpenManifold)
      (f := fun y : P.X × G.X => (y.1, (f y.1).f y.2))
      (g := fun y => (g y.1).f y.2) (x := z)
      (hg (z.1, (f z.1).f z.2) hz) (hf.split.smooth z hz) hz (hf.split.near _)

theorem PlacementPiecewiseSmooth.thenP {f : D → Manifold.Collars.OrientedEmbedding G H}
    {g : D → Manifold.Collars.OrientedEmbedding H I}
    (hf : PlacementPiecewiseSmooth f) (hg : PlacementPiecewiseSmooth g) :
    PlacementPiecewiseSmooth (fun x => (f x).comp (g x)) :=
  (Eventually.and hf hg).mono fun _ h => h.1.thenP h.2

end

structure DisjointPlacements (A : ι → Manifold.Collars.OrientedManifold n)
    (B : Manifold.Collars.OrientedManifold n) where
  e (i : ι) : Manifold.Collars.OrientedEmbedding (A i) B
  disjointImages : Pairwise fun i j => Disjoint (range (e i).f) (range (e j).f)

variable {A : ι → Manifold.Collars.OrientedManifold n} {B C : Manifold.Collars.OrientedManifold n}

abbrev DisjointPlacementsFamily (P : OpenManifold k) (s : Set P.X)
    (f : P.X → DisjointPlacements A B) :=
  ∀ i, PlacementFamily P s (fun p => (f p).e i)

abbrev DisjointPlacementsPiecewiseSmooth (f : D → DisjointPlacements A B) :=
  ∀ i, PlacementPiecewiseSmooth (fun p => (f p).e i)

theorem disjointPlacements_plotFilter [Finite ι] {f : D → DisjointPlacements A B} :
    DisjointPlacementsPiecewiseSmooth f ↔ ∀ᶠ p in plotFilter D, DisjointPlacementsFamily p.P p.s
      (fun x => f (p.r x)) :=
  eventually_all.symm

namespace DisjointPlacements

def single (e : Manifold.Collars.OrientedEmbedding B C) :
    DisjointPlacements (fun _ : Unit => B) C where
  e _ := e
  disjointImages := by intro _ _ h; exact (h rfl).elim

abbrev images (m : DisjointPlacements A B) := ⋃ i, range (m.e i).f

variable {α : Type}

open scoped Classical in
def spread (m : DisjointPlacements A B) (z : α) (a : ∀ i, (A i).X → α) (y : B.X) : α :=
  if h : ∃ i x, (m.e i).f x = y then a h.choose h.choose_spec.choose else z

theorem spread_read (m : DisjointPlacements A B) (z : α) (a : ∀ i, (A i).X → α) (i x) :
    m.spread z a ((m.e i).f x) = a i x := by
  have h : ∃ j y, (m.e j).f y = (m.e i).f x := ⟨i, x, rfl⟩
  rw [spread, dite_eq_left h]
  suffices ∀ j y, (m.e j).f y = (m.e i).f x → a j y = a i x from
    this _ _ h.choose_spec.choose_spec
  intro j y he
  have eq : i = j := by_contradiction fun ne =>
    disjoint_left.mp (m.disjointImages ne) ⟨x, rfl⟩ ⟨y, he⟩
  subst j
  cases (m.e i).inj he; rfl

theorem spread_off {m : DisjointPlacements A B} {y : B.X} (hy : y ∉ m.images) (z : α)
    (a : ∀ i, (A i).X → α) :
    m.spread z a y = z :=
  dite_eq_right (fun h => hy (mem_iUnion.mpr h))

def markPlacements (m : DisjointPlacements A B) : GaugedPlacements A B := ⟨m.e, m.disjointImages, 1⟩

def pushMarks (m : DisjointPlacements A B) (a : ∀ i, Field (A i).toOpenManifold) :
    Field B.toOpenManifold :=
  m.markPlacements.glueFields a 0

theorem pushMarks_read (m : DisjointPlacements A B) (a : ∀ i, Field (A i).toOpenManifold) (i) :
    gaugePull (A i).toOpenManifold (m.e i).f 1 (m.pushMarks a) = a i :=
  (m.markPlacements.extendsFields a 0).read i

theorem pushMarks_off {m : DisjointPlacements A B} {y : B.X} (hy : y ∉ m.images)
    (a : ∀ i, Field (A i).toOpenManifold) :
    m.pushMarks a y = 0 :=
  (m.markPlacements.extendsFields a 0).off hy

end DisjointPlacements

abbrev UniformAtInfinity {U : Type} [TopologicalSpace U] (P : OpenManifold k) (s : Set P.X)
    (R : P.X → U → Prop) :=
  ∀ᶠ y in cocompact U, ∀ p ∈ s, R p y

structure ControlledOffImage (P : OpenManifold k) (s : Set P.X)
    (f : P.X → DisjointPlacements A B) (R : P.X → B.X → Prop) : Prop where
  tail : UniformAtInfinity P s R
  off {p : P.X} {y : B.X} : y ∉ (f p).images →
    ∀ᶠ z in 𝓝[Prod.fst ⁻¹' s] (p, y), R z.1 z.2

theorem DisjointPlacementsFamily.controlledOffImage [Finite ι] [T2Space P.X]
    {f : P.X → DisjointPlacements A B}
    (hf : DisjointPlacementsFamily P s f) (hs : IsCompact s) (R : P.X → B.X → Prop)
    (off : ∀ p ∈ s, ∀ y ∉ (f p).images, R p y)
    (read : ∀ i, UniformAtInfinity P s (fun p x => R p (((f p).e i).f x))) :
    ControlledOffImage P s f R := by
  obtain ⟨K, hk, onK, offK⟩ := GaugedPlacements.fixed_off_image hs (fun p => (f p).markPlacements)
    (fun i z hz => (hf i z hz).continuous hz) R off read
  constructor
  · filter_upwards [(hk.image continuous_snd).compl_mem_cocompact] with y hy p hp
    exact offK p hp y (mt (mem_image_of_mem Prod.snd) hy)
  · intro p y hy
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (hk.isClosed.isOpen_compl.mem_nhds (mt (onK (p, y)) hy)), self_mem_nhdsWithin]
    exact fun z hz hp => offK _ hp _ hz

structure PhasedAt (h : PhaseMode) (P : OpenManifold k) (G : OpenManifold m) (s : Set P.X)
    (L : P.X → G.X → LocalPhases) (a : P.X → Field G) (z : P.X × G.X) : Prop where
  phaseCondition : FamilyCompatibleAt h P G s L a (Prod.fst ⁻¹' s) z
  reg : RegularAt (uncurry L) (Prod.fst ⁻¹' s) z
  bare : h = .bare → uncurry L z = 1

abbrev PhasedOn (h : PhaseMode) (P : OpenManifold k) (G : OpenManifold m) (s : Set P.X)
    (L : P.X → G.X → LocalPhases) (a : P.X → Field G) :=
  ∀ z : P.X × G.X, z.1 ∈ s → PhasedAt h P G s L a z

section
variable {G : OpenManifold m} {H : OpenManifold n} {z : P.X × G.X}
  {L : P.X → G.X → LocalPhases} {M : P.X → H.X → LocalPhases}
  {a : P.X → Field G} {b : P.X → Field H}

theorem PhasedOn.base (ha : PhasedOn h P G s L a) :
    RegularBackground h (uncurry L) (Prod.fst ⁻¹' s) :=
  ⟨fun _ hz => (ha _ hz).reg, fun he _ hz => (ha _ hz).bare he⟩

theorem PhasedOn.phaseCondition (ha : PhasedOn h P G s L a) :
    CompatibleFamily h P G s L a :=
  fun _ hz => (ha _ hz).phaseCondition

theorem PhasedOn.mk (hb : RegularBackground h (uncurry L) (Prod.fst ⁻¹' s))
    (ha : CompatibleFamily h P G s L a) : PhasedOn h P G s L a :=
  fun _ hz => ⟨ha _ hz, hb.reg _ hz, fun he => hb.unphased he hz⟩

theorem markedPoint_phased {G : OpenManifold 2} {d : P.X → Boundary h G}
    (hd : BoundaryFamilyOn P s d) :
    PhasedOn h P G s (fun p => (d p).phases) (fun p => (d p).field) :=
  PhasedOn.mk hd.regularBackground hd.compatible

theorem phased_zero : PhasedOn h P G s 1 0 :=
  PhasedOn.mk RegularBackground.one (CompatibleField.const (fun _ => compatible_zero))

theorem PhasedAt.congr {L' : P.X → G.X → LocalPhases} {a' : P.X → Field G}
    (ha : PhasedAt h P G s L a z) (hz : z.1 ∈ s)
    (eL : uncurry L =ᶠ[fiberNhds s z] uncurry L') (ea : uncurry a =ᶠ[fiberNhds s z] uncurry a') :
    PhasedAt h P G s L' a' z :=
  ⟨ha.phaseCondition.congr (area hz) eL ea, ha.reg.congr hz eL,
    fun he => (eL.eq_of_nhdsWithin hz).symm.trans (ha.bare he)⟩

theorem PhasedAt.pushforward {f : P.X × G.X → H.X} (ha : PhasedAt h P G s L a z)
    (hf : FiberwiseDiffeoAt P G H f s z)
    (eL : uncurry M ∘ «over» f = uncurry L)
    (ea : familyGaugePull G f 1 b = a) : PhasedAt h P H s M b («over» f z) := by
  refine ⟨compatibleAt_rise hf (area hf.mem) hf.map
    (L := L) (G := 1) (by rw [eL]; exact .refl) (ea ▸ ha.phaseCondition),?_,?_⟩

  · obtain ⟨g, hg, hl, hr⟩ := hf.inverse
    have e : «over» g («over» f z) = z := hl.eq_of_nhdsWithin hf.mem
    have hreg : RegularAt (uncurry M ∘ «over» f) (Prod.fst ⁻¹' s)
        («over» g («over» f z)) := by rw [eL,e]; exact ha.reg
    exact (hreg.comp hg.tendsto_fiberNhds).congr hg.mem (hr.mono fun _ hy => congrArg _ hy)
  · exact fun he => (congrFun eL z).trans (ha.bare he)

end

theorem PlacementFamily.fiber {f : P.X → Manifold.Collars.OrientedEmbedding B C}
    (hf : PlacementFamily P s f)
    {z : P.X × B.X} (hz : z.1 ∈ s) :
    FiberwiseDiffeoAt P B.toOpenManifold C.toOpenManifold (fun y => (f y.1).f y.2) s z :=
  ⟨hz, hf z hz, place_here (f z.1) z.2⟩

theorem DisjointPlacementsFamily.phased [Finite ι] [T2Space P.X] {f : P.X → DisjointPlacements A B}
    {L : P.X → ∀ i, (A i).X → LocalPhases}
    {a : P.X → ∀ i, Field (A i).toOpenManifold}
    (hf : DisjointPlacementsFamily P s f) (hs : IsCompact s)
    (ha : ∀ i, PhasedOn h P (A i).toOpenManifold s (fun p => L p i) (fun p => a p i))
    (small : ∀ i, UniformAtInfinity P s (fun p x => L p i x = 1 ∧ a p i x = 0)) :
    let M p := (f p).spread 1 (L p)
    let b p := (f p).pushMarks (a p)
    PhasedOn h P B.toOpenManifold s M b ∧ UniformAtInfinity P s (fun p y => M p y = 1 ∧ b p y =
        0) := by
  intro M b
  have hg : ControlledOffImage P s f (fun p y => M p y = 1 ∧ b p y = 0) := by
    refine hf.controlledOffImage hs _ (fun p _ _ he =>
      ⟨DisjointPlacements.spread_off he .., DisjointPlacements.pushMarks_off he _⟩) fun i =>
        (small i).mono fun x hx p hp => ⟨((f p).spread_read ..).trans (hx p hp).1, ?_⟩
    change (f p).pushMarks (a p) _ = (0 : Field B.toOpenManifold) (((f p).e i).f x)
    rw [← gaugePull_cancel (g := 1) (place_here ((f p).e i) x).bij.2, gaugePull_zero,
        DisjointPlacements.pushMarks_read]
    exact (hx p hp).2
  refine ⟨?_, hg.tail⟩
  rintro ⟨p, y⟩ hp
  by_cases he : y ∈ (f p).images
  · obtain ⟨i, x, rfl⟩ := mem_iUnion.mp he
    exact (ha i (p, x) hp).pushforward ((hf i).fiber hp)
      (funext fun _ => DisjointPlacements.spread_read ..) (funext fun _ => DisjointPlacements.pushMarks_read ..)
  · exact (phased_zero _ hp).congr hp
      ((hg.off he).mono fun _ h => h.1.symm) ((hg.off he).mono fun _ h => h.2.symm)

abbrev Endpoint (h : PhaseMode) (Y : Manifold.Collars.OrientedManifold 2) :=
  Boundary h Y.toOpenManifold

theorem PhasedOn.mkMarkedPoint {G : OpenManifold 2} [T2Space G.X]
    {L : P.X → G.X → LocalPhases} {a : P.X → Field G}
    (ha : PhasedOn h P G s L a)
    (small : UniformAtInfinity P s (fun p y => L p y = 1 ∧ a p y = 0)) (p : P.X) (hp : p ∈ s) :
    ∃ z : Boundary h G, z.field = a p ∧ z.phases = L p := by
  have hb : RegularBackground h (L p) univ := ha.base.comp (f := fun x => (p, x))
    (continuous_const.prodMk continuous_id).continuousOn (fun _ _ => hp)
  have hg : CompatibleField h G (L p) (a p) := fun x =>
    (ha.phaseCondition (p, x) hp).fiberwise hp (.of_forall fun _ => hp)
  obtain ⟨K, hk, ho⟩ := mem_cocompact.mp small
  have hc : IsCompact (TangleCategory.support (a p).frame) := by
    refine hk.of_isClosed_subset (closed_of_regularFrameAt (fun x => (hg x).regularFrame)) ?_
    intro x hx
    by_contra hn
    exact hx (congrArg Fiber.frame (ho hn p hp).2)
  obtain ⟨z, he⟩ := mk_spot (fun x => (hg x).regularFrame) hc
  have eq : makeField z.w (a p).phase = a p := by rw [he]
  exact ⟨⟨z, (a p).phase, L p, hb, eq ▸ hg, by
    rw [eq]; exact small.mono fun _ hx => hx p hp⟩, eq, rfl⟩

namespace DisjointPlacements

private theorem mkEndpoint [Finite ι] (m : DisjointPlacements X Y) (d : ∀ i, Endpoint h (X i)) :
    ∃ z : Endpoint h Y, z.field = m.pushMarks (fun i => (d i).field) ∧
      z.phases = m.spread 1 (fun i => (d i).phases) := by
  obtain ⟨ha, hb⟩ := DisjointPlacementsFamily.phased (P := R) (s := {(0 : ℝ)}) (f := fun _ => m)
    (fun _ => PlacementFamily.const _) isCompact_singleton
    (L := fun _ i => (d i).phases) (a := fun _ i => (d i).field)
    (fun _ => markedPoint_phased (BoundaryFamilyOn.const _))
    (fun _ => (BoundaryFamilyOn.const _).trivialAtInfinity)
  exact ha.mkMarkedPoint hb _ rfl

abbrev Points (Y : Manifold.Collars.OrientedManifold 2) := FramedPoints Y.toOpenManifold

structure Sets (m : DisjointPlacements X Y) (p : ∀ i, Points (X i)) (q : Points Y) : Prop where
  read (i) : pullFrame (X i).toOpenManifold (m.e i).f q.w = (p i).w
  off {y} : y ∉ m.images → q.w y = 0

theorem sets_unique {m : DisjointPlacements X Y} {p : ∀ i, Points (X i)} {q q' : Points Y}
    (h : m.Sets p q) (h' : m.Sets p q') : q = q' := by
  refine spot_ext (funext fun y => ?_)
  by_cases he : y ∈ m.images
  · obtain ⟨i, x, rfl⟩ := mem_iUnion.mp he
    rw [← (place_here (m.e i) x).cancel, h.read, h'.read]
  · exact (h.off he).trans (h'.off he).symm

private theorem sets_pushMarks {m : DisjointPlacements X Y} {d : ∀ i, Endpoint h (X i)}
    {z : Endpoint h Y}
    (hz : z.field = m.pushMarks (fun i => (d i).field)) :
    m.Sets (fun i => (d i).points) z.points := by
  refine ⟨fun i => ?_, fun {y} hy => ?_⟩
  · exact congrArg Field.frame (show gaugePull (X i).toOpenManifold (m.e i).f 1 z.field =
        (d i).field by
      rw [hz, pushMarks_read])
  · exact congrArg Fiber.frame ((congrFun hz y).trans (pushMarks_off hy _))

variable [Finite ι]

def conf (m : DisjointPlacements X Y) (p : ∀ i, Points (X i)) : Points Y :=
  (m.mkEndpoint (fun i => unphasedBoundary (p i))).choose.points

theorem sets (m : DisjointPlacements X Y) (p : ∀ i, Points (X i)) :
    m.Sets p (m.conf p) :=
  sets_pushMarks (m.mkEndpoint (fun i => unphasedBoundary (p i))).choose_spec.1

def extendPhase (m : DisjointPlacements A B) (h : PhaseMode) {α : Type} [One α]
    (a : ∀ i, (A i).X → α) :
    B.X → α :=
  match h with
  | .bare => 1
  | .lifted => m.spread 1 a

private theorem allEndpoint (m : DisjointPlacements X Y) (d : ∀ i, Endpoint h (X i)) :
    ∃ z : Endpoint h Y, z.field = m.pushMarks (fun i => (d i).field) ∧
      z.phases = m.spread 1 (fun i => (d i).phases) ∧
      z.points = m.conf (fun i => (d i).points) ∧
      z.phase = m.extendPhase h (fun i => (d i).phase) ∧ z.phases = m.extendPhase h
        (fun i => (d i).phases) := by
  obtain ⟨z, hp, hL⟩ := m.mkEndpoint d
  refine ⟨z, hp, hL, sets_unique (sets_pushMarks hp) (sets ..), ?_⟩
  cases h
  · exact ⟨z.u_one, z.phases_one⟩
  · refine ⟨funext fun y => ?_, hL⟩
    by_cases he : y ∈ m.images
    · obtain ⟨i, x, rfl⟩ := mem_iUnion.mp he
      rw [extendPhase, spread_read]
      have e : gaugePull (X i).toOpenManifold (m.e i).f 1 z.field = (d i).field := by rw [hp, pushMarks_read]
      rw [← div_one (z.phase _)]
      exact congrArg Fiber.phase (congrFun e x)
    · rw [extendPhase, spread_off he]
      exact congrArg Fiber.phase ((congrFun hp y).trans (pushMarks_off he _))

def markedPoint (m : DisjointPlacements X Y) (d : ∀ i, Endpoint h (X i)) : Endpoint h Y where
  points := m.conf (fun i => (d i).points)
  phase := m.extendPhase h (fun i => (d i).phase)
  phases := m.extendPhase h (fun i => (d i).phases)
  regularBackground := by
    obtain ⟨z, _, _, _, _, e⟩ := m.allEndpoint d
    rw [← e]; exact z.regularBackground
  compatible := by
    obtain ⟨z, _, _, e, f, g⟩ := m.allEndpoint d
    rw [← e, ← f, ← g]; exact z.compatible
  trivialAtInfinity := by
    obtain ⟨z, _, _, e, f, g⟩ := m.allEndpoint d
    rw [← e, ← f, ← g]; exact z.trivialAtInfinity

theorem markedPoint_eqs (m : DisjointPlacements X Y) (d : ∀ i, Endpoint h (X i)) :
    (m.markedPoint d).field = m.pushMarks (fun i => (d i).field) ∧
    (m.markedPoint d).phases = m.spread 1 (fun i => (d i).phases) := by
  obtain ⟨z, hp, hL, e, f, g⟩ := m.allEndpoint d
  have : z = m.markedPoint d := Boundary.ext (Field.ext (congrArg FramedPoints.w e) f) g
  rw [← this]; exact ⟨hp, hL⟩

theorem markedPoint_read (m : DisjointPlacements X Y) (d : ∀ i, Endpoint h (X i)) (i) :
    gaugePull (X i).toOpenManifold (m.e i).f 1 (m.markedPoint d).field = (d i).field := by
  rw [(markedPoint_eqs m d).1, pushMarks_read]

theorem markedPoint_off {m : DisjointPlacements X Y} (d : ∀ i, Endpoint h (X i)) {y : Y.X}
    (hy : y ∉ m.images) :
    (m.markedPoint d).field y = 0 ∧ (m.markedPoint d).phases y = 1 := by
  rw [(markedPoint_eqs m d).1, (markedPoint_eqs m d).2, pushMarks_off hy, spread_off hy]
  exact ⟨rfl, rfl⟩

end DisjointPlacements

variable [Finite ι]

theorem DisjointPlacementsFamily.markedPoint [T2Space P.X] {f : P.X → DisjointPlacements X Y}
    {d : P.X → ∀ i, Endpoint h (X i)}
    (hf : DisjointPlacementsFamily P s f) (hs : IsCompact s)
    (hd : ∀ i, BoundaryFamilyOn P s (fun p => d p i)) :
    BoundaryFamilyOn P s (fun p => (f p).markedPoint (d p)) := by
  let M p := ((f p).markedPoint (d p)).phases
  let a p := ((f p).markedPoint (d p)).field
  suffices PhasedOn h P Y.toOpenManifold s M a ∧
      UniformAtInfinity P s (fun p y => M p y = 1 ∧ a p y = 0) from
    ⟨this.1.base, this.1.phaseCondition, this.2⟩
  have eM : M = _ := funext fun p => ((f p).markedPoint_eqs (d p)).2
  have ea : a = _ := funext fun p => ((f p).markedPoint_eqs (d p)).1
  rw [eM, ea]
  exact hf.phased hs (fun i => markedPoint_phased (hd i)) (fun i => (hd i).trivialAtInfinity)

theorem DisjointPlacementsPiecewiseSmooth.markedPoint {f : D → DisjointPlacements X Y}
    {d : D → ∀ i, Endpoint h (X i)}
    (hf : DisjointPlacementsPiecewiseSmooth f) (hd : ∀ i, BoundaryPlot (fun p => d p i)) :
    BoundaryPlot (fun p => (f p).markedPoint (d p)) := by
  rw [markedPoint_plotFilter]
  filter_upwards [disjointPlacements_plotFilter.mp hf, eventually_all.mpr
      (fun i => markedPoint_plotFilter.mp (hd i))]
    with p f d
  exact f.markedPoint p.cp d

end

end OAI.Geometry.Skein.Cylinder
