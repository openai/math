import OAI.Geometry.Skein.PhasedTangle.UnaryAndBinary

/-!
Gauged placements glue fields from disjoint components and extend tangle insertions by empty inputs.
-/

namespace OAI.Geometry.Skein.PhasedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing OAI.Topology.HermitianLine FramedFamily

variable {k l m n : ℕ} {h : PhaseMode}

variable {ι : Type} {M : ι → Manifold.Collars.OrientedManifold n}
  {N : Manifold.Collars.OrientedManifold n}

structure GaugedPlacements (M : ι → Manifold.Collars.OrientedManifold n)
    (N : Manifold.Collars.OrientedManifold n) where
  placements (i : ι) : Manifold.Collars.OrientedEmbedding (M i) N
  disjoint_ranges : Pairwise fun i j => Disjoint (range (placements i).f) (range (placements j).f)
  gauges (i : ι) : (M i).X → Circle

namespace GaugedPlacements

abbrev image (A : GaugedPlacements M N) := ⋃ i, range (A.placements i).f

abbrev PullsBack (A : GaugedPlacements M N) (a : ∀ i, Field (M i).toOpenManifold)
    (b : Field N.toOpenManifold) :
    Prop :=
  ∀ i, gaugePull (M i).toOpenManifold (A.placements i).f (A.gauges i) b = a i

structure ExtendsFields (A : GaugedPlacements M N)
    (a : ∀ i, Field (M i).toOpenManifold) (b₀ b : Field N.toOpenManifold) : Prop where
  read : A.PullsBack a b
  off : EqOn b b₀ A.imageᶜ

variable {A : GaugedPlacements M N} {a a' : ∀ i, Field (M i).toOpenManifold}
  {b₀ b b' : Field N.toOpenManifold}

theorem PullsBack.eq_at (ha : A.PullsBack a b) (ha' : A.PullsBack a' b') (i) (x) :
    b ((A.placements i).f x) = b' ((A.placements i).f x) ↔ a i x = a' i x := by
  rw [← gaugePull_cancel (g := A.gauges i) (place_here (A.placements i) x).bij.2, ha, ha']

theorem PullsBack.unique (ha : A.PullsBack a b) (ha' : A.PullsBack a b') (ho : EqOn b b' A.imageᶜ) :
    b = b' := by
  funext y
  by_cases hy : y ∈ A.image
  · obtain ⟨i, x, rfl⟩ := mem_iUnion.mp hy
    exact (ha.eq_at ha' i x).mpr rfl
  · exact ho hy

theorem ExtendsFields.unique (h : A.ExtendsFields a b₀ b) (h' : A.ExtendsFields a b₀ b') : b = b' :=
  h.read.unique h'.read (h.off.trans h'.off.symm)

private def pushForward (A : GaugedPlacements M N) (a : ∀ i, Field (M i).toOpenManifold)
    (i : ι) (x : (M i).X) : Fiber N.toOpenManifold :=
  let f := (place_here (A.placements i) x).inv
  gaugePull N.toOpenManifold f (A.gauges i ∘ f)⁻¹ (a i) ((A.placements i).f x)

open scoped Classical in
def glueFields (A : GaugedPlacements M N) (a : ∀ i, Field (M i).toOpenManifold)
    (b₀ : Field N.toOpenManifold) : Field N.toOpenManifold :=
  fun y => if h : ∃ i x, (A.placements i).f x = y then
    A.pushForward a h.choose h.choose_spec.choose
  else b₀ y

theorem extendsFields (A : GaugedPlacements M N) (a : ∀ i, Field (M i).toOpenManifold)
    (b₀ : Field N.toOpenManifold) :
    A.ExtendsFields a b₀ (A.glueFields a b₀) := by
  classical
  refine ⟨?_, fun _ hy => dite_eq_right (fun h => hy (mem_iUnion.mpr h))⟩
  intro i
  funext x
  have hn := place_here (A.placements i) x
  apply (gaugePull_inverse hn hn.left).mpr
  have h : ∃ j y, (A.placements j).f y = (A.placements i).f x := ⟨i, x, rfl⟩
  rw [glueFields, dite_eq_left h]
  suffices ∀ j y, (A.placements j).f y =
      (A.placements i).f x → A.pushForward a i x = A.pushForward a j y from
    this _ _ h.choose_spec.choose_spec
  intro j y he
  have eq : i = j := by_contradiction fun ne =>
    disjoint_left.mp (A.disjoint_ranges ne) ⟨x, rfl⟩ ⟨y, he⟩
  subst j
  cases (A.placements i).inj he
  rfl

/-- Compact control for disjoint operations, independent of gluing formula. A predicate on
output space holds off moving compact if it holds off moving interiors and off input
compacts on images. -/
theorem fixed_off_image [Finite ι] {P : Type} [TopologicalSpace P]
    {s : Set P} (hs : IsCompact s) (A : P → GaugedPlacements M N)
    (hc : ∀ i, ContinuousOn (fun z : P × (M i).X => ((A z.1).placements i).f z.2) (Prod.fst ⁻¹' s))
    (p : P → N.X → Prop)
    (off : ∀ q ∈ s, ∀ y ∉ (A q).image, p q y)
    (inside : ∀ i, ∀ᶠ x in cocompact (M i).X, ∀ q ∈ s, p q (((A q).placements i).f x)) :
    ∃ K : Set (P × N.X), IsCompact K ∧
      (∀ z ∈ K, z.2 ∈ (A z.1).image) ∧
      (∀ q ∈ s, ∀ y, (q, y) ∉ K → p q y) := by
  choose K hk hi using fun i => mem_cocompact.mp (inside i)
  let F i (z : P × (M i).X) := (z.1, ((A z.1).placements i).f z.2)
  refine ⟨⋃ i, F i '' (s ×ˢ K i), isCompact_iUnion fun i =>
    (hs.prod (hk i)).image_of_continuousOn
      (continuousOn_fst.prodMk ((hc i).mono (fun _ h => h.1))), ?_, ?_⟩
  · intro z hz
    obtain ⟨i, w, _, rfl⟩ := mem_iUnion.mp hz
    exact mem_iUnion.mpr ⟨i, w.2, rfl⟩
  · intro q hq y hy
    by_cases e : y ∈ (A q).image
    · obtain ⟨i, x, rfl⟩ := mem_iUnion.mp e
      have he : x ∉ K i := fun hx => hy (mem_iUnion.mpr ⟨i, (q, x), ⟨hq, hx⟩, rfl⟩)
      exact hi i he q hq
    exact off q hq y e

abbrev SmoothFamily (P : OpenManifold k) (s : Set P.X) (A : P.X → GaugedPlacements M N) :=
  ∀ i (z : P.X × (M i).X), z.1 ∈ s →
    SmoothGermWithin (P.prod (M i).toOpenManifold) N.toOpenManifold
      (fun y => ((A y.1).placements i).f y.2) (Prod.fst ⁻¹' s) z

variable {P : OpenManifold k} {s : Set P.X}

abbrev GaugeFamilyOn (h : PhaseMode) (P : OpenManifold k) (s : Set P.X)
    (A : P.X → GaugedPlacements M N) (L : P.X → ∀ i, (M i).X → LocalPhases) (T : P.X → N.X →
        LocalPhases) :=
  ∀ i, GaugeOn h
    (fun z : P.X × (M i).X => L z.1 i z.2)
    (fun z => T z.1 (((A z.1).placements i).f z.2))
    (fun z => (A z.1).gauges i z.2) (Prod.fst ⁻¹' s)

theorem compatibleFamily_change [Finite ι] [T2Space P.X] (hs : IsCompact s)
    {A : P.X → GaugedPlacements M N}
    {L : P.X → ∀ i, (M i).X → LocalPhases} {T : P.X → N.X → LocalPhases}
    {a a₀ : P.X → ∀ i, Field (M i).toOpenManifold} {b b₀ : P.X → Field N.toOpenManifold}
    (hc : SmoothFamily P s A) (hg : GaugeFamilyOn h P s A L T)
    (ha₀ : ∀ p, (A p).PullsBack (a₀ p) (b₀ p))
    (hb : ∀ p, (A p).ExtendsFields (a p) (b₀ p) (b p))
    (hg₀ : CompatibleFamily h P N.toOpenManifold s T b₀)
    (hd : ∀ i, ∀ᶠ x in cocompact (M i).X, ∀ p ∈ s, a p i x = a₀ p i x)
    (ha : ∀ i, CompatibleFamily h P (M i).toOpenManifold s (fun p => L p i) (fun p => a p i)) :
    (∀ᶠ y in cocompact N.X, ∀ p ∈ s, b p y = b₀ p y) ∧
      CompatibleFamily h P N.toOpenManifold s T b := by
  obtain ⟨K, hk, hi, ho⟩ := fixed_off_image hs A
    (fun i z hz => (hc i z hz).continuous hz) (fun p y => b p y = b₀ p y)
    (fun p _ _ he => (hb p).off he)
    (fun i => (hd i).mono fun x hx p hp =>
      ((hb p).read.eq_at (ha₀ p) i x).mpr (hx p hp))
  constructor
  · filter_upwards [(hk.image continuous_snd).compl_mem_cocompact] with y hy p hp
    exact ho p hp y (mt (mem_image_of_mem Prod.snd) hy)
  rintro ⟨p, y⟩ hp
  by_cases e : y ∈ (A p).image
  · obtain ⟨i, x, rfl⟩ := mem_iUnion.mp e
    let F (z : P.X × (M i).X) := ((A z.1).placements i).f z.2
    let G (z : P.X × (M i).X) := (A z.1).gauges i z.2
    have hf : FiberwiseDiffeoAt P (M i).toOpenManifold N.toOpenManifold F s (p, x) :=
      ⟨hp, hc i _ hp, place_here ((A p).placements i) x⟩
    refine compatibleAt_rise (L := fun p => L p i) (G := G) hf (area hp) hf.map
      ((hg i).loc (x := (p, x)) hp) ?_
    rw [show familyGaugePull (M i).toOpenManifold F G b = (fun p => a p i) from
      funext fun p => (hb p).read i]
    exact ha i _ hp
  · apply (hg₀ (p, y) hp).congr (area hp) (.refl ..)
    have ne : (p, y) ∉ K := mt (hi _) e
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hk.isClosed.isOpen_compl.mem_nhds ne),
      self_mem_nhdsWithin] with z he hz
    exact (ho _ hz _ he).symm

theorem SmoothFamily.const (A : GaugedPlacements M N) : SmoothFamily P s (fun _ => A) :=
  fun i z _ =>
    (SmoothAt.comp (A := P.prod (M i).toOpenManifold) (B := (M i).toOpenManifold)
      (C := N.toOpenManifold) (f := Prod.snd) (g := (A.placements i).f)
      (place_here (A.placements i) z.2).smoothAt smoothAt_snd).smoothGermWithin

theorem compatible_change [Finite ι]
    {L : ∀ i, (M i).X → LocalPhases} {T : N.X → LocalPhases}
    (hg : ∀ i, GaugeOn h (L i) (T ∘ (A.placements i).f) (A.gauges i) univ)
    (ha₀ : A.PullsBack a' b₀) (hb : A.ExtendsFields a b₀ b)
    (hg₀ : CompatibleField h N.toOpenManifold T b₀)
    (hd : ∀ i, a i =ᶠ[cocompact _] a' i)
    (ha : ∀ i, CompatibleField h (M i).toOpenManifold (L i) (a i)) :
    b =ᶠ[cocompact _] b₀ ∧ CompatibleField h N.toOpenManifold T b := by
  obtain ⟨ho, hi⟩ := compatibleFamily_change (P := R) (s := {(0 : ℝ)})
    (L := fun _ => L) (T := fun _ => T)
    isCompact_singleton (.const A)
    (fun i => (hg i).comp continuous_snd.continuousOn (mapsTo_univ ..))
    (a := fun _ => a) (a₀ := fun _ => a') (b := fun _ => b) (b₀ := fun _ => b₀)
    (fun _ => ha₀) (fun _ => hb) hg₀.const
    (fun i => (hd i).mono fun _ hx _ _ => hx) (fun i => (ha i).const)
  exact ⟨ho.mono fun _ hx => hx _ rfl, fun x =>
    (hi (_, x) rfl).fiberwise rfl (.of_forall fun _ => rfl)⟩

end GaugedPlacements

end

end OAI.Geometry.Skein.PhasedTangle

namespace OAI.Geometry.Skein.PhasedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing OAI.Topology.HermitianLine FramedFamily

variable {k l m n : ℕ} {h : PhaseMode}

section
variable {A : OpenManifold n} {L M : A.X → LocalPhases} {a b : Field A}

theorem gauge_compatible (ha : CompatibleField h A L a) (hb : CompatibleField h A M b)
    (e : a.frame = b.frame) :
    GaugeOn h L M (b.phase / a.phase) univ where
  unphased p x _ := by rw [Pi.div_apply,(hb x).unphased p,(ha x).unphased p,div_one]; rfl
  phased p x _ := by
    have H := ((hb x).phased p).div ((ha x).phased p)
    rwa [e, mul_div_mul_right_eq_div] at H

variable {P : OpenManifold k} {s : Set P.X}

theorem gauge_compatibleFamily {a b : P.X → Field A} {L M : P.X → A.X → LocalPhases}
    (ha : CompatibleFamily h P A s L a) (hb : CompatibleFamily h P A s M b)
    (e : (fun p => (a p).frame) = (fun p => (b p).frame)) :
    GaugeOn h (uncurry L) (uncurry M)
      (fun z => (b z.1).phase z.2 / (a z.1).phase z.2) (Prod.fst ⁻¹' s) where
  unphased p z hz := by simp only [(hb z hz).unphased p,(ha z hz).unphased p,div_one]; rfl
  phased p z hz := by
    have H := ((hb z hz).phased p).div ((ha z hz).phased p)
    rwa [e, mul_div_mul_right_eq_div] at H

end

variable {ι : Type} {M : ι → Manifold.Collars.CollaredPiece 2}
  {N : Manifold.Collars.CollaredPiece 2}
variable {b : ∀ i, Background h (M i)} {c : Background h N}

abbrev InteriorPlacements (M : ι → Manifold.Collars.CollaredPiece 2)
    (N : Manifold.Collars.CollaredPiece 2) :=
  GaugedPlacements (fun i => (M i).inside) N.inside

abbrev Insertion.interiorPlacements (F : Insertion b c) : InteriorPlacements M N :=
  ⟨F.placements, F.disjoint_ranges, F.gauges⟩

theorem Insertion.gauges_eq_ratio (F : Insertion b c) (a : ∀ i, DecoratedTangle (b i)) (i : ι) (x) :
    F.gauges i x = (F.insert a).phase ((F.placements i).f x) / (a i).phase x := by
  have h : (F.insert a).phase ((F.placements i).f x) / F.gauges i x = (a i).phase x :=
    congrArg Fiber.phase (congrFun (F.pull_insert a i) x)
  rw [← h, div_div_cancel]

theorem Insertion.interiorPlacements_ext {F G : Insertion b c} (he : F.placements = G.placements)
    (a : ∀ i, DecoratedTangle (b i)) (ha : F.insert a = G.insert a) :
    F.interiorPlacements = G.interiorPlacements := by
  have hg : F.gauges = G.gauges := by
    funext i x; rw [F.gauges_eq_ratio a, G.gauges_eq_ratio a, he, ha]
  cases F; cases G; cases he; cases hg; rfl

theorem GaugedPlacements.frame_unique {A : InteriorPlacements M N} {w w' : Frame (Inner N)}
    (hr : ∀ i, pullFrame (Inner (M i)) (A.placements i).f w = pullFrame (Inner (M i))
        (A.placements i).f w')
    (ho : EqOn w w' A.imageᶜ) :
    w = w' := by
  funext y
  by_cases e : y ∈ A.image
  · obtain ⟨i, x, rfl⟩ := mem_iUnion.mp e
    exact (place_here (A.placements i) x).cancel.mp (congrFun (hr i) x)
  exact ho e

theorem Insertion.undecorated_ext {F G : Insertion b c} (he : F.placements = G.placements)
    (a : ∀ i, Undecorated (b i)) (ha : F.insertRaw a = G.insertRaw a) :
    F.insertRaw = G.insertRaw := by
  funext a'
  apply tangle_ext
  refine GaugedPlacements.frame_unique (A := F.interiorPlacements) (fun i => ?_) ?_
  · change pullFrame _ (F.placements i).f _ = pullFrame _ (F.placements i).f _
    rw [F.pull_insertRaw, he, G.pull_insertRaw]
  · refine (F.insertRaw_eq_off a' a).trans ?_
    rw [ha, he]
    exact G.insertRaw_eq_off a a'

theorem Insertion.insertionSample_ext {F G : Insertion b c} (he : F.placements = G.placements)
    (a : ∀ i, DecoratedTangle (b i)) (ha : F.insert a = G.insert a) : F = G := by
  have eb := Insertion.interiorPlacements_ext he a ha
  refine Insertion.ext (by rw [he]; intros; rfl) (congrArg GaugedPlacements.gauges eb)
    (Insertion.undecorated_ext he (fun i => (a i).tangle) ?_) ?_
  · rw [← F.underlying_insert, ← G.underlying_insert, ha]
  · funext a'
    have hr : F.interiorPlacements.PullsBack (fun i => (a' i).field) (F.insert a').field :=
      F.pull_insert a'
    refine DecoratedTangle.ext (hr.unique ?_ ((F.insert_eq_off a' a).trans ?_))
    · rw [eb]; exact G.pull_insert a'
    · rw [ha, he]; exact G.insert_eq_off a a'

structure InsertionSample (b : ∀ i, Background h (M i)) (c : Background h N) where
  placements (i : ι) : Manifold.Collars.OrientedEmbedding (M i).inside N.inside
  disjoint_ranges : Pairwise fun i j => Disjoint (range (placements i).f) (range (placements j).f)
  inputs : ∀ i, DecoratedTangle (b i)
  output : DecoratedTangle c
  frame (i) : pullFrame (Inner (M i)) (placements i).f output.tangle.w = (inputs i).tangle.w

namespace InsertionSample
variable (S : InsertionSample b c)

def interiorPlacements : InteriorPlacements M N :=
  ⟨S.placements, S.disjoint_ranges, fun i => (S.output.phase ∘ (S.placements i).f) /
      (S.inputs i).phase⟩

theorem pullsBack : S.interiorPlacements.PullsBack (fun i => (S.inputs i).field) S.output.field :=
  fun i => Field.ext (S.frame i) (div_div_cancel _ _)

theorem gauge (i : ι) :
    GaugeOn h (b i).phases (c.phases ∘ (S.placements i).f) (S.interiorPlacements.gauges i)
      univ := by
  let a := gaugePull (Inner (M i)) (S.placements i).f 1 S.output.field
  have hg : CompatibleField h (Inner (M i)) (c.phases ∘ (S.placements i).f) a := by
    intro x
    have hf := place_here (S.placements i) x
    exact (S.output.compatible _).pull hf.smoothAt (.of_forall fun _ => trivial) .refl
      (fun he => ((S.output.compatible _).regularFrame.surjective he).comp hf.bij.2)
  have h := gauge_compatible (S.inputs i).compatible hg (S.frame i).symm
  rw [show a.phase = S.output.phase ∘ (S.placements i).f from div_one _] at h
  exact h

def forget : InsertionSample (fun i => (b i).forget) c.forget :=
  ⟨S.placements, S.disjoint_ranges, fun i => (S.inputs i).forget, S.output.forget, S.frame⟩

variable [Finite ι]

private theorem exists_new (a : ∀ i, DecoratedTangle (b i)) :
    ∃ z : DecoratedTangle c, S.interiorPlacements.ExtendsFields (fun i => (a i).field)
      S.output.field z.field := by
  have hp := S.interiorPlacements.extendsFields (fun i => (a i).field) S.output.field
  obtain ⟨he, hg⟩ := GaugedPlacements.compatible_change S.gauge S.pullsBack hp S.output.compatible
    (fun i => (a i).agree _) (fun i => (a i).compatible)
  exact ⟨realizeNear hg S.output he, hp⟩

def newDecoratedTangle (a : ∀ i, DecoratedTangle (b i)) := (S.exists_new a).choose

theorem extendsFields (a : ∀ i, DecoratedTangle (b i)) :
    S.interiorPlacements.ExtendsFields (fun i => (a i).field) S.output.field
      (S.newDecoratedTangle a).field :=
  (S.exists_new a).choose_spec

def newUndecorated (a : ∀ i, Undecorated (b i)) : Undecorated c :=
  (S.forget.newDecoratedTangle (fun i => unphasedDecoratedTangle _ (a i))).tangle

theorem readUndecorated (a : ∀ i, Undecorated (b i)) (i : ι) :
    pullFrame (Inner (M i)) (S.placements i).f (S.newUndecorated a).w = (a i).w :=
  congrArg Field.frame ((S.forget.extendsFields (fun i => unphasedDecoratedTangle _ (a i))).read i)

theorem offUndecorated (a : ∀ i, Undecorated (b i)) :
    EqOn (S.newUndecorated a).w S.output.tangle.w S.interiorPlacements.imageᶜ :=
  fun _ hx => congrArg Fiber.frame ((S.forget.extendsFields (fun i => unphasedDecoratedTangle _
          (a i))).off hx)

def insertion : Insertion b c where
  placements := S.placements
  disjoint_ranges := S.disjoint_ranges
  insertRaw := S.newUndecorated
  pull_insertRaw := S.readUndecorated
  insertRaw_eq_off a a' := (S.offUndecorated a).trans (S.offUndecorated a').symm
  gauges := S.interiorPlacements.gauges
  gaugeOn := S.gauge
  insert := S.newDecoratedTangle
  pull_insert a := (S.extendsFields a).read
  insert_eq_off a a' := (S.extendsFields a).off.trans (S.extendsFields a').off.symm
  underlying_insert a :=
    tangle_ext (GaugedPlacements.frame_unique (A := S.interiorPlacements)
      (fun i => (congrArg Field.frame ((S.extendsFields a).read i)).trans (S.readUndecorated (fun i => (a i).tangle) i).symm)
      (fun _ hx => (congrArg Fiber.frame ((S.extendsFields a).off hx)).trans (S.offUndecorated _ hx).symm))

theorem insert_inputs : S.insertion.insert S.inputs = S.output :=
  DecoratedTangle.ext ((S.extendsFields S.inputs).unique ⟨S.pullsBack, fun _ _ => rfl⟩)

end InsertionSample

variable [Finite ι]

/-- Existence and uniqueness from one sample. -/
theorem insertionSample_insertion (e : ∀ i, Manifold.Collars.OrientedEmbedding
      (M i).inside N.inside)
    (hd : Pairwise fun i j => Disjoint (range (e i).f) (range (e j).f))
    (a : ∀ i, DecoratedTangle (b i)) (z : DecoratedTangle c)
    (hr : ∀ i, pullFrame (Inner (M i)) (e i).f z.tangle.w = (a i).tangle.w) :
    ∃! F : Insertion b c, F.placements = e ∧ F.insert a = z :=
  let S : InsertionSample b c := ⟨e, hd, a, z, hr⟩
  ⟨S.insertion, ⟨rfl, S.insert_inputs⟩, fun _ h => Insertion.insertionSample_ext h.1 a
      (h.2.trans S.insert_inputs.symm)⟩

theorem lift_insertion (a : ∀ i, DecoratedTangle (b i))
    (F : Insertion (fun i => (b i).forget) c.forget)
    (z : DecoratedTangle c) (hz : F.insert (fun i => (a i).forget) = z.forget) :
    ∃! G : Insertion b c, G.forget = F ∧ G.insert a = z := by
  have hr : ∀ i, pullFrame (Inner (M i)) (F.placements i).f z.tangle.w = (a i).tangle.w := by
    intro i
    have h := F.pull_insert (fun i => (a i).forget) i
    rw [hz] at h
    exact congrArg Field.frame h
  obtain ⟨G, ⟨he, hg⟩, hu⟩ := insertionSample_insertion F.placements F.disjoint_ranges a z hr
  exact ⟨G, ⟨Insertion.insertionSample_ext he (fun i => (a i).forget)
      (by rw [hz,G.forget_decoratedTangle,hg]),hg⟩,
    fun _ h => hu _ ⟨congrArg Insertion.placements h.1, h.2⟩⟩

end

end OAI.Geometry.Skein.PhasedTangle

namespace OAI.Geometry.Skein.PhasedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing OAI.Topology.HermitianLine FramedFamily

variable {k l m n : ℕ} {h : PhaseMode}

variable {ι : Type} {M : ι → Manifold.Collars.CollaredPiece 2}
  {N : Manifold.Collars.CollaredPiece 2}
variable {P : OpenManifold k} {Q : OpenManifold l} {s : Set P.X} {t : Set Q.X}

section
variable {b : P.X → ∀ i, Background h (M i)} {c : P.X → Background h N}
variable {F : ∀ p, Insertion (b p) (c p)}

/-- Jointly smooth motion of the embeddings. -/
abbrev InsertionSmooth (P : OpenManifold k) (s : Set P.X)
    {b : P.X → ∀ i, Background h (M i)} {c : P.X → Background h N}
    (F : ∀ p, Insertion (b p) (c p)) :=
  GaugedPlacements.SmoothFamily P s (fun p => (F p).interiorPlacements)

abbrev InsertionGaugeOn (P : OpenManifold k) (s : Set P.X)
    {b : P.X → ∀ i, Background h (M i)} {c : P.X → Background h N}
    (F : ∀ p, Insertion (b p) (c p)) :=
  GaugedPlacements.GaugeFamilyOn h P s (fun p => (F p).interiorPlacements)
    (fun p i => (b p i).phases) (fun p => (c p).phases)

theorem InsertionSmooth.reparam (hf : InsertionSmooth P s F)
    {r : Q.X → P.X} (hr : SmoothChangeOn Q P t s r) :
    InsertionSmooth Q t (fun q => F (r q)) :=
  fun i z hz =>
    let hp := hr.crossing (Inner (M i))
    SmoothGermWithin.comp (A := Q.prod (Inner (M i))) (B := P.prod (Inner (M i)))
      (C := Inner N) (f := prodMapLeft r) (g := fun y => ((F y.1).placements i).f y.2) (x := z)
      (hf i (prodMapLeft r z) (hp.maps hz)) (hp.smooth z hz) hz (hp.near _)

theorem InsertionSmooth.gaugeOn (hf : InsertionSmooth P s F)
    (a : ∀ p i, DecoratedTangle (b p i))
    (ha : ∀ i, DecoratedTangleFamilyOn P s (fun p => a p i))
    (hz : DecoratedTangleFamilyOn P s (fun p => (F p).insert (a p))) :
    InsertionGaugeOn P s F := by
  intro i
  let z p := (F p).insert (a p)
  let f (y : P.X × (M i).inside.X) := ((F y.1).placements i).f y.2
  let u := familyGaugePull (Inner (M i)) f 1 (fun p => (z p).field)
  have hg : CompatibleFamily h P (Inner (M i)) s (fun p x => (c p).phases (f (p, x))) u := by
    intro y hy
    have hh := hz.compatible («over» f y) hy
    have he := place_here ((F y.1).placements i) y.2
    exact hh.pull (G := 1) (area hy) (hf i y hy) self_mem_nhdsWithin .refl
      (fun hmem => (hh.regularFrame.surjective hy hmem).comp he.bij.2)
  have h := gauge_compatibleFamily (ha i).compatible hg
    (funext fun p => (congrArg Field.frame ((F p).pull_insert (a p) i)).symm)
  refine h.congr (fun _ _ => rfl) (fun _ _ => rfl) ?_
  rintro ⟨p, x⟩ _
  change (z p).phase (f (p, x)) / 1 / _ = (F p).gauges i x
  rw [div_one]
  exact ((F p).gauges_eq_ratio (a p) i x).symm

variable [Finite ι]

theorem InsertionSmooth.decoratedTangle [T2Space P.X] (hf : InsertionSmooth P s F)
    (hs : IsCompact s)
    (a : ∀ p i, DecoratedTangle (b p i))
    (ha : ∀ i, DecoratedTangleFamilyOn P s (fun p => a p i))
    (hz : DecoratedTangleFamilyOn P s (fun p => (F p).insert (a p)))
    (a' : ∀ p i, DecoratedTangle (b p i))
    (ha' : ∀ i, DecoratedTangleFamilyOn P s (fun p => a' p i)) :
    DecoratedTangleFamilyOn P s (fun p => (F p).insert (a' p)) :=
  let ⟨he, hg⟩ := GaugedPlacements.compatibleFamily_change hs
    (a₀ := fun p i => (a p i).field) (a := fun p i => (a' p i).field)
    (b := fun p => ((F p).insert (a' p)).field)
    hf (hf.gaugeOn a ha hz)
    (fun p => (F p).pull_insert (a p))
    (fun p => ⟨(F p).pull_insert (a' p), (F p).insert_eq_off (a' p) (a p)⟩)
    hz.compatible (fun i => (ha' i).agree (ha i)) (fun i => (ha' i).compatible)
  hz.of_near he hg

theorem InsertionSmooth.undecorated [T2Space P.X] (hf : InsertionSmooth P s F) (hs : IsCompact s)
    (a : ∀ p i, Undecorated (b p i))
    (ha : ∀ i, UndecoratedFamilyOn P s (fun p => b p i) (fun p => a p i))
    (hz : UndecoratedFamilyOn P s c (fun p => (F p).insertRaw (a p)))
    (a' : ∀ p i, Undecorated (b p i))
    (ha' : ∀ i, UndecoratedFamilyOn P s (fun p => b p i) (fun p => a' p i)) :
    UndecoratedFamilyOn P s c (fun p => (F p).insertRaw (a' p)) :=
  (InsertionSmooth.decoratedTangle (F := fun p => (F p).forget)
    hf hs (fun p i => unphasedDecoratedTangle _ (a p i)) (fun i => .of_unphased (ha i))
      (.of_unphased hz)
    (fun p i => unphasedDecoratedTangle _ (a' p i)) (fun i => .of_unphased (ha' i))).undecorated

theorem InsertionSmooth.familyOn (hf : InsertionSmooth P s F)
    (a : ∀ p i, DecoratedTangle (b p i))
    (ha : ∀ i, DecoratedTangleFamilyOn P s (fun p => a p i))
    (hz : DecoratedTangleFamilyOn P s (fun p => (F p).insert (a p))) :
    InsertionFamilyOn P s F where
  dom i := (ha i).background
  cod := hz.background
  smooth := hf
  gauge := hf.gaugeOn a ha hz
  insertRaw_familyOn := by
    intro _ _ _ _ r hr ht
    have hraw : UndecoratedFamilyOn P s c (fun p => (F p).insertRaw (fun i => (a p i).tangle)) := by
      simp_rw [← Insertion.underlying_insert]; exact hz.undecorated
    exact (hf.reparam hr).undecorated ht (fun q i => (a (r q) i).tangle)
      (fun i => ((ha i).reparam hr).undecorated) (hraw.reparamFamilyOn hr)
  insert_familyOn := by
    intro _ _ _ _ r hr ht
    exact (hf.reparam hr).decoratedTangle ht (fun q => a (r q))
      (fun i => (ha i).reparam hr) (hz.reparam hr)

theorem InsertionFamilyOn.of_forget (hf : InsertionFamilyOn P s (fun p => (F p).forget))
    (a : ∀ p i, DecoratedTangle (b p i))
    (ha : ∀ i, DecoratedTangleFamilyOn P s (fun p => a p i))
    (hz : DecoratedTangleFamilyOn P s (fun p => (F p).insert (a p))) :
    InsertionFamilyOn P s F :=
  InsertionSmooth.familyOn hf.smooth a ha hz

end

variable [Finite ι] {b : ∀ i, Background h (M i)} {c : Background h N}

theorem InsertionFamilyOn.const (F : Insertion b c) : InsertionFamilyOn P s (fun _ => F) where
  dom i := .const _
  cod := .const _
  smooth := GaugedPlacements.SmoothFamily.const F.interiorPlacements
  gauge i := (F.gaugeOn i).comp continuous_snd.continuousOn (mapsTo_univ ..)
  insertRaw_familyOn := by
    intro _ Q _ t _ _ ht a ha
    by_cases he : t.Nonempty
    · have hf : InsertionSmooth Q t (fun _ => F) := GaugedPlacements.SmoothFamily.const _
      exact hf.undecorated ht (fun _ => a he.some) (fun _ => .const _ _) (.const _ _) a ha
    · exact .empty he
  insert_familyOn := by
    intro _ Q _ t _ _ ht a ha
    by_cases he : t.Nonempty
    · have hf : InsertionSmooth Q t (fun _ => F) := GaugedPlacements.SmoothFamily.const _
      exact hf.decoratedTangle ht (fun _ => a he.some) (fun _ => .const _) (.const _) a ha
    · exact .empty he

theorem InsertionFamily.const (F : Insertion b c) : InsertionFamily P (fun _ : s => F) :=
  fun _ _ => .const _

theorem InsertionFamily.of_forget
    {b : s → ∀ i, Background h (M i)} {c : s → Background h N}
    {F : ∀ p, Insertion (b p) (c p)}
    (hf : InsertionFamily P (fun p => (F p).forget))
    (a : ∀ p i, DecoratedTangle (b p i))
    (ha : ∀ i, DecoratedTangleFamily P (fun p => a p i))
    (hz : DecoratedTangleFamily P (fun p => (F p).insert (a p))) :
    InsertionFamily P F :=
  fun ρ hρ => (hf ρ hρ).of_forget _ (fun i => ha i ρ hρ) (hz ρ hρ)

end

end OAI.Geometry.Skein.PhasedTangle

namespace OAI.Geometry.Skein.PhasedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing OAI.Topology.HermitianLine FramedFamily

variable {k l m n : ℕ} {h : PhaseMode}

variable {L M N : Manifold.Collars.CollaredPiece 2}
variable {e : Manifold.Collars.OrientedEmbedding M.inside N.inside}

theorem unary_forget
    (f : UnaryOp (nil h M) (nil h N)) (he : f.obj EnhancedSewing.emptyTangle =
        EnhancedSewing.emptyTangle) : f.Supported := by
  have hew := congrArg (fun x => x.tangle.w) he
  have heu := congrArg PhasedTangle.phase he
  constructor
  · exact fun a y hy => by_contradiction fun h => hy
      ((f.underlying.outside a EnhancedSewing.emptyTangle.tangle h).trans (congrFun hew y))
  · exact fun a y hy => by_contradiction fun h => hy
      ((f.out a EnhancedSewing.emptyTangle h).trans (congrFun heu y))

theorem binary_forget
    (f : BinaryOp (nil h L) (nil h M) (nil h N)) (he : f.obj EnhancedSewing.emptyTangle
        EnhancedSewing.emptyTangle = EnhancedSewing.emptyTangle) : f.Supported := by
  have hew := congrArg (fun x => x.tangle.w) he
  have heu := congrArg PhasedTangle.phase he
  constructor
  · exact fun a b y hy => by_contradiction fun h => hy
      ((f.underlying.outside a b EnhancedSewing.emptyTangle.tangle EnhancedSewing.emptyTangle.tangle h).trans (congrFun hew y))
  · exact fun a b y hy => by_contradiction fun h => hy
      ((f.out a b EnhancedSewing.emptyTangle EnhancedSewing.emptyTangle h).trans (congrFun heu y))

variable {s t u : PhasedSite h}

private theorem gauge_of_sample
    {ι : Type} {m : ι → PhasedSite h}
    (S : InsertionSample (fun i => site (m i)) (site u)) [Finite ι]
    (hu : ∀ i, S.output.phase ∘ (S.placements i).f = (S.inputs i).phase) :
    S.insertion.gauges = 1 :=
  funext fun i => div_eq_one.mpr (hu i)

def fromOne (e : Manifold.Collars.OrientedEmbedding s.piece.inside t.piece.inside)
    (a : EnhancedSewing.PhasedTangle s) (z : EnhancedSewing.PhasedTangle t)
    (hw : pullFrame _ e.f z.tangle.w = a.tangle.w) (hu : z.phase ∘ e.f = a.phase) :
    {f : UnaryOp s t // f.obj a = z} :=
  let S : InsertionSample (fun _ : Unit => site s) (site t) :=
    ⟨fun _ => e, fun _ _ hij => (hij (Subsingleton.elim ..)).elim,
      fun _ => decoratedTangle a, decoratedTangle z, fun _ => hw⟩
  let hg := gauge_of_sample S (fun _ => hu)
  ⟨asPhasedUnary s t S.insertion hg, by
    have he := phasedUnary_asPhasedUnary s t S.insertion hg
    have eq := (congrArg (fun F => F.insert S.inputs) he).trans S.insert_inputs
    exact congrArg (basedTangle t) eq⟩

def fromTwo (e : SplitPlace s.piece.inside t.piece.inside u.piece.inside)
    (a : EnhancedSewing.PhasedTangle s) (b : EnhancedSewing.PhasedTangle t)
      (z : EnhancedSewing.PhasedTangle u)
    (hwa : pullFrame _ e.l.f z.tangle.w = a.tangle.w) (hwb : pullFrame _ e.r.f z.tangle.w =
        b.tangle.w)
    (hua : z.phase ∘ e.l.f = a.phase) (hub : z.phase ∘ e.r.f = b.phase) :
    {f : BinaryOp s t u // f.obj a b = z} :=
  let S : InsertionSample (paired s t) (site u) :=
    ⟨both e.l e.r, by
      rintro (_|_) (_|_) hij
      · exact (hij rfl).elim
      · exact e.disjointRanges
      · exact e.disjointRanges.symm
      · exact (hij rfl).elim,
      both (decoratedTangle a) (decoratedTangle b), decoratedTangle z, both hwa hwb⟩
  let hg := gauge_of_sample (m := pairAt s t) S (both hua hub)
  ⟨asPhasedBinary s t u S.insertion hg, by
    have he := phasedBinary_asPhasedBinary s t u S.insertion hg
    have eq := (congrArg (fun F => F.insert S.inputs) he).trans S.insert_inputs
    exact congrArg (basedTangle u) eq⟩

private def emptyUnary (h : PhaseMode) (e : Manifold.Collars.OrientedEmbedding M.inside N.inside) :
    {f : UnaryOp (nil h M) (nil h N) // f.obj EnhancedSewing.emptyTangle =
        EnhancedSewing.emptyTangle} :=
  fromOne e EnhancedSewing.emptyTangle EnhancedSewing.emptyTangle rfl rfl

private def emptyBinary (h : PhaseMode) (e : SplitPlace L.inside M.inside N.inside) :
    {f : BinaryOp (nil h L) (nil h M) (nil h N) // f.obj EnhancedSewing.emptyTangle
        EnhancedSewing.emptyTangle = EnhancedSewing.emptyTangle} :=
  fromTwo e EnhancedSewing.emptyTangle EnhancedSewing.emptyTangle EnhancedSewing.emptyTangle rfl rfl
    rfl rfl

def emptyInsertions : EmptyBoundaryOps where
  one h _ _ e := (emptyUnary h e).val
  unary_supported h _ _ e := ⟨rfl, unary_forget _ (emptyUnary h e).property⟩
  unary_empty h _ _ e := (emptyUnary h e).property
  binaryOp h _ _ _ e := (emptyBinary h e).val
  binary_supported h _ _ _ e := ⟨rfl, rfl, binary_forget _ (emptyBinary h e).property⟩
  binary_empty h _ _ _ e := (emptyBinary h e).property

theorem phasedUnary_span {f g : UnaryOp s t} (he : f.embedding.f = g.embedding.f)
    (a : EnhancedSewing.PhasedTangle s) (ha : f.obj a = g.obj a) : f = g := by
  have eq : phasedUnary f = phasedUnary g :=
    Insertion.insertionSample_ext (funext fun _ => Manifold.Collars.OrientedEmbedding.ext_fun he) (fun _ => decoratedTangle a) (congrArg decoratedTangle ha)
  exact congrArg
    (fun F : {F : Unary (site s) (site t) // F.gauges = 1} =>
      asPhasedUnary s t F.val F.property)
    (show (⟨phasedUnary f, rfl⟩ : {F : Unary (site s) (site t) // F.gauges = 1}) =
      ⟨phasedUnary g, rfl⟩ from Subtype.ext eq)

theorem two_span {f g : BinaryOp s t u} (hl : f.leftEmbedding.f = g.leftEmbedding.f)
    (hr : f.rightEmbedding.f = g.rightEmbedding.f)
    (a : EnhancedSewing.PhasedTangle s) (b : EnhancedSewing.PhasedTangle t) (hab : f.obj a b =
        g.obj a b) : f = g := by
  have eq : phasedBinary f = phasedBinary g :=
    Insertion.insertionSample_ext (funext (both (Manifold.Collars.OrientedEmbedding.ext_fun hl) (Manifold.Collars.OrientedEmbedding.ext_fun hr)))
      (both (decoratedTangle a) (decoratedTangle b)) (congrArg decoratedTangle hab)
  exact congrArg
    (fun F : {F : Insertion (paired s t) (site u) // F.gauges = 1} =>
      asPhasedBinary s t u F.val F.property)
    (show (⟨phasedBinary f, rfl⟩ : {F : Insertion (paired s t) (site u) // F.gauges = 1}) =
      ⟨phasedBinary g, rfl⟩ from Subtype.ext eq)

theorem emptyInsertions_unique (p q : EmptyBoundaryOps) : p = q := by
  have h₁ : p.one = q.one := by
    funext h M N e
    apply phasedUnary_span _ EnhancedSewing.emptyTangle ((p.unary_empty ..).trans
        (q.unary_empty ..).symm)
    rw [(p.unary_supported ..).1, (q.unary_supported ..).1]
  have h₂ : p.binaryOp = q.binaryOp := by
    funext h L M N e
    apply two_span _ _ EnhancedSewing.emptyTangle EnhancedSewing.emptyTangle
      ((p.binary_empty ..).trans (q.binary_empty ..).symm)
    · rw [(p.binary_supported ..).1, (q.binary_supported ..).1]
    · rw [(p.binary_supported ..).2.1, (q.binary_supported ..).2.1]
  cases p; cases q; congr

variable {P : OpenManifold k} {v : Set P.X}

abbrev PlacesFamilyOn (P : OpenManifold k) (v : Set P.X) {G H : Manifold.Collars.OrientedManifold n}
    (f : P.X → Manifold.Collars.OrientedEmbedding G H) :=
  ∀ z : P.X × G.X, z.1 ∈ v →
    SmoothGermWithin (P.prod G.toOpenManifold) H.toOpenManifold (fun y => (f y.1).f y.2)
      (Prod.fst ⁻¹' v) z

theorem emptyUnary_family (h : PhaseMode) {f : P.X → Manifold.Collars.OrientedEmbedding M.inside
      N.inside} (hf : PlacesFamilyOn P v f) :
    InsertionFamilyOn P v (fun p => phasedUnary (emptyInsertions.one h M N (f p))) := by
  refine InsertionSmooth.familyOn (fun _ => hf)
    (fun _ _ => decoratedTangle EnhancedSewing.emptyTangle) (fun _ => .const _) ?_
  change DecoratedTangleFamilyOn P v (fun p => decoratedTangle
      ((emptyInsertions.one h M N (f p)).obj EnhancedSewing.emptyTangle))
  simp_rw [emptyInsertions.unary_empty]
  exact .const _

theorem emptyBinary_family (h : PhaseMode) {f : P.X → SplitPlace L.inside M.inside N.inside}
    (hl : PlacesFamilyOn P v (fun p => (f p).l))
    (hr : PlacesFamilyOn P v (fun p => (f p).r)) :
    InsertionFamilyOn P v (fun p => phasedBinary (emptyInsertions.binaryOp h L M N (f p))) := by
  refine InsertionSmooth.familyOn (both hl hr)
    (fun _ => both (decoratedTangle EnhancedSewing.emptyTangle) (decoratedTangle EnhancedSewing.emptyTangle)) (fun _ => .const _) ?_
  change DecoratedTangleFamilyOn P v (fun p => decoratedTangle
      ((emptyInsertions.binaryOp h L M N (f p)).obj EnhancedSewing.emptyTangle
        EnhancedSewing.emptyTangle))
  simp_rw [emptyInsertions.binary_empty]
  exact .const _

end

end OAI.Geometry.Skein.PhasedTangle
