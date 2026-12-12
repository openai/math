import OAI.Geometry.Skein.WeightedTangle.Basic

/-!
When singularities lie inside insertion slots, compatible boundary framings extend to a family of
framed operations.
-/

namespace OAI.Geometry.Skein.FramedInsertion

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing _root_.Topology Filter Set Function
open scoped _root_.Manifold ContDiff
open Skein TangleCategory FramedFamily PhasedTangle WeightedTangle

def AgreesAtInfinity {X : Type} {M : Manifold.Collars.CollaredPiece 2} (s : Set X)
    (b : WeightedTangle.Boundary M)
    (w : X → FrameField M) : Prop :=
  ∀ x : DecoratedTangle b, ∀ᶠ z in cocompact M.inside.X, ∀ p ∈ s, w p z = frame x z

variable {X Y : Type} {k l : ℕ} {A : OpenManifold k} {B : OpenManifold l}
  {M N : Manifold.Collars.CollaredPiece 2} {b : WeightedTangle.Boundary M} {s : Set A.X}

/-- Spatial regularity on a relative parameter space. -/
abbrev RegularFamily (A : OpenManifold k) (s : Set A.X) (w : A.X → FrameField M) :=
  ∀ p ∈ s, ∀ x, RegularFamilyAt A (Inner M) s w (p, x)

namespace AgreesAtInfinity
section
variable {s : Set X} {t : Set Y} {w : X → FrameField M} {p : X}

lemma mk (x : DecoratedTangle b) (h : ∀ᶠ z in cocompact M.inside.X, ∀ p ∈ s, w p z = frame x z) :
    AgreesAtInfinity s b w :=
  fun y => (h.and (x.agree y)).mono fun _ ⟨i, j⟩ p hp =>
    (i p hp).trans (congrArg Fiber.frame j)

lemma reindex (h : AgreesAtInfinity s b w) {f : Y → X} (g : MapsTo f t s) :
    AgreesAtInfinity t b (w ∘ f) := fun x =>
  (h x).mono fun _ i _ hp => i _ (g hp)

lemma fiber (h : AgreesAtInfinity s b w) (hp : p ∈ s) (x : DecoratedTangle b) :
    w p =ᶠ[cocompact M.inside.X] frame x :=
  (h x).mono fun _ i => i p hp

lemma congr {w' : X → FrameField M} (h : AgreesAtInfinity s b w)
    (e : ∀ᶠ z in cocompact M.inside.X, ∀ p ∈ s, w' p z = w p z) :
    AgreesAtInfinity s b w' :=
  fun x => (e.and (h x)).mono fun _ ⟨i, j⟩ p hp => (i p hp).trans (j p hp)

lemma as_act (h : AgreesAtInfinity s b w) (hp : p ∈ s) (ne : Nonempty (DecoratedTangle b))
    (n : ∀ z, RegularFrameAt (Inner M) (w p) z) :
    ∃ x : DecoratedTangle b, frame x = w p := by
  let pen := makeField (w p) 1
  have g : CompatibleField .bare (Inner M) b.phases pen := fun z =>
    ⟨n z, fun _ => rfl, by simp⟩
  exact ⟨realizeNear g ne.some ((h.fiber hp ne.some).mono
    fun z e => Fiber.ext e (congrFun ne.some.phase_one z).symm), rfl⟩

end

lemma smoothFamily {z : A.X → DecoratedTangle b} (h : AgreesAtInfinity s b (fun p => frame (z p)))
    (ne : Nonempty (DecoratedTangle b)) (n : FramedInsertion.RegularFamily A s
        (fun p => frame (z p))) :
    DecoratedTangleFamilyOn A s z :=
  (DecoratedTangleFamilyOn.const ne.some).of_near ((h ne.some).mono
    fun x e p hp => Fiber.ext (e p hp)
      (congrFun ((z p).phase_one.trans ne.some.phase_one.symm) x))
    (fun (p, x) hp => ⟨n p hp x, fun _ => congrFun (z p).phase_one x, by simp⟩)

lemma of_smoothFamily {z : A.X → DecoratedTangle b} (h : DecoratedTangleFamilyOn A s z) :
    AgreesAtInfinity s b (fun p => frame (z p)) :=
  fun x => (h.agree (.const x)).mono fun _ i _ hp => congrArg Fiber.frame (i _ hp)

lemma dress {w : A.X → FrameField M} (h : AgreesAtInfinity s b w)
    (ne : Nonempty (DecoratedTangle b))
    (n : FramedInsertion.RegularFamily A s w) :
    ∃ z : A.X → DecoratedTangle b, DecoratedTangleFamilyOn A s z ∧ ∀ p ∈ s, frame (z p) = w p := by
  have mk (p : A.X) : ∃ x : DecoratedTangle b, p ∈ s → frame x = w p := by
    by_cases hp : p ∈ s
    · obtain ⟨x, e⟩ := h.as_act hp ne fun y => (n p hp y).slice hp
      exact ⟨x, fun _ => e⟩
    · exact ⟨ne.some, fun i => (hp i).elim⟩
  choose z hz using mk
  refine ⟨z, (h.congr (.of_forall fun x p hp => congrFun (hz p hp) x)).smoothFamily ne ?_, hz⟩
  intro p hp y
  apply (n p hp y).congr
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact (congrFun (hz a.1 ha) a.2).symm

end AgreesAtInfinity

abbrev Embedding (M N : Manifold.Collars.CollaredPiece 2) :=
  Manifold.Collars.OrientedEmbedding M.inside N.inside

abbrev applyEmbedding (e : X → Embedding M N) (z : X × M.inside.X) := (e z.1).f z.2

abbrev totalMap (e : X → Embedding M N) := «over» (applyEmbedding e)

abbrev SmoothEmbeddingFamily (A : OpenManifold k) (s : Set A.X) (e : A.X → Embedding M N) :=
  ∀ z : A.X × M.inside.X, z.1 ∈ s → SmoothGermWithin (A.prod (Inner M)) (Inner N) (applyEmbedding e)
    (Prod.fst ⁻¹' s) z

namespace SmoothEmbeddingFamily

variable {e e' : A.X → Embedding M N} {z : A.X × M.inside.X}

lemma fiber (h : SmoothEmbeddingFamily A s e) (hp : z.1 ∈ s) :
    FiberwiseDiffeoAt A (Inner M) (Inner N) (applyEmbedding e) s z :=
  ⟨hp, h z hp, place_here (e z.1) _⟩

lemma totalMap_ct (h : SmoothEmbeddingFamily A s e) :
    ContinuousOn (totalMap e) (Prod.fst ⁻¹' s) :=
  fun z hz => continuousOn_fst z hz |>.prodMk ((h z hz).continuous hz)

lemma in_open (h : SmoothEmbeddingFamily A s e) {p x} (hp : p ∈ s) (m : x ∈ range (e p).f) :
    ∀ᶠ a in fiberNhds s (p, x), a.2 ∈ range (e a.1).f := by
  obtain ⟨y, rfl⟩ := m
  exact (h.fiber (z := (p, y)) hp).lift (.of_forall fun _ => ⟨_, rfl⟩)

lemma reparam (h : SmoothEmbeddingFamily A s e) {t : Set B.X} {r : B.X → A.X}
    (g : SmoothChangeOn B A t s r) : SmoothEmbeddingFamily B t (e ∘ r) := by
  intro u hu
  have c := g.crossing (Inner M)
  exact SmoothGermWithin.comp (A := B.prod _) (B := A.prod _) (f := prodMapLeft r)
    (g := applyEmbedding e) (x := u) (h (prodMapLeft r u) (g.maps hu))
    (c.smooth u hu) hu (c.near u)

lemma congr (h : SmoothEmbeddingFamily A s e) (a : EqOn e e' s) : SmoothEmbeddingFamily A s e' := by
  intro u hu
  refine (h u hu).congr ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  unfold applyEmbedding
  rw [a (show y.1 ∈ s from hy)]

end SmoothEmbeddingFamily

variable {I : Type} {L : I → Manifold.Collars.CollaredPiece 2}

abbrev slotFamily (e : X → Slots L M) (i) := fun p => e p i

structure DisjointFamily (A : OpenManifold k) (s : Set A.X) (e : A.X → Slots L M) : Prop where
  smoothEmbeddingFamily : ∀ i, SmoothEmbeddingFamily A s (slotFamily e i)
  disjoint (p) : p ∈ s → Pairwise (fun i j => Disjoint (range (e p i).f) (range (e p j).f))

abbrev PullbackAgreesAtInfinity {T : Manifold.Collars.CollaredPiece 2} (s : Set X)
    (t : WeightedTangle.Boundary T) (e : X → Embedding T M)
    (w : X → FrameField M) :=
  AgreesAtInfinity s t (fun p => pullFrame (Inner T) (e p).f (w p))

structure ExtendsExterior (w : FrameField M) (e : Slots L M)
    {t : ∀ i, WeightedTangle.Boundary (L i)} (F : Insertion t b) : Prop where
  exact_e : F.placements = e
  out : ∀ x, EqOn (frame (F.insert x)) w (Exterior e)

variable {e : A.X → Slots L M}

lemma DisjointFamily.reparam (h : DisjointFamily A s e) {t : Set B.X} {r : B.X → A.X}
    (g : SmoothChangeOn B A t s r) : DisjointFamily B t (e ∘ r) :=
  ⟨fun i => (h.smoothEmbeddingFamily i).reparam g, fun _ hp => h.disjoint _ (g.maps hp)⟩

lemma DisjointFamily.fill (h : DisjointFamily A s e) (w : A.X → FrameField M)
    (v : ∀ i, A.X → FrameField (L i)) :
    ∃ u : A.X → FrameField M, ∀ p ∈ s,
      EqOn (u p) (w p) (Exterior (e p)) ∧
      ∀ i, pullFrame (Inner (L i)) (e p i).f (u p) = v i p := by
  suffices ∀ p : A.X, ∃ z, p ∈ s →
      EqOn z (w p) (Exterior (e p)) ∧
      ∀ i, pullFrame (Inner (L i)) (e p i).f z = v i p from Classical.skolem.mp this
  intro p
  by_cases hp : p ∈ s
  · let P : InteriorPlacements L M := ⟨e p, h.disjoint p hp, fun _ => 1⟩
    have s := P.extendsFields (fun i => makeField (v i p) 1) (makeField (w p) 1)
    exact ⟨_, fun _ => ⟨fun _ m => congrArg Fiber.frame (s.off m),
      fun i => congrArg Field.frame (s.read i)⟩⟩
  · exact ⟨0, fun i => (hp i).elim⟩

lemma DisjointFamily.patch [Finite I] (h : DisjointFamily A s e) (hs : IsCompact s)
    (R : A.X → M.inside.X → Prop)
    (rim : ∀ p ∈ s, ∀ y ∈ Exterior (e p), R p y)
    (sub : ∀ i, ∀ᶠ x in cocompact (L i).inside.X, ∀ p ∈ s, R p ((e p i).f x)) :
    ∃ K : Set (A.X × M.inside.X), IsCompact K ∧
      (∀ z ∈ K, z.1 ∈ s ∧ z.2 ∉ Exterior (e z.1)) ∧
      ∀ p ∈ s, ∀ y, (p, y) ∉ K → R p y := by
  choose K ck kr using fun i => mem_cocompact.mp (sub i)
  refine ⟨⋃ i, totalMap (slotFamily e i) '' (s ×ˢ K i),
    isCompact_iUnion fun i => (hs.prod (ck i)).image_of_continuousOn
      ((h.smoothEmbeddingFamily i).totalMap_ct.mono (fun _ m => m.1)),
    ?_, ?_⟩
  · intro z hz
    obtain ⟨i, u, ⟨hu, _⟩, rfl⟩ := mem_iUnion.mp hz
    exact ⟨hu,fun rim => rim <| mem_iUnion.mpr ⟨i,u.2,rfl⟩⟩

  · intro p hp y hy
    by_cases m : y ∈ ⋃ i, range (e p i).f
    · obtain ⟨i, x, rfl⟩ := mem_iUnion.mp m
      exact kr i (fun hx => hy (mem_iUnion.mpr ⟨i, (p, x), ⟨hp, hx⟩, rfl⟩)) p hp
    · exact rim p hp y m

variable {t : ∀ i, WeightedTangle.Boundary (L i)} {w : A.X → FrameField M}

structure ExtendibleFamily (A : OpenManifold k) (s : Set A.X)
    (t : ∀ i, WeightedTangle.Boundary (L i)) (b : WeightedTangle.Boundary M)
    (w : A.X → FrameField M) (e : A.X → Slots L M) : Prop where
  disjointFamily : DisjointFamily A s e
  tail : AgreesAtInfinity s b w
  regularFamily (p) : p ∈ s → ∀ y ∈ Exterior (e p), RegularFamilyAt A (Inner M) s w (p, y)
  nest (i) : PullbackAgreesAtInfinity s (t i) (slotFamily e i) w

namespace ExtendibleFamily

variable [Finite I] [T2Space A.X]

theorem sample (h : ExtendibleFamily A s t b w e) (hs : IsCompact s)
    (x : ∀ i, DecoratedTangle (t i)) (ne : Nonempty (DecoratedTangle b)) :
    ∃ z : A.X → DecoratedTangle b, DecoratedTangleFamilyOn A s z ∧
      ∀ p ∈ s, EqOn (frame (z p)) (w p) (Exterior (e p)) ∧
        ∀ i, pullFrame (Inner (L i)) (e p i).f (frame (z p)) = frame (x i) := by
  obtain ⟨u, hu⟩ := h.disjointFamily.fill w (fun i _ => frame (x i))
  obtain ⟨K, ck, sub, ok⟩ := h.disjointFamily.patch hs
    (fun p y => u p y = w p y)
    (fun p hp _ hy => (hu p hp).1 hy)
    (fun i => (h.nest i (x i)).mono fun y hy p hp =>
      (place_here (e p i) y).cancel.mp ((congrFun ((hu p hp).2 i) y).trans (hy p hp).symm))

  have tail : AgreesAtInfinity s b u := h.tail.congr (by
    filter_upwards [(ck.image continuous_snd).compl_mem_cocompact] with y hy p hp
    exact ok p hp y (fun i => hy ⟨_, i, rfl⟩))
  have n : FramedInsertion.RegularFamily A s u := by
    intro p hp y
    by_cases m : y ∈ ⋃ i, range (e p i).f
    · obtain ⟨i, v, rfl⟩ := mem_iUnion.mp m
      refine ((h.disjointFamily.smoothEmbeddingFamily i).fiber
          (z := (p, v)) hp).regularFamily_of_pullback ?_
      refine ((x i).compatible v).regularFrame.family.congr ?_
      filter_upwards [self_mem_nhdsWithin] with vk hv
      exact (congrFun ((hu vk.1 hv).2 i) vk.2).symm
    · have miss : (p, y) ∉ K := fun a => (sub _ a).2 m
      apply (h.regularFamily p hp y m).congr
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        (ck.isClosed.isOpen_compl.mem_nhds miss), self_mem_nhdsWithin] with a ak ha
      exact (ok a.1 ha a.2 ak).symm
  obtain ⟨z, hz, ez⟩ := tail.dress ne n
  exact ⟨z, hz, fun p hp => by rw [ez p hp]; exact hu p hp⟩

theorem extension (h : ExtendibleFamily A s t b w e) (hs : IsCompact s) (ns : s.Nonempty)
    (tx : ∀ i, Nonempty (DecoratedTangle (t i))) (ne : Nonempty (DecoratedTangle b)) :
    ∃ F : A.X → Insertion t b, InsertionFamilyOn A s F ∧
      ∀ p ∈ s, ExtendsExterior (w p) (e p) (F p) := by
  let x i := (tx i).some
  obtain ⟨z, hz, k⟩ := h.sample hs x ne

  have mk p (hp : p ∈ s) : ∃ F : Insertion t b, F.placements = e p ∧ F.insert x = z p :=
    (insertionSample_insertion (e p) (h.disjointFamily.disjoint p hp) x (z p) (k p hp).2).exists
  have mk' p : ∃ F : Insertion t b, p ∈ s → F.placements = e p ∧ F.insert x = z p := by
    by_cases hp : p ∈ s
    · obtain ⟨F, m⟩ := mk p hp; exact ⟨F, fun _ => m⟩
    · exact ⟨(mk _ ns.some_mem).choose, fun i => (hp i).elim⟩
  choose F hf using mk'
  have sf : InsertionSmooth A s F :=
    fun i => (h.disjointFamily.smoothEmbeddingFamily i).congr (fun p hp => congrFun (hf p hp).1.symm i)
  refine ⟨F, sf.familyOn (fun _ => x) (fun _ => .const _) (hz.congr (fun _ _ => rfl)
    (fun p hp => congrArg DecoratedTangle.field (hf p hp).2.symm)), ?_⟩
  intro p hp
  refine ⟨(hf p hp).1, fun y v hv => ?_⟩
  have rim : v ∈ Exterior (F p).placements := by rw [(hf p hp).1]; exact hv
  have eq := (F p).insert_eq_off y x rim
  rw [(hf p hp).2] at eq
  exact (congrArg Fiber.frame eq).trans ((k p hp).1 hv)

end ExtendibleFamily

def CompactlyContained [TopologicalSpace X] (s : Set X) (e : X → Slots L M)
    (U : Set (X × M.inside.X)) : Prop :=
  ∃ K : Set (X × M.inside.X), IsCompact K ∧
    K ⊆ U ∧
    (∀ z ∈ K, z.1 ∈ s) ∧
    ∀ p ∈ s, ∀ i x, (p, (e p i).f x) ∈ K

abbrev LiesIn [TopologicalSpace X] (s : Set X) (e : X → Slots L M)
    (d : X → Embedding N M) :=
  CompactlyContained s e {z | z.2 ∈ range (d z.1).f}

/-- The inner family lifts every slot to the middle chamber. -/
abbrev Factors (s : Set X) (e : X → Slots L M) (d : X → Embedding N M)
    (g : X → Slots L N) :=
  ∀ p ∈ s, ∀ i x, (d p).f ((g p i).f x) = (e p i).f x

variable {d : A.X → Embedding N M} {g : A.X → Slots L N} {U V : Set (A.X × M.inside.X)}

lemma CompactlyContained.reparam [T2Space A.X] [T2Space B.X] {r : B.X → A.X} {t : Set B.X}
    (h : CompactlyContained s e U) (ht : IsCompact t)
    (hr : SmoothChangeOn B A t s r) : CompactlyContained t (e ∘ r) (prodMapLeft r ⁻¹' U) := by
  obtain ⟨K, k, u, _, m⟩ := h
  refine ⟨(Prod.fst ⁻¹' t) ∩ (prodMapLeft r ⁻¹' K), ?_,
    fun _ z => u z.2, fun _ z => z.1,
    fun p hp i x => ⟨hp, m _ (hr.maps hp) i x⟩⟩
  have hb := hr.crossing (Inner M)

  let L := t ×ˢ (Prod.snd '' K)
  have eq : (Prod.fst ⁻¹' t) ∩ (prodMapLeft r ⁻¹' K) = L ∩ (prodMapLeft r ⁻¹' K) :=
    Set.ext fun _ => ⟨fun z => ⟨⟨z.1, ⟨_, z.2, rfl⟩⟩, z.2⟩, fun z => ⟨z.1.1, z.2⟩⟩
  rw [eq]
  have lc : IsCompact L := ht.prod (k.image continuous_snd)
  exact lc.of_isClosed_subset
    (ContinuousOn.preimage_isClosed_of_isClosed
      (fun z hz => ((hb.smooth z hz.1).continuous hz.1).mono (fun _ w => w.1))
      lc.isClosed k.isClosed)
    inter_subset_left

lemma LiesIn.factors [TopologicalSpace X] {s : Set X} {e : X → Slots L M} {d : X → Embedding N M}
    (h : LiesIn s e d) (ns : s.Nonempty) :
    ∃ g, Factors s e d g := by
  obtain ⟨_, _, sub, _, m⟩ := h
  have mk p (hp : p ∈ s) i :
      ∃ j : Embedding (L i) N, ∀ x, (d p).f (j.f x) = (e p i).f x := by

    choose j hj using show ∀ x, ∃ y, (d p).f y = (e p i).f x from fun x =>
      sub (m p hp i x)
    refine ⟨⟨j, (d p).preservesOrientation.of_comp_left (d p).inj ?_, ?_⟩, hj⟩
    · rw [show (d p).f ∘ j = (e p i).f from funext hj]
      exact (e p i).preservesOrientation
    · exact fun x y eq => (e p i).inj ((hj x).symm.trans ((congrArg _ eq).trans (hj y)))
  classical
  refine ⟨fun p i => if hp : p ∈ s then (mk p hp i).choose
       else (mk _ ns.some_mem i).choose, fun p hp i x => ?_⟩
  dsimp only
  rw [dite_eq_left hp]
  exact (mk p hp i).choose_spec x

section inverse
variable [Nonempty N.inside.X]

def inverseApply (d : X → Embedding N M) (z : X × M.inside.X) :=
  invFun (d z.1).f z.2

lemma inverseApply_applyEmbedding (d : X → Embedding N M) (p : X) (x : N.inside.X) :
    inverseApply d (p, (d p).f x) = x := leftInverse_invFun (d p).inj x

lemma applyEmbedding_inverseApply {d : X → Embedding N M} {p : X} {y} (h : y ∈ range (d p).f) :
    (d p).f (inverseApply d (p, y)) = y := invFun_eq h

lemma SmoothEmbeddingFamily.inverseApply_fiber (h : SmoothEmbeddingFamily A s d)
    {p y} (hp : p ∈ s) (m : y ∈ range (d p).f) :
    FiberwiseDiffeoAt A (Inner M) (Inner N) (inverseApply d) s (p, y) := by
  obtain ⟨x, rfl⟩ := m
  exact (h.fiber (z := (p, x)) hp).of_left
    (.of_forall fun z => Prod.ext rfl (inverseApply_applyEmbedding ..))

lemma Factors.disjointFamily (h : Factors s e d g)
    (de : SmoothEmbeddingFamily A s d) (ee : DisjointFamily A s e) :
    DisjointFamily A s g where
  smoothEmbeddingFamily i z hz := by
    apply (((ee.smoothEmbeddingFamily i).fiber (z := z) hz).comp
      (de.inverseApply_fiber hz ⟨_, h _ hz i z.2⟩)).smoothGermWithin.congr
    filter_upwards [self_mem_nhdsWithin] with a ha
    change inverseApply d (a.1, (e a.1 i).f a.2) = (g a.1 i).f a.2
    rw [← h a.1 ha, inverseApply_applyEmbedding]
  disjoint p hp i j ij := by
    apply disjoint_left.mpr
    rintro _ ⟨x, rfl⟩ ⟨y, m⟩
    exact disjoint_left.mp (ee.disjoint p hp ij)
      ⟨x, (h p hp i x).symm⟩ ⟨y, (h p hp j y).symm.trans (congrArg _ m)⟩

lemma Factors.compactlyContained (h : Factors s e d g)
    (de : SmoothEmbeddingFamily A s d) (lt : LiesIn s e d) :
    CompactlyContained s g univ := by
  obtain ⟨K, k, sub, ks, m⟩ := lt
  refine ⟨«over» (inverseApply d) '' K, k.image_of_continuousOn
    (fun z hz => (continuousWithinAt_fst.prodMk
      (((de.inverseApply_fiber (ks z hz) (sub hz)).smoothGermWithin.continuous (ks z hz)).mono ks))),
    subset_univ _, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩; exact ks z hz
  · intro p hp i x
    exact ⟨_, m p hp i x, Prod.ext rfl
      (show inverseApply d (p,(e p i).f x) = _ by rw [← h p hp i x]; exact inverseApply_applyEmbedding ..)⟩

end inverse

namespace Factors
section
variable {t : Set X} {e : X → Slots L M} {d : X → Embedding N M} {g : X → Slots L N}
variable (h : Factors t e d g)
include h

lemma mem_exterior_iff {p} (hp : p ∈ t) (x) :
    (d p).f x ∈ Exterior (e p) ↔ x ∈ Exterior (g p) := by
  constructor
  · intro m hx
    obtain ⟨i, y, rfl⟩ := mem_iUnion.mp hx
    exact m (mem_iUnion.mpr ⟨i, y, (h p hp i y).symm⟩)
  · intro m hx
    obtain ⟨i, y, hy⟩ := mem_iUnion.mp hx
    exact m (mem_iUnion.mpr ⟨i, y, (d p).inj ((h p hp i y).trans hy)⟩)

lemma pullFrame_pullFrame {p} (hp : p ∈ t) (i) (w : FrameField M) :
    pullFrame (Inner (L i)) (g p i).f (pullFrame (Inner N) (d p).f w) =
    pullFrame (Inner (L i)) (e p i).f w := by
  rw [← show (d p).f ∘ (g p i).f = (e p i).f from funext (h p hp i)]
  exact funext fun x => (place_here (g p i) x).smoothAt.pullFrame_comp
    (place_here (d p) _).smoothAt _

end

lemma extension [Nonempty N.inside.X] (h : Factors s e d g) (de : SmoothEmbeddingFamily A s d)
    {c : WeightedTangle.Boundary N} (ct : PullbackAgreesAtInfinity s c d w)
    (res : ExtendibleFamily A s t b w e) :
    ExtendibleFamily A s t c (fun p => pullFrame (Inner N) (d p).f (w p)) g where
  disjointFamily := h.disjointFamily de res.disjointFamily
  tail := ct
  regularFamily p hp y my := (de.fiber (z := (p, y)) hp).pull
    (res.regularFamily p hp _ ((h.mem_exterior_iff hp y).mpr my))
  nest i := (res.nest i).congr (.of_forall fun _ _ hp => congrFun (h.pullFrame_pullFrame hp i _) _)

end Factors

lemma ExtendibleFamily.reparam (h : ExtendibleFamily A s t b w e) {r : B.X → A.X} {u : Set B.X}
    (hr : SmoothChangeOn B A u s r) :
    ExtendibleFamily B u t b (w ∘ r) (e ∘ r) where
  disjointFamily := h.disjointFamily.reparam hr
  tail := h.tail.reindex hr.maps
  regularFamily p hp _ my := (h.regularFamily _ (hr.maps hp) _ my).reparam hp (hr.smooth p hp) (hr.near p)
  nest i := (h.nest i).reindex hr.maps

end

end OAI.Geometry.Skein.FramedInsertion
