import OAI.Geometry.Manifold.OrientedEmbeddings
import OAI.Geometry.Skein.PhasedTangle.Families

/-!
Substitution, units, reversal and forgetting a phase in the tangle operad.
-/

/-! Bare geometry embedded by unit phases. Also forgetting. -/

namespace OAI.Geometry.Skein.PhasedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing OAI.Topology.HermitianLine FramedFamily

variable {k l m n : ℕ} {h : PhaseMode}

variable {P : OpenManifold k} {s : Set P.X} {N : Manifold.Collars.CollaredPiece 2}
  {B : OpenManifold 2}

theorem eventually_atInfinity (N : Manifold.Collars.CollaredPiece n) (p : N.inside.X → Prop) :
    (∀ᶠ x in atInfinity N, p x) ↔ ∃ K, IsCompact K ∧ ∀ x, N.interiorInclusion x ∉ K → p x := by
  change {x | p x} ∈ (cocompact N.X).comap N.interiorInclusion ↔ _
  constructor
  · rintro ⟨_, ht, h⟩
    obtain ⟨_, hk, hi⟩ := mem_cocompact.mp ht
    exact ⟨_, hk, fun _ hx => h (hi hx)⟩
  · rintro ⟨_, hk, hi⟩
    exact ⟨_, hk.compl_mem_cocompact, fun _ hx => hi _ hx⟩

theorem MatchesBoundary.sep {N : Manifold.Collars.CollaredPiece n} {d : Field N.bd}
    {a : Field (Inner N)}
    {x : N.bd.X × OpenUnit} :
    MatchesBoundary N d a x ↔
      pullFrame (CollarDomain N) N.body.innerCollar a.frame x = pullFrame
        (CollarDomain N) Prod.fst d.frame x ∧
      a.phase (N.body.innerCollar x) = d.phase x.1 :=
  ⟨fun h => ⟨congrArg Fiber.frame h, div_left_inj.mp (congrArg Fiber.phase h)⟩,
    fun h => Fiber.ext h.1 (div_left_inj.mpr h.2)⟩

theorem BoundaryFamilyOn.spots {d : P.X → Boundary h B} (hd : BoundaryFamilyOn P s d) :
    SpotPlot P B s (fun p => (d p).points) := by
  obtain ⟨_, hk, hi⟩ := mem_cocompact.mp hd.trivialAtInfinity
  exact ⟨fun _ hz => (hd.compatible _ hz).regularFrame, _, hk,
    fun _ hp _ hx => by_contradiction fun he => hx (congrArg Fiber.frame (hi he _ hp).2)⟩

theorem DecoratedTangleFamilyOn.undecorated {c : P.X → Background h N}
    {a : ∀ p, DecoratedTangle (c p)}
    (ha : DecoratedTangleFamilyOn P s a) : UndecoratedFamilyOn P s c (fun p => (a p).tangle) := by
  obtain ⟨_, hk, hi⟩ := (eventually_atInfinity _ _).mp ha.trivialAtInfinity
  obtain ⟨δ, hδ⟩ := ha.collar
  refine ⟨ha.background.boundary.spots, fun _ hz => (ha.compatible _ hz).regularFrame, ⟨_, hk, ?_⟩,
    ⟨δ, fun _ hp _ hx => (MatchesBoundary.sep.mp (hδ _ hx _ hp)).1⟩⟩
  rintro _ hp _ ⟨_, hx, rfl⟩
  exact by_contradiction fun he => hx (congrArg Fiber.frame (hi _ he _ hp))

theorem Boundary.u_one (d : Boundary .bare B) : d.phase = 1 :=
  funext fun x => (d.compatible x).unphased rfl

theorem Boundary.phases_one (d : Boundary .bare B) : d.phases = 1 :=
  funext fun _ => d.regularBackground.unphased rfl trivial

theorem Background.phases_one (c : Background .bare N) : c.phases = 1 :=
  funext fun _ => c.regularBackground.unphased rfl trivial

theorem DecoratedTangle.phase_one {c : Background .bare N} (a : DecoratedTangle c) : a.phase = 1 :=
  funext fun x => (a.compatible x).unphased rfl

theorem Boundary.unphased_ext {d e : Boundary .bare B} (hp : d.points = e.points) : d = e :=
  Boundary.ext (Field.ext (congrArg FramedPoints.w hp) (d.u_one.trans e.u_one.symm))
    (d.phases_one.trans e.phases_one.symm)

theorem Background.unphased_ext {c d : Background .bare N} (hp : c.boundary.points =
      d.boundary.points) :
    c = d :=
  Background.ext (Boundary.unphased_ext hp) (c.phases_one.trans d.phases_one.symm)

theorem DecoratedTangle.unphased_ext {c : Background .bare N} {a a' : DecoratedTangle c}
    (hp : a.tangle = a'.tangle) :
    a = a' :=
  DecoratedTangle.ext (Field.ext (congrArg Tangle.w hp) (a.phase_one.trans a'.phase_one.symm))

def unphasedBoundary [T1Space B.X] (p : FramedPoints B) : Boundary .bare B where
  points := p
  phase := 1
  phases := 1
  regularBackground := .one
  compatible x := ⟨regularFrameAt_spot p x, fun _ => rfl, by simp⟩
  trivialAtInfinity := mem_of_superset (spot_compact p).compl_mem_cocompact fun _ hx =>
    ⟨rfl, Fiber.ext (not_not.mp hx) rfl⟩

def unphasedBackground (N : Manifold.Collars.CollaredPiece 2) (p : BoundaryPoints N) :
    Background .bare N :=
  haveI : T2Space N.bd.X := N.orientedBoundary.hausdorff
  ⟨unphasedBoundary p, 1, .one, .of_forall fun _ => rfl, .of_forall fun _ => rfl⟩

theorem tangle_trivialAtInfinity {p : BoundaryPoints N} (a : Tangle N p) :
    ∀ᶠ x in atInfinity N, a.w x = 0 :=
  (eventually_atInfinity _ _).mpr ⟨_, a.relCompact.2, fun _ hx => by_contradiction fun he =>
    hx (subset_closure (mem_image_of_mem _ he))⟩

def unphasedDecoratedTangle (c : Background .bare N) (a : Undecorated c) : DecoratedTangle c where
  tangle := a
  phase := 1
  compatible x := ⟨regularFrameAt_tangle a x, fun _ => rfl, by simp⟩
  trivialAtInfinity := (tangle_trivialAtInfinity a).mono fun _ hx => Fiber.ext hx rfl
  collar :=
    let ⟨_, hδ⟩ := a.collar
    ⟨_, fun x hx => MatchesBoundary.sep.mpr ⟨hδ x hx, (congrFun c.boundary.u_one x.1).symm⟩⟩

theorem BoundaryFamilyOn.of_unphased {d : P.X → Boundary .bare B}
    (hd : SpotPlot P B s (fun p => (d p).points)) :
    BoundaryFamilyOn P s d := by
  obtain ⟨hd, _, hk, hi⟩ := hd
  exact ⟨RegularBackground.one.congr (fun z _ => (congrFun (d z.1).phases_one z.2).symm),
    fun z hz => ⟨hd z hz, fun _ => congrFun (d z.1).u_one z.2, by simp⟩,
    mem_of_superset hk.compl_mem_cocompact fun x hx p hp =>
      ⟨congrFun (d p).phases_one x,
        Fiber.ext (by_contradiction fun he => hx (hi p hp he)) (congrFun (d p).u_one x)⟩⟩

theorem BackgroundFamilyOn.of_unphased {c : P.X → Background .bare N}
    (hc : SpotPlot P N.bd s (fun p => (c p).boundary.points)) :
    BackgroundFamilyOn P s c :=
  ⟨.of_unphased hc,
    RegularBackground.one.congr (fun z _ => (congrFun (c z.1).phases_one z.2).symm),
    .of_forall fun x p _ => congrFun (c p).phases_one x,
    .of_forall fun x p _ => by rw [(c p).phases_one,(c p).boundary.phases_one]; rfl⟩

theorem DecoratedTangleFamilyOn.of_unphased {c : P.X → Background .bare N}
    {a : ∀ p, DecoratedTangle (c p)}
    (ha : UndecoratedFamilyOn P s c (fun p => (a p).tangle)) :
    DecoratedTangleFamilyOn P s a := by
  obtain ⟨_, hk, hi⟩ := ha.compact
  obtain ⟨_, hδ⟩ := ha.collar
  exact ⟨.of_unphased ha.bd,
    fun z hz => ⟨ha.inner z hz, fun _ => congrFun (a z.1).phase_one z.2, by simp⟩,
    (eventually_atInfinity _ _).mpr ⟨_, hk, fun x hx p hp => Fiber.ext
      (by_contradiction fun he => hx (hi p hp (mem_image_of_mem _ he))) (congrFun (a p).phase_one x)⟩,
    ⟨_, fun x hx p hp => MatchesBoundary.sep.mpr ⟨hδ p hp x hx,
      (congrFun (a p).phase_one _).trans (congrFun (c p).boundary.u_one _).symm⟩⟩⟩

variable {ι : Type} {M : ι → Manifold.Collars.CollaredPiece 2}

def unphasedInsertion {b : ∀ i, Background .bare (M i)} {c : Background .bare N}
    (e : ∀ i, Manifold.Collars.OrientedEmbedding (M i).inside N.inside)
    (apart : Pairwise fun i j => Disjoint (range (e i).f) (range (e j).f))
    (raw : (∀ i, Undecorated (b i)) → Undecorated c)
    (read0 : ∀ a i, pullFrame (Inner (M i)) (e i).f (raw a).w = (a i).w)
    (out0 : ∀ a a', EqOn (raw a).w (raw a').w (⋃ i, range (e i).f)ᶜ) :
    Insertion b c where
  placements := e
  disjoint_ranges := apart
  insertRaw := raw
  pull_insertRaw := read0
  insertRaw_eq_off := out0
  gauges _ := 1
  gaugeOn _ := ⟨fun _ _ _ => rfl, by simp⟩
  insert a := unphasedDecoratedTangle c (raw (fun i => (a i).tangle))
  underlying_insert _ := rfl
  pull_insert a i := Field.ext (read0 _ i) ((div_one _).trans (a i).phase_one.symm)
  insert_eq_off _ _ _ hx := Fiber.ext (out0 _ _ hx) rfl

theorem Insertion.gauges_one {b : ∀ i, Background .bare (M i)} {c : Background .bare N}
    (F : Insertion b c) : F.gauges = 1 :=
  funext fun i => funext fun _ => (F.gaugeOn i).unphased rfl trivial

theorem Insertion.unphased_ext {b : ∀ i, Background .bare (M i)} {c : Background .bare N}
    {F G : Insertion b c} (he : ∀ i, (F.placements i).f = (G.placements i).f) (hr : F.insertRaw =
        G.insertRaw) : F = G :=
  Insertion.ext he (F.gauges_one.trans G.gauges_one.symm) hr
    (funext fun _ => DecoratedTangle.unphased_ext
        (by rw [F.underlying_insert, G.underlying_insert, hr]))

theorem InsertionFamilyOn.of_unphased
    {b : P.X → ∀ i, Background .bare (M i)} {c : P.X → Background .bare N}
    {F : ∀ p, Insertion (b p) (c p)}
    (dom : ∀ i, BackgroundFamilyOn P s (fun p => b p i))
    (cod : BackgroundFamilyOn P s c)
    (hsmooth : ∀ i (z : P.X × (M i).inside.X), z.1 ∈ s →
      SmoothGermWithin (P.prod (Inner (M i))) (Inner N) (fun y => ((F y.1).placements i).f y.2) (Prod.fst ⁻¹' s) z)
    (onRaw : ∀ {l : ℕ} {Q : OpenManifold l} [T2Space Q.X] {t : Set Q.X} {r : Q.X → P.X},
      SmoothChangeOn Q P t s r → IsCompact t →
      ∀ a : ∀ q i, Undecorated (b (r q) i),
        (∀ i, UndecoratedFamilyOn Q t (fun q => b (r q) i) (fun q => a q i)) →
        UndecoratedFamilyOn Q t (fun q => c (r q)) (fun q => (F (r q)).insertRaw (a q))) :
    InsertionFamilyOn P s F where
  dom := dom
  cod := cod
  smooth := hsmooth
  gauge i := ⟨fun _ z _ => ((F z.1).gaugeOn i).unphased rfl trivial, by simp⟩
  insertRaw_familyOn := @onRaw
  insert_familyOn hr ht a ha := .of_unphased (by
    simp only [Insertion.underlying_insert]
    exact onRaw hr ht (fun q i => (a q i).tangle) (fun i => (ha i).undecorated))

def Boundary.forget (d : Boundary h B) : Boundary .bare B where
  points := d.points
  phase := 1
  phases := 1
  regularBackground := .one
  compatible x := ⟨(d.compatible x).regularFrame, fun _ => rfl, by simp⟩
  trivialAtInfinity := mem_of_superset (spot_compact d.points).compl_mem_cocompact fun _ hx =>
    ⟨rfl, Fiber.ext (not_not.mp hx) rfl⟩

def Background.forget (c : Background h N) : Background .bare N :=
  ⟨c.boundary.forget, 1, .one, .of_forall fun _ => rfl, .of_forall fun _ => rfl⟩

def DecoratedTangle.forget {c : Background h N} (a : DecoratedTangle c) :
    DecoratedTangle c.forget :=
  unphasedDecoratedTangle _ a.tangle

def Insertion.forget {b : ∀ i, Background h (M i)} {c : Background h N} (F : Insertion b c) :
    Insertion (fun i => (b i).forget) c.forget :=
  unphasedInsertion F.placements F.disjoint_ranges F.insertRaw F.pull_insertRaw F.insertRaw_eq_off

theorem Insertion.forget_decoratedTangle {b : ∀ i, Background h (M i)} {c : Background h N}
    (F : Insertion b c) (a : ∀ i, DecoratedTangle (b i)) :
    F.forget.insert (fun i => (a i).forget) = (F.insert a).forget :=
  DecoratedTangle.unphased_ext (F.underlying_insert a).symm

theorem BoundaryFamilyOn.forget {d : P.X → Boundary h B}
    (hd : BoundaryFamilyOn P s d) :
    BoundaryFamilyOn P s (fun p => (d p).forget) :=
  .of_unphased hd.spots

theorem BackgroundFamilyOn.forget {c : P.X → Background h N}
    (hc : BackgroundFamilyOn P s c) :
    BackgroundFamilyOn P s (fun p => (c p).forget) :=
  .of_unphased hc.boundary.spots

theorem DecoratedTangleFamilyOn.forget {c : P.X → Background h N} {a : ∀ p, DecoratedTangle (c p)}
    (ha : DecoratedTangleFamilyOn P s a) :
    DecoratedTangleFamilyOn P s (fun p => (a p).forget) :=
  .of_unphased ha.undecorated

theorem InsertionFamilyOn.forget {b : P.X → ∀ i, Background h (M i)} {c : P.X → Background h N}
    {F : ∀ p, Insertion (b p) (c p)}
    (hF : InsertionFamilyOn P s F) :
    InsertionFamilyOn P s (fun p => (F p).forget) :=
  .of_unphased (fun i => (hF.dom i).forget) hF.cod.forget hF.smooth (@hF.insertRaw_familyOn)

theorem BoundaryFamily.forget {d : s → Boundary h B}
    (hd : BoundaryFamily P d) :
    BoundaryFamily P (fun p => (d p).forget) :=
  fun ρ hρ => (hd ρ hρ).forget

theorem BackgroundFamily.forget {c : s → Background h N}
    (hc : BackgroundFamily P c) :
    BackgroundFamily P (fun p => (c p).forget) :=
  fun ρ hρ => (hc ρ hρ).forget

theorem DecoratedTangleFamily.forget {c : s → Background h N} {a : ∀ p, DecoratedTangle (c p)}
    (ha : DecoratedTangleFamily P a) :
    DecoratedTangleFamily P (fun p => (a p).forget) :=
  fun ρ hρ => (ha ρ hρ).forget

theorem InsertionFamily.forget {b : s → ∀ i, Background h (M i)} {c : s → Background h N}
    {F : ∀ p, Insertion (b p) (c p)}
    (hF : InsertionFamily P F) :
    InsertionFamily P (fun p => (F p).forget) :=
  fun ρ hρ => (hF ρ hρ).forget

end

end OAI.Geometry.Skein.PhasedTangle

/-! Ambient orientation reversal. -/

namespace OAI.Geometry.Skein.PhasedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing OAI.Topology.HermitianLine FramedFamily

variable {k l m n : ℕ} {h : PhaseMode}

variable {P : OpenManifold k} {s : Set P.X}
variable {ι : Type} {M : ι → Manifold.Collars.CollaredPiece 2}
  {N : Manifold.Collars.CollaredPiece 2}

def Background.opposite (c : Background h N) : Background h N.neg :=
  ⟨c.boundary, c.phases, c.regularBackground, c.trivialAtInfinity, c.collar⟩

def undecoratedOpposite (c : Background h N) (a : Undecorated c) : Undecorated c.opposite :=
  ⟨a.w, a.neat, a.collar, a.relCompact⟩

def DecoratedTangle.opposite {c : Background h N} (a : DecoratedTangle c) :
    DecoratedTangle c.opposite :=
  ⟨undecoratedOpposite c a.tangle, a.phase, a.compatible, a.trivialAtInfinity, a.collar⟩

def undecoratedBack (c : Background h N) (a : Undecorated c.opposite) : Undecorated c :=
  ⟨a.w, a.neat, a.collar, a.relCompact⟩

def decoratedTangleBack (c : Background h N) (a : DecoratedTangle c.opposite) : DecoratedTangle c :=
  ⟨undecoratedBack c a.tangle, a.phase, a.compatible, a.trivialAtInfinity, a.collar⟩

def Insertion.opposite {b : ∀ i, Background h (M i)} {c : Background h N} (F : Insertion b c) :
    Insertion (M := fun i => (M i).neg) (fun i => (b i).opposite) c.opposite where
  placements i := (F.placements i).neg
  disjoint_ranges := F.disjoint_ranges
  insertRaw a := undecoratedOpposite c (F.insertRaw (fun i => undecoratedBack (b i) (a i)))
  pull_insertRaw _ i := F.pull_insertRaw _ i
  insertRaw_eq_off _ _ := F.insertRaw_eq_off _ _
  gauges := F.gauges
  gaugeOn := F.gaugeOn
  insert a := (F.insert (fun i => decoratedTangleBack (b i) (a i))).opposite
  underlying_insert _ := congrArg (undecoratedOpposite c) (F.underlying_insert _)
  pull_insert _ i := F.pull_insert _ i
  insert_eq_off _ _ := F.insert_eq_off _ _

theorem BackgroundFamilyOn.back {c : P.X → Background h N}
    (hc : BackgroundFamilyOn P s (fun p => (c p).opposite)) : BackgroundFamilyOn P s c :=
  ⟨hc.boundary, hc.regularBackground, hc.trivialAtInfinity, hc.collar⟩

theorem DecoratedTangleFamilyOn.back {c : P.X → Background h N}
    {a : ∀ p, DecoratedTangle (c p).opposite}
    (ha : DecoratedTangleFamilyOn P s a) :
    DecoratedTangleFamilyOn P s (fun p => decoratedTangleBack (c p) (a p)) :=
  ⟨ha.background.back, ha.compatible, ha.trivialAtInfinity, ha.collar⟩

theorem UndecoratedFamilyOn.back {c : P.X → Background h N} {a : ∀ p, Undecorated (c p).opposite}
    (ha : UndecoratedFamilyOn P s (fun p => (c p).opposite) a) :
    UndecoratedFamilyOn P s c (fun p => undecoratedBack (c p) (a p)) :=
  ⟨ha.bd, ha.inner, ha.compact, ha.collar⟩

theorem UndecoratedFamilyOn.opposite {c : P.X → Background h N} {a : ∀ p, Undecorated (c p)}
    (ha : UndecoratedFamilyOn P s c a) :
    UndecoratedFamilyOn P s (fun p => (c p).opposite) (fun p => undecoratedOpposite (c p) (a p)) :=
  ⟨ha.bd, ha.inner, ha.compact, ha.collar⟩

theorem BackgroundFamilyOn.opposite {c : P.X → Background h N}
    (hc : BackgroundFamilyOn P s c) :
    BackgroundFamilyOn P s (fun p => (c p).opposite) :=
  ⟨hc.boundary, hc.regularBackground, hc.trivialAtInfinity, hc.collar⟩

theorem DecoratedTangleFamilyOn.opposite {c : P.X → Background h N} {a : ∀ p, DecoratedTangle (c p)}
    (ha : DecoratedTangleFamilyOn P s a) :
    DecoratedTangleFamilyOn P s (fun p => (a p).opposite) :=
  ⟨ha.background.opposite, ha.compatible, ha.trivialAtInfinity, ha.collar⟩

theorem InsertionFamilyOn.opposite {b : P.X → ∀ i, Background h (M i)} {c : P.X → Background h N}
    {F : ∀ p, Insertion (b p) (c p)}
    (hF : InsertionFamilyOn P s F) :
    InsertionFamilyOn P s (fun p => (F p).opposite) :=
  ⟨fun i => (hF.dom i).opposite, hF.cod.opposite, hF.smooth, hF.gauge,
    fun hr ht a ha =>
      (hF.insertRaw_familyOn hr ht (fun q i => undecoratedBack _ (a q i))
          (fun i => (ha i).back)).opposite,
    fun hr ht a ha =>
      (hF.insert_familyOn hr ht (fun q i => decoratedTangleBack _ (a q i)) (fun i => (ha i).back)).opposite⟩

theorem BackgroundFamily.opposite {c : s → Background h N}
    (hc : BackgroundFamily P c) :
    BackgroundFamily P (fun p => (c p).opposite) :=
  fun ρ hρ => (hc ρ hρ).opposite

theorem DecoratedTangleFamily.opposite {c : s → Background h N} {a : ∀ p, DecoratedTangle (c p)}
    (ha : DecoratedTangleFamily P a) :
    DecoratedTangleFamily P (fun p => (a p).opposite) :=
  fun ρ hρ => (ha ρ hρ).opposite

theorem InsertionFamily.opposite {b : s → ∀ i, Background h (M i)} {c : s → Background h N}
    {F : ∀ p, Insertion (b p) (c p)}
    (hF : InsertionFamily P F) :
    InsertionFamily P (fun p => (F p).opposite) :=
  fun ρ hρ => (hF ρ hρ).opposite

end

end OAI.Geometry.Skein.PhasedTangle

/-! Unary unit and nullary operations. -/

namespace OAI.Geometry.Skein.PhasedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing OAI.Topology.HermitianLine FramedFamily

variable {k l m n : ℕ} {h : PhaseMode}

theorem place_here {G H : Manifold.Collars.OrientedManifold n}
    (e : Manifold.Collars.OrientedEmbedding G H) (x : G.X) :
    LocalDiffeoAt G.toOpenManifold H.toOpenManifold e.f x :=
  e.preservesOrientation.regular x

variable {P : OpenManifold k} {s : Set P.X}
variable {ι : Type} {M : ι → Manifold.Collars.CollaredPiece 2}
  {N : Manifold.Collars.CollaredPiece 2}

section
variable [Subsingleton ι]

private def singlePlace (i j : ι) : Manifold.Collars.OrientedEmbedding (M j).inside (M i).inside :=
  Eq.rec (motive := fun k _ => Manifold.Collars.OrientedEmbedding (M j).inside (M k).inside)
    (.refl _) (Subsingleton.elim j i)

def Insertion.unit (b : ∀ i, Background h (M i)) (i : ι) : Insertion b (b i) where
  placements := singlePlace i
  disjoint_ranges := fun _ _ hij => (hij (Subsingleton.elim ..)).elim
  insertRaw a := a i
  pull_insertRaw _ j := by cases Subsingleton.elim j i; exact pullFrame_id _
  insertRaw_eq_off _ _ _ hx := (hx (mem_iUnion.mpr ⟨i, _, rfl⟩)).elim
  gauges _ := 1
  gaugeOn j := by cases Subsingleton.elim j i; exact GaugeOn.refl
  insert a := a i
  underlying_insert _ := rfl
  pull_insert _ j := by cases Subsingleton.elim j i; exact gaugePull_id _
  insert_eq_off _ _ _ hx := (hx (mem_iUnion.mpr ⟨i, _, rfl⟩)).elim

theorem Insertion.e_unit (b : ∀ i, Background h (M i)) (i : ι) :
    (unit b i).placements i = .refl _ := rfl

theorem InsertionFamilyOn.unit {b : P.X → ∀ i, Background h (M i)}
    (i : ι) (hb : BackgroundFamilyOn P s (fun p => b p i)) :
    InsertionFamilyOn P s (fun p => Insertion.unit (b p) i) where
  dom j := by cases Subsingleton.elim j i; exact hb
  cod := hb
  smooth j := by cases Subsingleton.elim j i; exact fun _ _ => smoothAt_snd.smoothGermWithin
  gauge j := by cases Subsingleton.elim j i; exact GaugeOn.refl
  insertRaw_familyOn _ _ _ ha := ha i
  insert_familyOn _ _ _ ha := ha i

theorem InsertionFamily.unit {b : s → ∀ i, Background h (M i)}
    (i : ι) (hb : BackgroundFamily P (fun p => b p i)) :
    InsertionFamily P (fun p => Insertion.unit (b p) i) :=
  fun ρ hρ => .unit i (hb ρ hρ)

end

variable [IsEmpty ι]

def Insertion.null (b : ∀ i, Background h (M i)) {c : Background h N} (a : DecoratedTangle c) :
    Insertion b c where
  placements i := isEmptyElim i
  disjoint_ranges := fun i => isEmptyElim i
  insertRaw _ := a.tangle
  pull_insertRaw _ i := isEmptyElim i
  insertRaw_eq_off _ _ _ _ := rfl
  gauges i := isEmptyElim i
  gaugeOn i := isEmptyElim i
  insert _ := a
  underlying_insert _ := rfl
  pull_insert _ i := isEmptyElim i
  insert_eq_off _ _ _ _ := rfl

theorem InsertionFamilyOn.null (b : P.X → ∀ i, Background h (M i)) {c : P.X → Background h N}
    {a : ∀ p, DecoratedTangle (c p)} (ha : DecoratedTangleFamilyOn P s a) :
    InsertionFamilyOn P s (fun p => Insertion.null (b p) (a p)) where
  dom i := isEmptyElim i
  cod := ha.background
  smooth i := isEmptyElim i
  gauge i := isEmptyElim i
  insertRaw_familyOn hr _ _ _ := (ha.reparam hr).undecorated
  insert_familyOn hr _ _ _ := ha.reparam hr

theorem InsertionFamily.null (b : s → ∀ i, Background h (M i)) {c : s → Background h N}
    {a : ∀ p, DecoratedTangle (c p)} (ha : DecoratedTangleFamily P a) :
    InsertionFamily P (fun p => Insertion.null (b p) (a p)) :=
  fun ρ hρ => .null _ (ha ρ hρ)

end

end OAI.Geometry.Skein.PhasedTangle

/-! Composition using any partition of the input indices. -/

namespace OAI.Geometry.Skein.PhasedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing OAI.Topology.HermitianLine FramedFamily

variable {k l m n : ℕ} {h : PhaseMode}

variable {ι κ : Type} {J : κ → Type} {r : ∀ j, J j → ι}

def InputPartition (r : ∀ j, J j → ι) : Prop :=
  Bijective (fun x : Σ j, J j => r x.1 x.2)

theorem InputPartition.cover (hr : InputPartition r) (i : ι) : ∃ j x, r j x = i :=
  let ⟨⟨_, _⟩, hi⟩ := hr.2 i
  ⟨_, _, hi⟩

def InputPartition.assembleFamily (hr : InputPartition r) (A : ι → Type)
    (f : ∀ j x, A (r j x)) (i : ι) : A i :=
  have h := (hr.cover i).choose_spec
  h.choose_spec ▸ f _ _

theorem InputPartition.pack_apply (hr : InputPartition r) (A : ι → Type)
    (f : ∀ j x, A (r j x)) (j : κ) (x : J j) :
    hr.assembleFamily A f (r j x) = f j x := by
  have H (p : Σ j, J j) (e : r p.1 p.2 = r j x) :
      (e ▸ f p.1 p.2 : A (r j x)) = f j x := by
    have eq : p = ⟨j, x⟩ := hr.1 e
    subst p
    rfl
  exact H ⟨_, _⟩ _

variable {M : ι → Manifold.Collars.CollaredPiece 2} {N : κ → Manifold.Collars.CollaredPiece 2}
  {T : Manifold.Collars.CollaredPiece 2}
  {c : ∀ j, Background h (N j)} {d : Background h T}

def Insertion.subst (F : Insertion c d) (b : ∀ i, Background h (M i)) (hr : InputPartition r)
    (G : ∀ j, Insertion (fun x => b (r j x)) (c j)) : Insertion b d := by
  let e := hr.assembleFamily (fun i => Manifold.Collars.OrientedEmbedding (M i).inside T.inside)
    (fun j x => ((G j).placements x).comp (F.placements j))
  let g := hr.assembleFamily (fun i => (M i).inside.X → Circle)
    (fun j x => (F.gauges j ∘ ((G j).placements x).f) * (G j).gauges x)
  have he j x : e (r j x) = ((G j).placements x).comp (F.placements j) := hr.pack_apply ..
  have hg j x : g (r j x) = (F.gauges j ∘ ((G j).placements x).f) * (G j).gauges x :=
    hr.pack_apply ..
  have outside j y (hy : (F.placements j).f y ∉ ⋃ i, range (e i).f) :
      y ∉ ⋃ x, range ((G j).placements x).f := by
    intro hm
    obtain ⟨x, z, rfl⟩ := mem_iUnion.mp hm
    exact hy (mem_iUnion.mpr ⟨r j x, by rw [he]; exact ⟨z, rfl⟩⟩)
  refine ⟨e, ?_, fun a => F.insertRaw (fun j => (G j).insertRaw (fun x => a (r j x))), ?_, ?_,
    g, ?_, fun a => F.insert (fun j => (G j).insert (fun x => a (r j x))), ?_, ?_, ?_⟩
  · intro i i' hi
    obtain ⟨j, x, rfl⟩ := hr.cover i
    obtain ⟨j', x', rfl⟩ := hr.cover i'
    rw [he, he]
    apply disjoint_left.mpr
    rintro _ ⟨y, rfl⟩ ⟨z, hz⟩
    by_cases h : j = j'
    · subst j'
      exact disjoint_left.mp ((G j).disjoint_ranges (show x ≠ x' by rintro rfl; contradiction))
        ⟨y, rfl⟩ ⟨z, (F.placements j).inj hz⟩
    exact disjoint_left.mp (F.disjoint_ranges h) ⟨_, rfl⟩ ⟨_, hz⟩
  · intro a i
    obtain ⟨j, x, rfl⟩ := hr.cover i
    rw [he]
    have hsmooth := fun z => (place_here ((G j).placements x) z).smoothAt
    rw [show (((G j).placements x).comp (F.placements j)).f = _ from
      (rfl : _ = (F.placements j).f ∘ ((G j).placements x).f)]
    funext z
    rw [← (hsmooth z).pullFrame_comp (place_here (F.placements j) _).smoothAt, F.pull_insertRaw]
    exact congrFun ((G j).pull_insertRaw _ x) z
  · intro _ _ w hw
    by_cases hm : w ∈ ⋃ j, range (F.placements j).f
    · obtain ⟨j, y, rfl⟩ := mem_iUnion.mp hm
      rw [← (place_here (F.placements j) y).cancel, F.pull_insertRaw, F.pull_insertRaw]
      exact (G j).insertRaw_eq_off _ _ (outside j y hw)
    · exact F.insertRaw_eq_off _ _ hm
  · intro i
    obtain ⟨j, x, rfl⟩ := hr.cover i
    rw [he, hg]
    exact ((G j).gaugeOn x).trans
      ((F.gaugeOn j).comp ((G j).placements x).embedding.continuous.continuousOn (mapsTo_univ ..))
  · intro a
    exact (F.underlying_insert _).trans (congrArg F.insertRaw
        (funext fun j => (G j).underlying_insert _))
  · intro a i
    obtain ⟨j, x, rfl⟩ := hr.cover i
    rw [he, hg, show (((G j).placements x).comp (F.placements j)).f = (F.placements j).f ∘
        ((G j).placements x).f from rfl]
    funext z
    rw [← gaugePull_comp (place_here ((G j).placements x) z).smoothAt
        (place_here (F.placements j) _).smoothAt, F.pull_insert]
    exact congrFun ((G j).pull_insert _ x) z
  · intro _ _ w hw
    by_cases hm : w ∈ ⋃ j, range (F.placements j).f
    · obtain ⟨j, y, rfl⟩ := mem_iUnion.mp hm
      rw [← gaugePull_cancel (g := F.gauges j) (place_here (F.placements j) y).bij.2, F.pull_insert,
          F.pull_insert]
      exact (G j).insert_eq_off _ _ (outside j y hw)
    · exact F.insert_eq_off _ _ hm

theorem Insertion.placements_subst (F : Insertion c d) (b : ∀ i, Background h (M i))
    (hr : InputPartition r)
    (G : ∀ j, Insertion (fun x => b (r j x)) (c j)) (j : κ) (x : J j) :
    (F.subst b hr G).placements (r j x) = ((G j).placements x).comp (F.placements j) :=
  hr.pack_apply (fun i => Manifold.Collars.OrientedEmbedding (M i).inside T.inside)
    (fun j x => ((G j).placements x).comp (F.placements j)) j x

theorem Insertion.gauges_subst (F : Insertion c d) (b : ∀ i, Background h (M i))
    (hr : InputPartition r)
    (G : ∀ j, Insertion (fun x => b (r j x)) (c j)) (j : κ) (x : J j) :
    (F.subst b hr G).gauges (r j x) = (F.gauges j ∘ ((G j).placements x).f) * (G j).gauges x :=
  hr.pack_apply (fun i => (M i).inside.X → Circle) (fun j x => (F.gauges j ∘
        ((G j).placements x).f) * (G j).gauges x) j x

variable {P : OpenManifold k} {s : Set P.X}

theorem InsertionFamilyOn.subst
    {c : P.X → ∀ j, Background h (N j)} {d : P.X → Background h T}
    {F : ∀ p, Insertion (c p) (d p)} (hF : InsertionFamilyOn P s F)
    (b : P.X → ∀ i, Background h (M i)) (hr : InputPartition r)
    (G : ∀ p j, Insertion (fun x => b p (r j x)) (c p j))
    (hG : ∀ j, InsertionFamilyOn P s (fun p => G p j)) :
    InsertionFamilyOn P s (fun p => (F p).subst (b p) hr (G p)) := by
  let H (j : κ) (x : J j) (y : P.X × (M (r j x)).inside.X) :=
    (y.1, ((G y.1 j).placements x).f y.2)
  have hH j x : SmoothChangeOn (P.prod (Inner (M (r j x)))) (P.prod (Inner (N j)))
      (Prod.fst ⁻¹' s) (Prod.fst ⁻¹' s) (H j x) :=
    ⟨fun _ => id, fun z hz => smoothAt_fst.smoothGermWithin.pair ((hG j).smooth x z hz)⟩
  refine ⟨?_, hF.cod, ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨j, x, rfl⟩ := hr.cover i
    exact (hG j).dom x
  · intro i
    obtain ⟨j, x, rfl⟩ := hr.cover i
    intro z hz
    simp only [Insertion.placements_subst]
    exact SmoothGermWithin.comp (A := P.prod (Inner (M (r j x)))) (B := P.prod (Inner (N j)))
      (C := Inner T) (f := H j x) (x := z) (g := fun y => ((F y.1).placements j).f y.2)
      (hF.smooth j (H j x z) hz) ((hH j x).smooth z hz) hz ((hH j x).near z)
  · intro i
    obtain ⟨j, x, rfl⟩ := hr.cover i
    simp only [Insertion.placements_subst, Insertion.gauges_subst]
    exact ((hG j).gauge x).trans ((hF.gauge j).comp (hH j x).cts (hH j x).maps)
  · intro _ _ _ _ u hu ht a ha
    exact hF.insertRaw_familyOn hu ht (fun q j => (G (u q) j).insertRaw (fun x => a q (r j x)))
      (fun j => (hG j).insertRaw_familyOn hu ht _ (fun x => ha _))
  · intro _ _ _ _ u hu ht a ha
    exact hF.insert_familyOn hu ht (fun q j => (G (u q) j).insert (fun x => a q (r j x)))
      (fun j => (hG j).insert_familyOn hu ht _ (fun x => ha _))

theorem InsertionFamily.subst
    {c : s → ∀ j, Background h (N j)} {d : s → Background h T}
    {F : ∀ p, Insertion (c p) (d p)} (hF : InsertionFamily P F)
    (b : s → ∀ i, Background h (M i)) (hr : InputPartition r)
    (G : ∀ p j, Insertion (fun x => b p (r j x)) (c p j))
    (hG : ∀ j, InsertionFamily P (fun p => G p j)) :
    InsertionFamily P (fun p => (F p).subst (b p) hr (G p)) :=
  fun ρ hρ => (hF ρ hρ).subst (fun p => b (ρ p)) hr (fun p => G (ρ p)) (fun j => hG j ρ hρ)

end

end OAI.Geometry.Skein.PhasedTangle

/-! `Field` constructors and elementary transport rules. -/

namespace OAI.Geometry.Skein.PhasedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle

variable {k l m n : ℕ} {h : PhaseMode}
variable {P : OpenManifold k} {s : Set P.X} {N : Manifold.Collars.CollaredPiece 2}

theorem Boundary.exists_of_field {X : OpenManifold 2} {L : X.X → LocalPhases} {p : Field X}
    (b : RegularBackground h L univ) (g : CompatibleField h X L p)
    (s : ∀ᶠ x in cocompact X.X, L x = 1 ∧ p x = 0) :
    ∃ d : Boundary h X, d.phases = L ∧ d.field = p := by
  obtain ⟨_, k, c⟩ := mem_cocompact.mp s
  have z := fun x => (g x).regularFrame
  obtain ⟨d, e⟩ := mk_spot z (k.of_isClosed_subset (closed_of_regularFrameAt z)
    (fun _ a => by_contradiction fun n => a (congrArg Fiber.frame (c n).2)))
  have j : makeField d.w p.phase = p := Field.ext e rfl
  exact ⟨⟨d, p.phase, L, b, by rw [j]; exact g, by rw [j]; exact s⟩, rfl, j⟩

def DecoratedTangle.ofField {b : Background h N} (p : Field (Inner N))
    (g : CompatibleField h (Inner N) b.phases p)
    (s : ∀ᶠ x in atInfinity N, p x = 0)
    (c : ∀ᶠ x in nearBoundary N, MatchesBoundary N b.boundary.field p x) :
    DecoratedTangle b where
  tangle := ofRegularFrameAt (fun x => (g x).regularFrame)
    (let ⟨_, d⟩ := c; ⟨_, fun x k => (MatchesBoundary.sep.mp (d x k)).1⟩)
    (by
      obtain ⟨_, k, d⟩ := (eventually_atInfinity _ _).mp s
      refine ⟨_, k, ?_⟩
      rintro _ ⟨x, h, rfl⟩
      exact by_contradiction fun n => h (congrArg Fiber.frame (d _ n)))
  phase := p.phase
  compatible := g
  trivialAtInfinity := s
  collar := c

variable {A : OpenManifold m} {B : OpenManifold n} {f : A.X → B.X}

theorem CompatibleField.pull {L : B.X → LocalPhases} {p : Field B} (g : CompatibleField h B L p)
    (hf : ∀ x, LocalDiffeoAt A B f x) :
    CompatibleField h A (L ∘ f) (gaugePull A f 1 p) :=
  fun x => (g _).pull (hf x).smoothAt (.of_forall fun _ => trivial) .refl
    (fun y => ((g _).regularFrame.surjective y).comp (hf x).bij.2)

theorem CompatibleFamily.pull {L : P.X → B.X → LocalPhases} {p : P.X → Field B}
    (g : CompatibleFamily h P B s L p) (hf : ∀ x, LocalDiffeoAt A B f x) :
    CompatibleFamily h P A s (fun x => L x ∘ f) (fun x => gaugePull A f 1 (p x)) := by

  intro z hz
  have t : SmoothAt (P.prod A) B (f ∘ Prod.snd) z := (hf _).smoothAt.comp smoothAt_snd
  let d := g («over» (f ∘ Prod.snd) z) hz
  exact d.pull (G := 1) (area hz) t.smoothGermWithin self_mem_nhdsWithin .refl
    (fun y => (d.regularFrame.surjective hz y).comp (hf _).bij.2)

theorem gaugePull_one_comp {C : OpenManifold k} {i : B.X → C.X} {x : A.X}
    (hf : SmoothAt A B f x) (hi : SmoothAt B C i (f x)) (c : Field C) :
    gaugePull A f 1 (gaugePull B i 1 c) x = gaugePull A (i ∘ f) 1 c x := by rw [gaugePull_comp hf hi, mul_one]; rfl

theorem gaugePull_one_zero {x : A.X} {p : Field B} (h : p (f x) = 0) :
    gaugePull A f 1 p x = 0 :=
  (gaugePull_mono (c := 0) h).trans (congrFun (gaugePull_zero f) x)

theorem Insertion.eq_unit {ι : Type} [Subsingleton ι] {M : ι → Manifold.Collars.CollaredPiece 2}
    {b : ∀ i, Background h (M i)} {i : ι} {F : Insertion b (b i)}
    (e : (F.placements i).f = id) (g : F.gauges i = 1) :
    F = Insertion.unit b i := by
  apply Insertion.ext
  · intro j
    cases Subsingleton.elim j i
    exact e
  · funext j
    cases Subsingleton.elim j i
    exact g
  · exact funext fun a => tangle_ext (by simpa [e, pullFrame_id] using! F.pull_insertRaw a i)
  · exact funext fun a => DecoratedTangle.ext
      (by simpa [e, g, gaugePull_id] using! F.pull_insert a i)

end

end OAI.Geometry.Skein.PhasedTangle
