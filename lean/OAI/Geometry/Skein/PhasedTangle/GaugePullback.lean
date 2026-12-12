import OAI.Geometry.Skein.FramedFamily.FramedPoints
import OAI.Geometry.Skein.FramingClass
import OAI.Geometry.Skein.PhasedTangle.LocalPhases

/-!
Gauges transport phase decorations and their compatibility conditions along tangle placements.
-/

namespace OAI.Geometry.Skein.PhasedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing OAI.Topology.HermitianLine FramedFamily

variable {k l m n : ℕ} {h : PhaseMode}

structure Fiber (A : OpenManifold m) where
  frame : A.atlas.E →L[ℝ] Skein.Euclidean 2
  phase : Circle

instance (A : OpenManifold m) : Zero (Fiber A) := ⟨⟨0, 1⟩⟩

abbrev Field (A : OpenManifold m) := A.X → Fiber A

abbrev Field.frame {A : OpenManifold m} (a : Field A) : Frame A := fun x => (a x).frame

abbrev Field.phase {A : OpenManifold m} (a : Field A) : A.X → Circle := fun x => (a x).phase

abbrev makeField {A : OpenManifold m} (w : Frame A) (u : A.X → Circle) : Field A :=
  fun x => ⟨w x, u x⟩

def gaugePull (A : OpenManifold m) {B : OpenManifold n} (f : A.X → B.X) (g : A.X → Circle)
    (b : Field B) :
    Field A :=
  makeField (pullFrame A f b.frame) ((b.phase ∘ f) / g)

structure CompatibleAt (h : PhaseMode) (A : OpenManifold m) (L : A.X → LocalPhases) (a : Field A)
    (R : Set A.X) (x : A.X) : Prop where
  regularFrame : RegularFrameAt A a.frame x
  unphased : h = .bare → a.phase x = 1
  phased : h = .lifted → (line L * phaseLine A a.frame).SectionWithinAt a.phase R x

structure FamilyCompatibleAt (h : PhaseMode) (P : OpenManifold k) (A : OpenManifold m) (s : Set P.X)
    (L : P.X → A.X → LocalPhases) (a : P.X → Field A)
    (R : Set (P.X × A.X)) (z : P.X × A.X) : Prop where
  regularFrame : RegularFamilyAt P A s (fun p => (a p).frame) z
  unphased : h = .bare → (a z.1).phase z.2 = 1
  phased : h = .lifted →
    (line (uncurry L) * familyPhaseLine P A s (fun p => (a p).frame)).SectionWithinAt (fun y => (a y.1).phase y.2) R z

abbrev CompatibleField (h : PhaseMode) (A : OpenManifold m) (L : A.X → LocalPhases) (a : Field A) :=
  ∀ x, CompatibleAt h A L a univ x

abbrev CompatibleFamily (h : PhaseMode) (P : OpenManifold k) (A : OpenManifold m) (s : Set P.X)
    (L : P.X → A.X → LocalPhases) (a : P.X → Field A) :=
  ∀ z : P.X × A.X, z.1 ∈ s → FamilyCompatibleAt h P A s L a (Prod.fst ⁻¹' s) z

structure RegularBackground (h : PhaseMode) {X : Type} [TopologicalSpace X] (L : X → LocalPhases)
    (s : Set X) : Prop where
  reg : Regular L s
  unphased : h = .bare → EqOn L 1 s

/-- Gauge condition between backgrounds on same space (usually second one is pulled back along a
map). -/
structure GaugeOn (h : PhaseMode) {X : Type} [TopologicalSpace X] (L M : X → LocalPhases)
    (g : X → Circle) (s : Set X) : Prop where
  unphased : h = .bare → EqOn g 1 s
  phased : h = .lifted → (line M / line L).SectionOn g s

abbrev Inner (M : Manifold.Collars.CollaredPiece n) := M.inside.toOpenManifold

abbrev CollarDomain (M : Manifold.Collars.CollaredPiece n) := M.bd.prod openUnitInterval

abbrev atInfinity (M : Manifold.Collars.CollaredPiece n) :=
  (cocompact M.X).comap M.interiorInclusion

def nearBoundary (M : Manifold.Collars.CollaredPiece n) : Filter (M.bd.X × OpenUnit) where
  sets := {s | ∃ d : OpenUnit, ∀ x : M.bd.X × OpenUnit, x.2 < d → x ∈ s}
  univ_sets := ⟨⟨1/2, by norm_num⟩, fun _ _ => trivial⟩
  sets_of_superset := fun ⟨_, hd⟩ h => ⟨_, fun _ hx => h (hd _ hx)⟩
  inter_sets := fun ⟨d, hd⟩ ⟨d', hd'⟩ =>
    ⟨min d d', fun _ hx => ⟨hd _ (lt_min_iff.mp hx).1, hd' _ (lt_min_iff.mp hx).2⟩⟩

abbrev MatchesBoundary (M : Manifold.Collars.CollaredPiece n) (b : Field M.bd) (a : Field (Inner M))
    (x : M.bd.X × OpenUnit) :=
  gaugePull (CollarDomain M) M.body.innerCollar 1 a x = gaugePull (CollarDomain M) Prod.fst 1 b x

structure Boundary (h : PhaseMode) (A : OpenManifold 2) where
  points : FramedPoints A
  phase : A.X → Circle
  phases : A.X → LocalPhases
  regularBackground : RegularBackground h phases univ
  compatible : CompatibleField h A phases (makeField points.w phase)
  trivialAtInfinity : ∀ᶠ x in cocompact A.X, phases x = 1 ∧ makeField points.w phase x = 0

abbrev Boundary.field {A : OpenManifold 2} (d : Boundary h A) := makeField d.points.w d.phase

structure Background (h : PhaseMode) (M : Manifold.Collars.CollaredPiece 2) where
  boundary : Boundary h M.bd
  phases : M.inside.X → LocalPhases
  regularBackground : RegularBackground h phases univ
  trivialAtInfinity : ∀ᶠ x in atInfinity M, phases x = 1
  collar : ∀ᶠ x in nearBoundary M, phases (M.body.innerCollar x) = boundary.phases x.1

abbrev Undecorated {M : Manifold.Collars.CollaredPiece 2} (b : Background h M) :=
  Tangle M b.boundary.points

structure DecoratedTangle {M : Manifold.Collars.CollaredPiece 2} (b : Background h M) where
  tangle : Undecorated b
  phase : M.inside.X → Circle
  compatible : CompatibleField h (Inner M) b.phases (makeField tangle.w phase)
  trivialAtInfinity : ∀ᶠ x in atInfinity M, makeField tangle.w phase x = 0
  collar : ∀ᶠ x in nearBoundary M, MatchesBoundary M b.boundary.field (makeField tangle.w phase) x

abbrev DecoratedTangle.field {M : Manifold.Collars.CollaredPiece 2} {b : Background h M}
    (x : DecoratedTangle b) :=
  makeField x.tangle.w x.phase

structure BoundaryFamilyOn (P : OpenManifold k) (s : Set P.X) {A : OpenManifold 2}
    (d : P.X → Boundary h A) :
    Prop where
  regularBackground : RegularBackground h (fun z : P.X × A.X => (d z.1).phases z.2) (Prod.fst ⁻¹' s)
  compatible : CompatibleFamily h P A s (fun p => (d p).phases) (fun p => (d p).field)
  trivialAtInfinity : ∀ᶠ x in cocompact A.X, ∀ p ∈ s, (d p).phases x = 1 ∧ (d p).field x = 0

structure BackgroundFamilyOn (P : OpenManifold k) (s : Set P.X)
    {M : Manifold.Collars.CollaredPiece 2} (b : P.X → Background h M) :
    Prop where
  boundary : BoundaryFamilyOn P s (fun p => (b p).boundary)
  regularBackground : RegularBackground h (fun z : P.X × M.inside.X => (b z.1).phases z.2) (Prod.fst ⁻¹' s)
  trivialAtInfinity : ∀ᶠ x in atInfinity M, ∀ p ∈ s, (b p).phases x = 1
  collar : ∀ᶠ x in nearBoundary M, ∀ p ∈ s, (b p).phases (M.body.innerCollar x) = (b p).boundary.phases x.1

structure DecoratedTangleFamilyOn (P : OpenManifold k) (s : Set P.X)
    {M : Manifold.Collars.CollaredPiece 2}
    {b : P.X → Background h M} (a : ∀ p, DecoratedTangle (b p)) : Prop where
  background : BackgroundFamilyOn P s b
  compatible : CompatibleFamily h P (Inner M) s (fun p => (b p).phases) (fun p => (a p).field)
  trivialAtInfinity : ∀ᶠ x in atInfinity M, ∀ p ∈ s, (a p).field x = 0
  collar : ∀ᶠ x in nearBoundary M, ∀ p ∈ s, MatchesBoundary M (b p).boundary.field (a p).field x

variable {ι : Type} {M : ι → Manifold.Collars.CollaredPiece 2}
  {N : Manifold.Collars.CollaredPiece 2}

structure Insertion (b : ∀ i, Background h (M i)) (c : Background h N) where
  placements (i : ι) : Manifold.Collars.OrientedEmbedding (M i).inside N.inside
  disjoint_ranges : Pairwise fun i j => Disjoint (range (placements i).f) (range (placements j).f)
  insertRaw : (∀ i, Undecorated (b i)) → Undecorated c
  pull_insertRaw (a) (i) : pullFrame (Inner (M i)) (placements i).f (insertRaw a).w = (a i).w
  insertRaw_eq_off (a a') : EqOn (insertRaw a).w (insertRaw a').w (⋃ i, range (placements i).f)ᶜ
  gauges (i : ι) : (M i).inside.X → Circle
  gaugeOn (i : ι) : GaugeOn h (b i).phases (c.phases ∘ (placements i).f) (gauges i) univ
  insert : (∀ i, DecoratedTangle (b i)) → DecoratedTangle c
  underlying_insert (a) : (insert a).tangle = insertRaw (fun i => (a i).tangle)
  pull_insert (a) (i) : gaugePull (Inner (M i)) (placements i).f (gauges i) (insert a).field = (a i).field
  insert_eq_off (a a') : EqOn (insert a).field (insert a').field (⋃ i, range (placements i).f)ᶜ

abbrev UndecoratedFamilyOn (P : OpenManifold k) (s : Set P.X) (b : P.X → Background h N)
    (a : ∀ p, Undecorated (b p)) :=
  TanglePlot P N s (fun p => (b p).boundary.points) a

structure SmoothChangeOn (P : OpenManifold k) (Q : OpenManifold l) (s : Set P.X) (t : Set Q.X)
    (r : P.X → Q.X) : Prop where
  maps : MapsTo r s t
  smooth : ∀ x ∈ s, SmoothGermWithin P Q r s x

structure InsertionFamilyOn (P : OpenManifold k) (s : Set P.X)
    {b : P.X → ∀ i, Background h (M i)} {c : P.X → Background h N}
    (F : ∀ p, Insertion (b p) (c p)) : Prop where
  dom (i : ι) : BackgroundFamilyOn P s (fun p => b p i)
  cod : BackgroundFamilyOn P s c
  smooth (i : ι) (z : P.X × (M i).inside.X) : z.1 ∈ s →
    SmoothGermWithin (P.prod (Inner (M i))) (Inner N) (fun y => ((F y.1).placements i).f y.2) (Prod.fst ⁻¹' s) z
  gauge (i : ι) : GaugeOn h
    (fun z : P.X × (M i).inside.X => (b z.1 i).phases z.2)
    (fun z => (c z.1).phases (((F z.1).placements i).f z.2))
    (fun z => (F z.1).gauges i z.2) (Prod.fst ⁻¹' s)
  insertRaw_familyOn {l : ℕ} {Q : OpenManifold l} [T2Space Q.X] {t : Set Q.X} {r : Q.X → P.X} :
    SmoothChangeOn Q P t s r → IsCompact t →
    ∀ a : ∀ q i, Undecorated (b (r q) i),
      (∀ i, UndecoratedFamilyOn Q t (fun q => b (r q) i) (fun q => a q i)) →
      UndecoratedFamilyOn Q t (fun q => c (r q)) (fun q => (F (r q)).insertRaw (a q))
  insert_familyOn {l : ℕ} {Q : OpenManifold l} [T2Space Q.X] {t : Set Q.X} {r : Q.X → P.X} :
    SmoothChangeOn Q P t s r → IsCompact t →
    ∀ a : ∀ q i, DecoratedTangle (b (r q) i),
      (∀ i, DecoratedTangleFamilyOn Q t (fun q => a q i)) →
      DecoratedTangleFamilyOn Q t (fun q => (F (r q)).insert (a q))

abbrev Retracts {X : Type} {s : Set X} (r : X → s) := ∀ x : s, r x = x

def Reparam (P : OpenManifold k) (Q : OpenManifold l) {s : Set P.X} {t : Set Q.X}
    (r : s → t) : Prop :=
  ∀ ρ : P.X → s, Retracts ρ → SmoothChangeOn P Q s t (fun x => r (ρ x))

def BoundaryFamily (P : OpenManifold k) {s : Set P.X} {A : OpenManifold 2}
    (d : s → Boundary h A) : Prop :=
  ∀ ρ : P.X → s, Retracts ρ → BoundaryFamilyOn P s (fun x => d (ρ x))

def BackgroundFamily (P : OpenManifold k) {s : Set P.X} (b : s → Background h N) : Prop :=
  ∀ ρ : P.X → s, Retracts ρ → BackgroundFamilyOn P s (fun x => b (ρ x))

def DecoratedTangleFamily (P : OpenManifold k) {s : Set P.X} {b : s → Background h N}
    (a : ∀ p, DecoratedTangle (b p)) : Prop :=
  ∀ ρ : P.X → s, Retracts ρ → DecoratedTangleFamilyOn P s (fun x => a (ρ x))

def InsertionFamily (P : OpenManifold k) {s : Set P.X}
    {b : s → ∀ i, Background h (M i)} {c : s → Background h N}
    (F : ∀ p, Insertion (b p) (c p)) : Prop :=
  ∀ ρ : P.X → s, Retracts ρ → InsertionFamilyOn P s (fun x => F (ρ x))

def UndecoratedFamily (P : OpenManifold k) {s : Set P.X} (b : s → Background h N)
    (a : ∀ p, Undecorated (b p)) : Prop :=
  ∀ ρ : P.X → s, Retracts ρ → UndecoratedFamilyOn P s (fun x => b (ρ x)) (fun x => a (ρ x))

theorem Fiber.ext {A : OpenManifold m} {i j : Fiber A} (hw : i.frame = j.frame)
    (hu : i.phase = j.phase) :
    i = j :=
  by cases i; cases j; congr

theorem Field.ext {A : OpenManifold m} {i j : Field A} (hw : i.frame = j.frame)
    (hu : i.phase = j.phase) :
    i = j :=
  funext fun _ => Fiber.ext (congrFun hw _) (congrFun hu _)

theorem Boundary.ext {A : OpenManifold 2} {d e : Boundary h A} (hp : d.field = e.field)
    (hL : d.phases = e.phases) : d = e := by
  have h₁ := spot_ext (congrArg Field.frame hp)
  have h₂ := congrArg Field.phase hp
  cases d; cases e; congr

theorem Background.ext {b c : Background h N} (hd : b.boundary = c.boundary)
    (hL : b.phases = c.phases) :
    b = c :=
  by cases b; cases c; congr

theorem DecoratedTangle.ext {b : Background h N} {a a' : DecoratedTangle b}
    (hp : a.field = a'.field) :
    a = a' := by
  have h₁ := tangle_ext (congrArg Field.frame hp)
  have h₂ := congrArg Field.phase hp
  cases a; cases a'; congr

theorem Insertion.ext {b : ∀ i, Background h (M i)} {c : Background h N} {F G : Insertion b c}
    (he : ∀ i, (F.placements i).f = (G.placements i).f) (hg : F.gauges = G.gauges)
      (hr : F.insertRaw = G.insertRaw)
    (ha : F.insert = G.insert) : F = G := by
  have : F.placements = G.placements := by
    funext i
    generalize ha : F.placements i = a; generalize hb : G.placements i = z
    replace he := he i
    rw [ha, hb] at he
    cases a; cases z; congr
  cases F; cases G; congr

end

end OAI.Geometry.Skein.PhasedTangle

/-! Using gauge changes locally. -/

namespace OAI.Geometry.Skein.PhasedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing OAI.Topology.HermitianLine FramedFamily

variable {k l m n : ℕ} {h : PhaseMode}

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {L M N : X → LocalPhases} {g g' : X → Circle} {s t : Set X} {x : X}
  {f : Y → X} {v : Set Y} {y : Y}

/-- Gauge condition at a point. -/
structure GaugeAt (h : PhaseMode) (L M : X → LocalPhases) (g : X → Circle)
    (s : Set X) (x : X) : Prop where
  unphased : h = .bare → g x = 1
  phased : h = .lifted → (line M / line L).SectionWithinAt g s x

theorem GaugeOn.loc (hs : GaugeOn h L M g s) (hx : x ∈ s) :
    GaugeAt h L M g s x :=
  ⟨fun b => hs.unphased b hx, fun b => hs.phased b x hx⟩

theorem gaugeOn_of_loc (hs : ∀ x ∈ s, GaugeAt h L M g s x) :
    GaugeOn h L M g s :=
  ⟨fun b x hx => (hs x hx).unphased b, fun b x hx => (hs x hx).phased b⟩

theorem GaugeAt.refl : GaugeAt h L L 1 s x :=
  ⟨fun _ => rfl, fun _ => by rw [div_self']; exact Line.within_one.mpr continuousWithinAt_const⟩

theorem GaugeAt.inv (hs : GaugeAt h L M g s x) : GaugeAt h M L g⁻¹ s x :=
  ⟨fun b => by rw [Pi.inv_apply, hs.unphased b, inv_one], fun b => by rw [← inv_div]; exact (hs.phased b).inv⟩

theorem GaugeAt.trans (hs : GaugeAt h L M g s x) (ht : GaugeAt h M N g' s x) :
    GaugeAt h L N (g' * g) s x := by
  refine ⟨fun b => by rw [Pi.mul_apply, hs.unphased b, ht.unphased b, mul_one], fun b => ?_⟩
  rw [← div_mul_div_cancel (line N) (line M) (line L)]
  exact (ht.phased b).mul (hs.phased b)

theorem GaugeAt.congr {L' M' : X → LocalPhases} (hs : GaugeAt h L M g s x) (hx : x ∈ s)
    (hl : L =ᶠ[𝓝[s] x] L') (hm : M =ᶠ[𝓝[s] x] M') (hg : g =ᶠ[𝓝[s] x] g') :
    GaugeAt h L' M' g' s x := by
  refine ⟨fun b => by rw [← hg.eq_of_nhdsWithin hx, hs.unphased b], fun b => ?_⟩
  rw [Line.SectionWithinAt, map_div, ←view_line_congr hx hm, ←view_line_congr hx hl, ←map_div]
  exact (hs.phased b).congr' hx hg.symm

theorem view_pull_mul (L M : Line X) (hf : ContinuousWithinAt f v y) :
    Line.view v y ((L * M).pull f) = Line.view v y (L.pull f * M.pull f) :=
  (((L.at_repr (f y)).mul (M.at_repr _)).pull hf (mapsTo_univ ..)).symm.trans
    ((L.pull_within f v y).mul (M.pull_within f v y))

theorem view_pull_div (L M : Line X) (hf : ContinuousWithinAt f v y) :
    Line.view v y ((L / M).pull f) = Line.view v y (L.pull f / M.pull f) :=
  (((L.at_repr (f y)).div (M.at_repr _)).pull hf (mapsTo_univ ..)).symm.trans
    ((L.pull_within f v y).div (M.pull_within f v y))

theorem GaugeAt.comp (hs : GaugeAt h L M g s (f y))
    (hf : Tendsto f (𝓝[v] y) (𝓝[s] (f y))) :
    GaugeAt h (L ∘ f) (M ∘ f) (g ∘ f) v y := by
  refine ⟨hs.unphased, fun b => ?_⟩
  have hc : ContinuousWithinAt f v y := hf.mono_right nhdsWithin_le_nhds
  rw [Line.SectionWithinAt, map_div, view_line_comp L hc, view_line_comp M hc, ← map_div,
    ← view_pull_div _ _ hc]
  exact (hs.phased b).pull' hf

theorem GaugeOn.refl : GaugeOn h L L 1 s :=
  gaugeOn_of_loc fun _ _ => .refl

theorem GaugeOn.inv (hs : GaugeOn h L M g s) : GaugeOn h M L g⁻¹ s :=
  gaugeOn_of_loc fun _ hx => (hs.loc hx).inv

theorem GaugeOn.trans (hs : GaugeOn h L M g s) (ht : GaugeOn h M N g' s) :
    GaugeOn h L N (g' * g) s :=
  gaugeOn_of_loc fun _ hx => (hs.loc hx).trans (ht.loc hx)

theorem GaugeOn.comp (hs : GaugeOn h L M g s) (hf : ContinuousOn f v) (hm : MapsTo f v s) :
    GaugeOn h (L ∘ f) (M ∘ f) (g ∘ f) v :=
  gaugeOn_of_loc fun _ hy => (hs.loc (hm hy)).comp ((hf _ hy).tendsto_nhdsWithin hm)

theorem GaugeOn.congr {L' M' : X → LocalPhases} (hs : GaugeOn h L M g s)
    (hl : EqOn L L' s) (hm : EqOn M M' s) (hg : EqOn g g' s) :
    GaugeOn h L' M' g' s :=
  gaugeOn_of_loc fun _ hx => (hs.loc hx).congr hx
    (mem_of_superset self_mem_nhdsWithin hl)
    (mem_of_superset self_mem_nhdsWithin hm)
    (mem_of_superset self_mem_nhdsWithin hg)

theorem RegularBackground.comp (hb : RegularBackground h L s) (hf : ContinuousOn f v)
    (hm : MapsTo f v s) :
    RegularBackground h (L ∘ f) v :=
  ⟨hb.reg.comp hf hm, fun b _ hy => hb.unphased b (hm hy)⟩

theorem RegularBackground.congr (hb : RegularBackground h L s) (he : EqOn L M s) :
    RegularBackground h M s :=
  ⟨hb.reg.congr he, fun b => he.symm.trans (hb.unphased b)⟩

theorem RegularBackground.one : RegularBackground h 1 s :=
  ⟨regular_const _ _, fun _ _ _ => rfl⟩

theorem phase_pull {K : Y → LocalPhases} {W : Line X} {V : Line Y} {k : Y → Circle}
    (hf : Tendsto f (𝓝[v] y) (𝓝[s] (f y)))
    (hw : Line.view v y (W.pull f) = Line.view v y V)
    (hg : (line L * W).SectionWithinAt g s (f y))
    (hk : (line (L ∘ f) / line K).SectionWithinAt k v y) :
    (line K * V).SectionWithinAt ((g ∘ f) / k) v y := by
  have hc : ContinuousWithinAt f v y := hf.mono_right nhdsWithin_le_nhds
  have hu : (line (L ∘ f) * V).SectionWithinAt (g ∘ f) v y := by
    rw [Line.SectionWithinAt, map_mul, ←hw, view_line_comp _ hc, ←map_mul, ←view_pull_mul _ _ hc]
    exact hg.pull' hf
  rw [←show line (L ∘ f) * V / (line (L ∘ f) / line K) = line K * V from by
    rw [mul_comm _ V, mul_div_assoc, div_div_cancel, mul_comm]]
  exact hu.div hk

end

end OAI.Geometry.Skein.PhasedTangle

namespace OAI.Geometry.Skein.PhasedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing OAI.Topology.HermitianLine FramedFamily

variable {k l m n : ℕ} {h : PhaseMode}

variable {A : OpenManifold m} {B : OpenManifold n} {x : A.X}
  {f : A.X → B.X} {g : A.X → Circle}

theorem gaugePull_id (a : Field A) : gaugePull A id 1 a = a :=
  Field.ext (pullFrame_id _) (div_one _)

theorem gaugePull_zero (f : A.X → B.X) : gaugePull A f 1 (0 : Field B) = 0 :=
  Field.ext rfl (div_one _)

theorem gaugePull_mono {b c : Field B} (e : b (f x) = c (f x)) :
    gaugePull A f g b x = gaugePull A f g c x :=
  Fiber.ext (pullFrame_mono (congrArg Fiber.frame e)) (congrArg (fun i : Fiber B => i.phase / g x)
      e)

theorem gaugePull_germ {f' : A.X → B.X} {g' : A.X → Circle}
    (b : Field B) (e : f =ᶠ[𝓝 x] f') (eg : g x = g' x) :
    gaugePull A f g b x = gaugePull A f' g' b x :=
  Fiber.ext (pullFrame_germ _ e) (show b.phase (f x) / g x = b.phase (f' x) / g' x by
    rw [e.eq_of_nhds, eg])

theorem gaugePull_cancel {b c : Field B} (hf : Surjective (derivAt A B f x)) :
    gaugePull A f g b x = gaugePull A f g c x ↔ b (f x) = c (f x) :=
  ⟨fun e => Fiber.ext ((cancel_d hf).mp (congrArg Fiber.frame e))
      (div_left_inj (a := g x) |>.mp (congrArg Fiber.phase e)),
    gaugePull_mono⟩

theorem gaugePull_comp {C : OpenManifold k} {i : B.X → C.X} {j : B.X → Circle}
    (hf : SmoothAt A B f x) (hi : SmoothAt B C i (f x)) (c : Field C) :
    gaugePull A f g (gaugePull B i j c) x = gaugePull A (i ∘ f) ((j ∘ f) * g) c x :=
  Fiber.ext (hf.pullFrame_comp hi _) (div_div (c.phase (i (f x))) (j (f x)) (g x))

theorem gaugePull_inverse {a : Field A} {b : Field B} {i : B.X → A.X}
    (hf : LocalDiffeoAt A B f x) (hi : i ∘ f =ᶠ[𝓝 x] id) :
    gaugePull A f g b x = a x ↔ gaugePull B i (g ∘ i)⁻¹ a (f x) = b (f x) := by
  have hg : (((g ∘ i)⁻¹ ∘ f) * g) x = (1 : A.X → Circle) x := by
    change (g ((i ∘ f) x))⁻¹ * g x = 1
    rw [hi.eq_of_nhds, id_eq, inv_mul_cancel]
  rw [← gaugePull_cancel (g := g) hf.bij.2, gaugePull_comp hf.smoothAt (hf.of_left hi).smoothAt,
    gaugePull_germ a hi hg, gaugePull_id]
  exact eq_comm

section
variable {L L' : A.X → LocalPhases} {M : B.X → LocalPhases}
  {a a' : Field A} {b : Field B} {U U' : Set A.X} {W : Set B.X}

theorem CompatibleAt.congr_sep (ha : CompatibleAt h A L a U x) (hx : x ∈ U)
    (eL : L =ᶠ[𝓝[U] x] L') (ew : a.frame =ᶠ[𝓝 x] a'.frame) (eu : a.phase =ᶠ[𝓝[U] x] a'.phase) :
    CompatibleAt h A L' a' U x := by
  refine ⟨ha.regularFrame.congr ew,
      fun b => by rw [← eu.eq_of_nhdsWithin hx, ha.unphased b], fun b => ?_⟩
  rw [Line.SectionWithinAt, map_mul, ←view_line_congr hx eL, ←ha.regularFrame.view_congr ew,
      ←map_mul]
  exact (ha.phased b).congr' hx eu.symm

theorem CompatibleAt.congr (ha : CompatibleAt h A L a U x) (hx : x ∈ U)
    (eL : L =ᶠ[𝓝[U] x] L') (ea : a =ᶠ[𝓝 x] a') :
    CompatibleAt h A L' a' U x :=
  ha.congr_sep hx eL (ea.fun_comp Fiber.frame)
    ((ea.fun_comp Fiber.phase).filter_mono nhdsWithin_le_nhds)

theorem CompatibleAt.pull (ha : CompatibleAt h B M b W (f x)) (hf : SmoothAt A B f x)
    (hm : ∀ᶠ y in 𝓝[U] x, f y ∈ W)
    (hg : GaugeAt h L (M ∘ f) g U x)
    (ht : f x ∈ TangleCategory.support b.frame → Surjective (pullFrame A f b.frame x)) :
    CompatibleAt h A L (gaugePull A f g b) U x := by
  have tc := tendsto_nhdsWithin_iff.mpr ⟨hf.continuous.continuousWithinAt, hm⟩
  refine ⟨ha.regularFrame.pull hf ht, fun p => ?_, fun p =>
    phase_pull tc (ha.regularFrame.phaseLine_pull hf ht (.refl ..)) (ha.phased p) (hg.phased p)⟩
  change b.phase (f x) / g x = 1
  rw [ha.unphased p, hg.unphased p, div_one]

theorem compatible_zero : CompatibleAt h A 1 0 U x :=
  ⟨regularFrameAt_zero, fun _ => rfl, fun _ => by
    change (line 1 * phaseLine A 0).SectionWithinAt 1 U x
    rw [line_one, phaseLine_zero, mul_one]
    exact Line.within_one.mpr continuousWithinAt_const⟩

end

theorem phase_pull' {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {s : Set X} {v : Set Y} {y : Y} {f : Y → X} {L : X → LocalPhases}
    {W : Line X} {V : Line Y} {g : X → Circle}
    (hf : Tendsto f (𝓝[v] y) (𝓝[s] (f y)))
    (hw : Line.view v y (W.pull f) = Line.view v y V)
    (hg : (line L * W).SectionWithinAt g s (f y)) :
    (line (L ∘ f) * V).SectionWithinAt (g ∘ f) v y := by
  rw [← div_one (g ∘ f)]
  exact phase_pull hf hw hg (GaugeAt.refl.phased rfl)

variable {P : OpenManifold k} {s : Set P.X}
  {a a' : P.X → Field A} {b : P.X → Field B}
  {L L' : P.X → A.X → LocalPhases} {M : P.X → B.X → LocalPhases}
  {z : P.X × A.X} {U U' : Set (P.X × A.X)} {W : Set (P.X × B.X)}

abbrev RelativeNeighborhood {P A : Type} [TopologicalSpace P] [TopologicalSpace A]
    (s : Set P) (U : Set (P × A)) (z : P × A) :=
  z ∈ U ∧ Prod.fst ⁻¹' s ∈ 𝓝[U] z

theorem RelativeNeighborhood.mem (hu : RelativeNeighborhood s U z) : z.1 ∈ s :=
  show z ∈ Prod.fst ⁻¹' s from mem_of_mem_nhdsWithin hu.1 hu.2

theorem area (hz : z.1 ∈ s) : RelativeNeighborhood s (Prod.fst ⁻¹' s) z := ⟨hz, self_mem_nhdsWithin⟩

theorem FamilyCompatibleAt.congr_sep (ha : FamilyCompatibleAt h P A s L a U z)
    (hz : RelativeNeighborhood s U z)
    (eL : uncurry L =ᶠ[𝓝[U] z] uncurry L')
    (ew : ∀ᶠ y in fiberNhds s z, (a y.1).frame y.2 = (a' y.1).frame y.2)
    (eu : (fun y => (a y.1).phase y.2) =ᶠ[𝓝[U] z] fun y => (a' y.1).phase y.2) :
    FamilyCompatibleAt h P A s L' a' U z := by
  refine ⟨ha.regularFrame.congr ew, fun p => ((eu.eq_of_nhdsWithin hz.1).symm.trans
        (ha.unphased p)), fun p => ?_⟩
  rw [Line.SectionWithinAt, map_mul, ←view_line_congr hz.1 eL,
    ←ha.regularFrame.view_congr hz.mem self_mem_nhdsWithin ew hz.2, ←map_mul]
  exact (ha.phased p).congr' hz.1 eu.symm

theorem FamilyCompatibleAt.congr (ha : FamilyCompatibleAt h P A s L a U z)
    (hz : RelativeNeighborhood s U z)
    (eL : uncurry L =ᶠ[𝓝[U] z] uncurry L')
    (ea : uncurry a =ᶠ[fiberNhds s z] uncurry a') :
    FamilyCompatibleAt h P A s L' a' U z :=
  ha.congr_sep hz eL (ea.fun_comp Fiber.frame)
    ((ea.fun_comp Fiber.phase).filter_mono (nhdsWithin_le_of_mem hz.2))

abbrev familyGaugePull (A : OpenManifold m) {T : Type} {B : OpenManifold n}
    (F : T × A.X → B.X) (G : T × A.X → Circle) (b : T → Field B) :
    T → Field A :=
  fun p => gaugePull A (fun x => F (p, x)) (fun x => G (p, x)) (b p)

variable {F : P.X × A.X → B.X} {G : P.X × A.X → Circle}

theorem FamilyCompatibleAt.pull (ha : FamilyCompatibleAt h P B s M b W («over» F z))
    (hz : RelativeNeighborhood s U z)
    (hf : SmoothGermWithin (P.prod A) B F (Prod.fst ⁻¹' s) z)
    (hm : ∀ᶠ y in 𝓝[U] z, «over» F y ∈ W)
    (hg : GaugeAt h (uncurry L) (uncurry M ∘ «over» F) G U z)
    (ht : F z ∈ TangleCategory.support (b z.1).frame →
      Surjective (pullFamily A B F (fun p => (b p).frame) z.1 z.2)) :
    FamilyCompatibleAt h P A s L (familyGaugePull A F G b) U z := by
  have tc : Tendsto («over» F) (𝓝[U] z) (𝓝[W] («over» F z)) :=
    tendsto_nhdsWithin_iff.mpr ⟨((hf.over_tends hz.mem).mono_left (nhdsWithin_le_of_mem hz.2)).mono_right nhdsWithin_le_nhds, hm⟩
  refine ⟨ha.regularFrame.pull hz.mem hf ht, fun p => ?_, fun p =>
    phase_pull (f := «over» F) (g := fun y : P.X × B.X => (b y.1).phase y.2) tc (ha.regularFrame.familyPhaseLine_pull hz.mem hf ht (.of_forall fun _ => rfl) hz.2) (ha.phased p) (hg.phased p)⟩
  change (b («over» F z).1).phase («over» F z).2 / G z = 1
  rw [ha.unphased p, hg.unphased p, div_one]

variable {Q : OpenManifold l} {t : Set Q.X} {i : Q.X → P.X}

abbrev prodMapLeft {P Q A : Type} (i : Q → P) (z : Q × A) := (i z.1, z.2)

theorem FamilyCompatibleAt.reparam {w : Q.X × A.X} {V : Set (Q.X × A.X)}
    (ha : FamilyCompatibleAt h P A s L a U (prodMapLeft i w))
    (hw : RelativeNeighborhood t V w)
    (hi : SmoothGermWithin Q P i t w.1)
    (hs : ∀ᶠ y in 𝓝[t] w.1, i y ∈ s)
    (hm : ∀ᶠ y in 𝓝[V] w, prodMapLeft i y ∈ U) :
    FamilyCompatibleAt h Q A t (L ∘ i) (a ∘ i) V w := by
  have fst : Tendsto Prod.fst (𝓝[V] w) (𝓝[t] w.1) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuous_fst.continuousWithinAt, hw.2⟩
  have hc : Tendsto (prodMapLeft i) (𝓝[V] w) (𝓝[U] (prodMapLeft i w)) :=
    tendsto_nhdsWithin_iff.mpr ⟨((hi.continuous hw.mem).tendsto.comp fst).prodMk_nhds
      continuous_snd.continuousWithinAt, hm⟩
  exact ⟨ha.regularFrame.reparam hw.mem hi hs, ha.unphased, fun p =>
    phase_pull' hc (ha.regularFrame.familyPhaseLine_reparam (q := w) hw.mem hi hs (.of_forall fun _ => rfl)
      hw.2) (ha.phased p)⟩

theorem CompatibleAt.toFamily {a : Field A} {L : A.X → LocalPhases} {W : Set A.X}
    (ha : CompatibleAt h A L a W z.2) (hz : RelativeNeighborhood s U z)
    (hm : ∀ᶠ y in 𝓝[U] z, y.2 ∈ W) :
    FamilyCompatibleAt h P A s (fun _ => L) (fun _ => a) U z :=
  ⟨ha.regularFrame.family, ha.unphased, fun p =>
    phase_pull' (f := Prod.snd)
      (tendsto_nhdsWithin_iff.mpr ⟨continuous_snd.continuousWithinAt, hm⟩)
      (ha.regularFrame.familyPhaseLine_const hz.mem hz.2).symm (ha.phased p)⟩

theorem FamilyCompatibleAt.fiberwise {p : P.X} {W : Set A.X}
    (ha : FamilyCompatibleAt h P A s L a U (p, x)) (hp : p ∈ s)
    (hm : ∀ᶠ y in 𝓝[W] x, (p, y) ∈ U) :
    CompatibleAt h A (L p) (a p) W x :=
  ⟨ha.regularFrame.slice hp, ha.unphased, fun q =>
    phase_pull' (f := Prod.mk p)
      (tendsto_nhdsWithin_iff.mpr
        ⟨(continuous_const.prodMk continuous_id).continuousWithinAt, hm⟩)
      (ha.regularFrame.phaseLine_slice hp) (ha.phased q)⟩

theorem phase_rise {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {s : Set X} {v : Set Y} {y : Y} {f : Y → X}
    {L : X → LocalPhases} {K : Y → LocalPhases}
    {W : Line X} {V : Line Y} {g : X → Circle} {k : Y → Circle}
    (hf : (𝓝[v] y).map f = 𝓝[s] (f y))
    (hw : Line.view v y (W.pull f) = Line.view v y V)
    (hg : (line K * V).SectionWithinAt ((g ∘ f) / k) v y)
    (hk : (line (L ∘ f) / line K).SectionWithinAt k v y) :
    (line L * W).SectionWithinAt g s (f y) := by
  rw [Line.within_iff, ContinuousWithinAt, ←hf, tendsto_map'_iff]
  have c := hg.continuous (phase_pull hf.le hw ((line L * W).within_repr _ _) hk)
  rw [div_div_div_cancel_right] at c
  exact c

theorem compatible_rise {a : Field B} {L : A.X → LocalPhases} {M : B.X → LocalPhases}
    {U : Set A.X} {W : Set B.X}
    (hf : LocalDiffeoAt A B f x)
    (hm : (𝓝[U] x).map f = 𝓝[W] (f x))
    (hg : GaugeAt h L (M ∘ f) g U x)
    (ha : CompatibleAt h A L (gaugePull A f g a) U x) :
    CompatibleAt h B M a W (f x) := by
  have n : RegularFrameAt B a.frame (f x) := hf.regular_of_pullback ha.regularFrame
  refine ⟨n, fun p => ?_, fun p =>
    phase_rise hm
      (n.phaseLine_pull hf.smoothAt (fun he => (n.surjective he).comp hf.bij.2) (.refl ..))
      (ha.phased p) (hg.phased p)⟩
  exact (div_eq_one.mp (ha.unphased p)).trans (hg.unphased p)

theorem compatibleAt_rise
    (hf : FiberwiseDiffeoAt P A B F s z)
    (hz : RelativeNeighborhood s U z)
    (hm : (𝓝[U] z).map («over» F) = 𝓝[W] («over» F z))
    (hg : GaugeAt h (uncurry L) (uncurry M ∘ «over» F) G U z)
    (ha : FamilyCompatibleAt h P A s L (familyGaugePull A F G b) U z) :
    FamilyCompatibleAt h P B s M b W («over» F z) := by
  have n : RegularFamilyAt P B s (fun p => (b p).frame) («over» F z) :=
    hf.regularFamily_of_pullback ha.regularFrame
  refine ⟨n, fun p => ?_, fun p =>
    phase_rise hm
      (n.familyPhaseLine_pull hf.mem hf.smoothGermWithin
        (fun he => (n.surjective hf.mem he).comp hf.localDiffeoAt.bij.2)
        (.of_forall fun _ => rfl) hz.2)
      (ha.phased p) (hg.phased p)⟩
  exact (div_eq_one.mp (ha.unphased p)).trans (hg.unphased p)

end

end OAI.Geometry.Skein.PhasedTangle

namespace OAI.Geometry.Skein.PhasedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing EnhancedSewing

variable {h : PhaseMode} {N : Manifold.Collars.CollaredPiece 2} {b b' : Background h N}

def Undecorated.retag (e : b = b') (x : Undecorated b) : Undecorated b' where
  w := x.w
  neat := x.neat
  collar := by cases e; exact x.collar
  relCompact := x.relCompact

def DecoratedTangle.retag (e : b = b') (x : DecoratedTangle b) : DecoratedTangle b' where
  tangle := Undecorated.retag e x.tangle
  phase := x.phase
  compatible := by cases e; exact x.compatible
  trivialAtInfinity := x.trivialAtInfinity
  collar := by cases e; exact x.collar

variable {ι : Type} {M : ι → Manifold.Collars.CollaredPiece 2} {a a' : ∀ i, Background h (M i)}

def Insertion.retag (ea : ∀ i, a i = a' i) (eb : b = b') (p : Insertion a b) : Insertion a' b' where
  placements := p.placements
  disjoint_ranges := p.disjoint_ranges
  insertRaw x := Undecorated.retag eb (p.insertRaw fun i => Undecorated.retag (ea i).symm (x i))
  pull_insertRaw _ := p.pull_insertRaw _
  insertRaw_eq_off _ _ := p.insertRaw_eq_off _ _
  gauges := p.gauges
  gaugeOn i := by rw [← ea i, ← eb]; exact p.gaugeOn i
  insert x := (p.insert fun i => (x i).retag (ea i).symm).retag eb
  underlying_insert _ := congrArg (Undecorated.retag eb) (p.underlying_insert _)
  pull_insert _ := p.pull_insert _
  insert_eq_off _ _ := p.insert_eq_off _ _

variable {k : ℕ} {P : OpenManifold k} {s : Set P.X}

theorem DecoratedTangleFamilyOn.retag {b b' : P.X → Background h N} {x : ∀ t, DecoratedTangle (b t)}
    (hx : DecoratedTangleFamilyOn P s x) (eb : ∀ t, b t = b' t) :
    DecoratedTangleFamilyOn P s (fun t => (x t).retag (eb t)) := by
  obtain rfl : b = b' := funext eb
  exact hx

end

end OAI.Geometry.Skein.PhasedTangle
