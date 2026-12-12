import OAI.Geometry.Skein.WeightedSamples

/-!
Tangles and operations supported at a single weight include the ordinary unweighted ones at weight
zero.
-/

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily WeightedTangle
open TangleCategory (Frame support pullFrame)
open Cylinder (PlacementPiecewiseSmooth)

variable {I : Type} {L : I → Manifold.Collars.CollaredPiece 2}
  {M : Manifold.Collars.CollaredPiece 2} {P : Topology.Prism}

def changeBoundary {s t : WeightedTangle.Boundary M} (a : DecoratedTangle s)
    (eq : BoundaryFrame s = BoundaryFrame t) :
    DecoratedTangle t :=
  unphasedDecoratedTangle t ⟨frame a, a.tangle.neat, (by change TangleCategory.Collared _ _ (BoundaryFrame t); rw [← eq]; exact a.tangle.collar), a.tangle.relCompact⟩

lemma changeBoundary_plot {s t : P → WeightedTangle.Boundary M} {a : ∀ p, DecoratedTangle (s p)}
    (h : DecoratedTanglePlot a) (eq : ∀ p, BoundaryFrame (s p) = BoundaryFrame (t p)) :
    DecoratedTanglePlot (fun p => changeBoundary (a p) (eq p)) := by
  unfold DecoratedTanglePlot
  filter_upwards [h] with q hq
  intro ρ e
  apply DecoratedTangleFamilyOn.of_unphased
  have m := (hq ρ e).undecorated
  change ProperFamily _ _ _ (fun x => BoundaryFrame (t (q.i (ρ x))))
    (fun x => frame (a (q.i (ρ x))))
  simp_rw [← eq]; exact m

lemma frame_ext {s : WeightedTangle.Boundary M} {a b : DecoratedTangle s} (e : frame a = frame b) :
    a = b :=
  DecoratedTangle.unphased_ext (tangle_ext e)

lemma ColoredTangle.by_profile {s : WeightedTangle.Site M} {a b : ColoredTangle s}
    (e : a.profile = b.profile) :
    a = b := by
  have : a.fiber = b.fiber := funext fun _ => frame_ext (congrFun e _)
  cases a; cases b; cases this; rfl

lemma RegularTangle.by_w {s : WeightedTangle.Site M} {a b : RegularTangle s}
    (e : a.profile = b.profile) :
    a = b := by
  have : a.toColoredTangle = b.toColoredTangle := ColoredTangle.by_profile e
  cases a; cases b; cases this; rfl

section
variable {X : Type} {V : Type} [AddCommMonoid V] {w : ℝ → X → V}

def SupportedAt (k : ℝ) (w : ℝ → X → V) := ∀ c, c ≠ k → w c = 0

variable {k : ℝ}

lemma SupportedAt.finiteWeights (h : SupportedAt k w) : FiniteWeights w :=
  (eventually_cofinite_ne k).mono h

lemma SupportedAt.mergesWeights (h : SupportedAt k w) : MergesWeights w (w k) := by
  have u {c x} (r : w c x ≠ 0) : c = k :=
    by_contradiction fun j => r (congrFun (h _ j) x)
  exact ⟨fun _ _ _ r s => (u r).trans (u s).symm, fun _ _ r => u r ▸ rfl,
    fun _ a => a _⟩

lemma SupportedAt.disjointWeights (h : SupportedAt k w) : DisjointWeights w :=
  h.mergesWeights.disjointWeights

lemma SupportedAt.gather_eq (h : SupportedAt k w) : gather w = w k := h.mergesWeights.eq.symm

end

variable {k : ℝ}

def SingleWeight (k : ℝ) (s : WeightedTangle.Site M) : Prop :=
  SupportedAt k (fun c => BoundaryFrame (s.fiber c))

structure SingleWeightBoundary (k : ℝ) (s : WeightedTangle.Boundary M)
    (t : ℝ → WeightedTangle.Boundary M) :
    Prop where
  focus : BoundaryFrame (t k) = BoundaryFrame s
  more : SupportedAt k (fun c => BoundaryFrame (t c))

lemma SingleWeight.law {s : WeightedTangle.Site M} (h : SingleWeight k s) :
    SingleWeightBoundary k s.boundary s.fiber :=
  ⟨(SupportedAt.mergesWeights h).eq.trans s.mergesWeights.eq.symm, h⟩

namespace SingleWeightBoundary
section
variable {s : WeightedTangle.Boundary M} {t : ℝ → WeightedTangle.Boundary M}
  (h : SingleWeightBoundary k s t)
include h

lemma mergesWeights : MergesWeights (fun c => BoundaryFrame (t c)) (BoundaryFrame s) :=
  h.focus ▸ h.more.mergesWeights

lemma frame_eq_empty_of_ne (c) (n : c ≠ k) :
    BoundaryFrame (emptyBoundary M) = BoundaryFrame (t c) :=
  (emptyTangle_boundaryFrame M).trans (h.more _ n).symm

lemma boundaryFrame_center (c) (e : c = k) : BoundaryFrame s = BoundaryFrame (t c) :=
  e.symm ▸ h.focus.symm

variable (a : DecoratedTangle s)

def send (c : ℝ) : DecoratedTangle (t c) :=
  if e : c = k then changeBoundary a (h.boundaryFrame_center _ e)
  else changeBoundary (WeightedTangle.emptyTangle M) (h.frame_eq_empty_of_ne _ e)

lemma send_focus : frame (h.send a k) = frame a := by
  rw [send, dite_eq_left rfl]
  rfl

lemma supportedAt : SupportedAt k (fun c => frame (h.send a c)) := by
  intro c n
  change frame (h.send a c) = 0
  rw [send, dite_eq_right n]
  rfl

end

lemma plot {s : P → WeightedTangle.Boundary M} {t : P → ℝ → WeightedTangle.Boundary M}
    (h : ∀ p, SingleWeightBoundary k (s p) (t p))
    {a : ∀ p, DecoratedTangle (s p)} (ha : DecoratedTanglePlot a) (c) :
    DecoratedTanglePlot (fun p => (h p).send (a p) c) := by
  unfold send
  split_ifs
  · exact changeBoundary_plot ha _
  exact changeBoundary_plot (.const _) _

end SingleWeightBoundary

namespace RegularTangle

variable {s : WeightedTangle.Site M} (h : SingleWeight k s)

def withWeight (a : DecoratedTangle s.boundary) : RegularTangle s :=
  ⟨⟨h.law.send a, (h.law.supportedAt a).finiteWeights⟩, (h.law.supportedAt a).disjointWeights⟩

lemma withWeight_supportedAt (a : DecoratedTangle s.boundary) :
    SupportedAt k (withWeight h a).profile :=
  h.law.supportedAt a

lemma withWeight_w (a : DecoratedTangle s.boundary) : (withWeight h a).profile k = frame a :=
  h.law.send_focus a

lemma all_withWeight (a : DecoratedTangle s.boundary) : (withWeight h a).all = a := by
  apply frame_ext
  rw [(withWeight h a).mergesWeights.eq, (withWeight_supportedAt h a).gather_eq, withWeight_w]

lemma withWeight_all (a : RegularTangle s) (r : SupportedAt k a.profile) :
    withWeight h a.all = a := by
  apply by_w
  funext c
  rcases eq_or_ne c k with rfl|n
  · rw [withWeight_w, a.mergesWeights.eq, r.gather_eq]
  · rw [withWeight_supportedAt h _ _ n, r c n]

end RegularTangle

lemma RegularTanglePlot.withWeight {s : P → WeightedTangle.Site M} (h : ∀ p, SingleWeight k (s p))
    {a : ∀ p, DecoratedTangle (s p).boundary} (ha : DecoratedTanglePlot a) :
    RegularTanglePlot (fun p => RegularTangle.withWeight (h p) (a p)) := by

  refine ⟨SingleWeightBoundary.plot (fun p => (h p).law) ha, ?_⟩
  exact (eventually_cofinite_ne k).mono fun c n =>
    funext fun p => RegularTangle.withWeight_supportedAt (h p) _ _ n

def boundarySlice (k : ℝ) (s : WeightedTangle.Boundary M) (c : ℝ) :=
  if c = k then s else emptyBoundary M

lemma single_law (k : ℝ) (s : WeightedTangle.Boundary M) :
    SingleWeightBoundary k s (boundarySlice k s) := by
  constructor
  · simp [boundarySlice]
  · intro c n
    simp only [boundarySlice, ite_eq_right n]
    exact emptyTangle_boundaryFrame M

def Site.weightZero (s : WeightedTangle.Boundary M) (hs : Nonempty (DecoratedTangle s)) :
    WeightedTangle.Site M where
  boundary := s
  fiber := boundarySlice 0 s
  mergesWeights := (single_law _ _).mergesWeights
  count := 0
  port := Fin.elim0
  injective_center _ := Fin.elim0 ‹_›
  marked i := Fin.elim0 i
  covers c n x e := (e (congrFun ((single_law _ s).more c n) x)).elim
  realizable := by
    let a := hs.some
    have r := (single_law 0 s).supportedAt a
    exact ⟨_, r.disjointWeights, r.finiteWeights⟩

lemma weightZero_hue {s : WeightedTangle.Boundary M} {hs : Nonempty (DecoratedTangle s)} :
    SingleWeight 0 (Site.weightZero s hs) :=
  (single_law 0 s).more

namespace RegularTangle
variable {s : WeightedTangle.Boundary M}

def weightZero (a : DecoratedTangle s) : RegularTangle (Site.weightZero s ⟨a⟩) :=
  withWeight weightZero_hue a

lemma weightZero_w (a : DecoratedTangle s) : (weightZero a).profile 0 = frame a :=
  withWeight_w (s := .weightZero s ⟨a⟩) weightZero_hue a

lemma weightZero_weightZero (a : DecoratedTangle s) : WeightZero (weightZero a).profile :=
  withWeight_supportedAt (s := .weightZero s ⟨a⟩) weightZero_hue a

lemma all_weightZero (a : DecoratedTangle s) : (weightZero a).all = a :=
  all_withWeight (s := .weightZero s ⟨a⟩) weightZero_hue a

end RegularTangle

lemma RegularTanglePlot.weightZero {s : P → WeightedTangle.Boundary M}
    {a : ∀ p, DecoratedTangle (s p)} (ha : DecoratedTanglePlot a) :
    RegularTanglePlot (fun p => RegularTangle.weightZero (a p)) :=
  withWeight (s := fun p => .weightZero _ ⟨a p⟩) (fun _ => weightZero_hue) ha

lemma SitePlot.weightZero {s : P → WeightedTangle.Boundary M} {a : ∀ p, DecoratedTangle (s p)}
    (ha : DecoratedTanglePlot a) :
    SitePlot (fun p => Site.weightZero (s p) ⟨a p⟩) where
  sig := ha.background
  realizable := ⟨_, RegularTanglePlot.weightZero ha⟩
  count _ _ := rfl
  port i := Fin.elim0 (i P.point)

lemma no_portSection {s : P → WeightedTangle.Site M} {p : P} (h : (s p).count = 0)
    {u} (r : IsPortSection s u) : False := by
  obtain ⟨j, _⟩ := r
  exact Fin.elim0 ((j p).cast h)

lemma MatchedPorts.weightZero {s : P → WeightedTangle.Site M}
    {t : P → ∀ i, WeightedTangle.Site (L i)}
    {a : ∀ p, ColoredOp (t p) (s p)} {p : P}
    (d : ∀ i, (t p i).count = 0) (c : (s p).count = 0)
    (h : WeightZero (a p).profile) : MatchedPorts a p where
  input i _ r := (no_portSection (d i) r).elim
  output _ r := (no_portSection c r).elim
  free_or_seam _ _ n e := (e (congrFun (h _ n) _)).elim

abbrev NondegenerateInputs (L : I → Manifold.Collars.CollaredPiece 2)
    (M : Manifold.Collars.CollaredPiece 2) :=
  ∀ i, Nonempty (L i).inside.X ∨ (IsEmpty M.inside.X ∧ Subsingleton I)

namespace Sample
variable {s : WeightedTangle.Site M} {t : ∀ i, WeightedTangle.Site (L i)} [Finite I]

lemma coloredOp_supportedAt (g : Sample t s) (h : SupportedAt k g.z.profile) :
    SupportedAt k g.coloredOp.profile := by
  intro c n
  change (Exterior g.e).indicator (g.z.profile c) = 0
  rw [h _ n, indicator_zero']

end Sample

namespace RegularOp

variable [Finite I] {s : WeightedTangle.Boundary M} {t : ∀ i, WeightedTangle.Boundary (L i)}
  (dom : ∀ i, Nonempty (DecoratedTangle (t i))) (cod : Nonempty (DecoratedTangle s))
  (A : Insertion t s) (big : NondegenerateInputs L M)

private def sample (x : ∀ i, DecoratedTangle (t i)) :
    Sample (fun i => Site.weightZero (t i) (dom i)) (Site.weightZero s cod) where
  e := A.placements
  disjoint_ranges := A.disjoint_ranges
  nondegenerateInputs := big
  x i := (RegularTangle.weightZero (x i)).toColoredTangle
  z := (RegularTangle.weightZero (A.insert x)).toColoredTangle

  read i c := by
    rcases eq_or_ne c 0 with rfl|n
    · rw [RegularTangle.weightZero_w, RegularTangle.weightZero_w]
      exact congrArg Field.frame (A.pull_insert x i)
    rw [RegularTangle.weightZero_weightZero _ c n, RegularTangle.weightZero_weightZero _ c n]
    exact pullFrame_zero ..

def weightZero :
    RegularOp (fun i => Site.weightZero (t i) (dom i)) (Site.weightZero s cod) :=
  let g := sample dom cod A big (fun i => (dom i).some)
  have h : SupportedAt 0 g.coloredOp.profile :=
    g.coloredOp_supportedAt (RegularTangle.weightZero_weightZero _)
  ⟨⟨g.coloredOp, MatchedPorts.weightZero (by intro; rfl) rfl h⟩, h.disjointWeights⟩

lemma weightZero_weightZero : WeightZero (weightZero dom cod A big).profile :=
  (sample dom cod A big (fun i => (dom i).some)).coloredOp_supportedAt
    (RegularTangle.weightZero_weightZero _)

lemma weightZero_w (x : ∀ i, DecoratedTangle (t i)) {y} (hy : y ∈ Exterior A.placements) :
    (weightZero dom cod A big).profile 0 y = frame (A.insert x) y := by
  change (Exterior A.placements).indicator ((RegularTangle.weightZero (A.insert _)).profile 0) y = _
  rw [indicator_of_mem hy, RegularTangle.weightZero_w]
  exact congrArg Fiber.frame (A.insert_eq_off _ x hy)

lemma pack_weightZero : (weightZero dom cod A big).pack = A := by
  let x i := (dom i).some
  refine Insertion.insertionSample_ext rfl x ?_
  apply frame_ext
  apply GaugedPlacements.frame_unique (A := A.interiorPlacements)
  · intro i
    exact (congrArg Field.frame ((weightZero dom cod A big).pack.pull_insert x i)).trans
      (congrArg Field.frame (A.pull_insert x i)).symm

  intro y hy
  rw [pack_exterior _ _ hy,
    SupportedAt.gather_eq (weightZero_weightZero dom cod A big), weightZero_w dom cod A big x hy]

end RegularOp

lemma RegularOp.by_pack [Finite I] {s : WeightedTangle.Site M} {t : ∀ i, WeightedTangle.Site (L i)}
    {A B : RegularOp t s} (h : SupportedAt k A.profile) (g : SupportedAt k B.profile)
    (e : A.pack = B.pack) : A = B := by
  apply ext
  apply AdmissibleOp.ext
  have m : A.placements = B.placements := congrArg Insertion.placements e
  apply ColoredOp.ext (fun i => by rw [m])
  funext c
  rcases eq_or_ne c k with w|w
  · rw [w, ← h.gather_eq, ← g.gather_eq]
    funext y
    by_cases p : y ∈ Exterior A.placements
    · let x := fun i => (t i).exists_regularTangle.some.all
      rw [← A.pack_exterior x p, ← B.pack_exterior x (m ▸ p), e]
    rw [h.gather_eq, g.gather_eq, A.erased _ p, B.erased _ (m ▸ p)]
  rw [h _ w, g _ w]

namespace Site

lemma viable_sig (s : WeightedTangle.Site M) : Nonempty (DecoratedTangle s.boundary) :=
  ⟨s.exists_regularTangle.some.all⟩

def forgetWeights (s : WeightedTangle.Site M) : WeightedTangle.Site M :=
  weightZero s.boundary s.viable_sig

end Site

def RegularTangle.forgetWeights {s : WeightedTangle.Site M} (x : RegularTangle s) :
    RegularTangle s.forgetWeights :=
  weightZero x.all

def RegularOp.forgetWeights [Finite I] {s : WeightedTangle.Site M}
    {t : ∀ i, WeightedTangle.Site (L i)}
    (A : RegularOp t s) : RegularOp (fun i => (t i).forgetWeights) s.forgetWeights :=
  weightZero _ _ A.pack A.nondegenerateInputs

section
variable [Finite I] {s : WeightedTangle.Site M} {t : ∀ i, WeightedTangle.Site (L i)}

lemma RegularOp.supportedAt_filled {A : RegularOp t s}
    (h : SupportedAt k A.profile) {x : ∀ i, RegularTangle (t i)} (g : ∀ i,
        SupportedAt k (x i).profile) :
    SupportedAt k (A.filled x).profile :=
  fun c n => A.gone _ (h _ n) (fun i => g i c n)

lemma RegularOp.pack_forgetWeights (A : RegularOp t s) : A.forgetWeights.pack = A.pack :=
  pack_weightZero _ _ A.pack A.nondegenerateInputs

lemma RegularOp.forgetWeights_weightZero (A : RegularOp t s) : WeightZero A.forgetWeights.profile :=
  weightZero_weightZero _ _ A.pack A.nondegenerateInputs

lemma RegularOp.forgetWeights_w (A : RegularOp t s) :
    A.forgetWeights.profile 0 = gather A.profile := by
  funext y
  by_cases h : y ∈ Exterior A.placements
  · let x i := (t i).viable_sig.some
    exact (weightZero_w _ _ A.pack A.nondegenerateInputs x h).trans (A.pack_exterior x h)
  rw [A.forgetWeights.erased _ h]
  exact (A.disjointWeights.mergesWeights.none y fun c => A.erased c h).symm

end

lemma RegularOp.filled_weightZero [Finite I] {s : WeightedTangle.Boundary M}
    {t : ∀ i, WeightedTangle.Boundary (L i)}
    (dom : ∀ i, Nonempty (DecoratedTangle (t i))) (cod : Nonempty (DecoratedTangle s))
    (A : Insertion t s) (big : NondegenerateInputs L M) (x : ∀ i, DecoratedTangle (t i)) :
    (weightZero dom cod A big).filled (fun i => RegularTangle.weightZero (x i)) =
      RegularTangle.weightZero (A.insert x) := by

  have h := (weightZero dom cod A big).pack_act (fun i => RegularTangle.weightZero (x i))
  simp only [pack_weightZero, RegularTangle.all_weightZero] at h
  have g := (weightZero dom cod A big).supportedAt_filled
    (weightZero_weightZero dom cod A big) (fun i => RegularTangle.weightZero_weightZero (x i))
  exact (RegularTangle.withWeight_all weightZero_hue _ g).symm.trans
    (congrArg (RegularTangle.withWeight (s := Site.weightZero s cod) weightZero_hue) h.symm)

lemma RegularOpPlot.weightZero [Finite I] {s : P → WeightedTangle.Boundary M}
    {t : P → ∀ i, WeightedTangle.Boundary (L i)}
    (dom : ∀ p i, Nonempty (DecoratedTangle (t p i))) (cod : ∀ p, Nonempty (DecoratedTangle (s p)))
    {A : ∀ p, Insertion (t p) (s p)} (big : NondegenerateInputs L M) (h : InsertionPlot A)
    {x : ∀ p i, DecoratedTangle (t p i)} (viable : ∀ i, DecoratedTanglePlot (fun p => x p i)) :
    RegularOpPlot (fun p => RegularOp.weightZero (dom p) (cod p) (A p) big) := by
  let B p := RegularOp.weightZero (dom p) (cod p) (A p) big
  have y : DecoratedTanglePlot (fun p => (A p).insert (x p)) := h.insert_plot x viable
  apply ColoredOpPlot.seed (fun i => SitePlot.weightZero (viable i))
    (SitePlot.weightZero y) h.slot
    (fun p i => (RegularTangle.weightZero (x p i)).toColoredTangle)
    (fun i => RegularTanglePlot.weightZero (viable i))
  · change RegularTanglePlot (fun p => (B p).filled (fun i => RegularTangle.weightZero (x p i)))
    simpa only [B, RegularOp.filled_weightZero] using RegularTanglePlot.weightZero y
  · exact fun p => MatchedPorts.weightZero (by intro; rfl) rfl (RegularOp.weightZero_weightZero _ _ _ _)

lemma SitePlot.forgetWeights {s : P → WeightedTangle.Site M} (h : SitePlot s) :
    SitePlot (fun p => (s p).forgetWeights) := by
  obtain ⟨_, a⟩ := h.realizable
  exact weightZero (a.all h)

lemma RegularOpPlot.forgetWeights [Finite I] {s : P → WeightedTangle.Site M}
    {t : P → ∀ i, WeightedTangle.Site (L i)}
    {A : ∀ p, RegularOp (t p) (s p)} (h : RegularOpPlot A) :
    RegularOpPlot (fun p => (A p).forgetWeights) := by
  choose y g using fun i => (h.dom i).realizable
  exact weightZero _ _ (A P.point).nondegenerateInputs h.pack (x := fun p i => (y i p).all)
    (fun i => (g i).all (h.dom i))

section
variable [Finite I] {s : WeightedTangle.Site M} {t : ∀ i, WeightedTangle.Site (L i)}
  {J : I → Type} {K : Type} {R : K → Manifold.Collars.CollaredPiece 2} {r : ∀ i, J i → K}
  [∀ i, Finite (J i)] [Finite K]

omit [∀ (i : I), Finite (J i)] [Finite K] in
lemma ColoredOp.supportedAt_graft {A : ColoredOp t s}
    (u : ∀ k, WeightedTangle.Site (R k)) (hr : InputPartition r)
    {B : ∀ i, ColoredOp (fun j => u (r i j)) (t i)}
    (h : SupportedAt k A.profile) (g : ∀ i, SupportedAt k (B i).profile) :
    SupportedAt k (A.graft u hr B).profile :=
  fun c n => A.pasted_zero _ c (h _ n) (fun i => g i c n)

lemma RegularOp.forgetWeights_graft (A : RegularOp t s)
    (u : ∀ k, WeightedTangle.Site (R k)) (hr : InputPartition r)
    (B : ∀ i, RegularOp (fun j => u (r i j)) (t i)) :
    (A.graft u hr B).forgetWeights = A.forgetWeights.graft _ hr (fun i => (B i).forgetWeights) := by
  refine by_pack (forgetWeights_weightZero _) (ColoredOp.supportedAt_graft _ _
      A.forgetWeights_weightZero (fun i => (B i).forgetWeights_weightZero)) ?_
  simp_rw [pack_forgetWeights, pack_graft, pack_forgetWeights]
  rfl

end

lemma RegularOp.forgetWeights_var [Subsingleton I] (t : ∀ i, WeightedTangle.Site (L i)) (i : I) :
    (RegularOp.var t i).forgetWeights = RegularOp.var _ i := by
  refine by_pack (forgetWeights_weightZero _) (fun _ _ => rfl) ?_
  rw [pack_forgetWeights, pack_var, pack_var]
  rfl

abbrev vac (M : Manifold.Collars.CollaredPiece 2) : WeightedTangle.Site M :=
  Site.weightZero (emptyBoundary M) ⟨WeightedTangle.emptyTangle M⟩

lemma vac_cl (M : Manifold.Collars.CollaredPiece 2) (c) : (vac M).fiber c = emptyBoundary M := by
  change boundarySlice _ _ _ = _
  simp [boundarySlice]

lemma vac_hue (M : Manifold.Collars.CollaredPiece 2) (k : ℝ) : SingleWeight k (vac M) := by
  intro c _
  change BoundaryFrame ((vac M).fiber c) = 0
  rw [vac_cl, emptyTangle_boundaryFrame]

abbrev emptyRegularTangle (M : Manifold.Collars.CollaredPiece 2) : RegularTangle (vac M) :=
  RegularTangle.weightZero (WeightedTangle.emptyTangle M)

lemma blank_w (M : Manifold.Collars.CollaredPiece 2) : (emptyRegularTangle M).profile = 0 := by
  funext c
  rcases eq_or_ne c 0 with rfl|n
  · exact (RegularTangle.weightZero_w _).trans (emptyTangle_blank M)
  exact RegularTangle.weightZero_weightZero _ _ n

end

end OAI.Geometry.Skein.WeightedTangle

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)
set_option genInjectivity false

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

variable {s : WeightedTangle.Site M} {t : ∀ i, WeightedTangle.Site (L i)}

lemma RegularTangle.minus_all (x : RegularTangle s) : x.minus.all = x.all.opposite :=
  frame_ext <| x.minus.mergesWeights.eq.trans x.mergesWeights.eq.symm

lemma RegularOp.minus_filled [Finite I] (A : RegularOp t s) (x : ∀ i, RegularTangle (t i)) :
    (A.filled x).minus = A.minus.filled (fun i => (x i).minus) := rfl

lemma RegularOp.minus_pack [Finite I] (A : RegularOp t s) :
    A.minus.pack = A.pack.opposite := by
  let x i := (t i).exists_regularTangle.some
  refine Insertion.insertionSample_ext rfl (fun i => (x i).all.opposite) ?_
  simp_rw [← RegularTangle.minus_all, pack_act, ← minus_filled]
  rw [RegularTangle.minus_all]
  simp_rw [RegularTangle.minus_all]
  exact congrArg DecoratedTangle.opposite (A.pack_act x).symm

lemma RegularOp.minus_var [Subsingleton I] (t : ∀ i, WeightedTangle.Site (L i)) (i : I) :
    (RegularOp.var t i).minus = RegularOp.var _ i := by
  refine ext (AdmissibleOp.ext (ColoredOp.ext (fun j => ?_) rfl))
  obtain rfl : i = j := Subsingleton.elim ..
  exact funext fun x => (var_eq (t := t) i x).trans (var_eq (t := fun i => (t i).minus) i x).symm

lemma RegularOp.minus_graft [Finite I]
    {J : I → Type} [∀ i, Finite (J i)] {K : Type} {R : K → Manifold.Collars.CollaredPiece 2}
      {r : ∀ i, J i → K}
    (A : RegularOp t s) (u : ∀ k, WeightedTangle.Site (R k)) (h : InputPartition r)
    (B : ∀ i, RegularOp (fun j => u (r i j)) (t i)) :
    (A.graft u h B).minus = A.minus.graft (fun k => (u k).minus) h (fun i => (B i).minus) := by
  refine ext (AdmissibleOp.ext (ColoredOp.ext ?_ ?_))
  · intro k
    obtain ⟨⟨i, j⟩, rfl⟩ := h.2 k
    exact funext fun x => (A.nested u h _ i j x).trans (A.minus.nested (fun k => (u k).minus) h
      (fun i => (B i).minus.toColoredOp) i j x).symm
  · exact (ColoredOp.Paste.mk
      (A.pasted (fun i => (B i).profile)).out (A.pasted _).read).unique

lemma Site.bit_ext {u v : WeightedTangle.Site M} (sig : u.boundary = v.boundary)
    (cl : u.fiber = v.fiber) (n : u.count = v.count)
    (port : ∀ i, u.port i = v.port (i.cast n)) : u = v := by
  cases u; cases v; cases sig; cases cl; cases n; simp only [Fin.cast_eq_self] at port; cases funext port; rfl

lemma Site.minus_weightZero (s : WeightedTangle.Boundary M) (h : Nonempty (DecoratedTangle s)) :
    (Site.weightZero s h).minus = Site.weightZero s.opposite ⟨h.some.opposite⟩ := by
  refine bit_ext rfl (funext fun c => ?_) rfl (fun i => Fin.elim0 i)
  change (boundarySlice _ _ _).opposite = boundarySlice _ _ _
  unfold boundarySlice
  split_ifs <;> rfl

lemma RegularTangle.by_w' {s s' : WeightedTangle.Site M} {x : RegularTangle s}
    {x' : RegularTangle s'}
    (e : s = s') (w : x.profile = x'.profile) : HEq x x' := by
  subst s'; exact heq_of_eq (by_w w)

lemma RegularTangle.minus_weightZero_w {s : WeightedTangle.Boundary M} (x : DecoratedTangle s) :
    (weightZero x).minus.profile = (weightZero x.opposite).profile := by
  funext c
  rcases eq_or_ne c 0 with rfl|n
  · exact (weightZero_w x).trans (weightZero_w x.opposite).symm
  · exact (weightZero_weightZero x c n).trans (weightZero_weightZero x.opposite c n).symm

lemma RegularTangle.minus_weightZero {s : WeightedTangle.Boundary M} (x : DecoratedTangle s) :
    HEq (weightZero x).minus (weightZero x.opposite) :=
  by_w' (Site.minus_weightZero s _) (minus_weightZero_w _)

end

end OAI.Geometry.Skein.WeightedTangle
