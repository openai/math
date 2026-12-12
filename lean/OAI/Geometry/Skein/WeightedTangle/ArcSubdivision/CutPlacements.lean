import OAI.Geometry.Skein.WeightedSamples
import OAI.Geometry.Skein.WeightedTangle.ArcSubdivision.Interpolation

/-!
Arc placements specify the cut seams and marked inputs of a subdivision along a term path.
-/

/-! Making sector layouts. -/

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)

namespace ArcSubdivision
open Subdivision
open Cylinder (PlacementPiecewiseSmooth)
open PortAction _root_.CategoryTheory

variable {M : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {p : P}
  {I : Type} {L : I → Manifold.Collars.CollaredPiece 2}
  {s : P → WeightedTangle.Site M} {t : P → ∀ i, WeightedTangle.Site (L i)}
  {A : ∀ q, ColoredOp (t q) (s q)}
  {k g : SeamChart P M}

variable {R : LocalModels}

lemma port_run {z : WeightedTangle.Site M} (d : z.ports) :
    IsPortSection (fun _ : P => z) (fun _ => z.port d) :=
  ⟨fun _ => d, fun _ _ => rfl, fun _ => rfl⟩

lemma run_get {z : WeightedTangle.Site M} {u} (r : IsPortSection (fun _ : P => z) u) :
    ∃ d, u = fun _ => z.port d := by
  obtain ⟨j, a, e⟩ := r
  exact ⟨_, funext fun q => (e q).trans (congrArg z.port (Fin.ext (a q P.point)))⟩

lemma lands_exterior {s : WeightedTangle.Site M} {t : ∀ i, WeightedTangle.Site (L i)}
    {A : ColoredOp t s}
    {i : I} {x} {f : OpenUnit → (L i).inside.X} {r : (L i).bd.X}
    (edge : Tendsto ((L i).interiorInclusion ∘ f) smallDepth (𝓝 ((L i).body.collar.boundary r)))
    (h : Tendsto ((A.placements i).f ∘ f) smallDepth (𝓝 x)) :
    x ∈ Exterior A.placements := by

  intro m
  obtain ⟨j, y, rfl⟩ := mem_iUnion.mp m
  obtain rfl : i = j := by
    obtain ⟨_, e⟩ :=
      (h.eventually ((A.placements j).embedding.isOpen_range.eventually_mem ⟨_, rfl⟩)).exists
    exact by_contradiction fun n => A.distinct n _ e
  have k := (A.placements i).embedding.isInducing.tendsto_nhds_iff.mpr h
  have g := (L i).interiorInclusion_embedding.continuous.continuousAt.tendsto.comp k
  exact (L i).body.inner_not_boundary y ⟨_, tendsto_nhds_unique edge g⟩

lemma anchor_exterior {s : WeightedTangle.Site M} {t : ∀ i, WeightedTangle.Site (L i)}
    {A : ColoredOp t s}
    {x} (h : x ∈ anchors A) :
    x ∈ Exterior A.placements := by
  obtain ⟨_, _, l⟩ := h
  exact lands_exterior (smallDepth_exterior _) l

lemma atInput_cut {i : I} {u : P → Port (L i)} {f c b}
    (h : AtInput A p f c b i u) (w : PlotAt PortSpace (Inner M) f p (0 : PortCoordinates)) :
    ∀ᶠ z in 𝓝 (p, (0 : Plane)), f z.1 (z.2, 0) ∈ Exterior (A z.1).placements := by
  have y : ∀ᶠ z in 𝓝 (p, (0 : Plane)), ∀ᶠ d in smallDepth,
      ((A z.1).placements i).f ((u z.1).half (z.2, d)) = f z.1 (inc b (z.2, d)) := by
    obtain ⟨a, ha, v, hv, e⟩ := mem_prod_iff.mp h.2.2
    obtain ⟨x, hx, t, ht, d⟩ := mem_prod_iff.mp hv

    rw [nhds_prod_eq]
    filter_upwards [prod_mem_prod ha hx] with z j
    filter_upwards [ht] with r hr
    exact @e (z.1, z.2, r) ⟨j.1, d ⟨j.2, hr⟩⟩
  filter_upwards [y, (tendsto_tip p).eventually w.around] with ⟨q, x⟩ j k
  apply lands_exterior (i := i) (f := fun d => (u q).half (x, d)) (r := (u q).chart x)
  · change Tendsto (fun d => (L i).interiorInclusion ((L i).body.innerCollar ((u q).chart x, d)))
      smallDepth _
    simp only [(L i).interiorInclusion_innerCollar]
    have l : Tendsto toHalf smallDepth (𝓝 0) := tendsto_subtype_rng.mpr tendsto_comap
    exact (L i).body.collar.emb.continuous.continuousAt.tendsto.comp
      (tendsto_const_nhds.prodMk_nhds l)
  exact (k.tendsto.comp (tendsto_const_nhds.prodMk_nhds
    (tendsto_const_nhds.prodMk_nhds (smallDepth_inc b).snd_nhds))).congr' (j.mono fun _ => Eq.symm)

structure ArcPlacements (R : LocalModels) (P : Topology.Prism)
    (M : Manifold.Collars.CollaredPiece 2) where
  idx : Index R
  site (j : idx.J) (p : P) : Manifold.Collars.OrientedEmbedding (R.chamber (idx.key j)).inside M.inside

namespace ArcPlacements

variable (D : ArcPlacements R P M)

abbrev key := D.idx.key

abbrev port (j) := (R.site (D.key j)).port

abbrev chamber (j) := R.chamber (D.key j)

def region (p : P) : Set M.inside.X :=
  ⋃ j, range (D.site j p).f

lemma region_mem (j p x) : (D.site j p).f x ∈ D.region p :=
  mem_iUnion.mpr ⟨_, _, rfl⟩

def MeetsSeam (p : P) (k : SeamChart P M) (b : Bool) (j) (d) :=
  (D.port j d).weight = k.weight ∧ (D.port j d).out = b ∧
  ∀ᶠ z in halfGerm p, (D.site j z.1).f ((D.port j d).half z.2) = k.chart z.1 (inc b z.2)

def MatchesPort (p : P) (v : P → Port M) (j) (d) :=
  (D.port j d).weight = (v p).weight ∧ (D.port j d).out = (v p).out ∧
  ∀ᶠ z in halfGerm p, (D.site j z.1).f ((D.port j d).half z.2) = (v z.1).half z.2

variable (A)

structure Matched (p : P) (k : SeamChart P M) : Prop where
  admissibleSeam : AdmissibleSeam A p k
  exists_meeting (b) : InExterior A p k.chart b → ∃ j d, D.MeetsSeam p k b j d

structure DisjointPlacement : Prop where
  exterior (p : P) : D.region p ⊆ Exterior (A p).placements
  disjoint_ranges (p : P) : Pairwise fun i j => Disjoint (range (D.site i p).f) (range (D.site j p).f)
  plot j : PlacementPiecewiseSmooth (D.site j)
  read (j) (p : P) c :
    pullFrame (Inner (D.chamber j)) (D.site j p).f ((A p).profile c) = (R.wire (D.key j)).profile c

structure Complete : Prop extends D.DisjointPlacement A where
  weightedSupport (p : P) x : WeightedSupport (A p) x → x ∉ D.region p → ∃ k, D.Matched A p k ∧ k.center p = x
  fill (p : P) v : IsPortSection s v → OutsideInputs A p v → ∃ j d, D.MatchesPort p v j d
  ends (p : P) j d :
    (∃ v, IsPortSection s v ∧ D.MatchesPort p v j d) ∨ (∃ k b, D.Matched A p k ∧ D.MeetsSeam p k b j d)

abbrev CutFamily := ∀ q, ColoredOp (D.idx.sites (t q)) (s q)

structure Overlay (C : D.CutFamily (t := t) (s := s)) : Prop where
  old (p : P) (i) : (C p).placements (.inl i) = (A p).placements i
  slot (p : P) (j) : (C p).placements (.inr j) = D.site j p
  exterior (p : P) {x} : x ∈ Exterior (C p).placements → ∀ c, (C p).profile c x = (A p).profile c x

variable {A D} {C : D.CutFamily (t := t) (s := s)}

namespace Overlay

lemma exterior_iff (h : D.Overlay A C) {x} :
    x ∈ Exterior (C p).placements ↔ x ∈ Exterior (A p).placements ∧ x ∉ D.region p := by
  simp only [Exterior, mem_compl_iff, mem_iUnion, Sum.exists, h.old, h.slot, not_or, region]

lemma weightedSupport (h : D.Overlay A C) {x} :
    WeightedSupport (C p) x ↔ WeightedSupport (A p) x ∧ x ∉ D.region p := by

  constructor
  · intro l
    have x := l.exterior
    obtain ⟨_, n, e⟩ := l
    rw [h.exterior _ x] at e
    exact ⟨⟨_, n, e⟩, (h.exterior_iff.mp x).2⟩
  rintro ⟨l, y⟩
  have x := h.exterior_iff.mpr ⟨l.exterior, y⟩
  obtain ⟨_, n, e⟩ := l
  exact ⟨_, n, h.exterior _ x _ ▸ e⟩

lemma disjointWeights (h : D.Overlay A C) (m : DisjointWeights (A p).profile) :
    DisjointWeights (C p).profile := by
  intro c d x e g
  have r : x ∈ Exterior (C p).placements := by_contradiction fun n => e ((C _).erased _ n)
  rw [h.exterior _ r] at e g
  exact m _ _ _ e g

lemma seated (h : D.Overlay A C) {i u b} :
    AtInput C p k.chart k.weight b (.inl i) u ↔ AtInput A p k.chart k.weight b i u := by
  simp only [AtInput, h.old]

lemma carried (h : D.Overlay A C) {i u v} :
    carries C p (.inl i) u v ↔ carries A p i u v := by
  simp only [carries, h.old]

lemma taken (h : D.Overlay A C) {j d b} :
    AtInput C p k.chart k.weight b (.inr j) (fun _ => D.port j d) ↔ D.MeetsSeam p k b j d := by
  simp only [AtInput, MeetsSeam, h.slot]

lemma held (h : D.Overlay A C) {j d v} :
    carries C p (.inr j) (fun _ => D.port j d) v ↔ D.MatchesPort p v j d := by
  simp only [carries, MatchesPort, h.slot]

lemma exists_portSection_atInput (h : D.Overlay A C) (y : D.Matched A p k) (b) :
    ∃ i u, IsPortSection (fun q => D.idx.sites (t q) i) u ∧ AtInput C p k.chart k.weight b i u := by
  rcases y.admissibleSeam.seam.sides b with z|⟨i,_,r,s⟩
  · obtain ⟨j, d, e⟩ := y.exists_meeting b z
    exact ⟨.inr j, _, port_run d, h.taken.mpr e⟩
  exact ⟨.inl i, _, r, h.seated.mpr s⟩

lemma admissibleSeam (h : D.Overlay A C) (y : D.Matched A p k) :
    AdmissibleSeam C p k := by
  obtain ⟨_, _, _, s⟩ := h.exists_portSection_atInput y true
  have j := y.admissibleSeam.orientedChart
  refine ⟨⟨j.plot, j.localDiffeoAt, atInput_cut s j.plot, ?_, fun b => Or.inr (h.exists_portSection_atInput y b)⟩, j,
      y.admissibleSeam.nz⟩
  filter_upwards [y.admissibleSeam.seam.through] with _ r m d
  exact (pullFrame_mono (h.exterior _ m d)).trans (r (h.exterior_iff.mp m).1 d)

lemma lock (h : D.Overlay A C) (z : D.Complete A) {x} (l : WeightedSupport (C p) x) :
    ∃ k, D.Matched A p k ∧ k.center p = x :=
  z.weightedSupport _ _ (h.weightedSupport.mp l).1 (h.weightedSupport.mp l).2

lemma finiteFibers [Finite I] (h : D.Overlay A C) (z : D.Complete A) (p : P) :
    FiniteNonzeroFibers (C p) := by
  intro c n
  refine (finite_anchors (C p)).subset fun x e => ?_
  obtain ⟨_, y, rfl⟩ := h.lock z ⟨_, n, e⟩
  obtain ⟨_, _, r, s⟩ := h.exists_portSection_atInput y false
  exact (h.admissibleSeam y).anchor r s

lemma inherits (h : D.Overlay A C) :
    anchors (A p) ⊆ anchors (C p) := by
  rintro x ⟨i, d, l⟩
  refine ⟨.inl i, d, ?_⟩
  rwa [tendsToPort, h.old]

lemma lock_anchor (h : D.Overlay A C) (z : D.Complete A)
    (a : ColoredOpPlot A) {x} (w : x ∈ anchors (A p)) :
    ∃ k, D.Matched A p k ∧ k.center p = x :=
  z.weightedSupport p x ((anchor_iff a).mp w).1
    (h.exterior_iff.mp (anchor_exterior (h.inherits w))).2

lemma clear (h : D.Overlay A C) (z : D.Complete A) (a : ColoredOpPlot A) (p : P) :
    MatchedPorts C p where
  output v r := by
    right
    rcases (a.clear p).output v r with g|⟨i,_,d,c⟩
    · obtain ⟨j, d, e⟩ := z.fill p v r g
      exact ⟨.inr j, _, port_run d, h.held.mpr e⟩
    exact ⟨.inl i, _, d, h.carried.mpr c⟩

  free_or_seam c x n e := by
    obtain ⟨_, y, rfl⟩ := h.lock z ⟨_, n, e⟩
    have b := h.admissibleSeam y
    rw [(b.center c).mp e]
    exact .inr ⟨_, b.seam, rfl⟩
  input := by
    rintro (i|j) u r
    · change IsPortSection (fun q => t q i) u at r
      rcases (a.clear p).input i u r with ⟨_,d,c⟩|⟨_,g,s⟩
      · exact .inl ⟨_, d, h.carried.mpr c⟩
      have l := lands_of_atInput g s
      obtain ⟨_, y, e⟩ := h.lock_anchor z a (anchor_lands r l)
      unfold SeamChart.center at e
      have t := atInput_of_lands a r y.admissibleSeam.seam (e ▸ l)
      rw [t.1]
      exact .inr ⟨_, (h.admissibleSeam y).seam, h.seated.mpr t⟩
    obtain ⟨d, rfl⟩ := run_get r
    rcases z.ends p j d with ⟨_,g,e⟩|⟨_,_,y,e⟩
    · exact .inl ⟨_, g, h.held.mpr e⟩
    have s := h.taken.mpr e
    rw [s.1, s.2.1]
    exact .inr ⟨_, (h.admissibleSeam y).seam, s⟩

end Overlay

lemma DisjointPlacement.takes_inExterior (h : D.DisjointPlacement A) {b j d}
    (e : D.MeetsSeam p k b j d) :
    InExterior A p k.chart b := by
  filter_upwards [e.2.2] with _ y
  rw [← y]
  exact h.exterior _ (D.region_mem ..)

lemma DisjointPlacement.holds_outsideInputs (h : D.DisjointPlacement A) {v j d}
    (e : D.MatchesPort p v j d) :
    OutsideInputs A p v := by
  filter_upwards [e.2.2] with _ y
  rw [← y]
  exact h.exterior _ (D.region_mem ..)

variable (D) in
def coloredTangle (a : ∀ i, ColoredTangle (t p i)) : ∀ i, ColoredTangle (D.idx.sites (t p) i)
  | .inl i => a i
  | .inr j => (R.wire (D.key j)).toColoredTangle

lemma coloredTanglePlot {a : ∀ q i, ColoredTangle (t q i)}
    (h : ∀ i, ColoredTanglePlot (fun q => a q i)) :
    ∀ i, ColoredTanglePlot (fun q => D.coloredTangle (a q) i)
  | .inl i => h i
  | .inr _ => ColoredTanglePlot.const _

namespace Overlay

lemma fill_old (h : D.Overlay A C) (z : D.DisjointPlacement A)
    (x : ∀ i, ColoredTangle (t p i)) (c) {y} (m : y ∈ Exterior (A p).placements) :
    (C p).fill (D.coloredTangle x) c y = (A p).profile c y := by
  by_cases q : y ∈ D.region p
  · obtain ⟨j, r, rfl⟩ := mem_iUnion.mp q

    apply (place_here (D.site j p) r).cancel.mp
    erw [z.read, ← h.slot]
    exact congrFun ((C p).see (.inr j) (D.coloredTangle x) c) r
  have y := h.exterior_iff.mpr ⟨m, q⟩
  exact ((C p).exterior _ _ y).trans (h.exterior _ y _)

lemma matched [Finite I] (h : D.Overlay A C) (z : D.DisjointPlacement A)
    (a : ColoredOpPlot C) (d : FiniteNonzeroFibers (C p)) (y : AdmissibleSeam C p k) :
    D.Matched A p k := by
  have side (b) : (∃ i u, IsPortSection (fun q => t q i) u ∧ AtInput A p k.chart k.weight b i u)
      ∨ ∃ j r, D.MeetsSeam p k b j r := by
    obtain ⟨i|j,_,r,s⟩ := atInput_of_finiteNonzeroFibers d y.nz y.seam b
    · exact Or.inl ⟨i, _, r, h.seated.mp s⟩
    obtain ⟨w, rfl⟩ := run_get r
    exact Or.inr ⟨j, w, h.taken.mp s⟩
  refine ⟨⟨⟨y.orientedChart.plot, y.orientedChart.localDiffeoAt, y.seam.cut.mono
          (fun _ e => (h.exterior_iff.mp e).1),
    ?_, fun b => ?_⟩, y.orientedChart, y.nz⟩, fun b n => ?_⟩
  · let x q i : ColoredTangle (t q i) := (((a.dom (.inl i)).realizable.choose) q).toColoredTangle
    have r :=
      y.seam.resolvedTangle a (coloredTanglePlot (a := x) fun i => (a.dom _).realizable.choose_spec)
    filter_upwards [r] with _ e m c
    exact (pullFrame_mono (h.fill_old z _ c m).symm).trans (e c)
  · exact (side b).symm.imp_left fun ⟨_, _, e⟩ => z.takes_inExterior e
  · exact (side b).resolve_left fun ⟨_, _, _, s⟩ => ArcSubdivision.seated s n

lemma complete [Finite I] (h : D.Overlay A C) (z : D.DisjointPlacement A)
    (a : ColoredOpPlot C) (d : ∀ p, FiniteNonzeroFibers (C p)) (m : ∀ p,
        DisjointWeights (C p).profile) :
    D.Complete A where
  toDisjointPlacement := z
  weightedSupport p _ l y := by
    obtain ⟨_, b, e⟩ := weightedSupport_admissibleSeam a (m p) (h.weightedSupport.mpr ⟨l, y⟩)
    exact ⟨_, h.matched z a (d p) b, e⟩
  fill p _ r v := by
    obtain ⟨i|j,_,w,c⟩ := carries_of_finiteNonzeroFibers a (d p) r
    · exact (ArcSubdivision.carried (h.carried.mp c) v).elim
    obtain ⟨e, rfl⟩ := run_get w
    exact ⟨j, e, h.held.mp c⟩
  ends p j w := by
    rcases (a.clear p).input (.inr j) _ (port_run w) with ⟨_,r,c⟩|⟨f,g,s⟩
    · exact .inl ⟨_, r, h.held.mp c⟩
    have b : AdmissibleSeam C p ⟨f, (D.port j w).weight⟩ :=
      ⟨g, atInput_orientedChart g s, (D.port j w).ne⟩
    exact .inr ⟨_, _, h.matched z a (d p) b, h.taken.mp s⟩

end Overlay

variable (A D) in
def stack (p : P) : Slots (D.idx.chamber L) M
  | .inl i => (A p).placements i
  | .inr j => D.site j p

variable [Finite I]

def sample (z : D.DisjointPlacement A) (p : P) (x : ∀ i, ColoredTangle (t p i)) :
    Sample (D.idx.sites (t p)) (s p) where
  e := D.stack A p
  disjoint_ranges := by
    have sep (i j) : Disjoint (range ((A p).placements i).f) (range (D.site j p).f) :=
      disjoint_left.mpr fun _ u v => z.exterior _ (mem_iUnion.mpr ⟨_, v⟩)
        (mem_iUnion.mpr ⟨_, u⟩)
    rintro (i|i) (j|j) n
    · exact disjoint_left.mpr (by
        rintro _ ⟨_, rfl⟩
        exact (A p).distinct (mt (congrArg Sum.inl) n) _)
    · exact sep i j
    · exact (sep j i).symm
    · exact z.disjoint_ranges p (mt (congrArg Sum.inr) n)
  nondegenerateInputs := by
    rintro (i|j)
    · rcases (A p).nondegenerateInputs i with e | ⟨y,g⟩
      · exact .inl e
      have : IsEmpty D.idx.J := ⟨fun j => y.false
        ((D.site j p).f (R.nonempty_interior (D.key j)).some)⟩
      refine .inr ⟨y, ⟨?_⟩⟩
      rintro (i|j)
      · rintro (_|j)
        · exact congrArg _ (Subsingleton.elim _ _)
        · exact isEmptyElim j
      · exact isEmptyElim j
    exact .inl (R.nonempty_interior _)
  x := D.coloredTangle x
  z := (A p).regularOp x
  read := by
    rintro (i|j) c
    · exact (A p).see i x c
    exact funext fun y => (pullFrame_mono ((A p).exterior x c
          (z.exterior _ (D.region_mem j p y)))).trans
      (congrFun (z.read j p c) y)

lemma Complete.overlay (z : D.Complete A) (a : ColoredOpPlot A) :
    ∃ C, D.Overlay A C ∧ ColoredOpPlot C := by
  let x q i := ((a.dom i).realizable.choose q).toColoredTangle
  have g : ∀ i, ColoredTanglePlot (fun q => x q i) := fun i => (a.dom i).realizable.choose_spec
  let w q := sample z.toDisjointPlacement q (x q)
  have h : D.Overlay A (fun q => (w q).coloredOp) := by
    refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun q y m c => ?_⟩
    have e := (w q).coloredOp.exterior (w q).x c m
    change ( (w q).coloredOp.regularOp (w q).x ).profile c y = _ at e
    rw [(w q).hit] at e
    refine e.symm.trans ((A q).exterior (x q) c ?_)
    intro v
    obtain ⟨i, n⟩ := mem_iUnion.mp v
    exact m (mem_iUnion.mpr ⟨.inl i, n⟩)
  refine ⟨_, h, Sample.plot ?_ a.cod ?_ (coloredTanglePlot g) (a.regularOp g) (h.clear z a)⟩
  · rintro (i|j)
    · exact a.dom i
    · exact SitePlot.const _
  · rintro (i|j)
    · exact a.place i
    · exact z.plot j

end ArcPlacements

abbrev down (A : ∀ q, RegularOp (t q) (s q)) :=
  fun q => (A q).toColoredOp

variable {A : ∀ q, RegularOp (t q) (s q)} (D : Subdivision.CutFamily R A)

def arcPlacements : ArcPlacements R P M where
  idx := D.idx
  site j p := (D.pt p).spot j

abbrev cut := down fun p => (D.plan p).cut

lemma arcPlacements_overlay : (arcPlacements D).Overlay (down A) (cut D) :=
  ⟨fun p => (D.plan p).old, fun _ _ => rfl, fun p => (D.plan p).outside _⟩

lemma arcPlacements_ready : (arcPlacements D).DisjointPlacement (down A) where
  exterior p _ h := by
    obtain ⟨j, x, rfl⟩ := mem_iUnion.mp h
    intro n
    obtain ⟨i, e⟩ := mem_iUnion.mp n
    apply (cut D p).distinct (i := .inr j) (k := .inl i) (by simp) x
    rw [(arcPlacements_overlay D).old]
    exact e
  disjoint_ranges p _ _ n := disjoint_left.mpr (by
    rintro _ ⟨_, rfl⟩
    exact (cut D p).distinct (mt (Sum.inr.inj) n) _)
  plot j := ColoredOpPlot.place D.plot (.inr j)
  read j p := (D.plan p).inside j

variable [Finite I]

lemma perfect : (arcPlacements D).Complete (down A) :=
  (arcPlacements_overlay D).complete (arcPlacements_ready D) D.plot
    (fun p => (D.plan p).finiteFibers) (fun p => (D.plan p).cut.disjointWeights)

lemma present (a : RegularOpPlot A) {F : ArcPlacements R P M} (z : F.Complete (down A)) :
    ∃ D : Subdivision.CutFamily R A, arcPlacements D = F := by
  obtain ⟨C, h, b⟩ := z.overlay a
  let G (p) : CutData F.idx (A p) :=
    { cut := { toColoredOp := C p
               clear := b.pt p
               disjointWeights := h.disjointWeights (A p).disjointWeights }
      finiteFibers := h.finiteFibers z p
      old := h.old p
      outside := fun _ => h.exterior p
      inside := by
        intro j c
        change pullFrame _ ((C p).placements (.inr j)).f _ = _
        rw [h.slot]
        exact z.read j p c }
  refine ⟨⟨F.idx, G, b⟩, ?_⟩
  show ArcPlacements.mk F.idx (fun j p => (C p).placements (.inr j)) = F
  rw [show (fun j p => ((C p).placements (.inr j) : Manifold.Collars.OrientedEmbedding
          (F.chamber j).inside M.inside)) = F.site from
    funext fun j => funext fun p => h.slot p j]

/-- A marked seam. -/
def CutSeam (p : P) (k : SeamChart P M) := AdmissibleSeam (cut D) p k

lemma cutSeam_lock :
    CutSeam D p k ↔ (arcPlacements D).Matched (down A) p k :=
  ⟨(arcPlacements_overlay D).matched (arcPlacements_ready D) D.plot (D.plan p).finiteFibers,
      (arcPlacements_overlay D).admissibleSeam⟩

def marks (p : P) := anchors (cut D p)

lemma marks_finite (p : P) : (marks D p).Finite :=
  finite_anchors _

omit [Finite I] in
lemma marked {x} (h : x ∈ marks D p) :
    ∃ k, CutSeam D p k ∧ k.center p = x :=
  anchor_admissibleSeam D.plot h

lemma marks_iff {x} :
    x ∈ marks D p ↔ WeightedSupport (down A p) x ∧ x ∉ (arcPlacements D).region p :=
  (show x ∈ marks D p ↔ WeightedSupport (cut D p) x from
    ⟨fun h => ((anchor_iff D.plot).mp h).1, finiteFibers_weightedSupport D.plot (D.plan p).cut.disjointWeights (D.plan p).finiteFibers⟩).trans
      (arcPlacements_overlay D).weightedSupport

omit [Finite I] in
lemma marked_anchors : anchors (down A p) ⊆ marks D p :=
  (arcPlacements_overlay D).inherits

namespace CutSeam

variable {D}

omit [Finite I] in
lemma marks (h : CutSeam D p k) : k.center p ∈ ArcSubdivision.marks D p :=
  AdmissibleSeam.finiteFibers_anchor h (D.plan p).finiteFibers

lemma locked (h : CutSeam D p k) : (arcPlacements D).Matched (down A) p k :=
  (cutSeam_lock D).mp h

lemma admissibleSeam (h : CutSeam D p k) : AdmissibleSeam (down A) p k :=
  h.locked.admissibleSeam

omit [Finite I]

lemma near (h : CutSeam D p k) : ∀ᶠ q in 𝓝 p, CutSeam D q k :=
  AdmissibleSeam.near h D.plot

lemma congr (h : CutSeam D p k) (e : SameGerm p k g) : CutSeam D p g :=
  AdmissibleSeam.congr h e

lemma sameGerm (h : CutSeam D p k) (j : CutSeam D p g) (e : k.center p = g.center p) :
    SameGerm p k g :=
  AdmissibleSeam.finiteFibers_unique h j D.plot (D.plan p).finiteFibers e

lemma res (r : Q ⟶ P) {q} (h : CutSeam D (r q) k) : CutSeam (D.res r) q (k.res r) :=
  AdmissibleSeam.res r h

lemma source (r : Q ⟶ P) {q g} (h : CutSeam (D.res r) q g) :
    ∃ k, CutSeam D (r q) k ∧ SameGerm q (k.res r) g := by
  obtain ⟨_, j, e⟩ := marked D (p := r q) h.marks
  exact ⟨_, j, (j.res r).sameGerm h e⟩

end CutSeam

omit [Finite I] in
lemma cutSeam_anchor_near (h : CutSeam D p k) (w : k.center p ∈ anchors (down A p)) :
    ∀ᶠ q in 𝓝 p, k.center q ∈ anchors (down A q) := by
  obtain ⟨i, d, l⟩ := w
  have r := (D.plot.dom (.inl i)).portSection_runs (p := p) d
  have s := atInput_of_lands D.plot r (AdmissibleSeam.seam h) (by
    rw [tendsToPort, (arcPlacements_overlay D).old]
    exact l)
  filter_upwards [h.near, atInput_near D.plot r s] with q h s
  have m := lands_of_atInput (AdmissibleSeam.seam h) s
  rw [tendsToPort, (arcPlacements_overlay D).old] at m
  exact anchor_lands (i := i) (A := down A) r m

def seamSystem : SeamSystem (down A) where
  has p k := CutSeam D p k ∧ k.center p ∈ anchors (down A p)
  anchor h := h.2
  admissibleSeam h := h.1.admissibleSeam
  cover w := by
    obtain ⟨_, h, rfl⟩ := marked D (marked_anchors D w)
    exact ⟨_, ⟨h, w⟩, rfl⟩
  near h := h.1.near.and (cutSeam_anchor_near D h.1 h.2)
  congr h e := ⟨h.1.congr e, e.center ▸ h.2⟩
  sameGerm h j := h.1.sameGerm j.1

lemma seamSystem_res (r : Q ⟶ P) : seamSystem (D.res r) = (seamSystem D).res r := by
  symm
  apply SeamSystem.ext
  rintro _ _ ⟨_, ⟨h, w⟩, e⟩
  exact ⟨(h.res r).congr e, e.center ▸ w⟩

lemma seamSystem_eq {U : SeamSystem (down A)}
    (h : ∀ p k, U.has p k → CutSeam D p k) : seamSystem D = U :=
  (SeamSystem.ext fun p k w => (⟨h p k w, U.anchor w⟩ : (seamSystem D).has p k)).symm

lemma marks_termPath {R : P → M.inside.X → Prop}
    (h : ∀ x ∈ marks D p, ∃ k, CutSeam D p k ∧ k.center p = x ∧
      ∀ᶠ q in 𝓝 p, R q (k.center q)) :
    ∀ᶠ q in 𝓝 p, ∀ x ∈ marks D q, R q x :=
  termPath D.plot h

lemma cutSeam_termPath {R : P → SeamChart P M → Prop}
    (stable : ∀ q k g, R q k → SameGerm q k g → R q g)
    (h : ∀ k, CutSeam D p k → ∀ᶠ q in 𝓝 p, R q k) :
    ∀ᶠ q in 𝓝 p, ∀ k, CutSeam D q k → R q k := by
  suffices u : ∀ᶠ q in 𝓝 p, ∀ x ∈ marks D q, ∀ k, CutSeam D q k → k.center q = x → R q k from
    u.mono fun _ i _ j => i _ j.marks _ j rfl
  apply marks_termPath
  intro x w
  obtain ⟨k, j, e⟩ := marked D w
  refine ⟨k, j, e, ?_⟩

  filter_upwards [h k j, j.near] with q h j g y t
  exact stable q k g h (j.sameGerm y t.symm)

end ArcSubdivision

end

end OAI.Geometry.Skein.WeightedTangle
