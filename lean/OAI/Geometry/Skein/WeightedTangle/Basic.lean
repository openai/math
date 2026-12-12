import OAI.Geometry.Skein.PhasedTangle.Plots

/-!
A real weight indexes the components of a tangle and its boundary frames. Ports are framed collar
charts for the marked boundary points. The compatibility conditions on families are expressed using
plots and germs.
-/

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily

open TangleCategory (Frame support pullFrame)

abbrev Plane := Skein.Euclidean 2

abbrev Boundary (M : Manifold.Collars.CollaredPiece 2) := Background .bare M

abbrev FrameField (M : Manifold.Collars.CollaredPiece 2) := Frame (Inner M)

abbrev Profile (M : Manifold.Collars.CollaredPiece 2) := ℝ → FrameField M

set_option genInjectivity false

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism}

abbrev BoundaryFrame (u : WeightedTangle.Boundary M) := u.boundary.points.w

abbrev frame {u : WeightedTangle.Boundary M} (x : DecoratedTangle u) := x.tangle.w

section
variable {X : Type} {V : Type} [AddCommMonoid V]

/-- Disjoint, pointwise in X. -/
def DisjointWeights (w : ℝ → X → V) :=
  ∀ c d x, w c x ≠ 0 → w d x ≠ 0 → c = d

def FiniteWeights (w : ℝ → X → V) := ((Function.support w).Finite)

def WeightZero (w : ℝ → X → V) := ∀ c : ℝ, c ≠ 0 → w c = 0

/-- More convenient criterion than sums. -/
structure MergesWeights (w : ℝ → X → V) (v : X → V) : Prop where
  disjointWeights : DisjointWeights w
  any (x : X) (c) : w c x ≠ 0 → v x = w c x
  none (x : X) : (∀ c, w c x = 0) → v x = 0

end

/-- Transverse port chart germ. The longitudinal coordinate is depth, up to sign only. -/
structure Port (M : Manifold.Collars.CollaredPiece 2) where
  weight : ℝ
  ne : weight ≠ 0
  chart : Plane → M.bd.X
  out : Bool
  pos : Manifold.Orientation.PreservesOrientationAt (Manifold.Collars.euclidean 2).orientation (if out then M.orientedBoundary.orientation else M.orientedBoundary.orientation.neg) chart 0

abbrev Port.center (c : Port M) := c.chart 0

structure Site (M : Manifold.Collars.CollaredPiece 2) where
  boundary : WeightedTangle.Boundary M
  fiber : ℝ → WeightedTangle.Boundary M
  mergesWeights : MergesWeights (fun c => BoundaryFrame (fiber c)) (BoundaryFrame boundary)
  count : ℕ
  port : Fin count → Port M
  injective_center : Injective (Port.center ∘ port)
  marked (i) :
    pullFrame (Manifold.Collars.euclidean 2).toOpenManifold (port i).chart (BoundaryFrame (fiber (port i).weight)) 0 = .id ℝ Plane
  covers (c : ℝ) : c ≠ 0 → ∀ x, BoundaryFrame (fiber c) x ≠ 0 →
    ∃ i, (port i).weight = c ∧ (port i).center = x
  realizable : ∃ a : ∀ c, DecoratedTangle (fiber c), DisjointWeights (fun c => frame (a c)) ∧ FiniteWeights (fun c => frame (a c))

abbrev Site.ports (s : WeightedTangle.Site M) := Fin s.count

variable {s : WeightedTangle.Site M}

structure ColoredTangle (s : WeightedTangle.Site M) where
  fiber (c) : DecoratedTangle (s.fiber c)
  finiteWeights : FiniteWeights (fun c => frame (fiber c))

abbrev ColoredTangle.profile (x : ColoredTangle s) : Profile M := fun c => frame (x.fiber c)

structure RegularTangle (s : WeightedTangle.Site M) extends ColoredTangle s where
  disjointWeights : DisjointWeights toColoredTangle.profile

structure ResolvedTangle (s : WeightedTangle.Site M) where
  colored : RegularTangle s
  underlying : DecoratedTangle s.boundary
  mergesWeights : MergesWeights colored.profile (frame underlying)

def PlotAt {m n : ℕ} (A : OpenManifold m) (B : OpenManifold n)
    (f : P → A.X → B.X) (p : P) (x : A.X) : Prop :=
  ∀ᶠ s in Topology.AffinePlot.cover P.s, p.val ∈ s.v →
    ∃ g : P.E × A.X → B.X, SmoothAt ((vec P.E).prod A) B g (p.val, x) ∧
      ∀ᶠ y in 𝓝 (p, x), y.1.val ∈ s.v → g (y.1.val, y.2) = f y.1 y.2

def UniformlyFiniteWeights {Y : Type} (w : Y → Profile M) : Prop := FiniteWeights (fun c y => w y c)

def ColoredTanglePlot {s : P → WeightedTangle.Site M} (x : ∀ p, ColoredTangle (s p)) : Prop :=
  (∀ c, DecoratedTanglePlot (fun p => (x p).fiber c)) ∧ UniformlyFiniteWeights
    (fun p => (x p).profile)

abbrev RegularTanglePlot {s : P → WeightedTangle.Site M} (x : ∀ p, RegularTangle (s p)) :=
  ColoredTanglePlot (fun p => (x p).toColoredTangle)

def ConstantIndex {s : P → WeightedTangle.Site M} (i : ∀ p, (s p).ports) : Prop :=
  ∀ p q, (i p).val = (i q).val

def PortPlot (c : P → Port M) : Prop :=
  (∀ p q, (c p).weight = (c q).weight ∧ (c p).out = (c q).out) ∧
  ∀ p, PlotAt (Manifold.Collars.euclidean 2).toOpenManifold M.bd (fun q => (c q).chart) p 0

structure SitePlot (s : P → WeightedTangle.Site M) : Prop where
  sig : BackgroundPlot (fun p => (s p).boundary)
  realizable : ∃ x : ∀ p, RegularTangle (s p), RegularTanglePlot x
  count (p q) : (s p).count = (s q).count
  port (i : ∀ p, (s p).ports) : ConstantIndex i →
    PortPlot (fun p => (s p).port (i p))

lemma SitePlot.fiber {s : P → WeightedTangle.Site M} (hs : SitePlot s) (c) :
    BackgroundPlot (fun p => (s p).fiber c) := hs.realizable.choose_spec.1 c |>.background

variable {I : Type} {L : I → Manifold.Collars.CollaredPiece 2} {t : ∀ i, WeightedTangle.Site (L i)}

abbrev Slots (L : I → Manifold.Collars.CollaredPiece 2) (M : Manifold.Collars.CollaredPiece 2) :=
  ∀ i, Manifold.Collars.OrientedEmbedding (L i).inside M.inside

def Exterior (e : Slots L M) : Set M.inside.X :=
  (⋃ i, range (e i).f)ᶜ

/-- Exterior singular arrow. We restrict to no slots with empty interior, except *unary-or-less*
slot placements on empty-interior targets. This keeps all operations free of symmetries. -/
structure ColoredOp (t : ∀ i, WeightedTangle.Site (L i)) (s : WeightedTangle.Site M) where
  placements : Slots L M
  fiber (c : ℝ) : Insertion (fun i => (t i).fiber c) (s.fiber c)
  placements_eq c : (fiber c).placements = placements
  profile : Profile M
  out (c : ℝ) (x : ∀ i, DecoratedTangle ((t i).fiber c)) :
    (Exterior placements).indicator (frame ((fiber c).insert x)) = profile c
  finiteWeights : FiniteWeights profile
  nondegenerateInputs (i) : Nonempty (L i).inside.X ∨ (IsEmpty M.inside.X ∧ Subsingleton I)

abbrev PortCoordinates := Plane × ℝ

abbrev LineM : OpenManifold 1 := ⟨ℝ, SmoothStructure.self ℝ (by simp)⟩

abbrev PortSpace := (Manifold.Collars.euclidean 2).toOpenManifold.prod LineM

def axis : Frame PortSpace :=
  ({x : PortCoordinates | x.1 = 0} : Set PortCoordinates).indicator (fun _ =>
    ContinuousLinearMap.fst ℝ Plane ℝ)

def weightedAxis (wt c : ℝ) : Frame PortSpace :=
  if wt = c then axis else 0

/-- Port half chart on the interior. -/
def Port.half (x : Port M) (z : Plane × OpenUnit) : M.inside.X :=
  M.body.innerCollar (x.chart z.1, z.2)

def inc (b : Bool) (z : Plane × OpenUnit) : PortCoordinates :=
  (z.1, if b then -z.2.val else z.2.val)

/-- Points just inside the collar, jointly in parameter. -/
def halfGerm (p : P) : Filter (P × (Plane × OpenUnit)) :=
  (𝓝 p) ×ˢ ((𝓝 0) ×ˢ comap Subtype.val (𝓝 (0 : ℝ)))

section clearing
variable {s : P → WeightedTangle.Site M} {t : P → ∀ i, WeightedTangle.Site (L i)}
variable (A : ∀ q, ColoredOp (t q) (s q)) (p : P)

abbrev PortSection {s : P → WeightedTangle.Site M} (c : P → Port M) :=
  ∃ j : ∀ q, (s q).ports, ConstantIndex j ∧ ∀ q, c q = (s q).port (j q)

def IsPortSection (s : P → WeightedTangle.Site M) (c : P → Port M) := PortSection (s := s) c

def carries (i) (u : P → Port (L i)) (v : P → Port M) :=
  (u p).weight = (v p).weight ∧ (u p).out = (v p).out ∧
  ∀ᶠ y in halfGerm p, ((A y.1).placements i).f ((u y.1).half y.2) = (v y.1).half y.2

def free (x : M.inside.X) :=
  ∀ᶠ y in 𝓝 (p, x), y.2 ∈ Exterior (A y.1).placements

def AtInput (f : P → PortCoordinates → M.inside.X) (c : ℝ) (b : Bool) (i) (u : P → Port (L i)) :=
  (u p).weight = c ∧ (u p).out = b ∧
  ∀ᶠ y in halfGerm p, ((A y.1).placements i).f ((u y.1).half y.2) = f y.1 (inc b y.2)

def InExterior (f : P → PortCoordinates → M.inside.X) (b : Bool) :=
  ∀ᶠ y in halfGerm p, f y.1 (inc b y.2) ∈ Exterior (A y.1).placements

structure Seam (f : P → PortCoordinates → M.inside.X) (c : ℝ) : Prop where
  plot : PlotAt PortSpace (Inner M) f p (0 : PortCoordinates)
  localDiffeoAt : LocalDiffeoAt PortSpace (Inner M) (f p) (0 : PortCoordinates)
  cut : ∀ᶠ y in 𝓝 (p, (0 : Plane)), f y.1 (y.2, 0) ∈ Exterior (A y.1).placements
  through : ∀ᶠ y in 𝓝 (p, (0 : PortCoordinates)), f y.1 y.2 ∈ Exterior (A y.1).placements →
    ∀ d, pullFrame PortSpace (f y.1) ((A y.1).profile d) y.2 = weightedAxis c d y.2
  sides b : InExterior A p f b ∨
    ∃ i u, IsPortSection (fun q => t q i) u ∧ AtInput A p f c b i u

structure MatchedPorts : Prop where
  input (i u) : IsPortSection (fun q => t q i) u →
    (∃ v, IsPortSection s v ∧ carries A p i u v) ∨
    (∃ f, Seam A p f (u p).weight ∧ AtInput A p f (u p).weight (u p).out i u)
  output (v) : IsPortSection s v →
    (∀ᶠ y in halfGerm p, (v y.1).half y.2 ∈ Exterior (A y.1).placements) ∨
    (∃ i u, IsPortSection (fun q => t q i) u ∧ carries A p i u v)
  free_or_seam (c x) : c ≠ 0 → (A p).profile c x ≠ 0 →
    free A p x ∨ ∃ f, Seam A p f c ∧ f p 0 = x

end clearing

/-- Exterior operation. -/
structure AdmissibleOp (t : ∀ i, WeightedTangle.Site (L i))
    (s : WeightedTangle.Site M) extends ColoredOp t s where
  clear : MatchedPorts (fun _ : Topology.Prism.unit => toColoredOp) Topology.Prism.unit.point

structure RegularOp (t : ∀ i, WeightedTangle.Site (L i))
    (s : WeightedTangle.Site M) extends AdmissibleOp t s where
  disjointWeights : DisjointWeights profile

structure ColoredOpPlot {s : P → WeightedTangle.Site M} {t : P → ∀ i, WeightedTangle.Site (L i)}
    (A : ∀ p, ColoredOp (t p) (s p)) : Prop where
  dom i : SitePlot (fun p => t p i)
  cod : SitePlot s
  fiber c : InsertionPlot (fun p => (A p).fiber c)
  uniformlyFiniteWeights : UniformlyFiniteWeights (fun p => (A p).profile)
  clear p : MatchedPorts A p

abbrev AdmissibleOpPlot {s : P → WeightedTangle.Site M} {t : P → ∀ i, WeightedTangle.Site (L i)}
    (A : ∀ p, AdmissibleOp (t p) (s p)) :=
  ColoredOpPlot (fun p => (A p).toColoredOp)

abbrev RegularOpPlot {s : P → WeightedTangle.Site M} {t : P → ∀ i, WeightedTangle.Site (L i)}
    (A : ∀ p, RegularOp (t p) (s p)) :=
  AdmissibleOpPlot (fun p => (A p).toAdmissibleOp)

lemma eventually_of_pieces {p : P} {Y : Type*} {l : Filter Y} {u : Y → P} (m : Tendsto u l (𝓝 p))
    {v : Y → Prop} (h : ∀ᶠ s in Topology.AffinePlot.cover P.s, p.val ∈ s.v →
      ∀ᶠ y in l, (u y).val ∈ s.v → v y) : ∀ᶠ y in l, v y := by
  obtain ⟨a, ka, ha, ca⟩ := Topology.AffinePlot.cover_finite P.cell h
  have : ∀ᶠ y in l, ∀ s ∈ a, (u y).val ∈ s.v → v y := by
    refine (eventually_all_finite ka).mpr ?_
    intro s hs
    by_cases j : p.val ∈ s.v
    · exact ha s hs j
    have t := continuous_subtype_val.continuousAt.tendsto.comp m
    filter_upwards [t.eventually <| s.cell.compact.isClosed.isOpen_compl.eventually_mem j]
      with y hy
    exact fun e => (hy e).elim
  filter_upwards [this] with y hy
  obtain ⟨s, hs, k⟩ := mem_iUnion₂.mp (Set.ext_iff.mp ca _ |>.mpr (u y).prop)
  exact hy s hs k

lemma eventually_prod_of_pieces {p : P} {X : Type*} [TopologicalSpace X] {x : X} {v : P × X → Prop}
    (h : ∀ᶠ s in Topology.AffinePlot.cover P.s, p.val ∈ s.v →
      ∀ᶠ y in 𝓝 (p, x), y.1.val ∈ s.v → v y) : ∀ᶠ y in 𝓝 (p, x), v y :=
  eventually_of_pieces continuous_fst.continuousAt h

open _root_.CategoryTheory

lemma tendsto_prismMap (f : P ⟶ Q) (p : P) : Tendsto f (𝓝 p) (𝓝 (f p)) := by
  apply IsInducing.subtypeVal.tendsto_nhds_iff.mpr
  intro v hv
  apply eventually_of_pieces (u := id) tendsto_id
  filter_upwards [(Topology.Prism.piecewiseLinear f).cover] with s hs
  obtain ⟨_, ⟨a, e⟩, w⟩ := hs
  intro hp
  have g (q : P) (hq : q.val ∈ s.v) : a q = (f q).val :=
    (e hq).symm.trans (w ⟨_, hq⟩)
  rw [← g p hp] at hv
  filter_upwards [(a.continuous_of_finiteDimensional.comp
        continuous_subtype_val).continuousAt.tendsto hv]
    with y hy
  exact fun i => show (f y).val ∈ v from g y i ▸ hy

namespace PlotAt

variable {m n l : ℕ} {A : OpenManifold m} {B : OpenManifold n} {C : OpenManifold l}
  {f f' : P → A.X → B.X} {p : P} {x : A.X}

lemma pv : Tendsto (fun y : P × A.X => (y.1.val, y.2)) (𝓝 (p, x)) (𝓝 (p.val, x)) :=
  ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).continuousAt

lemma tendsto (h : PlotAt A B f p x) :
    Tendsto (uncurry f) (𝓝 (p, x)) (𝓝 (f p x)) := by
  intro v hv
  apply eventually_prod_of_pieces
  filter_upwards [h] with s hs
  intro hp
  obtain ⟨g, sg, e⟩ := hs hp
  rw [← e.self_of_nhds hp] at hv
  filter_upwards [e, (sg.continuous.tendsto.comp
    (pv (p := p) (x := x))) hv]
    with y ey hy
  intro j
  change f _ _ ∈ v
  rw [← ey j]
  exact hy

abbrev total (f : P → A.X → B.X) (z : P × A.X) : P × B.X := (z.1, f z.1 z.2)

lemma tendsto_graph (h : PlotAt A B f p x) :
    Tendsto (fun z => (z.1, f z.1 z.2)) (𝓝 (p, x)) (𝓝 (p, f p x)) :=
  continuous_fst.continuousAt.tendsto.prodMk_nhds h.tendsto

lemma const {g : A.X → B.X} (h : SmoothAt A B g x) :
    PlotAt A B (fun _ => g) p x :=
  .of_forall fun _ _ => ⟨_, h.comp smoothAt_snd, .of_forall fun _ _ => rfl⟩

lemma congr (h : PlotAt A B f p x) (e : uncurry f =ᶠ[𝓝 (p, x)] uncurry f') :
    PlotAt A B f' p x := by
  filter_upwards [h] with s hs
  intro hp
  obtain ⟨g, sg, hg⟩ := hs hp
  exact ⟨g, sg, (hg.and e).mono fun _ ⟨a, b⟩ hs => (a hs).trans b⟩

lemma post {f : A.X → B.X} {g : B.X → C.X} (u : SmoothAt A B f x) (v : SmoothAt B C g (f x)) :
    SmoothAt A C (g ∘ f) x := v.comp u

lemma comp {g : P → B.X → C.X} (k : PlotAt B C g p (f p x)) (h : PlotAt A B f p x) :
    PlotAt A C (fun p y => g p (f p y)) p x := by
  filter_upwards [h, k] with s hs ks
  intro hp
  obtain ⟨u, su, eu⟩ := hs hp
  obtain ⟨v, sv, ev⟩ := ks hp
  rw [← eu.self_of_nhds hp] at sv
  refine ⟨_, post (smoothAt_fst.pair su) sv, ?_⟩
  filter_upwards [eu, h.tendsto_graph.eventually ev] with y ey dy
  intro j; simp only [comp_apply, ey j]; exact dy j

lemma reindex (j : Q ⟶ P) {q : Q} (h : PlotAt A B f (j q) x) :
    PlotAt A B (fun z => f (j z)) q x := by
  filter_upwards [(Topology.Prism.piecewiseLinear j).base_change h] with s hs
  intro hp
  obtain ⟨t, a, ht, m, e⟩ := hs
  obtain ⟨g, sg, hg⟩ := ht (m ⟨_, hp⟩)
  have eq : (j q).val = a q := e ⟨_, hp⟩
  rw [eq] at sg
  refine ⟨_, post ((post smoothAt_fst (smoothAt_affine a q)).pair smoothAt_snd) sg, ?_⟩
  have b : Tendsto (fun y => (j y.1, y.2)) (𝓝 (q, x)) (𝓝 (j q, x)) :=
    ((tendsto_prismMap j q).comp (continuous_fst.continuousAt (x := (q, x)))).prodMk_nhds continuous_snd.continuousAt
  filter_upwards [b.eventually hg] with y hy
  intro ym
  have ey : (j y.1).val = a y.1 := e ⟨_, ym⟩
  change g (a _, _) = _
  rw [← ey]
  exact hy (m ⟨_, ym⟩)

lemma lift (h : PlotAt A B f p x) (k : LocalDiffeoAt A B (f p) x)
    {r : P × B.X → Prop} (hr : ∀ᶠ y in 𝓝 (p, x), r (y.1, f y.1 y.2)) :
    ∀ᶠ y in 𝓝 (p, f p x), r y := by
  apply eventually_prod_of_pieces
  filter_upwards [h] with s hs
  intro hp
  obtain ⟨g, sg, e⟩ := hs hp
  have e' : (fun z => g (p.val, z)) =ᶠ[𝓝 x] f p := by
    have t : Tendsto (Prod.mk p) (𝓝 x) (𝓝 (p, x)) :=
      (continuous_const.prodMk continuous_id).continuousAt
    exact (t.eventually e).mono fun _ k => k hp
  have H := sg.localDiffeoAt_over (k.congr e'.symm)
  rw [← e'.eq_of_nhds]
  have v := pv (p := p) (x := g (p.val, x)) (A := B)
  have V := H.tendsto_inv.comp v
  have t : Tendsto (fun y => (y.1, (H.inv (y.1.val, y.2)).2))
      (𝓝 (p, g (p.val, x))) (𝓝 (p, x)) :=
    continuous_fst.continuousAt.tendsto.prodMk_nhds
      ((continuous_snd.continuousAt (x := (p.val, x))).tendsto.comp V)
  filter_upwards [t.eventually (hr.and e), v.eventually H.right] with y ⟨ry, ey⟩ hy
  intro i
  have a : (H.inv (y.1.val, y.2)).1 = y.1.val := congrArg Prod.fst hy
  rw [← ey i, ← show H.inv (y.1.val, y.2) = (y.1.val, (H.inv (y.1.val, y.2)).2) from Prod.ext a
      rfl] at ry
  rwa [show g (H.inv (y.1.val, y.2)) = y.2 from congrArg Prod.snd hy] at ry

lemma smoothGerm (h : PlotAt A B f p x) :
    ∀ᶠ y in 𝓝 (p, x), SmoothAt A B (f y.1) y.2 := by
  apply eventually_prod_of_pieces
  filter_upwards [h] with s hs
  intro hp
  obtain ⟨g, sg, e⟩ := hs hp
  filter_upwards [(pv (A := A)).eventually sg.near, eventually_eventually_nhds.mpr e] with y g' e'
  intro i
  have t : Tendsto (Prod.mk y.1) (𝓝 y.2) (𝓝 y) :=
    (continuous_const.prodMk continuous_id).continuousAt
  exact g'.slice.congr ((t.eventually e').mono fun _ k => k i)

lemma eventually_inj (h : PlotAt A B f p x) (k : LocalDiffeoAt A B (f p) x)
    {Y : Type*} {l : Filter Y} {u : Y → P} {a b : Y → A.X}
    (hu : Tendsto u l (𝓝 p)) (ha : Tendsto a l (𝓝 x)) (hb : Tendsto b l (𝓝 x)) :
    ∀ᶠ y in l, f (u y) (a y) = f (u y) (b y) → a y = b y := by
  apply eventually_of_pieces hu
  filter_upwards [h] with s hs
  intro hp
  obtain ⟨g, sg, e⟩ := hs hp
  have t : Tendsto (Prod.mk p) (𝓝 x) (𝓝 (p, x)) :=
    (continuous_const.prodMk continuous_id).continuousAt
  have H := sg.localDiffeoAt_over (k.congr ((t.eventually e).mono fun _ j => (j hp).symm))
  have j : ∀ᶠ y in 𝓝 (p, x), (y.1.val ∈ s.v →
      H.inv (y.1.val,f y.1 y.2) = (y.1.val,y.2)) := by
    filter_upwards [e, (pv (A := A)).eventually H.left] with y ey hy
    intro i
    rw [← ey i]
    exact hy
  filter_upwards [(hu.prodMk_nhds ha).eventually j, (hu.prodMk_nhds hb).eventually j] with y e₁ e₂
  intro i he
  exact congrArg Prod.snd <| (e₁ i).symm.trans
    ((congrArg (fun z => H.inv ((u y).val, z)) he).trans (e₂ i))

end PlotAt

section plots

variable {s : P → WeightedTangle.Site M} {x : ∀ p, ColoredTangle (s p)}

lemma UniformlyFiniteWeights.reindex {Y : Type} {w : Y → Profile M} (h : UniformlyFiniteWeights w)
    {X : Type} (j : X → Y) :
    UniformlyFiniteWeights (w ∘ j) :=
  Set.Finite.subset h fun _ k e => k (funext fun _ => congrFun e _)

lemma FiniteWeights.const {w : Profile M} (h : FiniteWeights w) (X : Type) :
    UniformlyFiniteWeights (fun _ : X => w) :=
  Set.Finite.subset h fun _ k e => k (funext fun _ => e)

lemma ColoredTanglePlot.reindex (h : ColoredTanglePlot x) (j : Q ⟶ P) :
    ColoredTanglePlot (fun p => x (j p)) :=
  ⟨fun _ => (h.1 _).reindex (Topology.Prism.piecewiseLinear j), h.2.reindex j⟩

lemma RegularTanglePlot.reindex {x : ∀ p, RegularTangle (s p)} (h : RegularTanglePlot x)
    (j : Q ⟶ P) :
    RegularTanglePlot (fun p => x (j p)) := ColoredTanglePlot.reindex h j

lemma ColoredTanglePlot.const {s : WeightedTangle.Site M} (x : ColoredTangle s) :
    ColoredTanglePlot (fun _ : P => x) :=
  ⟨fun _ => DecoratedTanglePlot.const _, x.finiteWeights.const _⟩

lemma RegularTanglePlot.const {s : WeightedTangle.Site M} (x : RegularTangle s) :
    RegularTanglePlot (fun _ : P => x) :=
  ColoredTanglePlot.const x.toColoredTangle

lemma PortPlot.reindex {u : P → Port M} (h : PortPlot u) (j : Q ⟶ P) :
    PortPlot (fun p => u (j p)) :=
  ⟨fun _ _ => h.1 _ _, fun _ => (h.2 _).reindex j⟩

lemma PortPlot.const (x : Port M) : PortPlot (fun _ : P => x) :=
  ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ => PlotAt.const (LocalDiffeoAt.smoothAt x.pos.regular)⟩

lemma Site.exists_regularTangle (s : WeightedTangle.Site M) : Nonempty (RegularTangle s) := by
  obtain ⟨x, m, t⟩ := s.realizable
  exact ⟨⟨⟨x, t⟩, m⟩⟩

lemma SitePlot.const (s : WeightedTangle.Site M) : SitePlot (fun _ : P => s) where
  sig := .const _
  realizable := ⟨_, RegularTanglePlot.const s.exists_regularTangle.some⟩
  count _ _ := rfl
  port i fi := by
    have : i = fun _ => i P.point := funext fun _ => Fin.ext (fi ..)
    rw [this]
    exact .const _

lemma ConstantIndex.source (a : SitePlot s) (j : Q → P) {r : ∀ q, (s (j q)).ports}
    (h : ConstantIndex r) :
    ∃ i : ∀ p, (s p).ports, ConstantIndex i ∧ r = fun q => i (j q) :=
  ⟨fun p => (r Q.point).cast (a.count _ p), fun _ _ => rfl,
    funext fun q => Fin.ext (h q Q.point)⟩

lemma SitePlot.reindex (a : SitePlot s) (j : Q ⟶ P) :
    SitePlot (fun q => s (j q)) where
  sig := a.sig.reindex (Topology.Prism.piecewiseLinear j)
  realizable := by
    obtain ⟨_, h⟩ := a.realizable
    exact ⟨_, h.reindex j⟩
  count _ _ := a.count ..
  port _ fi := by
    obtain ⟨k, h, rfl⟩ := fi.source a j
    exact (a.port k h).reindex j

lemma IsPortSection.source (a : SitePlot s) (j : Q → P) {r}
    (h : IsPortSection (fun q => s (j q)) r) :
    ∃ u, IsPortSection s u ∧ r = fun q => u (j q) := by
  obtain ⟨_, fi, e⟩ := h
  obtain ⟨k, h, rfl⟩ := fi.source a j
  exact ⟨_, ⟨k, h, fun _ => rfl⟩, funext e⟩

lemma IsPortSection.plot {u} (h : IsPortSection s u) (a : SitePlot s) : PortPlot u := by
  obtain ⟨k, f, e⟩ := h
  rw [funext e]
  exact a.port k f

lemma IsPortSection.reindex {u} (h : IsPortSection s u) (j : Q → P) :
    IsPortSection (fun q => s (j q)) (fun q => u (j q)) := by
  obtain ⟨k, f, e⟩ := h
  exact ⟨fun q => k (j q), fun _ _ => f .., fun _ => e _⟩

variable {t : P → ∀ i, WeightedTangle.Site (L i)} {A : ∀ p, ColoredOp (t p) (s p)}
variable (j : Q ⟶ P) {q : Q}

lemma prism_left {X : Type} [TopologicalSpace X] (x : X) :
    Tendsto (fun y => (j y.1, y.2)) (𝓝 (q, x)) (𝓝 (j q, x)) :=
  ((tendsto_prismMap j q).comp (continuous_fst.continuousAt (x := (q, x)))).prodMk_nhds
    continuous_snd.continuousAt

lemma halfGerm_reindex : Tendsto (fun y => (j y.1, y.2)) (halfGerm q) (halfGerm (j q)) :=
  ((tendsto_prismMap j q).comp tendsto_fst).prodMk tendsto_snd

lemma carries.reindex {i u v} (h : carries A (j q) i u v) :
    carries (fun q => A (j q)) q i (fun q => u (j q)) (fun q => v (j q)) :=
  ⟨h.1, h.2.1, (halfGerm_reindex j).eventually h.2.2⟩

lemma AtInput.reindex {f c b i u} (h : AtInput A (j q) f c b i u) :
    AtInput (fun q => A (j q)) q (fun q => f (j q)) c b i (fun q => u (j q)) :=
  ⟨h.1, h.2.1, (halfGerm_reindex j).eventually h.2.2⟩

lemma Seam.reindex {f c} (h : Seam A (j q) f c) :
    Seam (fun q => A (j q)) q (fun q => f (j q)) c where
  plot := h.plot.reindex j
  localDiffeoAt := h.localDiffeoAt
  cut := (prism_left j _).eventually h.cut
  through := (prism_left j _).eventually h.through
  sides b := by
    rcases h.sides b with u|⟨i,v,r,d⟩
    · exact .inl ((halfGerm_reindex j).eventually u)
    · exact .inr ⟨_, _, r.reindex j, d.reindex j⟩

lemma MatchedPorts.reindex (mem : SitePlot s) (dom : ∀ i, SitePlot (fun p => t p i))
    (h : MatchedPorts A (j q)) :
    MatchedPorts (fun q => A (j q)) q where
  input i _ r := by
    obtain ⟨u, ru, rfl⟩ := r.source (dom i) j
    rcases h.input i u ru with ⟨v,d,k⟩ | ⟨_,d,k⟩
    · exact .inl ⟨_, d.reindex j, k.reindex j⟩
    · exact .inr ⟨_, d.reindex j, k.reindex j⟩
  output _ r := by
    obtain ⟨u, ru, rfl⟩ := r.source mem j
    rcases h.output u ru with k | ⟨_,_,d,k⟩
    · exact .inl ((halfGerm_reindex j).eventually k)
    · exact .inr ⟨_, _, d.reindex j, k.reindex j⟩
  free_or_seam c x e w := by
    rcases h.free_or_seam c x e w with k | ⟨_,d,k⟩
    · exact .inl ((prism_left j _).eventually k)
    · exact .inr ⟨_, d.reindex j, k⟩

lemma ColoredOpPlot.reindex (h : ColoredOpPlot A) : ColoredOpPlot (fun q => A (j q)) where
  dom i := (h.dom i).reindex j
  cod := h.cod.reindex j
  fiber c := (h.fiber c).reindex (Topology.Prism.piecewiseLinear j)
  uniformlyFiniteWeights := h.uniformlyFiniteWeights.reindex j
  clear q := (h.clear (j q)).reindex j h.cod h.dom

lemma ColoredOpPlot.pt (h : ColoredOpPlot A) (q : P) :
    MatchedPorts (fun _ => A q) Topology.Prism.unit.point :=
  (h.reindex (Topology.Prism.const _ q)).clear _

lemma AdmissibleOpPlot.reindex {f : ∀ p, AdmissibleOp (t p) (s p)} (h : AdmissibleOpPlot f) :
    AdmissibleOpPlot (fun q => f (j q)) :=
  ColoredOpPlot.reindex j h

lemma RegularOpPlot.reindex {f : ∀ p, RegularOp (t p) (s p)} (h : RegularOpPlot f) :
    RegularOpPlot (fun q => f (j q)) :=
  AdmissibleOpPlot.reindex j h

end plots

lemma AdmissibleOpPlot.const [Finite I] (f : AdmissibleOp t s) :
    AdmissibleOpPlot (fun _ : P => f) where
  dom _ := .const _
  cod := .const _
  fiber _ := InsertionFamily.plot (.const _)
  uniformlyFiniteWeights := f.finiteWeights.const _
  clear q :=
    f.clear.reindex (q := q) (A := fun _ => f.toColoredOp) (Topology.Prism.const P Topology.Prism.unit.point) (.const _) (fun _ => .const _)

lemma RegularOpPlot.const [Finite I] (f : RegularOp t s) : RegularOpPlot (fun _ : P => f) :=
  AdmissibleOpPlot.const _

end

end OAI.Geometry.Skein.WeightedTangle

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)
open _root_.CategoryTheory
variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

/-- A map fixed near p. -/
structure LocalReparam (p : P) where
  map : P ⟶ P
  fix : ∀ᶠ x in 𝓝 p, map x = x

namespace LocalReparam
open OAI.Topology.Prism OAI.Topology.Prism.WeightInterpolation

lemma weight_near {L : ℝ} (x : ℝ) (l : 0 < L) {t : Topology.Prism.interval} (h : 0 < t.val) :
    ∀ᶠ y in 𝓝 x, weight L x y t = y := by
  have ht := mul_pos h l
  filter_upwards [Ioo_mem_nhds (sub_lt_self x ht) (lt_add_of_pos_right x ht)]
    with y hy
  rw [weight, min_eq_left hy.2.le, max_eq_right hy.1.le]

lemma blend_near (p : P) {t : Topology.Prism.interval} (h : 0 < t.val) :
    ∀ᶠ q in 𝓝 p, interpolation p q t = q := by
  induction P with
  | seg a b hab =>
    rcases lt_or_eq_of_le hab with l|e
    · filter_upwards [(continuous_subtype_val.continuousAt (x := p)).eventually
        (weight_near _ (sub_pos.mpr l) h)] with q hq
      exact Subtype.ext hq
    · subst b
      exact Eventually.of_forall fun q => Subtype.ext
        ((le_antisymm (interpolation p q t).2.2 (interpolation p q t).2.1).trans
          (le_antisymm q.2.1 q.2.2))
  | prod P Q a b =>
    filter_upwards [(tendsto_prismMap (fst ..) p).eventually (a _),
      (tendsto_prismMap (snd ..) p).eventually (b _)] with q ha hb
    exact congrArg₂ pair ha hb
  | simplex n =>
    have e (i : ℕ) : ∀ᶠ q in 𝓝 p, cumulative p q t i = sum q i := by
      have : Continuous (fun q : simplex n => sum q i) := by
        unfold sum
        apply continuous_finsetSum
        exact fun j _ => (continuous_apply j).comp continuous_subtype_val
      exact this.continuousAt.eventually (weight_near _ (by norm_num : (0 : ℝ) < 1-0) h)
    suffices ∀ᶠ q in 𝓝 p, ∀ i, (interpolation p q t).val i = q.val i by
      filter_upwards [this] with q hq
      exact Subtype.ext (funext hq)
    exact eventually_all.mpr fun i => ((e (i.val+1)).and (e i.val)).mono fun q hq =>
      (congrArg₂ (· - ·) hq.1 hq.2).trans (sum_diff q i)

lemma tighten {p : P} (F : P → Prop) (h : ∀ᶠ x in 𝓝 p, F x) :
    ∃ l : LocalReparam p, ∀ x, F (l.map x) := by
  have : CompactSpace P := isCompact_iff_compactSpace.mp P.cell.compact
  have g :
      ∀ᶠ t in 𝓝 (0 : Topology.Prism.interval), ∀ y ∈ (univ : Set P), F (interpolation p y t) := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro y _
    have ct : Continuous (fun z : Topology.Prism.interval × P => triple p z.2 z.1) :=
      ((continuous_const.prodMk (continuous_subtype_val.comp continuous_snd)).prodMk
        (continuous_subtype_val.comp continuous_fst)).subtype_mk _
    have b := (tendsto_prismMap (interpolator P).map (triple p y 0)).comp
      (ct.continuousAt (x := ((0 : Topology.Prism.interval), y)))
    apply b.eventually
    change ∀ᶠ x in 𝓝 (interpolation p y 0), F x
    rwa [interpolation_zero]
  rw [nhds_subtype_eq_comap] at g
  obtain ⟨s, a, b⟩ := g
  obtain ⟨t, ht, hts⟩ :=
    Filter.nonempty_of_mem (inter_mem (Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1))
    (mem_nhdsWithin_of_mem_nhds a))
  let r : interval := ⟨t, ht.1.le, ht.2⟩
  exact ⟨⟨interpolationMap (const P p) (𝟙 _) (const P r), blend_near p ht.1⟩,
    fun x => (b (a := r) hts) x trivial⟩

def net (p : P) : Filter (LocalReparam p) :=
  (𝓝 p).lift' fun s => {l | ∀ x, l.map x ∈ s}

lemma net_iff {p : P} (R : LocalReparam p → Prop) :
    (∀ᶠ l in net p, R l) ↔ ∃ s ∈ 𝓝 p, ∀ l : LocalReparam p, (∀ x, l.map x ∈ s) → R l := by
  exact eventually_lift'_iff (by intro s t h l a x; exact h (a x))

instance (p : P) : NeBot (net p) := by
  constructor
  intro h'
  have h : ∀ᶠ _ in net p, False := by rw [h']; exact eventually_bot
  obtain ⟨s, a, b⟩ := (net_iff (p := p) (fun _ => False)).mp h
  obtain ⟨l, e⟩ := tighten (· ∈ s) a
  exact b l e

lemma soon {p : P} {R : P → Prop} (h : ∀ᶠ x in 𝓝 p, R x) :
    ∀ᶠ l in net p, ∀ x, R (l.map x) :=
  (net_iff _).mpr ⟨_, h, fun _ a => a⟩

lemma installed {q : Q} (j : Q ⟶ P) (k : LocalReparam (j q)) :
    ∀ᶠ l in net q, (l.map ≫ j) ≫ k.map = l.map ≫ j := by
  filter_upwards [soon ((tendsto_prismMap j q).eventually k.fix)] with l h
  exact ext h

end LocalReparam

end

end OAI.Geometry.Skein.WeightedTangle
