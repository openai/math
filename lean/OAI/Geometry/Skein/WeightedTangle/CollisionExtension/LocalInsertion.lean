import OAI.Geometry.Skein.WeightedTangle.CollisionExtension.InsertionCharts

/-!
Removing a crossing box leaves an operation with one extra input. Filling that input with the
positive resolution gives a moving cut.
-/

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)
open _root_.CategoryTheory
variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

open Manifold.TangentOrientation Manifold.Cutting Crossing

namespace CollisionExtension
variable {X Y : Labels} {g : Prop}

abbrev adjoinBox (L : I → Manifold.Collars.CollaredPiece 2) :
    Unit ⊕ I → Manifold.Collars.CollaredPiece 2 :=
  Sum.elim (fun _ => Manifold.Collars.planeCylinder) L

@[reducible] def adjoinSite (d : CrossingChart M) (t : ∀ i, WeightedTangle.Site (L i)) :
    ∀ i, WeightedTangle.Site (adjoinBox L i)
  | .inl _ => CollisionExtension.crossingSite d
  | .inr i => t i

def insertionRange (d : CrossingChart M) : Set M.inside.X := range (insertionMap d)

def masked (d : CrossingChart M) (w : Profile M) : Profile M :=
  fun c => (insertionRange d)ᶜ.indicator (w c)

lemma masked_same (w : Profile M) {d} {z} (hz : z ∉ insertionRange d) (c) :
    masked d w c z = w c z := indicator_of_mem hz _

lemma masked_zero (w : Profile M) {d} {z} (hz : z ∈ insertionRange d) (c) :
    masked d w c z = 0 := indicator_of_notMem (not_not_intro hz) _

lemma insertionRange_chartImage (d : CrossingChart M) : insertionRange d ⊆ chartImage d :=
  (slot_boxImage d).trans (boxImage_chartImage d)

variable {J : Type} {K : J → Manifold.Collars.CollaredPiece 2}

section
variable {s : WeightedTangle.Site M} {t : ∀ i, WeightedTangle.Site (L i)}
  {u : ∀ i, WeightedTangle.Site (K i)}
  {x : Term X g u s} {A : ColoredOp t s} {d : CrossingChart M} {B : ColoredOp (adjoinSite d t) s}

structure CuttableOperation (x : Term X g u s) (A : ColoredOp t s) (d : CrossingChart M) :
    Prop where
  fits : Fits x d
  clean : chartImage d ⊆ Exterior A.placements
  profile : A.profile = x.profile

structure CutOperation (x : Term X g u s) (A : ColoredOp t s) (d : CrossingChart M)
    (B : ColoredOp (adjoinSite d t) s) : Prop extends CuttableOperation x A d where
  slot : (B.placements (.inl ())).f = insertionMap d
  rest (i) : B.placements (.inr i) = A.placements i
  splice : B.profile = masked d x.profile

lemma adjoinSite_exterior (f : (B.placements (.inl ())).f = insertionMap d)
    (k : ∀ i, B.placements (.inr i) = A.placements i) {y} :
    y ∈ Exterior B.placements ↔ y ∈ Exterior A.placements ∧ y ∉ insertionRange d := by
  simp [Exterior, Sum.forall, f, k, insertionRange, and_comm]
  exact fun _ => ⟨fun i => i (), fun i _ => i⟩

namespace CutOperation
variable (h : CutOperation x A d B)
include h

lemma exterior {y} :
    y ∈ Exterior B.placements ↔ y ∈ Exterior A.placements ∧ y ∉ insertionRange d := by
  exact adjoinSite_exterior h.slot h.rest

lemma same {y} (m : y ∈ Exterior B.placements) (c) : B.profile c y = x.profile c y := by
  rw [h.splice, masked_same _ (h.exterior.mp m).2]

lemma threshold {v} (m : v ∈ window) (n : 1 ≤ |v.2|) :
    d.chart v ∈ Exterior B.placements := by
  refine h.exterior.mpr ⟨h.clean ⟨_, m, rfl⟩, ?_⟩
  rintro ⟨y, e⟩
  obtain rfl := h.fits.inj (localReparam_mem y) m e
  exact (boxCoordinates_cylinder y).not_ge n

end CutOperation
end

local instance (p : P) : NeBot (halfGerm p) := by
  have : NeBot (comap (Subtype.val : OpenUnit → ℝ) (𝓝 0)) := by
    apply comap_neBot
    intro v hv
    obtain ⟨x, vx, k⟩ := mem_closure_iff_nhds.mp
      (show (0 : ℝ) ∈ closure (Ioo 0 1) by rw [closure_Ioo zero_ne_one]; exact left_mem_Icc.mpr zero_le_one)
      v hv
    exact ⟨⟨x, k⟩, vx⟩
  unfold halfGerm
  infer_instance

section
variable {s : P → WeightedTangle.Site M} {t : P → ∀ i, WeightedTangle.Site (L i)}
  {u : P → ∀ i, WeightedTangle.Site (K i)}
  {x : ∀ p, Term X g (u p) (s p)} {A : ∀ p, ColoredOp (t p) (s p)} {d : P → CrossingChart M}
  {B : ∀ p, ColoredOp (adjoinSite (d p) (t p)) (s p)} {p : P}

lemma CrossingChartPlot.chartImage_near (a : CrossingChartPlot d) (h : Fits (x p) (d p)) {y}
    (m : y ∈ chartImage (d p)) : ∀ᶠ z in 𝓝 (p, y), z.2 ∈ chartImage (d z.1) := by
  obtain ⟨v, k, rfl⟩ := m
  have b := return_solution (a.plot p k) (h.pos k).regular
  have kk : (fun q => inverseGerm (B := ChartSpace) v (d q).chart) p ((d p).chart v) ∈ window := by
    rw [b.1]; exact k
  have m := (b.2.1.tendsto).eventually (window_open.eventually_mem kk)
  filter_upwards [m, b.on] with _ m e
  exact ⟨_, m, e⟩

lemma CrossingChartPlot.slot_away (a : CrossingChartPlot d) (p : P) (u : P → Port M) :
    ∀ᶠ z in halfGerm p, (u z.1).half z.2 ∉ insertionRange (d z.1) := by
  obtain ⟨r, k⟩ := (nearBoundary_tends M)
    ((a.cp.image continuous_snd).compl_mem_cocompact)
  filter_upwards [halfGerm_zero p (gt_mem_nhds r.prop.1)] with z n m
  exact k ((u z.1).chart z.2.1, z.2.2) n ⟨(z.1, _), slot_boxImage _ m, rfl⟩

structure MovingCut (x : ∀ p, Term X g (u p) (s p)) (A : ∀ p, ColoredOp (t p) (s p))
    (d : P → CrossingChart M) (B : ∀ p, ColoredOp (adjoinSite (d p) (t p)) (s p)) : Prop where
  plot : CrossingChartPlot d
  cutOperation (p : P) : CutOperation (x p) (A p) (d p) (B p)

lemma tendsto_zeroSection (p : P) :
    Tendsto (fun y => (y.1, y.2, (0 : ℝ))) (𝓝 (p, (0 : Plane))) (𝓝 (p, (0 : PortCoordinates))) :=
  (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousAt

namespace MovingCut
variable (h : MovingCut x A d B)
include h

lemma carry {i} {u : _} {v} (b : carries A p i u v) : carries B p (.inr i) u v :=
  ⟨b.1, b.2.1, b.2.2.mono fun z e => by rw [(h.cutOperation _).rest]; exact e⟩

lemma atInput {f c b i} {u : _} (s : AtInput A p f c b i u) : AtInput B p f c b (.inr i) u :=
  ⟨s.1, s.2.1, s.2.2.mono fun z e => by rw [(h.cutOperation _).rest]; exact e⟩

lemma preserve {y} (m : y ∉ boxImage (d p)) :
    ∀ᶠ z in 𝓝 (p, y), z.2 ∈ Exterior (A z.1).placements → z.2 ∈ Exterior (B z.1).placements :=
  (h.plot.away m).mono fun _ n a => (h.cutOperation _).exterior.mpr ⟨a,
      fun j => n (slot_boxImage _ j)⟩

lemma seam {f c} (s : Seam A p f c) (m : f p 0 ∉ boxImage (d p)) :
    Seam B p f c := by
  have j := s.plot.tendsto_graph.eventually (h.preserve m)
  refine ⟨s.plot, s.localDiffeoAt, s.cut.mp ((tendsto_zeroSection p).eventually j), ?_, ?_⟩
  · filter_upwards [s.through] with z t i g
    rw [← t ((h.cutOperation _).exterior.mp i).1 g, (h.cutOperation _).profile]
    exact pullFrame_mono ((h.cutOperation _).same i g)
  · intro b
    rcases s.sides b with l|⟨i,u,r,t⟩
    · exact Or.inl (l.mp ((halfGerm_inc p b).eventually j))
    exact Or.inr ⟨Sum.inr i, _, r, h.atInput t⟩

lemma elsewhere {f c b i} {u : _} (s : Seam A p f c) (t : AtInput A p f c b i u) :
    f p 0 ∉ boxImage (d p) := by
  intro m
  obtain ⟨z, e, q⟩ := (t.2.2.and ((halfGerm_inc p b).eventually
    (s.plot.tendsto_graph.eventually (h.plot.chartImage_near (h.cutOperation p).fits (boxImage_chartImage _ m))))).exists
  exact (h.cutOperation z.1).clean q (mem_iUnion.mpr ⟨i, _, e⟩)

lemma localReparam {b i} (n : ∀ p, (d p).weights i ≠ 0) :
    AtInput B p (fun q => pullChart (d q) b i) ((d p).weights i) b (.inl ())
      (fun q => portSlot (d q).weights (d q).framing b i (n q)) := by
  refine ⟨rfl, rfl, .of_forall fun z => ?_⟩
  rw [(h.cutOperation _).slot]
  exact congrArg (d z.1).chart (collarChart_half ..)

lemma localReparam_seam (b i) (n : ∀ p, (d p).weights i ≠ 0) :
    Seam B p (fun q => pullChart (d q) b i) ((d p).weights i) where
  plot := pull_plot h.plot p b i
  localDiffeoAt := followed (collarChart_here _ b i) ((h.cutOperation p).fits.pos (collarChart_window ..)).regular
  cut := by
    filter_upwards [(tendsto_zeroSection p).eventually (h.plot.collarChart_mem p b i)] with z m
    exact (h.cutOperation _).threshold m (show 1 ≤ |0 + tip b| by cases b <;> norm_num [tip])
  through := by
    filter_upwards [pull_through h.plot (fun p => (h.cutOperation p).fits) p b i] with z t m c
    rw [← t c]
    exact pullFrame_mono ((h.cutOperation _).same m c)
  sides b' := by
    by_cases e : b = b'
    · subst b'
      exact Or.inr ⟨Sum.inl (), _, (portSection_iff (m := fun p => (d p).framing) h.plot.key _).mpr
          ⟨b, i, n, rfl⟩, h.localReparam n⟩
    left
    filter_upwards [(halfGerm_inc p b').eventually (h.plot.collarChart_mem p b i)] with z m
    exact (h.cutOperation _).threshold m (collarChart_wrong _ e _ _)

lemma regular (c : MatchedPorts A p) : MatchedPorts B p where
  input
    | .inr i, u, r => by
      rcases c.input i u r with ⟨v,s,t⟩ | ⟨f,s,t⟩
      · exact Or.inl ⟨_, s, h.carry t⟩
      exact Or.inr ⟨_, h.seam s (h.elsewhere s t), h.atInput t⟩
    | .inl _, u, r => by
      obtain ⟨b, i, n, rfl⟩ := (portSection_iff (m := fun p => (d p).framing) h.plot.key _).mp r
      exact Or.inr ⟨_, h.localReparam_seam b i n, h.localReparam n⟩
  output v r := by
    rcases c.output v r with s | ⟨i,u,t,g⟩
    · exact Or.inl ((s.and (h.plot.slot_away p v)).mono fun _ m => (h.cutOperation _).exterior.mpr
          m)
    exact Or.inr ⟨Sum.inr i, _, t, h.carry g⟩
  free_or_seam q y nq j := by
    have r : y ∈ Exterior (B p).placements := by_contra fun n => j ((B p).erased q n)
    rw [(h.cutOperation p).same r q] at j
    by_cases m : y ∈ boxImage (d p)
    · obtain ⟨v, m, rfl⟩ := m
      obtain ⟨b, i, rfl, rfl⟩ :=
        (h.cutOperation p).fits.hits_bound m ((h.cutOperation p).exterior.mp r).2 j
      have n t : (d t).weights i ≠ 0 := by rw [h.plot.key t p]; exact nq
      exact Or.inr ⟨_, h.localReparam_seam b i n, congrArg _ (collarChart_zero ..)⟩
    rw [← (h.cutOperation p).profile] at j
    rcases c.free_or_seam q y nq j with f | ⟨f,s,rfl⟩
    · exact Or.inl (f.mp (h.preserve m))
    exact Or.inr ⟨_, h.seam s m, rfl⟩

end MovingCut
end

variable [Finite I]
section
variable {s : WeightedTangle.Site M} {t : ∀ i, WeightedTangle.Site (L i)}
  {u : ∀ i, WeightedTangle.Site (K i)}
  {x : Term X g u s} {A : ColoredOp t s} {d : CrossingChart M}

def insideBox : Manifold.Collars.planeCylinder.inside.X :=
  ((endpointFrame standardFraming false false).pt, ⟨0, by constructor <;> norm_num⟩)

def CuttableOperation.agreesOutside (h : CuttableOperation x A d) (a : ∀ i, ColoredTangle (t i)) :
    Sample (adjoinSite d t) s where
  e := Sum.rec (fun _ => h.fits.slot) A.placements
  disjoint_ranges := by
    have k i : Disjoint (range h.fits.slot.f) (range (A.placements i).f) :=
      disjoint_left.mpr fun _ n m => h.clean (h.fits.slot_chartImage n) (mem_iUnion.mpr ⟨i, m⟩)
    rintro (_|i) (_|j) z
    · exact (z rfl).elim
    · exact k _
    · exact (k _).symm
    exact disjoint_left.mpr (by
      rintro _ ⟨_, rfl⟩
      exact A.distinct (fun e => z (congrArg Sum.inr e)) _)
  nondegenerateInputs
    | .inl _ => Or.inl ⟨insideBox⟩
    | .inr i => Or.inl ((A.nondegenerateInputs i).resolve_right fun m =>
        m.1.false (h.fits.slot.f insideBox))
  x := Sum.rec (motive := fun i => ColoredTangle (adjoinSite d t i)) (fun _ => installed (d := d) h.fits.sort) a
  z := A.regularOp a
  read
    | .inr i,c => A.see i a c
    | .inl _,c => by
        refine Eq.trans ?_ (h.fits.read c)
        funext y
        rw [← h.profile]
        exact pullFrame_mono (A.exterior a c (h.clean (h.fits.slot_chartImage ⟨y, rfl⟩)))

lemma CuttableOperation.cutOperation (h : CuttableOperation x A d) (a : ∀ i, ColoredTangle (t i)) :
    CutOperation x A d (h.agreesOutside a).coloredOp := by
  refine ⟨h, rfl, fun _ => rfl, ?_⟩
  funext c y
  let B := (h.agreesOutside a).coloredOp
  have r : y ∈ Exterior B.placements ↔ y ∈ Exterior A.placements ∧ y ∉ insertionRange d :=
    adjoinSite_exterior rfl (fun _ => rfl)
  change B.profile c y = _
  by_cases i : y ∈ Exterior B.placements
  · obtain ⟨j, n⟩ := r.mp i
    rw [masked_same _ n, ← h.profile]
    exact (indicator_of_mem i _).trans (A.exterior a c j)
  rw [B.erased c i]
  by_cases n : y ∈ insertionRange d
  · rw [masked_zero _ n]
  rw [masked_same _ n, ← h.profile, A.erased c (fun j => i (r.mpr ⟨j, n⟩))]

end

lemma extend_cutOperation {s : P → WeightedTangle.Site M} {t : P → ∀ i, WeightedTangle.Site (L i)}
    {u : P → ∀ i, WeightedTangle.Site (K i)}
    {x : ∀ p, Term X g (u p) (s p)} {A : ∀ p, ColoredOp (t p) (s p)} {d : P → CrossingChart M}
    (h : ∀ p, CuttableOperation (x p) (A p) (d p)) (a : ColoredOpPlot A) (b : CrossingChartPlot d) :
    ∃ B : ∀ p, AdmissibleOp (adjoinSite (d p) (t p)) (s p), AdmissibleOpPlot B ∧
      ∀ p, CutOperation (x p) (A p) (d p) (B p).toColoredOp := by
  let z (p) i := ((a.dom i).realizable.choose p).toColoredTangle
  let g p := (h p).agreesOutside (z p)
  have ok i : ColoredTanglePlot (fun p => z p i) := (a.dom i).realizable.choose_spec
  have k : MovingCut x A d (fun p => (g p).coloredOp) := ⟨b, fun p => (h p).cutOperation _⟩
  have j : ColoredOpPlot (fun p => (g p).coloredOp) := by
    refine Sample.plot ?_ a.cod ?_ ?_ (a.regularOp ok) (fun p => k.regular (a.clear p))
    · rintro (_|i)
      · exact b.crossingSite
      · exact a.dom i
    · rintro (_|i)
      · exact b.slot (fun p => (h p).fits)
      · exact a.place i
    · rintro (_|i)
      · exact b.installed (fun p => (h p).fits.sort)
      · exact ok i
  exact ⟨fun p => ⟨_, j.pt p⟩, j, k.cutOperation⟩

end CollisionExtension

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

open Manifold.TangentOrientation Manifold.Cutting Crossing

namespace CollisionExtension
variable {X Y : Labels} {g : Prop}

lemma Fits.offset {s : WeightedTangle.Site M} {t : ∀ i, WeightedTangle.Site (L i)}
    {x : Term X g t s}
    {d} (h : Fits x d) (m : DisjointWeights x.profile) : d.offset.val ≠ 0 := by
  intro z
  have y := (pos_collision d.offset.val 0).mpr ⟨rfl, z⟩
  have a := @tip_window d.offset 0
    (by simpa using zero_lt_one.trans cutoffData.short) false
  exact sorted_ne h.sort (m _ _ _
    ((h.support a _).mpr ⟨false, rfl, rfl⟩)
    ((h.support a _).mpr ⟨true, rfl, y⟩))

lemma masked_disjointWeights {w : Profile M} (m : DisjointWeights w) (d) :
    DisjointWeights (masked d w) := by
  intro c b y a t
  by_cases n : y ∈ insertionRange d
  · exact (a (masked_zero _ n _)).elim
  rw [masked_same _ n] at a t
  exact m c b y a t

structure Cut {s : WeightedTangle.Site M} {t : ∀ i, WeightedTangle.Site (L i)}
    (x : Term X g t s) (d : CrossingChart M) (z : Term X g (adjoinSite d t) s) : Prop where
  splice : z.profile = masked d x.profile
  marks : z.marks = x.marks
  slot : (z.placements (.inl ())).f = insertionMap d
  rest (i) : z.placements (.inr i) = x.placements i

abbrev reassoc (I J : Type) : Unit ⊕ (I ⊕ J) ≃ (Unit ⊕ I) ⊕ J :=
  (Equiv.sumAssoc Unit I J).symm

lemma cut {s : P → WeightedTangle.Site M} {t : P → ∀ i, WeightedTangle.Site (L i)}
    {x : ∀ p, Term X g (t p) (s p)} {d : P → CrossingChart M}
    (a : TermPlot x) (b : CrossingChartPlot d) (h : ∀ p, Fits (x p) (d p)) :
    ∃ z : ∀ p, Term X g (adjoinSite (d p) (t p)) (s p), TermPlot z ∧ ∀ p,
      Cut (x p) (d p) (z p) := by
  obtain ⟨u, A, a, e⟩ := a
  have := (x P.point).finite
  have f p : CuttableOperation (x p) (A p).toColoredOp (d p) :=
    ⟨h p, fun _ n => (outside_represents (e p) _).mp ((h p).free n), (e p).profile⟩
  obtain ⟨B, b, l⟩ := extend_cutOperation f a b
  let y p := u.site (adjoinSite (d p) (t p))
  let σ := reassoc I u.slot
  have k p j : (adjoinSite (d p) (u.site (t p)) j).bundledSite = (y p (σ j)).bundledSite := by
    rcases j with (_ | (_|_)) <;> rfl

  let C (p) : Presentation u (adjoinSite (d p) (t p)) (s p) :=
    (B p).shuffle _ σ.bijective (k p)
  have c : AdmissibleOpPlot C := b.shuffle y σ.bijective k
  have w p : (C p).profile = masked (d p) (x p).profile :=
    ((B p).shuffle_w _ σ.bijective (k p)).trans (l p).splice
  have g p : g → DisjointWeights (C p).profile := by
    rw [w]
    intro t
    exact masked_disjointWeights ((x p).guarded t) _
  refine ⟨_, TermPlot.write c g, fun p => ⟨w p, ?_, ?_, ?_⟩⟩
  · change range (Presentation.mark (C p)) = _
    rw [← (e p).marks]
    congr 1
    funext j
    have r : (C p).placements (.inr j) = (A p).placements (.inr j) :=
      Eq.trans (InputPlacement.same ((B p).shuffle_inputPlacement _ σ.bijective (k p) (.inr (.inr j))))
        ((l p).rest _)
    exact congrArg (Mark.mk (u.labelAtSite j)) r
  · exact Eq.trans (congrArg Manifold.Collars.OrientedEmbedding.f
      (InputPlacement.same ((B p).shuffle_inputPlacement _ σ.bijective (k p) (.inl ())))) (l p).slot
  · intro i
    exact Eq.trans (InputPlacement.same ((B p).shuffle_inputPlacement _ σ.bijective (k p)
          (.inr (.inl i))))
      (((l p).rest _).trans ((e p).placements i))

section
variable {s : WeightedTangle.Site M} {t : ∀ i, WeightedTangle.Site (L i)} {x : Term X g t s}
  {d : CrossingChart M}

lemma Cut.unique {y z} (a : Cut x d y) (b : Cut x d z) : y = z := by
  refine Term.ext (a.splice.trans b.splice.symm) (a.marks.trans b.marks.symm) ?_
  rintro (_|i)
  · exact Manifold.Collars.OrientedEmbedding.ext_fun (a.slot.trans b.slot.symm)
  · exact (a.rest i).trans (b.rest i).symm

lemma Fits.cuts (h : Fits x d) : ∃ y, Cut x d y :=
  let ⟨_, _, k⟩ := cut (P := Topology.Prism.unit) (TermPlot.const x) (.const h) (fun _ => h)
  ⟨_, k Topology.Prism.unit.point⟩

def cutTerm (h : Fits x d) := h.cuts.choose

lemma Fits.cut (h : Fits x d) : Cut x d (cutTerm h) :=
  h.cuts.choose_spec

structure Insertion (d : CrossingChart M) (g : Prop) where
  filling : ColoredTangle (CollisionExtension.crossingSite d)
  disjointWeights : g → DisjointWeights filling.profile

abbrev Fits.original (h : Fits x d) : CollisionExtension.Insertion d g :=
  ⟨installed h.sort, fun i => (coloredCrossing_disjointWeights _).mpr (h.offset (x.guarded i))⟩

abbrev positiveInsertion (d : CrossingChart M) (g : Prop) : CollisionExtension.Insertion d g :=
  ⟨coloredCrossing d.weights d.framing plus (.inr plus_pos.ne'),
      fun _ => (coloredCrossing_disjointWeights _).mpr plus_pos.ne'⟩

abbrev localTerm (X : Labels) (b : CollisionExtension.Insertion d g) :=
  ClosedTerm.ofColoredTangle X b.filling b.disjointWeights

def remainingSlots : Unit ⊕ I → Type := Sum.elim (fun _ => Empty) (fun _ => Unit)

def wireIndex : (j : Unit ⊕ I) → remainingSlots j → I
  | .inl _ => Empty.elim
  | .inr i => fun _ => i

lemma wire_split : InputPartition (wireIndex (I := I)) := by
  constructor
  · rintro ⟨_|i,j⟩
    · exact Empty.elim j
    rintro ⟨_|k,l⟩
    · exact Empty.elim l
    change i = k → _
    rintro rfl
    rfl
  · exact fun i => ⟨⟨.inr i, ()⟩, rfl⟩

def extendInputs (X : Labels) (t : ∀ i, WeightedTangle.Site (L i))
    (b : CollisionExtension.Insertion d g) :
    ∀ j : Unit ⊕ I, Term X g (fun a => t (wireIndex j a)) (adjoinSite d t j)
  | .inl _ => Term.ofAdmissibleOp (I:=Empty) _ (AdmissibleOp.null (I:=Empty) _ b.filling) b.disjointWeights
  | .inr i => Context.id X (t i)

@[reducible] def adjoinFilling (a : ∀ i, ClosedTerm X g (t i))
    (z : ClosedTerm X g (CollisionExtension.crossingSite d)) :
    ∀ j, ClosedTerm X g (adjoinSite d t j)
  | .inl _ => z
  | .inr i => a i

lemma extendInputs_plug (a : ∀ i, ClosedTerm X g (t i)) (b : CollisionExtension.Insertion d g) (j) :
    (extendInputs X t b j).plug (fun l => a (wireIndex j l)) = adjoinFilling a
      (localTerm X b) j := by
  rcases j with (_|i)
  · apply ClosedTerm.ext
    · rw [Term.plug_profile]
      exact Eq.trans (congrArg _ (funext fun j => (j : Empty).elim))
        (Term.paste_empty (extendInputs X t b (.inl ())))
    rw [Term.plug_marks]
    erw [iUnion_of_empty (ι := Empty), union_empty]
    rfl
  · exact Context.fill_id (a i)

def insertLocal (h : Fits x d) (b : CollisionExtension.Insertion d g) : Term X g t s :=
  (cutTerm h).splice t wire_split (extendInputs X t b)

namespace InsertLocal
variable (h : Fits x d) (b : CollisionExtension.Insertion d g)

lemma plug (a : ∀ i, ClosedTerm X g (t i)) :
    (insertLocal h b).plug a = (cutTerm h).plug (adjoinFilling a (localTerm X b)) :=
  (Term.plug_splice ..).trans (congrArg (cutTerm h).plug (funext (extendInputs_plug a b)))

lemma marks : (insertLocal h b).marks = x.marks := by
  have m j : (extendInputs X t b j).marks = ∅ := by cases j <;> rfl
  simp [insertLocal, Term.splice_marks, h.cut.marks, m]

lemma slots : (insertLocal h b).placements = x.placements := by
  funext i
  refine (Term.splice_placements (cutTerm h) t wire_split (extendInputs X t b) (.inr i) ()).trans ?_
  change (((Context.id X (g := g) (t i)).placements ()).comp _) = _
  rw [Context.id_e, h.cut.rest]
  rfl

lemma read (c) :
    TangleCategory.pullFrame (Inner Manifold.Collars.planeCylinder) (insertionMap d)
      ((insertLocal h b).profile c) = b.filling.profile c := by
  rw [insertLocal, Term.splice_profile, ← h.cut.slot]
  exact (cutTerm h).pasted_read (fun i => (extendInputs X t b i).profile) (.inl ()) c

lemma frame_eq {z} (n : z ∉ insertionRange d) (c) :
    (insertLocal h b).profile c z = x.profile c z := by
  rcases (cutTerm h).orOuter z with r | ⟨(_|i),p,rfl⟩
  · rw [insertLocal, Term.splice_profile, Term.pasted_out _ _ c r, h.cut.splice, masked_same _ n]
  · rw [h.cut.slot] at n
    exact (n ⟨_, rfl⟩).elim
  rw [h.cut.rest, x.erase, ← slots h b, (insertLocal h b).erase]

lemma restore : insertLocal h h.original = x := by
  apply Term.ext _ (marks ..) (congrFun (slots ..))
  funext c z
  by_cases n : z ∈ insertionRange d
  · obtain ⟨p, rfl⟩ := n
    apply (place_here h.slot p).cancel.mp
    rw [show h.slot.f = insertionMap d from rfl, read]
    exact congrFun (h.read c).symm _
  exact frame_eq _ _ n _

end InsertLocal

abbrev makePositive (h : Fits x d) := insertLocal h (positiveInsertion d _)

end

section
variable {s : P → WeightedTangle.Site M} {t : P → ∀ i, WeightedTangle.Site (L i)}
    {x : ∀ p, Term X g (t p) (s p)} {d : P → CrossingChart M}

lemma cutTerm_plot (a : TermPlot x) (b : CrossingChartPlot d) (h : ∀ p, Fits (x p) (d p)) :
    TermPlot (fun p => cutTerm (h p)) := by
  obtain ⟨_, c, e⟩ := cut a b h
  rwa [show (fun p => cutTerm (h p)) = _ from funext fun p => (h p).cut.unique (e p)]

lemma positiveInsertion_plot (b : CrossingChartPlot d) (g : Prop) :
    ColoredTanglePlot (fun p => (positiveInsertion (d p) g).filling) := by
  suffices ∀ k : P → Bool → ℝ, (∀ p q, k p = k q) →
      ColoredTanglePlot (fun p => coloredCrossing (k p) (d p).framing plus (.inr plus_pos.ne')) from this _ b.key
  intro k j
  rw [show k = fun _ => k P.point from funext fun p => j p P.point]
  exact coloredCrossing_plot _ b.transverseFrame (PlotVal.const _) _

lemma makePositive_plot (a : TermPlot x) (b : CrossingChartPlot d) (h : ∀ p, Fits (x p) (d p)) :
    TermPlot (fun p => makePositive (h p)) := by
  refine (cutTerm_plot a b h).splice t wire_split
    (y := fun p => extendInputs X (t p) (positiveInsertion (d p) _)) ?_
  rintro (_|i)
  · exact TermPlot.ofAdmissibleOp (I := Empty) _ (AdmissibleOpPlot.null _ b.crossingSite
        (positiveInsertion_plot b g)) _
  · exact TermPlot.id _ (a.dom _)

end

variable {s : WeightedTangle.Site M} {t : ∀ i, WeightedTangle.Site (L i)} {x : Term X g t s}
  {d : CrossingChart M}

lemma makePositive_marks (h : Fits x d) : (makePositive h).marks = x.marks := InsertLocal.marks ..

lemma makePositive_slots (h : Fits x d) : (makePositive h).placements = x.placements :=
  InsertLocal.slots ..

lemma makePositive_shade (h : Fits x d) {z} (n : z ∉ insertionRange d) (c) :
    (makePositive h).profile c z = x.profile c z := InsertLocal.frame_eq _ _ n c

lemma makePositive_insertionRange {g' : Prop} {y : Term X g' t s} (h : Fits x d) (k : Fits y d)
    {z} (m : z ∈ insertionRange d) (c) :
    (makePositive h).profile c z = (makePositive k).profile c z := by
  obtain ⟨v, rfl⟩ := m
  apply (place_here h.slot v).cancel.mp
  erw [InsertLocal.read, InsertLocal.read]

lemma Fits.wrap {g' : Prop} (h : Fits x d) (j : g' → DisjointWeights x.profile) :
    Fits (x.changeConstraint j) d :=
  ⟨h.sort, h.inj, h.pos, h.free, h.support, h.jet⟩

lemma Fits.allowCollisions (h : Fits x d) : Fits x.allowCollisions d := h.wrap _

lemma makePositive_allowCollisions (h : Fits x d) :
    (makePositive h).allowCollisions = makePositive h.allowCollisions := by
  refine Term.ext ?_ ((makePositive_marks h).trans (makePositive_marks h.allowCollisions).symm)
    (congrFun ((makePositive_slots h).trans (makePositive_slots h.allowCollisions).symm))
  change (makePositive h).profile = _
  funext c z
  by_cases m : z ∈ insertionRange d
  · exact makePositive_insertionRange _ _ m _
  rw [makePositive_shade _ m, makePositive_shade _ m]
  rfl

lemma Fits.persist {d' : CrossingChart M} (h : Fits x d') (k : Fits x d)
    (j : Disjoint (chartImage d) (chartImage d')) : Fits (makePositive k) d' where
  sort := h.sort
  inj := h.inj
  pos := h.pos
  free m := by
    rw [outside, makePositive_slots, makePositive_marks]
    exact h.free m
  support m c := by
    rw [makePositive_shade, h.support m]
    exact fun n => disjoint_left.mp j (insertionRange_chartImage _ n) ⟨_, m, rfl⟩
  jet m i r := by
    rw [← h.jet m i r]
    exact pullFrame_mono (makePositive_shade _ (fun n => disjoint_left.mp j
          (insertionRange_chartImage _ n) ⟨_, m, rfl⟩) _)

lemma makePositive_comm {d' : CrossingChart M} (h : Fits x d) (k : Fits x d')
    (j : Disjoint (chartImage d) (chartImage d')) :
    makePositive (k.persist h j) = makePositive (h.persist k j.symm) := by
  refine Term.ext ?_ (by simp only [makePositive_marks]) (by intro; simp only [makePositive_slots])
  funext c z
  by_cases m : z ∈ insertionRange d
  · rw [makePositive_shade _ (fun r => disjoint_left.mp j (insertionRange_chartImage _ m)
          (insertionRange_chartImage _ r))]
    exact makePositive_insertionRange _ _ m _
  rw [makePositive_shade _ m]
  by_cases n : z ∈ insertionRange d'
  · exact makePositive_insertionRange _ _ n _
  rw [makePositive_shade _ n, makePositive_shade _ n, makePositive_shade _ m]

lemma Fits.collision_insertionRange (h : Fits x d) {z} (m : z ∈ chartImage d)
    (u : Collision x.profile z) :
    z ∈ insertionRange d := by
  obtain ⟨⟨y, r⟩, m, rfl⟩ := m
  obtain ⟨c, b, n, a0, e0⟩ := u
  obtain ⟨i, rfl, a⟩ := (h.support m c).mp a0
  obtain ⟨j, rfl, e⟩ := (h.support m b).mp e0
  change y = Crossing.pos d.offset.val i r at a
  subst y
  have t : r = 0 := by
    cases i <;> cases j
    · exact (n rfl).elim
    · exact ((pos_collision ..).mp e).1
    · exact ((pos_collision ..).mp e.symm).1
    · exact (n rfl).elim
  exact ⟨(⟨_, pos_mem ..⟩, ⟨r, by rw [t]; constructor <;> norm_num⟩), rfl⟩

lemma makePositive_collision (h : Fits x d) {z} (u : Collision (makePositive h).profile z) :
    Collision x.profile z ∧ z ∉ chartImage d := by
  have n : z ∉ insertionRange d := by
    rintro ⟨v, rfl⟩
    have w c : (makePositive h).profile c (insertionMap d v) ≠ 0 →
        (positiveInsertion d g).filling.profile c v ≠ 0 :=
      ((place_here h.slot v).same (congrFun (InsertLocal.read h (positiveInsertion d g) c) v)).mpr
    obtain ⟨c, b, n, a, e⟩ := u
    exact n ((positiveInsertion d True).disjointWeights trivial _ _ _ (w _ a) (w _ e))
  simp only [Collision, makePositive_shade _ n] at u
  exact ⟨u, fun m => n (h.collision_insertionRange m u)⟩

end CollisionExtension

end

end OAI.Geometry.Skein.WeightedTangle
