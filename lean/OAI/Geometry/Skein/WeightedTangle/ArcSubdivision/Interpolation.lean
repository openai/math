import OAI.Geometry.Skein.WeightedTangle.ArcSubdivision.LocalCuts
import OAI.Geometry.Skein.WeightedTangle.Subdivision

/-!
Seam systems with the same local germ admit interpolations compatible with restriction and fixed
endpoints.
-/

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)

namespace ArcSubdivision
open PortAction _root_.CategoryTheory

variable {M : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {p : P}
  {I : Type} {L : I → Manifold.Collars.CollaredPiece 2}
  {s : P → WeightedTangle.Site M} {t : P → ∀ i, WeightedTangle.Site (L i)}
  {A : ∀ q, ColoredOp (t q) (s q)}
  {k g : SeamChart P M}

lemma eventually_eventually {X : Type*} [TopologicalSpace X] {x : X} {r : P × X → Prop}
    (h : ∀ᶠ z in 𝓝 (p, x), r z) :
    ∀ᶠ q in 𝓝 p, ∀ᶠ z in 𝓝 (q, x), r z :=
  (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually (eventually_eventually_nhds.mpr h)

def SeamChart.res (k : SeamChart P M) (f : Q ⟶ P) : SeamChart Q M :=
  ⟨fun q => k.chart (f q), k.weight⟩

structure SameGerm (p : P) (k g : SeamChart P M) : Prop where
  color : k.weight = g.weight
  eq : uncurry k.chart =ᶠ[𝓝 (p, 0)] uncurry g.chart

namespace SameGerm

lemma refl : SameGerm p k k := ⟨rfl, EventuallyEq.rfl⟩

lemma symm (e : SameGerm p k g) : SameGerm p g k := ⟨e.color.symm, e.eq.symm⟩

lemma trans {l} (e : SameGerm p k g) (w : SameGerm p g l) : SameGerm p k l :=
  ⟨e.color.trans w.color, e.eq.trans w.eq⟩

lemma center (e : SameGerm p k g) : k.center p = g.center p :=
  e.eq.eq_of_nhds

lemma halfGerm (e : SameGerm p k g) (b) :
    ∀ᶠ z in WeightedTangle.halfGerm p, k.chart z.1 (inc b z.2) = g.chart z.1 (inc b z.2) :=
  (halfGerm_inc p b).eventually e.eq

lemma near (e : SameGerm p k g) : ∀ᶠ q in 𝓝 p, SameGerm q k g :=
  (eventually_eventually e.eq).mono fun _ h => ⟨e.color, h⟩

lemma res (f : Q ⟶ P) {q} (e : SameGerm (f q) k g) : SameGerm q (k.res f) (g.res f) :=
  ⟨e.color, (prism_left f _).eventually e.eq⟩

lemma atInput (e : SameGerm p k g) {b i u} (s : AtInput A p k.chart k.weight b i u) :
    AtInput A p g.chart g.weight b i u :=
  ⟨s.1.trans e.color, s.2.1, (s.2.2.and (e.halfGerm b)).mono fun _ h => h.1.trans h.2⟩

lemma inExterior (e : SameGerm p k g) {b} (s : InExterior A p k.chart b) :
    InExterior A p g.chart b :=
  (s.and (e.halfGerm b)).mono fun _ h => h.2 ▸ h.1

end SameGerm

lemma AdmissibleSeam.res (f : Q ⟶ P) {q} (h : AdmissibleSeam A (f q) k) :
    AdmissibleSeam (fun q => A (f q)) q (k.res f) :=
  ⟨h.seam.reindex f, ⟨h.orientedChart.plot.reindex f, h.orientedChart.pos⟩, h.nz⟩

lemma AdmissibleSeam.congr (h : AdmissibleSeam A p k) (e : SameGerm p k g) :
    AdmissibleSeam A p g := by
  have j := h.orientedChart.congr e.eq
  refine ⟨⟨j.plot, j.localDiffeoAt, ?_, ?_, fun b => ?_⟩, j, e.color ▸ h.nz⟩
  · filter_upwards [h.seam.cut, (tendsto_tip p).eventually e.eq] with _ x y
    dsimp only [uncurry] at y
    exact y ▸ x
  · filter_upwards [h.seam.through, eventually_eventually_nhds.mpr e.eq] with z x y m d
    have t : k.chart z.1 =ᶠ[𝓝 z.2] g.chart z.1 := slice_eq y
    rw [pullFrame_germ _ t.symm, ← e.color]
    exact x (t.eq_of_nhds ▸ m) d
  exact (h.seam.sides b).imp e.inExterior fun ⟨i, u, r, s⟩ => ⟨i, u, r, e.atInput s⟩

variable {i : I} {u : P → Port (L i)} {v : P → Port M}

lemma atInput_near (a : ColoredOpPlot A) (r : IsPortSection (fun q => t q i) u)
    {f c b} (h : AtInput A p f c b i u) :
    ∀ᶠ q in 𝓝 p, AtInput A q f c b i u :=
  let w := (r.plot (a.dom i)).1
  (halfGerm_again h.2.2).mono fun _ b =>
    ⟨(w _ p).1.trans h.1, (w _ p).2.trans h.2.1, b⟩

lemma carries_near (a : ColoredOpPlot A) (r : IsPortSection (fun q => t q i) u)
    (s : IsPortSection s v) (h : carries A p i u v) :
    ∀ᶠ q in 𝓝 p, carries A q i u v :=
  let w := (r.plot (a.dom i)).1
  let y := (s.plot a.cod).1
  (halfGerm_again h.2.2).mono fun _ b =>
    ⟨(w _ p).1.trans (h.1.trans (y p _).1), (w _ p).2.trans (h.2.1.trans (y p _).2), b⟩

lemma seated {f c b} (h : AtInput A p f c b i u) : ¬ InExterior A p f b := by
  intro z
  obtain ⟨_, e, g⟩ := ((smallDepth_halfGerm p).eventually (h.2.2.and z)).exists
  exact (A _).occupy i _ (e ▸ g)

lemma carried (h : carries A p i u v) : ¬ OutsideInputs A p v := by
  intro z
  obtain ⟨_, e, g⟩ := ((smallDepth_halfGerm p).eventually (h.2.2.and z)).exists
  exact (A _).occupy i _ (e ▸ g)

lemma AdmissibleSeam.near (h : AdmissibleSeam A p k) (a : ColoredOpPlot A) :
    ∀ᶠ q in 𝓝 p, AdmissibleSeam A q k := by
  have : ∀ᶠ q in 𝓝 p, ∀ b, InExterior A q k.chart b ∨
      ∃ i u, IsPortSection (fun r => t r i) u ∧ AtInput A q k.chart k.weight b i u := by
    rw [eventually_all]
    intro b
    rcases h.seam.sides b with z|⟨i,u,r,s⟩
    · exact (halfGerm_again z).mono fun _ => Or.inl
    · exact (atInput_near a r s).mono fun _ d => .inr ⟨_, _, r, d⟩
  filter_upwards [this, eventually_eventually h.seam.cut, eventually_eventually h.seam.through,
      eventually_eventually h.orientedChart.near]
    with q s c r j
  have w := j.self_of_nhds
  exact ⟨⟨w.plot, w.localDiffeoAt, c, r, s⟩, w, h.nz⟩

lemma AdmissibleSeam.inExterior_near (h : AdmissibleSeam A p k) (a : ColoredOpPlot A) (b) :
    ∀ᶠ q in 𝓝 p, InExterior A q k.chart b ↔ InExterior A p k.chart b := by
  rcases h.seam.sides b with z|⟨_,_,r,s⟩
  · exact (halfGerm_again z).mono fun _ w => iff_of_true w z
  · exact (atInput_near a r s).mono fun _ d => iff_of_false (seated d) (seated s)

lemma outsideInputs_near (a : ColoredOpPlot A) (r : IsPortSection s v) (p) :
    ∀ᶠ q in 𝓝 p, OutsideInputs A q v ↔ OutsideInputs A p v := by
  rcases (a.clear p).output v r with z|⟨_,_,d,h⟩
  · exact (halfGerm_again z).mono fun _ w => iff_of_true w z

  · exact (carries_near a d r h).mono fun _ c => iff_of_false (carried c) (carried h)

lemma AdmissibleSeam.inExterior_res (f : Q ⟶ P) {q} (h : AdmissibleSeam A (f q) k) (b) :
    InExterior (fun q => A (f q)) q (k.res f).chart b ↔ InExterior A (f q) k.chart b := by
  rcases h.seam.sides b with z|⟨_,_,_,s⟩
  · exact iff_of_true ((halfGerm_reindex f).eventually z) z
  · exact iff_of_false (seated (s.reindex f)) (seated s)

lemma outsideInputs_res (a : ColoredOpPlot A) (f : Q ⟶ P) (r : IsPortSection s v) (q) :
    OutsideInputs (fun q => A (f q)) q (fun q => v (f q)) ↔ OutsideInputs A (f q) v := by
  rcases (a.clear (f q)).output v r with z|⟨_,_,_,h⟩
  · exact iff_of_true ((halfGerm_reindex f).eventually z) z
  · exact iff_of_false (carried (h.reindex f)) (carried h)

def anchors {s : WeightedTangle.Site M} {t : ∀ i, WeightedTangle.Site (L i)} (A : ColoredOp t s) :=
  {x | ∃ i d, tendsToPort A i ((t i).port d) x}

lemma anchor_lands (r : IsPortSection (fun q => t q i) u) {x}
    (h : tendsToPort (A p) i (u p) x) : x ∈ anchors (A p) := by
  obtain ⟨j, _, e⟩ := r
  exact ⟨i, j p, e p ▸ h⟩

lemma anchor_get (a : ColoredOpPlot A) {x} (h : x ∈ anchors (A p)) :
    ∃ i u, IsPortSection (fun q => t q i) u ∧ tendsToPort (A p) i (u p) x := by
  obtain ⟨i, d, h⟩ := h
  exact ⟨i, _, (a.dom i).portSection_runs d, h⟩

lemma finite_anchors [Finite I] {s : WeightedTangle.Site M} {t : ∀ i, WeightedTangle.Site (L i)}
    (A : ColoredOp t s) : (anchors A).Finite :=
  (finite_iUnion fun i => (finite_iUnion fun d =>
    (show {x | tendsToPort A i ((t i).port d) x}.Subsingleton from
      fun _ h _ => lands_unique h).finite)).subset
    fun _ ⟨i, d, h⟩ => mem_iUnion₂.mpr ⟨i, d, h⟩

lemma anchor_admissibleSeam (a : ColoredOpPlot A) {x} (h : x ∈ anchors (A p)) :
    ∃ k, AdmissibleSeam A p k ∧ k.center p = x := by
  obtain ⟨i, u, r, l⟩ := anchor_get a h
  rcases (a.clear p).input i u r with ⟨_,_,c⟩|⟨f,g,s⟩
  · exact (not_lands c l).elim
  exact ⟨⟨f, _⟩, ⟨g, atInput_orientedChart g s, (u p).ne⟩, lands_unique (lands_of_atInput g s) l⟩

lemma AdmissibleSeam.anchor_atInput (h : AdmissibleSeam A p k) (a : ColoredOpPlot A)
    (w : k.center p ∈ anchors (A p)) :
    ∃ b i u, IsPortSection (fun q => t q i) u ∧ AtInput A p k.chart k.weight b i u := by
  obtain ⟨_, _, r, l⟩ := anchor_get a w
  exact ⟨_, _, _, r, atInput_of_lands a r h.seam l⟩

lemma AdmissibleSeam.anchor (h : AdmissibleSeam A p k) {b}
    (r : IsPortSection (fun q => t q i) u) (s : AtInput A p k.chart k.weight b i u) :
    k.center p ∈ anchors (A p) :=
  anchor_lands r (lands_of_atInput h.seam s)

lemma anchor_iff (a : ColoredOpPlot A) {x} :
    x ∈ anchors (A p) ↔ WeightedSupport (A p) x ∧ ¬ free A p x := by
  constructor
  · intro w
    obtain ⟨k, h, rfl⟩ := anchor_admissibleSeam a w
    obtain ⟨b, _, _, _, s⟩ := h.anchor_atInput a w
    exact ⟨h.weightedSupport, fun f => seated s ((h.orientedChart.plot.tendsto_graph.comp
            (halfGerm_inc p b)).eventually f)⟩
  rintro ⟨l, f⟩
  obtain ⟨_, h, rfl, _, _, _, r, s⟩ := admissibleSeam_boundary (a.clear p) l f
  exact h.anchor r s

lemma termPath [Finite I] (a : ColoredOpPlot A) {R : P → M.inside.X → Prop}
    (h : ∀ x ∈ anchors (A p), ∃ k, AdmissibleSeam A p k ∧ k.center p = x ∧
      ∀ᶠ q in 𝓝 p, R q (k.center q)) :
    ∀ᶠ q in 𝓝 p, ∀ x ∈ anchors (A q), R q x := by
  suffices ∀ᶠ q in 𝓝 p, ∀ i u, IsPortSection (fun q => t q i) u →
      ∀ x, tendsToPort (A q) i (u q) x → R q x by
    filter_upwards [this] with _ e x m
    obtain ⟨_, _, r, l⟩ := anchor_get a m
    exact e _ _ r x l
  rw [eventually_all]
  intro i
  refine (eventually_all_finite (finite_runs (a.dom i))).mpr fun u r => ?_
  rcases (a.clear p).input i u r with ⟨_,s,c⟩|⟨_,g,s⟩
  · exact (carries_near a r s c).mono fun _ w _ l => (not_lands w l).elim
  have l := lands_of_atInput g s
  obtain ⟨_, b, e, w⟩ := h _ (anchor_lands r l)
  unfold SeamChart.center at e
  have t := atInput_of_lands a r b.seam (e ▸ l)
  filter_upwards [b.near a, atInput_near a r t, w] with _ b t w x l
  exact lands_unique (lands_of_atInput b.seam t) l ▸ w

namespace AdmissibleSeam

lemma color (h : AdmissibleSeam A p k) (j : AdmissibleSeam A p g)
    (e : k.center p = g.center p) : k.weight = g.weight :=
  (j.center _).mp (e ▸ (h.center _).mpr rfl)

lemma halfGerm_eq (h : AdmissibleSeam A p k) (j : AdmissibleSeam A p g) (a : ColoredOpPlot A)
    (e : k.center p = g.center p) {b} (y : ¬ InExterior A p k.chart b) :
    ∀ᶠ z in halfGerm p, k.chart z.1 (inc b z.2) = g.chart z.1 (inc b z.2) := by
  obtain ⟨_, _, r, s⟩ := (h.seam.sides b).resolve_left y
  unfold SeamChart.center at e
  have t := atInput_of_lands a r j.seam (e ▸ lands_of_atInput h.seam s)
  rw [s.2.1] at t
  exact (s.2.2.and t.2.2).mono fun _ w => w.1.symm.trans w.2

lemma side_visit {r : P × PortCoordinates → Prop} {b}
    (h : ∀ᶠ z in halfGerm p, r (z.1, inc b z.2)) :
    ∀ᶠ z in 𝓝 (p, (0 : PortCoordinates)), z.2.2 ∈ side b → r z := by
  cases b
  · exact halfGerm_visit false h
  · exact halfGerm_visit true h

lemma edge_eq (h : AdmissibleSeam A p k) (j : AdmissibleSeam A p g) (a : ColoredOpPlot A)
    (e : k.center p = g.center p) (w : k.center p ∈ anchors (A p)) :
    ∀ᶠ z in 𝓝 (p, (0 : Plane)),
      k.chart z.1 (z.2, 0) = g.chart z.1 (z.2, 0) := by
  obtain ⟨b, _, _, _, s⟩ := h.anchor_atInput a w
  have eq :
      ∀ᶠ z in 𝓝 (p, (0 : PortCoordinates)), z.2.2 ∈ side b → k.chart z.1 z.2 = g.chart z.1 z.2 :=
    side_visit (h.halfGerm_eq j a e (seated s))
  filter_upwards [(tendsto_tip p).eventually h.orientedChart.plot.around,
    (tendsto_tip p).eventually j.orientedChart.plot.around,
    (tendsto_tip p).eventually (eventually_eventually_nhds.mpr eq)] with ⟨q, x⟩ t u v
  have m : Tendsto (fun d => (q, x, (inc b (0, d)).2)) smallDepth (𝓝 (q, x, (0 : ℝ))) :=
    tendsto_const_nhds.prodMk_nhds
      (tendsto_const_nhds.prodMk_nhds (smallDepth_inc b).snd_nhds)
  let := M.inside.hausdorff
  exact tendsto_nhds_unique_of_eventuallyEq (t.tendsto.comp m) (u.tendsto.comp m)
    ((m.eventually v).mono fun _ y => y (inc_side _ _))

lemma blocked (h : AdmissibleSeam A p k) (d : FiniteNonzeroFibers (A p)) (b) :
    ¬ InExterior A p k.chart b := by
  obtain ⟨_, _, _, s⟩ := atInput_of_finiteNonzeroFibers d h.nz h.seam b
  exact seated s

lemma finiteFibers_anchor (h : AdmissibleSeam A p k) (d : FiniteNonzeroFibers (A p)) :
    k.center p ∈ anchors (A p) := by
  obtain ⟨_, _, r, s⟩ := atInput_of_finiteNonzeroFibers d h.nz h.seam true
  exact h.anchor r s

lemma finiteFibers_unique (h : AdmissibleSeam A p k) (j : AdmissibleSeam A p g)
    (a : ColoredOpPlot A)
    (d : FiniteNonzeroFibers (A p)) (e : k.center p = g.center p) :
    SameGerm p k g :=
  ⟨h.color j e, halfGerm_merge (h.edge_eq j a e (h.finiteFibers_anchor d))
    fun b => h.halfGerm_eq j a e (h.blocked d b)⟩

end AdmissibleSeam

lemma weightedSupport_admissibleSeam [Finite I] (a : ColoredOpPlot A)
    (m : DisjointWeights (A p).profile) {x}
    (l : WeightedSupport (A p) x) :
    ∃ k, AdmissibleSeam A p k ∧ k.center p = x := by
  by_cases f : free A p x
  · exact admissibleSeam_free a m l f
  exact anchor_admissibleSeam a ((anchor_iff a).mpr ⟨l, f⟩)

lemma finiteFibers_weightedSupport [Finite I] (a : ColoredOpPlot A)
    (m : DisjointWeights (A p).profile)
    (d : FiniteNonzeroFibers (A p)) {x} (l : WeightedSupport (A p) x) : x ∈ anchors (A p) := by
  obtain ⟨_, h, rfl⟩ := weightedSupport_admissibleSeam a m l
  exact h.finiteFibers_anchor d

section Warp

def interpolates (k : SeamChart P M) (f : ChartChange P) : SeamChart P M :=
  ⟨fun q => k.chart q ∘ f q, k.weight⟩

lemma AdmissibleSeam.interpolates (h : AdmissibleSeam A p k) {f : ChartChange P}
    (s : RegularTransition f p 0)
    (e : ∀ᶠ z in 𝓝 (p, (0 : Plane)), f z.1 (z.2, 0) = (z.2, 0))
    (m : ∀ᶠ z in 𝓝 (p, (0 : PortCoordinates)),
      k.chart z.1 z.2 ∉ Exterior (A z.1).placements → f z.1 z.2 = z.2) :
    AdmissibleSeam A p (interpolates k f) := by

  have fix : f p (axisPoint 0) = 0 := e.self_of_nhds
  have j := OrientedChart.pre (f := k.chart) (fix ▸ h.orientedChart) s
  have lim := s.plot.tendsto_graph
  rw [fix] at lim
  have m' : ∀ᶠ z in 𝓝 (p, (0 : PortCoordinates)),
      k.chart z.1 z.2 ∈ Exterior (A z.1).placements → k.chart z.1 (f z.1 z.2) ∈ Exterior (A z.1).placements := by
    filter_upwards [lim.eventually m, s.plot.eventually_inj s.pos.regular
      (continuous_fst.continuousAt (x := (p, (0 : PortCoordinates)))) lim.snd_nhds
      continuous_snd.continuousAt] with z i y a
    by_contra b
    apply b
    rwa [y (i b)]
  refine ⟨⟨j.plot, j.localDiffeoAt, ?_, ?_, fun b => ?_⟩, j, h.nz⟩
  · filter_upwards [h.seam.cut, e] with z a y
    change k.chart z.1 (f z.1 _) ∈ _
    rwa [y]
  · filter_upwards [lim.eventually (h.orientedChart.near.and h.seam.through),
      s.matchesAxis (W := fun q => (A q).profile) (f := k.chart) (c := k.weight)]
      with _ a b r
    exact b a.1 (a.2 r)
  rcases h.seam.sides b with u|⟨i,v,r,a⟩
  · exact Or.inl ((((halfGerm_inc p b).eventually m').and u).mono fun _ y => y.1 y.2)
  refine Or.inr ⟨i, v, r, a.1, a.2.1, ?_⟩
  filter_upwards [(halfGerm_inc p b).eventually m, a.2.2] with z y c
  exact c.trans (congrArg _ (y (c ▸ (A _).occupy i _)).symm)

structure BasedTransition (p : P) (f : ChartChange P) : Prop where
  plot : PlotAt PortSpace PortSpace f p (0 : PortCoordinates)
  zero : ∀ᶠ q in 𝓝 p, f q 0 = 0

lemma BasedTransition.near {f} (h : BasedTransition p f) : ∀ᶠ q in 𝓝 p, BasedTransition q f := by
  filter_upwards [eventually_eventually h.plot.around, eventually_eventually_nhds.mpr h.zero] with _
    i j
  exact ⟨i.self_of_nhds, j⟩

lemma BasedTransition.res (r : Q ⟶ P) {q f} (h : BasedTransition (r q) f) :
    BasedTransition q (fun q => f (r q)) :=
  ⟨h.plot.reindex r, (tendsto_prismMap r _).eventually h.zero⟩

lemma BasedTransition.lim {f} (h : BasedTransition p f) :
    Tendsto (PlotAt.total (A := PortSpace) (B := PortSpace) f)
      (𝓝 (p, (0 : PortCoordinates))) (𝓝 (p, (0 : PortCoordinates))) := by
  have i := h.plot.tendsto_graph
  rwa [h.zero.self_of_nhds] at i

def interpolateChange (w : P → ℝ) (f : ChartChange P) : ChartChange P :=
  fun q z => mix (w q) z (f q z)

/-- `Interpolates` third chart from first and second. -/
def Interpolates (p : P) (w : P → ℝ) (k g l : SeamChart P M) :=
  ∃ f, BasedTransition p f ∧ BasedTransition p (interpolateChange w f) ∧
    SameGerm p g (interpolates k f) ∧ SameGerm p l (interpolates k (interpolateChange w f))

variable {l : SeamChart P M} {w : P → ℝ}

lemma Interpolates.near (h : Interpolates p w k g l) :
    ∀ᶠ q in 𝓝 p, Interpolates q w k g l := by
  obtain ⟨_, a, b, c, d⟩ := h
  filter_upwards [a.near, b.near, c.near, d.near] with _ a b c d
  exact ⟨_, a, b, c, d⟩

lemma Interpolates.res (r : Q ⟶ P) {q} (h : Interpolates (r q) w k g l) :
    Interpolates q (fun q => w (r q)) (k.res r) (g.res r) (l.res r) := by
  obtain ⟨_, a, b, c, d⟩ := h
  exact ⟨_, a.res r, b.res r, c.res r, d.res r⟩

lemma BasedTransition.sameGerm {f} (h : BasedTransition p f) (e : SameGerm p k g) :
    SameGerm p (interpolates k f) (interpolates g f) :=
  ⟨e.color, h.lim.eventually e.eq⟩

lemma Interpolates.congr {k' g' l'} (h : Interpolates p w k g l)
    (u : SameGerm p k k') (v : SameGerm p g g') (z : SameGerm p l l') :
    Interpolates p w k' g' l' := by
  obtain ⟨_, a, b, c, d⟩ := h
  exact ⟨_, a, b, (v.symm.trans c).trans (a.sameGerm u), (z.symm.trans d).trans (b.sameGerm u)⟩

lemma BasedTransition.center {f} (h : BasedTransition p f) (e : SameGerm p g (interpolates k f)) :
    g.center p = k.center p :=
  e.center.trans (congrArg _ h.zero.self_of_nhds)

lemma Interpolates.centers (h : Interpolates p w k g l) :
    g.center p = k.center p ∧ l.center p = k.center p := by
  obtain ⟨_, a, b, c, d⟩ := h
  exact ⟨a.center c, b.center d⟩

lemma Interpolates.unique {l'} (h : Interpolates p w k g l) (j : Interpolates p w k g l')
    (v : AdmissibleSeam A p k) :
    SameGerm p l l' := by
  obtain ⟨_, a, _, c, d⟩ := h
  obtain ⟨_, e, _, m, n⟩ := j
  refine d.trans (SameGerm.trans ?_ n.symm)
  refine ⟨rfl, ?_⟩
  filter_upwards [(c.symm.trans m).eq,
    v.orientedChart.plot.eventually_inj v.orientedChart.localDiffeoAt continuous_fst.continuousAt
      a.lim.snd_nhds e.lim.snd_nhds] with z r i
  exact congrArg (k.chart z.1) (congrArg (mix (w z.1) z.2) (i r))

lemma Interpolates.left (h : Interpolates p 0 k g l) : SameGerm p l k := by
  obtain ⟨_, _, _, _, d⟩ := h
  exact d.trans ⟨rfl, .of_forall fun _ => congrArg _ (mix_zero ..)⟩

lemma Interpolates.right (h : Interpolates p 1 k g l) : SameGerm p l g := by
  obtain ⟨_, _, _, c, d⟩ := h
  refine d.trans (SameGerm.trans ?_ c.symm)
  exact ⟨rfl, .of_forall fun z => congrArg (k.chart z.1) (mix_one ..)⟩

structure UnitParameter (w : P → ℝ) : Prop where
  plot : PlotScalar w
  unit : ∀ q, w q ∈ Icc 0 1

lemma UnitParameter.res (h : UnitParameter w) (r : Q ⟶ P) : UnitParameter (fun q => w (r q)) :=
  ⟨h.plot.reindex r, fun _ => h.unit _⟩

theorem interpolates_exists [Finite I] (a : ColoredOpPlot A)
    (d : UnitParameter w) (h : AdmissibleSeam A p k) (j : AdmissibleSeam A p g)
    (e : k.center p = g.center p) (e0 : k.center p ∈ anchors (A p)) :
    ∃ l, AdmissibleSeam A p l ∧ Interpolates p w k g l := by
  let x q i := ((a.dom i).realizable.choose q).toColoredTangle
  let W q := (A q).fill (x q)
  have u : ∀ i, ColoredTanglePlot (fun q => x q i) := fun i => (a.dom i).realizable.choose_spec
  have r := h.seam.resolvedTangle a u
  have s := j.seam.resolvedTangle a u
  have col := h.color j e
  rw [← col] at s
  obtain ⟨f, b, z, y⟩ := OrientedChart.into (u := 0) (t := 0) (W := W) (c := k.weight)
    j.orientedChart h.orientedChart s r e
  have lim := b.plot.tendsto_graph
  rw [z] at lim
  have fixed : ∀ᶠ v in 𝓝 (p, (0 : PortCoordinates)), k.chart v.1 v.2 = g.chart v.1 v.2 →
      f v.1 v.2 = v.2 ∧ interpolateChange w f v.1 v.2 = v.2 := by
    filter_upwards [y, h.orientedChart.plot.eventually_inj h.orientedChart.localDiffeoAt
      continuous_fst.continuousAt lim.snd_nhds continuous_snd.continuousAt] with v yv i ov
    have t := i (yv.trans ov.symm)
    exact ⟨t, by rw [interpolateChange, t, mix_sameGerm]⟩
  have edge := (h.edge_eq j a e e0).mp ((tendsto_tip p).eventually fixed)
  have center := (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually edge
  have idt : RegularTransition (fun _ => id) p 0 :=
    RegularTransition.axial (b := id) smoothAt_id (by simp)
  have t : RegularTransition (interpolateChange w f) p 0 :=
    idt.interpolate b (a := fun q _ => w q) (d.plot.use) (d.unit p).1 (d.unit p).2 (by simp)
  refine ⟨interpolates k (interpolateChange w f),
    h.interpolates t (edge.mono fun _ v => v.2) ?_,
    f, ⟨b.plot, center.mono fun _ v => v.1⟩, ⟨t.plot, center.mono fun _ v => v.2⟩,
    ⟨col.symm, y.mono fun _ i => i.symm⟩, .refl⟩
  apply halfGerm_merge (edge.mono fun _ v _ => v.2)
  intro sign
  by_cases c : InExterior A p k.chart sign
  · exact c.mono fun _ i n => (n i).elim
  · filter_upwards [h.halfGerm_eq j a e c, (halfGerm_inc p sign).eventually fixed] with _ r m _
    exact (m r).2

end Warp

variable (A) in

structure SeamSystem where
  has (p : P) (k : SeamChart P M) : Prop
  anchor {p : P} {k : _} : has p k → k.center p ∈ anchors (A p)
  admissibleSeam {p : P} {k : _} : has p k → AdmissibleSeam A p k
  cover {p : P} {x : _} : x ∈ anchors (A p) → ∃ k, has p k ∧ k.center p = x
  near {p : P} {k : _} : has p k → ∀ᶠ q in 𝓝 p, has q k
  congr {p : P} {k g : _} : has p k → SameGerm p k g → has p g
  sameGerm {p : P} {k g : _} : has p k → has p g → k.center p = g.center p → SameGerm p k g

namespace SeamSystem

lemma ext {U V : SeamSystem A}
    (h : ∀ p k, U.has p k → V.has p k) : U = V := by
  have : U.has = V.has := by
    funext p k
    refine propext ⟨h p k, fun w => ?_⟩
    obtain ⟨_, u, e⟩ := U.cover (V.anchor w)
    exact U.congr u (V.sameGerm (h _ _ u) w e)
  cases U; cases V; cases this; rfl

variable (U V : SeamSystem A) (r : Q ⟶ P)

def res : SeamSystem (fun q => A (r q)) where
  has q k := ∃ g, U.has (r q) g ∧ SameGerm q (g.res r) k
  anchor := by
    rintro q k ⟨g, h, e⟩
    exact e.center ▸ U.anchor h
  admissibleSeam := by
    rintro q k ⟨g, h, e⟩
    exact ((U.admissibleSeam h).res r).congr e
  cover := by
    intro q x w
    obtain ⟨_, h, e⟩ := U.cover w

    exact ⟨_, ⟨_, h, .refl⟩, e⟩
  near := by
    rintro q k ⟨g, h, e⟩
    filter_upwards [(tendsto_prismMap r q).eventually (U.near h), e.near] with _ h e
    exact ⟨_, h, e⟩
  congr := by
    rintro _ _ _ ⟨_, h, e⟩ y
    exact ⟨_, h, e.trans y⟩
  sameGerm := by
    rintro _ _ _ ⟨_, h, e⟩ ⟨_, j, w⟩ y
    exact e.symm.trans (((U.sameGerm h j ((e.center.trans y).trans w.center.symm)).res r).trans w)

lemma res_res {N : Topology.Prism} (j : N ⟶ Q) : (U.res r).res j = U.res (j ≫ r) := by
  apply ext
  rintro _ _ ⟨_, ⟨_, h, e⟩, w⟩
  exact ⟨_, h, (e.res j).trans w⟩

lemma res_id : U.res (𝟙 _) = U := by
  apply ext
  rintro _ _ ⟨_, h, e⟩
  exact U.congr h e

variable [Finite I] (a : ColoredOpPlot A) {w : P → ℝ} (d : UnitParameter w)

include a d in
def interpolate : SeamSystem A where
  has p l := AdmissibleSeam A p l ∧ ∃ k g, U.has p k ∧ V.has p g ∧ Interpolates p w k g l
  anchor := by
    rintro _ _ ⟨_, _, _, u, _, y⟩
    exact y.centers.2 ▸ U.anchor u
  admissibleSeam h := h.1
  cover := by
    intro p x m
    obtain ⟨_, u, rfl⟩ := U.cover m
    obtain ⟨_, v, e⟩ := V.cover m
    obtain ⟨_, b, y⟩ := interpolates_exists a d (U.admissibleSeam u) (V.admissibleSeam v) e.symm m
    exact ⟨_, ⟨b, _, _, u, v, y⟩, y.centers.2⟩
  near := by
    rintro _ _ ⟨b, _, _, u, v, y⟩
    filter_upwards [b.near a, U.near u, V.near v, y.near] with _ b u v y
    exact ⟨b, _, _, u, v, y⟩
  congr := by
    rintro _ _ _ ⟨b, _, _, u, v, y⟩ e
    exact ⟨b.congr e, _, _, u, v, y.congr .refl .refl e⟩
  sameGerm := by
    rintro _ _ _ ⟨_, _, _, u, v, y⟩ ⟨_, _, _, h, j, z⟩ e
    have m := (y.centers.2.symm.trans e).trans z.centers.2
    have n := (y.centers.1.trans m).trans z.centers.1.symm
    exact (y.congr (U.sameGerm u h m) (V.sameGerm v j n) .refl).unique z (U.admissibleSeam h)

lemma interpolate_res : (U.interpolate V a d).res r =
    (U.res r).interpolate (V.res r) (a.reindex r) (d.res r) := by
  apply ext
  rintro _ _ ⟨_, ⟨b, _, _, u, v, y⟩, e⟩
  exact ⟨(b.res r).congr e, _, _, ⟨_, u, .refl⟩, ⟨_, v, .refl⟩, (y.res r).congr .refl .refl e⟩

lemma interpolate_zero (e : w = 0) : U.interpolate V a d = U := by
  subst w
  apply ext
  rintro _ _ ⟨_, _, _, u, _, y⟩
  exact U.congr u y.left.symm

lemma interpolate_one (e : w = 1) : U.interpolate V a d = V := by
  subst w
  apply ext
  rintro _ _ ⟨_, _, _, _, v, y⟩
  exact V.congr v y.right.symm

end SeamSystem
end ArcSubdivision

end

end OAI.Geometry.Skein.WeightedTangle
