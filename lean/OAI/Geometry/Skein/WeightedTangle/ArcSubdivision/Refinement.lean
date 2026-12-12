import OAI.Geometry.Skein.WeightedTangle.ArcSubdivision.CutPlacements

/-!
Refinement of arc placements factors each small cut through the larger cut containing it. These
comparisons compose.
-/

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
  {A : ∀ q, RegularOp (t q) (s q)}
  {k g : SeamChart P M}

variable {R : LocalModels}

section Pull

variable {n : ℕ} {X Y Z : Manifold.Collars.OrientedManifold n}

open Manifold.Cutting

variable [Nonempty Y.X]

def factorPlacement (f : Manifold.Collars.OrientedEmbedding X Z)
    (g : Manifold.Collars.OrientedEmbedding Y Z) (h : range f.f ⊆ range g.f) :
    Manifold.Collars.OrientedEmbedding X Y :=
  let l := invFun g.f ∘ f.f
  have e : g.f ∘ l = f.f := funext fun x => invFun_eq (h ⟨x, rfl⟩)
  ⟨l, g.preservesOrientation.of_comp_left g.inj (e ▸ f.preservesOrientation),
      Injective.of_comp (e ▸ f.inj)⟩

lemma factorPlacement_f {f : Manifold.Collars.OrientedEmbedding X Z}
    {g : Manifold.Collars.OrientedEmbedding Y Z} (h : range f.f ⊆ range g.f) (x) :
    g.f ((factorPlacement f g h).f x) = f.f x :=
  invFun_eq (h ⟨x, rfl⟩)

lemma factorPlacement_plot {f : P → Manifold.Collars.OrientedEmbedding X Z}
    {g : P → Manifold.Collars.OrientedEmbedding Y Z}
    (hf : PlacementPiecewiseSmooth f) (hg : PlacementPiecewiseSmooth g) (h : ∀ p, range (f p).f ⊆
        range (g p).f) :
    PlacementPiecewiseSmooth (fun p => factorPlacement (f p) (g p) (h p)) := by
  filter_upwards [hf, hg] with S sf sg z m
  have i := sf.fiber (z := z) m
  obtain ⟨y, e⟩ := h (S.r z.1) ⟨z.2, rfl⟩
  have j := (sg.fiber (z := (z.1, y)) m).of_left
    (g := fun z => invFun (g (S.r z.1)).f z.2)
    (.of_forall fun z => Prod.ext rfl (leftInverse_invFun (g _).inj z.2))

  dsimp only [«over»] at j
  rw [e] at j
  exact (i.comp j).smoothGermWithin

end Pull

structure Finer (D E : Subdivision.CutFamily R A) : Prop where
  slot (i : E.idx.J) : ∃ j, ∀ p : P,
    range ((arcPlacements E).site i p).f ⊆ range ((arcPlacements D).site j p).f
  cutSeam (p : P) (k) : CutSeam D p k → CutSeam E p k

namespace Finer
variable {D E H : Subdivision.CutFamily R A}

lemma refl : Finer D D :=
  ⟨fun i => ⟨i, fun _ => subset_rfl⟩, fun _ _ => id⟩

lemma trans (h : Finer D E) (g : Finer E H) : Finer D H where
  slot i := by
    obtain ⟨j, u⟩ := g.slot i
    obtain ⟨k, v⟩ := h.slot j
    exact ⟨k, fun p => (u p).trans (v p)⟩
  cutSeam p k m := g.cutSeam p k (h.cutSeam p k m)

lemma preserves [Finite I] (h : Finer D E) : seamSystem D = seamSystem E :=
  (seamSystem_eq E (U := seamSystem D) (fun p k m => h.cutSeam p k m.1)).symm

end Finer

lemma mem_exterior_nullaryWire (i : R.Key) (x) : x ∈ Exterior (Subdivision.nullaryWire R i).placements := by
  simp [Exterior]

namespace ArcPlacements
variable {A : ∀ q, ColoredOp (t q) (s q)}
  {D E : ArcPlacements R P M} {j : D.idx.J} {i : E.idx.J}

abbrev sub (D : ArcPlacements R P M) (j) :=
  down fun _ : P => Subdivision.nullaryWire R (D.key j)

lemma DisjointPlacement.weightedSupport (d : D.DisjointPlacement A) {x} :
    WeightedSupport (A p) ((D.site j p).f x) ↔ WeightedSupport (D.sub j p) x := by
  have y (c) : ((D.sub j p).profile c x ≠ 0) ↔ (A p).profile c ((D.site j p).f x) ≠ 0 :=
    (place_here _ _).same (congrFun (d.read j p c) x)
  simp only [WeightedSupport, y]

lemma DisjointPlacement.open (d : D.DisjointPlacement A) {x} (m : x ∈ range (D.site j p).f) :
    ∀ᶠ z in 𝓝 (p, x), z.2 ∈ range (D.site j z.1).f := by
  obtain ⟨y, rfl⟩ := m
  exact ((d.plot j).piecewiseSmoothAt p y).lift (place_here _ _) (.of_forall fun _ => ⟨_, rfl⟩)

lemma DisjointPlacement.free (d : D.DisjointPlacement A) {x} (m : x ∈ D.region p) : free A p x := by
  obtain ⟨_, r⟩ := mem_iUnion.mp m
  exact (d.open r).mono fun _ i => d.exterior _ (mem_iUnion.mpr ⟨_, i⟩)

lemma all_inExterior (h : AdmissibleSeam A p k) (u : free A p (k.center p)) (b) :

    InExterior A p k.chart b :=
  (h.orientedChart.plot.tendsto_graph.comp (halfGerm_inc p b)).eventually u

def post (D : ArcPlacements R P M) (j) (k : SeamChart P (D.chamber j)) : SeamChart P M :=
  ⟨fun q => (D.site j q).f ∘ k.chart q, k.weight⟩

lemma DisjointPlacement.pull (d : D.DisjointPlacement A) (h : AdmissibleSeam A p k)
    (m : k.center p ∈ range (D.site j p).f) :
    ∃ l, AdmissibleSeam (D.sub j) p l ∧ SameGerm p (D.post j l) k := by
  obtain ⟨x, e⟩ := m
  obtain ⟨v, a, _, r⟩ := ((d.plot j).piecewiseSmoothAt p x).inverse (place_here _ _)
  rw [e] at a r
  let l : SeamChart P (D.chamber j) := ⟨fun q => v q ∘ k.chart q, k.weight⟩
  have y : SameGerm p (D.post j l) k := ⟨rfl, h.orientedChart.plot.tendsto_graph.eventually r⟩
  have w := h.congr y.symm
  have b : OrientedChart (D.chamber j).inside l.chart p 0 :=
    ⟨a.comp (A := PortSpace) (B := Inner M) (g := v) (f := k.chart) h.orientedChart.plot,
      ((D.site j p).preservesOrientation.pointwise _).of_comp_left (D.site _ _).inj w.orientedChart.pos⟩
  refine ⟨l, ⟨⟨b.plot, b.localDiffeoAt, .of_forall (fun _ => mem_exterior_nullaryWire _ _), ?_, fun _ =>
    Or.inl (.of_forall fun _ => mem_exterior_nullaryWire _ _)⟩, b, h.nz⟩, y⟩
  filter_upwards [b.plot.smoothGerm, w.seam.through] with z s t _ c
  have m := t (d.exterior _ (D.region_mem ..)) c

  change pullFrame _ _ ((R.wire _).profile c) _ = _
  rw [← d.read]
  erw [s.pullFrame_comp (place_here _ _).smoothAt]
  exact m

def Under (D E : ArcPlacements R P M) (j i) :=
  ∀ q, range (E.site i q).f ⊆ range (D.site j q).f

def child (D E : ArcPlacements R P M) (j) : ArcPlacements R P (D.chamber j) :=
  letI := R.nonempty_interior (D.key j)
  { idx := ⟨{i // D.Under E j i}, inferInstance, fun i => E.key i.val⟩
    site i q := factorPlacement (E.site i.val q) (D.site j q) (i.property q) }

lemma child_site (i : (D.child E j).idx.J) (q x) :
    (D.site j q).f (((D.child E j).site i q).f x) = (E.site i.val q).f x :=
  letI := R.nonempty_interior (D.key j)
  factorPlacement_f (i.property q) x

structure Refines (A : ∀ q, ColoredOp (t q) (s q)) (D E : ArcPlacements R P M) : Prop where
  old : D.Complete A
  new : E.Complete A
  under (i : E.idx.J) : ∃ j, D.Under E j i
  forward (p : P) (k : SeamChart P M) : D.Matched A p k → E.Matched A p k
  backward (p : P) (k : SeamChart P M) :
    E.Matched A p k → k.center p ∉ D.region p → D.Matched A p k

namespace Refines

variable (n : Refines A D E)
include n

lemma hit {x} (m : (E.site i p).f x ∈ range (D.site j p).f) :
    D.Under E j i := by
  obtain ⟨r, h⟩ := n.under i
  obtain rfl : j = r := by_contradiction fun ne =>
    disjoint_left.mp (n.old.disjoint_ranges p ne) m (h p ⟨_, rfl⟩)
  exact h

lemma unique {w} (u : D.Under E j i) (v : D.Under E w i) : j = w :=
  by_contradiction fun ne =>
    disjoint_left.mp (n.old.disjoint_ranges P.point ne)
      (u _ ⟨(R.nonempty_interior _).some, rfl⟩) (v _ ⟨_, rfl⟩)

lemma disjointPlacement : (D.child E j).DisjointPlacement (D.sub j) where
  exterior _ _ _ := mem_exterior_nullaryWire _ _
  disjoint_ranges p i r h := disjoint_left.mpr (by
    rintro _ ⟨x, rfl⟩ ⟨y, e⟩
    exact disjoint_left.mp (n.new.disjoint_ranges p (mt Subtype.ext h))
      ⟨x,rfl⟩ ⟨y,by rw [← child_site i p x,← child_site r p y,e]⟩)
  plot i :=
    letI := R.nonempty_interior (D.key j)
    factorPlacement_plot (n.new.plot i.val) (n.old.plot j) i.property
  read i p c := by
    funext x
    change pullFrame _ _ ((R.wire _).profile c) x = _
    rw [← n.old.read]
    erw [(place_here _ _).smoothAt.pullFrame_comp (place_here _ _).smoothAt]
    rw [show (D.site j p).f ∘ ((D.child E j).site i p).f = _ from funext (child_site i p)]
    exact congrFun (n.new.read i.val p c) x

variable {b : Bool} {d : (R.site (E.key i)).ports}

lemma take_under (h : AdmissibleSeam A p k) (m : k.center p ∈ range (D.site j p).f)
    (t : E.MeetsSeam p k b i d) :
    D.Under E j i := by
  obtain ⟨_, e, x⟩ := ((smallDepth_halfGerm p).eventually (t.2.2.and
    ((h.orientedChart.plot.tendsto_graph.comp (halfGerm_inc p b)).eventually (n.old.open m)))).exists
  dsimp only [Function.comp_apply] at x e
  rw [← e] at x
  exact n.hit x

omit n in
lemma take {l : SeamChart P (D.chamber j)}
    (e : SameGerm p (D.post j l) k)
    (u : D.Under E j i) (t : E.MeetsSeam p k b i d) :
    (D.child E j).MeetsSeam p l b ⟨i, u⟩ d := by
  refine ⟨t.1.trans e.color.symm, t.2.1, ?_⟩
  filter_upwards [t.2.2, e.halfGerm b] with z h y
  apply (D.site _ _).inj
  rw [child_site]
  exact h.trans y.symm

lemma pull (h : E.Matched A p k) (m : k.center p ∈ range (D.site j p).f) :
    ∃ l, (D.child E j).Matched (D.sub j) p l ∧ SameGerm p (D.post j l) k := by
  obtain ⟨_, v, e⟩ := n.old.pull h.admissibleSeam m
  refine ⟨_, ⟨v, fun b _ => ?_⟩, e⟩
  obtain ⟨_, _, t⟩ :=
    h.exists_meeting b (all_inExterior h.admissibleSeam (n.old.free (mem_iUnion.mpr ⟨_, m⟩)) b)
  exact ⟨_, _, take e (n.take_under h.admissibleSeam m t) t⟩

variable {w : (R.site (D.key j)).ports}

lemma match_hold (wt : (E.port i d).weight = (D.port j w).weight)
    (out : (E.port i d).out = (D.port j w).out)
    (eq : ∀ᶠ z in halfGerm p, (E.site i z.1).f ((E.port i d).half z.2) =
      (D.site j z.1).f ((D.port j w).half z.2)) :
    ∃ u, (D.child E j).MatchesPort p (fun _ => D.port j w) ⟨i, u⟩ d := by
  obtain ⟨_, y⟩ := ((smallDepth_halfGerm p).eventually eq).exists
  refine ⟨n.hit ⟨_, y.symm⟩, wt, out, ?_⟩
  filter_upwards [eq] with z h
  apply (D.site _ _).inj
  rw [child_site]
  exact h

lemma match_takes (t : E.MeetsSeam p k b i d) (s : D.MeetsSeam p k b j w) :
    ∃ u, (D.child E j).MatchesPort p (fun _ => D.port j w) ⟨i, u⟩ d :=
  n.match_hold (t.1.trans s.1.symm) (t.2.1.trans s.2.1.symm)
    ((t.2.2.and s.2.2).mono fun _ e => e.1.trans e.2.symm)

lemma match_holds {v} (t : E.MatchesPort p v i d) (s : D.MatchesPort p v j w) :
    ∃ u, (D.child E j).MatchesPort p (fun _ => D.port j w) ⟨i, u⟩ d :=
  n.match_hold (t.1.trans s.1.symm) (t.2.1.trans s.2.1.symm)
    ((t.2.2.and s.2.2).mono fun _ e => e.1.trans e.2.symm)

lemma complete : (D.child E j).Complete (D.sub j) where
  toDisjointPlacement := n.disjointPlacement
  weightedSupport p x h y := by
    have m : (D.site j p).f x ∉ E.region p := by
      intro z
      obtain ⟨i, r, e⟩ := mem_iUnion.mp z
      let c : (D.child E j).idx.J := ⟨i, n.hit ⟨_, e.symm⟩⟩
      exact y (mem_iUnion.mpr ⟨c, r, (D.site j p).inj ((child_site c p _).trans e)⟩)
    obtain ⟨_, b, e⟩ := n.new.weightedSupport _ _ (n.old.toDisjointPlacement.weightedSupport.mpr h) m
    obtain ⟨_, k, w⟩ := n.pull b ⟨_, e.symm⟩
    exact ⟨_, k, (D.site j p).inj (w.center.trans e)⟩
  fill p _ r _ := by
    obtain ⟨w, rfl⟩ := run_get r
    rcases n.old.ends p j w with ⟨_,v,s⟩ | ⟨_,b,h,s⟩
    · obtain ⟨_, _, t⟩ := n.new.fill p _ v (n.old.holds_outsideInputs s)
      obtain ⟨_, y⟩ := n.match_holds t s
      exact ⟨_, _, y⟩
    obtain ⟨_, _, t⟩ := (n.forward p _ h).exists_meeting b (n.old.takes_inExterior s)
    obtain ⟨_, y⟩ := n.match_takes t s
    exact ⟨_, _, y⟩

  ends := by
    rintro p ⟨i, u⟩ d
    rcases n.new.ends p i d with ⟨_,r,t⟩ | ⟨k,b,h,t⟩
    · obtain ⟨_, w, s⟩ := n.old.fill p _ r (n.new.holds_outsideInputs t)
      obtain ⟨v, y⟩ := n.match_holds t s
      obtain rfl := n.unique u v
      exact .inl ⟨_, port_run w, y⟩
    by_cases m : k.center p ∈ D.region p
    · obtain ⟨_, m⟩ := mem_iUnion.mp m
      obtain rfl := n.unique u (n.take_under h.admissibleSeam m t)
      obtain ⟨_, l, e⟩ := n.pull h m
      exact .inr ⟨_, _, l, take e u t⟩
    obtain ⟨_, w, s⟩ := (n.backward p k h m).exists_meeting b (n.new.takes_inExterior t)
    obtain ⟨v, y⟩ := n.match_takes t s
    obtain rfl := n.unique u v
    exact .inl ⟨_, port_run w, y⟩

end Refines

def mark (D : ArcPlacements R P M) (p : P) (j : D.idx.J) : Mark R M :=
  ⟨_, D.site j p⟩

def marks (D : ArcPlacements R P M) (p : P) := range (D.mark p)

lemma mark_child (p : P) (i : (D.child E j).idx.J) :
    Mark.post (D.site j p) ((D.child E j).mark p i) = E.mark p i.val :=
  congrArg (fun f => (⟨_, f⟩ : Mark R M))
    (Manifold.Collars.OrientedEmbedding.ext_fun (funext (child_site i p)))

lemma marks_child (u : ∀ i, ∃ j, D.Under E j i) (p : P) :
    E.marks p = ⋃ j, Mark.post (D.site j p) '' (D.child E j).marks p := by
  ext
  rw [mem_iUnion]
  constructor
  · rintro ⟨i, rfl⟩
    obtain ⟨j, v⟩ := u i
    exact ⟨j, _, ⟨⟨i, v⟩, rfl⟩, mark_child ..⟩
  rintro ⟨_, _, ⟨i, rfl⟩, rfl⟩
  exact ⟨_, (mark_child p i).symm⟩

end ArcPlacements

variable [Finite I]

lemma Finer.narrow {D E : Subdivision.CutFamily R A} (h : Finer D E) :
    (arcPlacements D).Refines (down A) (arcPlacements E) where
  old := perfect D
  new := perfect E
  under := h.slot
  forward p k b :=
    (h.cutSeam _ _ ((cutSeam_lock D).mpr b)).locked

  backward p k b m := by
    obtain ⟨_, n, e⟩ := marked D ((marks_iff D).mpr ⟨b.admissibleSeam.weightedSupport, m⟩)
    exact (n.congr ((h.cutSeam p _ n).sameGerm ((cutSeam_lock E).mpr b) e)).locked

lemma Finer.grows {D E : Subdivision.CutFamily R A} (h : Finer D E) :
    RefinesFamily D E := by
  choose u e using fun j => present (A := fun _ : P => Subdivision.nullaryWire R (D.idx.key j))
    (RegularOpPlot.const _) h.narrow.complete
  refine ⟨u, fun p => ?_⟩
  change (arcPlacements E).marks p = ⋃ j, Mark.post ((arcPlacements D).site j p) ''
    (arcPlacements (u j)).marks p
  simp only [e]
  exact ArcPlacements.marks_child h.slot p

variable {s : WeightedTangle.Site M} {t : ∀ i, WeightedTangle.Site (L i)} {A : RegularOp t s}
  {D E G : Cutting R A}

omit [Finite I] in
private lemma sub_post {Y : Manifold.Collars.CollaredPiece 2}
    (f : Manifold.Collars.OrientedEmbedding Y.inside M.inside) (z : Mark R Y) :
    range (Mark.post f z).2.f ⊆ range f.f := by
  rintro _ ⟨_, rfl⟩
  exact ⟨_, rfl⟩

private def plugs (p : P) (k : SeamChart P M) (b : Bool) (z : Mark R M) :=
  ∃ d, ((R.site z.1).port d).weight = k.weight ∧ ((R.site z.1).port d).out = b ∧
    ∀ᶠ y in halfGerm p, z.2.f (((R.site z.1).port d).half y.2) = k.chart y.1 (inc b y.2)

private lemma plugs_child {b j w}
    (t : (arcPlacements (D.const P)).MeetsSeam p k b j w)
    (u : Layers D) :
    ∃ z ∈ (u j).marks, plugs p k b (Mark.post (D.spot j) z) := by
  obtain ⟨i, d, r⟩ := (perfect ((u j).const P)).fill p _ (port_run w)
    (.of_forall fun _ => mem_exterior_nullaryWire _ _)
  refine ⟨_, ⟨i, rfl⟩, d, r.1.trans t.1, r.2.1.trans t.2.1, ?_⟩
  filter_upwards [t.2.2, r.2.2] with _ e v
  exact (congrArg (D.spot j).f v).trans e

lemma finer_const : Finer (D.const P) (E.const P) ↔ Refine D E := by
  constructor
  · exact fun h => h.grows.pt P.point
  rintro ⟨u, e⟩
  constructor
  · intro i
    have m : (⟨_, E.spot i⟩ : Mark R M) ∈ E.marks := ⟨i, rfl⟩
    rw [e] at m
    obtain ⟨j, z, _, v⟩ := mem_iUnion.mp m
    have h := sub_post (D.spot j) z
    rw [v] at h
    exact ⟨j, fun _ => h⟩
  intro p k h
  apply (cutSeam_lock _).mpr
  refine ⟨h.admissibleSeam, fun b y => ?_⟩
  obtain ⟨j, _, t⟩ := h.locked.exists_meeting b y
  obtain ⟨z, m, r⟩ := plugs_child t u
  obtain ⟨i, v⟩ : Mark.post (D.spot j) z ∈ E.marks :=
    e.ge (mem_iUnion.mpr ⟨j, z, m, rfl⟩)
  rw [← v] at r
  exact ⟨i, r⟩

lemma refine_refl : Refine D D :=
  (finer_const (P := Topology.Prism.unit)).mp .refl

lemma refine_trans (h : Refine D E) (j : Refine E G) : Refine D G :=
  (finer_const (P := Topology.Prism.unit)).mp ((finer_const.mpr h).trans (finer_const.mpr j))

end ArcSubdivision

end

end OAI.Geometry.Skein.WeightedTangle
