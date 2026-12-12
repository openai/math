import OAI.Geometry.Skein.Cylinder.DisjointPlacements
import OAI.Geometry.Skein.WeightedTangle.Grafting

/-!
Sampling an insertion at prescribed inputs constructs a weighted operation. Aggregation recovers its
underlying tangle and commutes with plots.
-/

namespace OAI.Geometry.Skein

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)
open Cylinder (plotFilter act_plotFilter op_plotFilter PlacementPiecewiseSmooth)

variable {I : Type} {L : I → Manifold.Collars.CollaredPiece 2}
  {M : Manifold.Collars.CollaredPiece 2} {P : Topology.Prism}

namespace PhasedTangle
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {D : Set E}
variable {h : EnhancedSewing.PhaseMode} {t : D → ∀ i, Background h (L i)} {s : D → Background h M}
variable {A : ∀ p, Insertion (t p) (s p)}

lemma InsertionPlot.slot (hA : InsertionPlot A) (i : I) :
    PlacementPiecewiseSmooth (fun p => (A p).placements i) :=
  (op_plotFilter.mp hA).mono fun _ hp => hp.smooth i

lemma InsertionPlot.insertionSample [Finite I] (slot : ∀ i, PlacementPiecewiseSmooth
      (fun p => (A p).placements i))
    (x : ∀ p i, DecoratedTangle (t p i)) (a : ∀ i, DecoratedTanglePlot (fun p => x p i))
    (z : DecoratedTanglePlot (fun p => (A p).insert (x p))) :
    InsertionPlot A := by
  apply op_plotFilter.mpr
  filter_upwards [eventually_all.mpr slot, eventually_all.mpr (fun i => act_plotFilter.mp (a i)),
    act_plotFilter.mp z] with p hp hx hz
  exact InsertionSmooth.familyOn hp _ hx hz

lemma InsertionSample.plot [Finite I] {S : ∀ p, InsertionSample (t p) (s p)}
    (slot : ∀ i, PlacementPiecewiseSmooth (fun p => (S p).placements i))
    (a : ∀ i, DecoratedTanglePlot (fun p => (S p).inputs i))
    (z : DecoratedTanglePlot (fun p => (S p).output)) : InsertionPlot
      (fun p => (S p).insertion) := by
  apply InsertionPlot.insertionSample slot (fun p => (S p).inputs) a
  simpa only [InsertionSample.insert_inputs]

end PhasedTangle

namespace Cylinder
open WeightedTangle

variable {n : ℕ} {A B : Manifold.Collars.OrientedManifold n}
  {f : P → Manifold.Collars.OrientedEmbedding A B}

lemma PlacementPiecewiseSmooth.piecewiseSmoothAt (h : PlacementPiecewiseSmooth f) (p : P) (x) :
    PlotAt A.toOpenManifold B.toOpenManifold (fun q => (f q).f) p x := by
  filter_upwards [plotFilter_iff.mp h] with t ht
  intro hp
  obtain ⟨ρ, e⟩ := exists_retract t.cell.nonempty
  obtain ⟨g, sg, hg⟩ := ht _ (plotFilter_std e) (p.val, x) hp
  refine ⟨_, sg, ?_⟩
  filter_upwards [(PlotAt.pv (A := A.toOpenManifold)).eventually <|
    eventually_nhdsWithin_iff.mp hg] with y hy
  intro k
  have z := hy k
  change _ = (f (t.i _)).f _ at z
  rw [fixPiece t e y.1 k] at z
  exact z

end Cylinder

namespace WeightedTangle

variable {t : P → ∀ i, WeightedTangle.Site (L i)} {s : P → WeightedTangle.Site M}

lemma ColoredOpPlot.place {A : ∀ p, ColoredOp (t p) (s p)} (h : ColoredOpPlot A) (i) :
    PlacementPiecewiseSmooth (fun p => (A p).placements i) := by
  simpa only [ColoredOp.placements_eq] using (h.fiber 0).slot i

lemma ColoredOpPlot.seed [Finite I] {A : ∀ p, ColoredOp (t p) (s p)}
    (dom : ∀ i, SitePlot (fun p => t p i)) (cod : SitePlot s)
    (slot : ∀ i, PlacementPiecewiseSmooth (fun p => (A p).placements i))
    (x : ∀ p i, ColoredTangle (t p i))
    (a : ∀ i, ColoredTanglePlot (fun p => x p i))
    (z : ColoredTanglePlot (fun p => (A p).regularOp (x p)))
    (clear : ∀ p, MatchedPorts A p) : ColoredOpPlot A where
  dom := dom
  cod := cod
  clear := clear
  fiber c := InsertionPlot.insertionSample (by simp only [ColoredOp.placements_eq]; exact slot)
    (fun p i => (x p i).fiber c) (fun i => (a i).1 c) (z.1 c)
  uniformlyFiniteWeights := by
    change ∀ᶠ c in cofinite, (fun p => (A p).profile c) = 0
    filter_upwards [z.2.zero] with c hc
    funext p y
    by_cases h : y ∈ Exterior (A p).placements
    · exact ((A p).exterior (x p) c h).symm.trans (congrFun (hc p) y)
    exact (A p).erased c h

section

variable {t : ∀ i, WeightedTangle.Site (L i)} {s : WeightedTangle.Site M}

structure Sample (t : ∀ i, WeightedTangle.Site (L i)) (s : WeightedTangle.Site M) where
  e : Slots L M
  disjoint_ranges : Pairwise fun i j => Disjoint (range (e i).f) (range (e j).f)
  nondegenerateInputs (i) : Nonempty (L i).inside.X ∨ (IsEmpty M.inside.X ∧ Subsingleton I)
  x : ∀ i, ColoredTangle (t i)
  z : ColoredTangle s
  read (i c) : pullFrame (Inner (L i)) (e i).f (z.profile c) = (x i).profile c

namespace Sample
variable [Finite I] (g : Sample t s)

def seed (c) : InsertionSample (fun i => (t i).fiber c) (s.fiber c) :=
  ⟨g.e, g.disjoint_ranges, fun i => (g.x i).fiber c, g.z.fiber c, fun i => g.read i c⟩

def coloredOp : ColoredOp t s where
  placements := g.e
  nondegenerateInputs := g.nondegenerateInputs
  fiber c := (g.seed c).insertion
  placements_eq _ := rfl
  profile c := (Exterior g.e).indicator (g.z.profile c)
  out c y := by
    funext x
    by_cases h : x ∈ Exterior g.e
    · rw [indicator_of_mem h, indicator_of_mem h]
      have e := (g.seed c).insertion.insert_eq_off y (g.seed c).inputs h
      rw [(g.seed c).insert_inputs] at e
      exact congrArg Fiber.frame e
    simp only [indicator_of_notMem h]
  finiteWeights := by
    change ∀ᶠ c in cofinite, _ = 0
    filter_upwards [eventually_zero g.z.finiteWeights] with c hc
    change g.z.profile c = 0 at hc
    rw [hc, indicator_zero']

lemma hit : g.coloredOp.regularOp g.x = g.z := by
  suffices ∀ b : ColoredTangle s, b.fiber = g.z.fiber → b = g.z from
    this _ (funext fun c => (g.seed c).insert_inputs)
  generalize g.z = c
  rintro ⟨_, _⟩; cases c; rintro rfl; rfl

end Sample
end

lemma Sample.plot [Finite I] {g : ∀ p, Sample (t p) (s p)}
    (dom : ∀ i, SitePlot (fun p => t p i)) (cod : SitePlot s)
    (slot : ∀ i, PlacementPiecewiseSmooth (fun p => (g p).e i))
    (x : ∀ i, ColoredTanglePlot (fun p => (g p).x i))
    (z : ColoredTanglePlot (fun p => (g p).z))
    (clear : ∀ p, MatchedPorts (fun q => (g q).coloredOp) p) :
    ColoredOpPlot (fun q => (g q).coloredOp) :=
  ColoredOpPlot.seed dom cod slot (fun p => (g p).x) x (by simpa only [Sample.hit]) clear

variable {n : ℕ} {T : OpenManifold n} {d : Set T.X}

lemma boundaryFrame_blank {t : WeightedTangle.Boundary M} {a : DecoratedTangle t}
    (h : frame a = 0) :
    BoundaryFrame t = 0 := by
  funext x
  obtain ⟨δ, hδ⟩ := a.collar
  obtain ⟨r, hr, hr'⟩ := exists_between δ.property.1
  let y : M.bd.X × OpenUnit := (x, ⟨r, hr, hr'.trans δ.property.2⟩)
  suffices pullFrame (CollarDomain M) Prod.fst (BoundaryFrame t) y =
      pullFrame (CollarDomain M) Prod.fst (0 : Frame M.bd) y from
    (cancel_d (by rw [d_fst]; exact fun v => ⟨(v, 0), rfl⟩)).mp this
  refine (MatchesBoundary.sep.mp (hδ y hr')).1.symm.trans ?_
  change pullFrame (CollarDomain M) M.body.innerCollar (frame a) y = _
  rw [h, pullFrame_zero, pullFrame_zero]

lemma plot_blank {t : T.X → WeightedTangle.Boundary M} {a : ∀ x, DecoratedTangle (t x)}
    (h : ∀ x, frame (a x) = 0) : DecoratedTangleFamilyOn T d a := by
  apply DecoratedTangleFamilyOn.of_unphased
  suffices ProperFamily T M d (fun x => BoundaryFrame (t x)) (fun x => frame (a x)) from this
  have hd : ∀ x, BoundaryFrame (t x) = 0 := fun x => boundaryFrame_blank (h x)
  rw [funext hd, funext h]
  refine ⟨⟨fun _ _ => regularFamilyAt_zero, ∅, isCompact_empty, fun _ _ _ hx => (hx rfl).elim⟩,
    fun _ _ => regularFamilyAt_zero, ⟨∅,isCompact_empty,?_⟩, ⟨⟨1/2,by norm_num⟩, fun _ _ _ _ => rfl⟩⟩
  rintro _ _ _ ⟨_, hx, _⟩; exact (hx rfl).elim

section

variable {X Y : Type} {A B : Type} [AddCommMonoid A] [AddCommMonoid B]

open scoped Classical in
def gather (w : ℝ → X → A) (x : X) : A :=
  if h : ∃ c, w c x ≠ 0 then w h.choose x else 0

variable {w : ℝ → X → A} {v : X → A}

lemma DisjointWeights.mergesWeights (h : DisjointWeights w) : MergesWeights w (gather w) where
  disjointWeights := h
  any x c e := by
    have u : ∃ c, w c x ≠ 0 := ⟨_, e⟩
    rw [gather, dite_eq_left u, h _ _ _ u.choose_spec e]
  none _ a := dite_eq_right (by simpa)

lemma MergesWeights.eq (h : MergesWeights w v) : v = gather w := by
  funext x
  by_cases k : ∃ c, w c x ≠ 0
  · rw [gather, dite_eq_left k]; exact h.any _ _ k.choose_spec
  rw [gather, dite_eq_right k]; exact h.none _ (by simpa using k)

lemma MergesWeights.hit (h : MergesWeights w v) (x : X) :
    ∃ c, ∀ e, e ≠ c → w e x = 0 := by
  by_cases k : ∃ c, w c x ≠ 0
  · exact ⟨_, fun _ g => by_contradiction fun b => g (h.disjointWeights _ _ _ b k.choose_spec)⟩
  exact ⟨0, fun _ _ => by_contradiction fun b => k ⟨_, b⟩⟩

lemma MergesWeights.only (h : MergesWeights w v) {x c} (e : ∀ d, d ≠ c → w d x = 0) :
    v x = w c x := by
  by_cases k : w c x = 0
  · exact (h.none _ fun d => (eq_or_ne d c).elim (fun j => j ▸ k) (e d)).trans k.symm
  exact h.any _ _ k

lemma MergesWeights.map (h : MergesWeights w v) (f : Y → X) (g : Y → A → B) (g0 : ∀ y, g y 0 = 0) :
    MergesWeights (fun c y => g y (w c (f y))) (fun y => g y (v (f y))) where
  disjointWeights _ _ y h1 h2 := h.disjointWeights _ _ _ (fun e => h1 ((congrArg (g y) e).trans (g0 y)))
    (fun e => h2 ((congrArg (g y) e).trans (g0 y)))
  any y _ k := congrArg _ (h.any _ _ (fun e => k ((congrArg (g y) e).trans (g0 y))))
  none y k := by
    obtain ⟨c, r⟩ := h.hit (f y)
    exact (congrArg _ (h.only r)).trans (k _)

lemma MergesWeights.point {z : ℝ → Y → A} {u : Y → A} (h : MergesWeights w v)
    (g : MergesWeights z u)
    {x y} (k : ∀ c, w c x = z c y) : v x = u y := by
  obtain ⟨c, r⟩ := h.hit x
  rw [h.only r, g.only (c := c) (fun d e => (k d).symm.trans (r d e)), k]

end

lemma MergesWeights.back' {m} {A : OpenManifold m} {w : ℝ → Frame A} {v : Frame A}
    (h : MergesWeights w v)
    (f : T.X → A.X) : MergesWeights (fun c => pullFrame T f (w c)) (pullFrame T f v) :=
  h.map f (fun x p => p.comp (derivAt T A f x)) (fun _ => rfl)

section
variable {t : T.X → ℝ → WeightedTangle.Boundary M} {s : T.X → WeightedTangle.Boundary M}

private lemma aggregate (S : BackgroundFamilyOn T d s)
    (edgeC : ∀ p, MergesWeights (fun c => BoundaryFrame (t p c)) (BoundaryFrame (s p)))
    {a : ∀ p c, DecoratedTangle (t p c)}
    (A : ∀ c, DecoratedTangleFamilyOn T d (fun p => a p c))
    (few : UniformlyFiniteWeights (fun p c => frame (a p c)))
    {v : T.X → Frame (Inner M)} (h : ∀ p, MergesWeights (fun c => frame (a p c)) (v p)) :
    ProperFamily T M d (fun p => BoundaryFrame (s p)) v := by
  refine ⟨S.boundary.spots, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨c, r⟩ := (h z.1).hit z.2
    apply ((A c).undecorated.inner z hz).congr
    have F : ∀ᶠ y in fiberNhds d z, ∀ i, i ≠ c → frame (a y.1 i) y.2 = 0 := by
      refine eventually_forall_of_cofinite (few.zero.mono fun i e y _ => congrFun (e y.1) _)
        fun i => ?_
      by_cases k : i ≠ c
      · exact (((A i).undecorated.inner z hz).off hz (fun m => m (r i k))).mono fun _ g
          _ => not_not.mp g
      exact .of_forall fun _ g => (k g).elim
    exact F.mono fun y e => ((h _).only e).symm

  · have F : ∀ᶠ x in atInfinity M, ∀ i, ∀ p ∈ d, frame (a p i) x = 0 :=
      eventually_forall_of_cofinite (few.zero.mono fun _ e x p _ => congrFun (e p) x)
        (fun i => (A i).trivialAtInfinity.mono fun _ k _ hp => congrArg Fiber.frame (k _ hp))
    obtain ⟨_, hK, o⟩ := (eventually_atInfinity ..).mp F
    refine ⟨_, hK, ?_⟩
    rintro p hp _ ⟨x, hx, rfl⟩
    exact by_contradiction fun e => hx ((h p).none _ fun i => o x e i p hp)
  · have F :
        ∀ᶠ x in nearBoundary M, ∀ i, ∀ p ∈ d, pullFrame (CollarDomain M) M.body.innerCollar
          (frame (a p i)) x =
        pullFrame (CollarDomain M) Prod.fst (BoundaryFrame (t p i)) x := by
      apply eventually_forall_of_cofinite
      swap; exact fun i => (A i).collar.mono fun _ k p hp => (MatchesBoundary.sep.mp (k p hp)).1
      filter_upwards [few.zero] with i e
      intro x p _
      rw [e p, boundaryFrame_blank (e p), pullFrame_zero, pullFrame_zero]
    obtain ⟨δ, hδ⟩ := F
    exact ⟨δ, fun p hp x hx => ((h p).back' _).point ((edgeC p).back' _)
      (fun i => hδ x hx i p hp)⟩

end

def aggregateAct {t : ℝ → WeightedTangle.Boundary M} {s : WeightedTangle.Boundary M}
    (edgeC : MergesWeights (fun c => BoundaryFrame (t c)) (BoundaryFrame s)) (a : ∀ c,
        DecoratedTangle (t c))
    (thin : FiniteWeights (fun c => frame (a c)))
    {v : Frame (Inner M)} (h : MergesWeights (fun c => frame (a c)) v) : DecoratedTangle s :=
  let pf := aggregate (T := LineM) (d := univ) (.const s) (fun _ => edgeC)
    (fun c => .const (a c)) (thin.const _) (fun _ => h)
  unphasedDecoratedTangle s (ofRegularFrameAt (w := v)
    (fun x => (pf.inner (0, x) trivial).slice trivial)
    (by
      obtain ⟨δ, hδ⟩ := pf.collar; exact ⟨δ, hδ 0 trivial⟩)
    (by
      obtain ⟨_, k, e⟩ := pf.compact; exact ⟨_, k, e 0 trivial⟩))

theorem aggregatePlot {t : P → ℝ → WeightedTangle.Boundary M} {s : P → WeightedTangle.Boundary M}
    (S : BackgroundPlot s) (edgeC : ∀ p, MergesWeights (fun c => BoundaryFrame (t p c))
        (BoundaryFrame (s p)))
    {a : ∀ p c, DecoratedTangle (t p c)}
    (A : ∀ c, DecoratedTanglePlot (fun p => a p c))
    (few : UniformlyFiniteWeights (fun p c => frame (a p c)))
    {v : ∀ p, DecoratedTangle (s p)} (h : ∀ p, MergesWeights (fun c => frame (a p c))
        (frame (v p))) :
    DecoratedTanglePlot v := by
  have hs :
      ∀ᶠ q in Topology.AffinePlot.cover P.s, ∀ i, DecoratedTangleFamily (vec P.E)
        (fun x => a (q.i x) i) :=
    eventually_forall_of_cofinite (few.zero.mono fun _ e _ _ _ => plot_blank (fun _ => e _)) A

  unfold DecoratedTanglePlot
  filter_upwards [S, hs] with q hq qa
  intro ρ e
  exact .of_unphased (aggregate (hq ρ e) (fun _ => edgeC _) (fun i => qa i ρ e)
    (few.reindex (fun p => q.i (ρ p))) (fun _ => h _))

def RegularTangle.all {s : WeightedTangle.Site M} (a : RegularTangle s) :
    DecoratedTangle s.boundary :=
  aggregateAct s.mergesWeights a.fiber a.finiteWeights a.disjointWeights.mergesWeights

lemma RegularTangle.mergesWeights {s : WeightedTangle.Site M} (a : RegularTangle s) :
    MergesWeights a.profile (frame a.all) :=
  a.disjointWeights.mergesWeights

lemma RegularTanglePlot.all {a : ∀ p, RegularTangle (s p)} (h : RegularTanglePlot a)
    (hs : SitePlot s) :
    DecoratedTanglePlot (fun p => (a p).all) :=
  aggregatePlot hs.sig (fun p => (s p).mergesWeights) h.1 h.2 (fun p => (a p).mergesWeights)

namespace RegularOp
variable [Finite I] {t : ∀ i, WeightedTangle.Site (L i)} {s : WeightedTangle.Site M}
variable (A : RegularOp t s)

def filled (x : ∀ i, RegularTangle (t i)) : RegularTangle s where
  toColoredTangle := A.regularOp (fun i => (x i).toColoredTangle)
  disjointWeights := A.toColoredOp.disjointWeights _ A.disjointWeights (fun i => (x i).disjointWeights)

def gatherSeed (x : ∀ i, RegularTangle (t i)) :
    InsertionSample (fun i => (t i).boundary) s.boundary where
  placements := A.placements
  disjoint_ranges := A.placements_eq 0 ▸ (A.fiber 0).disjoint_ranges
  inputs i := (x i).all
  output := (A.filled x).all
  frame i := funext fun z =>
    ((A.filled x).mergesWeights.back' (A.placements i).f).point (x i).mergesWeights
      (fun c => congrFun (A.see i _ c) z)

def pack : Insertion (fun i => (t i).boundary) s.boundary :=
  (A.gatherSeed (fun i => (t i).exists_regularTangle.some)).insertion

lemma pack_e : A.pack.placements = A.placements := rfl

lemma pack_exterior (x : ∀ i, DecoratedTangle (t i).boundary) {y} (hy : y ∈ Exterior A.placements) :
    frame (A.pack.insert x) y = gather A.profile y := by
  let z i := (t i).exists_regularTangle.some
  have h : A.pack.insert (fun i => (z i).all) = (A.filled z).all := (A.gatherSeed z).insert_inputs
  have e := A.pack.insert_eq_off x (fun i => (z i).all) hy
  rw [h] at e
  exact (congrArg Fiber.frame e).trans ((A.filled z).mergesWeights.point
      A.disjointWeights.mergesWeights
    (fun c => A.exterior _ c hy))

lemma pack_act (x : ∀ i, RegularTangle (t i)) :
    A.pack.insert (fun i => (x i).all) = (A.filled x).all := by
  apply DecoratedTangle.unphased_ext
  apply tangle_ext
  apply GaugedPlacements.frame_unique (A := A.pack.interiorPlacements)
  · intro i
    exact (congrArg Field.frame (A.pack.pull_insert _ i)).trans ((A.gatherSeed x).frame i).symm
  exact fun _ hy => (A.pack_exterior _ hy).trans ((A.filled x).mergesWeights.point
      A.disjointWeights.mergesWeights
    (fun c => A.exterior _ c hy)).symm

lemma pack_graft
    {J : I → Type} {K : Type} {R : K → Manifold.Collars.CollaredPiece 2} {r : ∀ i, J i → K}
    [∀ i, Finite (J i)] [Finite K]
    (u : ∀ k, WeightedTangle.Site (R k)) (hr : InputPartition r)
    (B : ∀ i, RegularOp (fun j => u (r i j)) (t i)) :
    (A.graft u hr B).pack = A.pack.subst _ hr (fun i => (B i).pack) := by
  let x k := (u k).exists_regularTangle.some
  refine Insertion.insertionSample_ext ?_ (fun k => (x k).all) ?_
  · rw [pack_e]
    funext k
    obtain ⟨i, j, rfl⟩ := hr.cover k
    rw [Insertion.placements_subst]
    exact Manifold.Collars.OrientedEmbedding.ext_fun
      (funext (A.nested u hr (fun i => (B i).toColoredOp) i j))
  rw [pack_act]
  change _ = A.pack.insert (fun i => (B i).pack.insert (fun j => (x (r i j)).all))
  rw [funext (fun i => (B i).pack_act (fun j => x (r i j))), pack_act]
  rfl

end RegularOp

lemma RegularOpPlot.filled [Finite I] {A : ∀ p, RegularOp (t p) (s p)} (h : RegularOpPlot A)
    (x : ∀ p i, RegularTangle (t p i)) (hx : ∀ i, RegularTanglePlot (fun p => x p i)) :
    RegularTanglePlot (fun p => (A p).filled (x p)) :=
  ColoredOpPlot.regularOp h hx

lemma RegularOpPlot.pack [Finite I] {A : ∀ p, RegularOp (t p) (s p)} (h : RegularOpPlot A) :
    InsertionPlot (fun p => (A p).pack) := by
  choose x hx using fun i => (h.dom i).realizable
  refine InsertionPlot.insertionSample (fun i => ColoredOpPlot.place h i) (fun p i => (x i p).all)
    (fun i => (hx i).all (h.dom i)) ?_
  simp_rw [RegularOp.pack_act _ (fun i => x i _)]
  exact (h.filled _ hx).all h.cod

lemma RegularOp.pack_null [IsEmpty I] {s : WeightedTangle.Site M}
    (t : ∀ i, WeightedTangle.Site (L i)) (x : RegularTangle s) :
    (RegularOp.null t x).pack = Insertion.null _ x.all :=
  Insertion.insertionSample_ext (funext (fun i => isEmptyElim i)) _
    ((RegularOp.null t x).pack_act (fun i => isEmptyElim i))

lemma RegularOp.pack_var [Subsingleton I] (t : ∀ i, WeightedTangle.Site (L i)) (i : I) :
    (RegularOp.var t i).pack = Insertion.unit _ i := by
  refine Insertion.insertionSample_ext ?_ _ ((RegularOp.var t i).pack_act
      (fun j => (t j).exists_regularTangle.some))
  rfl

abbrev emptyBoundary (M : Manifold.Collars.CollaredPiece 2) : WeightedTangle.Boundary M :=
  site (EnhancedSewing.nil .bare M)

abbrev emptyTangle (M : Manifold.Collars.CollaredPiece 2) : DecoratedTangle (emptyBoundary M) :=
  decoratedTangle EnhancedSewing.emptyTangle

lemma emptyTangle_blank (M : Manifold.Collars.CollaredPiece 2) :
    frame (WeightedTangle.emptyTangle M) = 0 := rfl

lemma emptyTangle_boundaryFrame (M : Manifold.Collars.CollaredPiece 2) :
    BoundaryFrame (emptyBoundary M) = 0 :=
  boundaryFrame_blank (emptyTangle_blank M)

namespace BinaryFunctor

abbrev Both (M : Manifold.Collars.CollaredPiece 2) :=
  Σ s : WeightedTangle.Boundary M, DecoratedTangle s

open scoped Classical in
def two {X : Type*} (a b o : X) (c : ℝ) : X :=
  if c = 0 then a else if c = 1 then b else o

lemma law {X : Type*} {Y A : Type} [AddCommMonoid A] (a b o : X) (v : X → Y → A)
    (vo : v o = 0) (d : Disjoint (_root_.Function.support (v a)) (_root_.Function.support (v b))) :
    FiniteWeights (fun c => v (two a b o c)) ∧ MergesWeights (fun c => v (two a b o c))
      (v a + v b) := by
  have supportTwo (c y) (h : v (two a b o c) y ≠ 0) :
      (c = 0 ∧ v a y ≠ 0) ∨ (c = 1 ∧ v b y ≠ 0) := by
    unfold two at h
    split_ifs at h with h0 h1
    · exact .inl ⟨h0, h⟩
    · exact .inr ⟨h1, h⟩
    · exact (h (congrFun vo y)).elim
  constructor
  · change ∀ᶠ c in cofinite, _ = 0
    filter_upwards [eventually_cofinite_ne (0 : ℝ), eventually_cofinite_ne (1 : ℝ)] with c c0 c1
    rwa [two, ite_eq_right c0, ite_eq_right c1]

  · constructor
    · intro c e y h k
      rcases supportTwo c y h with ⟨rfl,u⟩ | ⟨rfl,u⟩ <;>
        rcases supportTwo e y k with ⟨rfl,w⟩ | ⟨rfl,w⟩
      · rfl
      · exact (disjoint_left.mp d u w).elim
      · exact (disjoint_left.mp d w u).elim
      · rfl
    · intro y c h
      rcases supportTwo c y h with ⟨rfl,u⟩ | ⟨rfl,u⟩
      · have : v b y = 0 := by_contradiction fun k => disjoint_left.mp d u k
        simp [this, two]
      · have : v a y = 0 := by_contradiction fun k => disjoint_left.mp d k u
        simp [this, two]
    · intro y h
      have a0 : v a y = 0 := by simpa [two] using h 0
      have b0 : v b y = 0 := by simpa [two] using h 1
      simp [a0, b0]

section
variable {s : WeightedTangle.Boundary M} (a : DecoratedTangle s)
  (b : DecoratedTangle (emptyBoundary M))

abbrev pairSites (c : ℝ) : Both M := two ⟨_, a⟩ ⟨_, b⟩ ⟨_, WeightedTangle.emptyTangle M⟩ c

lemma boundaryFrame :
    MergesWeights (fun c => BoundaryFrame (pairSites a b c).1) (BoundaryFrame s) := by
  have d : Disjoint (TangleCategory.support (BoundaryFrame s)) (TangleCategory.support (BoundaryFrame (emptyBoundary M))) := by
    rw [emptyTangle_boundaryFrame]
    exact Set.disjoint_left.mpr fun _ _ h => h rfl
  have :=
    law (X := Both M) ⟨_, a⟩ ⟨_, b⟩ ⟨_, WeightedTangle.emptyTangle M⟩ (fun z => BoundaryFrame z.1)
      (emptyTangle_boundaryFrame M) d
  exact (show BoundaryFrame s + BoundaryFrame (emptyBoundary M) =
      BoundaryFrame s by rw [emptyTangle_boundaryFrame, add_zero]) ▸ this.2

variable (dis : Disjoint (TangleCategory.support (frame a)) (TangleCategory.support (frame b)))

include dis in
lemma resolvedTangle :
    FiniteWeights (fun c => frame (pairSites a b c).2) ∧
    MergesWeights (fun c => frame (pairSites a b c).2) (frame a + frame b) :=
  law (X := Both M) ⟨_, a⟩ ⟨_, b⟩ ⟨_, WeightedTangle.emptyTangle M⟩ (fun z => frame z.2) rfl dis

def join : DecoratedTangle s :=
  aggregateAct (boundaryFrame a b) (fun c => (pairSites a b c).2) (resolvedTangle a b dis).1
    (resolvedTangle a b dis).2

end

lemma join_plot {s : P → WeightedTangle.Boundary M} {a : ∀ p, DecoratedTangle (s p)}
    {b : P → DecoratedTangle (emptyBoundary M)}
    (dis : ∀ p, Disjoint (TangleCategory.support (frame (a p))) (TangleCategory.support (frame (b p))))
      (x : DecoratedTanglePlot a) (y : DecoratedTanglePlot b) :
    DecoratedTanglePlot (fun p => join (a p) (b p) (dis p)) := by
  apply aggregatePlot x.background (fun p => boundaryFrame (a p) (b p))
    (a := fun p c => (pairSites (a p) (b p) c).2) _ _ (fun p => (resolvedTangle (a p) (b p) (dis p)).2)
  · intro c
    let ok (f : P → Both M) := DecoratedTanglePlot (fun p => (f p).2)
    change ok (fun p => pairSites (a p) (b p) c)
    unfold pairSites two
    split_ifs
    · exact x
    · exact y
    · exact DecoratedTanglePlot.const _
  · change ∀ᶠ c in cofinite, _ = 0
    filter_upwards [eventually_cofinite_ne (0 : ℝ), eventually_cofinite_ne (1 : ℝ)] with c c0 c1
    funext p
    rw [pairSites, two, ite_eq_right c0, ite_eq_right c1]
    rfl

end BinaryFunctor

end WeightedTangle

end

end OAI.Geometry.Skein
