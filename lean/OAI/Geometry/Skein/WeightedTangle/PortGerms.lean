import OAI.Geometry.Manifold.Cutting.GlueOrientations
import OAI.Geometry.Skein.WeightedTangle.Basic

/-!
Passage through an input collar is described by a germ along its weighted axis. Reversal preserves
port matching and the plot conditions.
-/

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)
set_option genInjectivity false

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

abbrev HalfCollar := Plane × OpenUnit

abbrev HalfSpace := (Manifold.Collars.euclidean 2).toOpenManifold.prod openUnitInterval

def boundaryAxis (wt c : ℝ) : Frame (Manifold.Collars.euclidean 2).toOpenManifold :=
  ({0} : Set Plane).indicator (fun _ => if wt = c then .id ℝ Plane else 0)

lemma followed {m n k} {A : OpenManifold m} {B : OpenManifold n} {C : OpenManifold k}
    {x} {f} {g} (h : LocalDiffeoAt A B f x) (i : LocalDiffeoAt B C g (f x)) :
      LocalDiffeoAt A C (g ∘ f) x :=
  i.comp h

lemma inc_here (b : Bool) (x) : LocalDiffeoAt HalfSpace PortSpace (inc b) x := by
  have d : LocalDiffeoAt openUnitInterval LineM (fun z => z.val) x.2 := localDiffeo_val 0 1 _
  have dx := localDiffeoAt_id (A := (Manifold.Collars.euclidean 2).toOpenManifold) (x := x.1)
  cases b
  · exact dx.prod d
  · let g : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.neg ℝ
    have k : LocalDiffeoAt LineM LineM g x.2.val :=
      g.toDiffeomorph.isLocalDiffeomorph _
    exact dx.prod (followed d k)

lemma weightedAxis_eq (c d) :
    weightedAxis c d = pullFrame PortSpace Prod.fst (boundaryAxis c d) := by
  funext x
  rw [pullFrame_fst]
  unfold weightedAxis boundaryAxis axis
  by_cases h : x.1 = 0 <;> split_ifs <;> simp [h]; rfl

lemma weightedAxis_inc (b c d) (x : HalfCollar) :
    pullFrame HalfSpace (B := PortSpace) (inc b) (weightedAxis c d) x = pullFrame HalfSpace Prod.fst
      (boundaryAxis c d) x := by
  rw [weightedAxis_eq]; exact (inc_here b x).smoothAt.pullFrame_comp smoothAt_fst _

lemma halfGerm_param (p : P) : Tendsto Prod.fst (halfGerm p) (𝓝 p) := tendsto_fst

lemma halfGerm_port (p : P) : Tendsto (fun y => (y.1, y.2.1)) (halfGerm p) (𝓝 (p, (0 : Plane))) :=
  (halfGerm_param p).prodMk_nhds (tendsto_fst.comp tendsto_snd)

lemma halfGerm_zero (p : P) : Tendsto (fun y => y.2.2.val) (halfGerm p) (𝓝 (0 : ℝ)) :=
  tendsto_comap.comp (tendsto_snd.comp tendsto_snd)

lemma halfGerm_inc (p : P) (b : Bool) :
    Tendsto (fun y => (y.1, inc b y.2)) (halfGerm p) (𝓝 (p, (0 : PortCoordinates))) := by
  have h : Tendsto (fun y => y.2.1) (halfGerm p) (𝓝 (0 : Plane)) :=
    tendsto_fst.comp tendsto_snd
  cases b
  · exact (halfGerm_param p).prodMk_nhds (h.prodMk_nhds (halfGerm_zero p))
  · exact (halfGerm_param p).prodMk_nhds
      (h.prodMk_nhds (neg_zero (G := ℝ) ▸ (halfGerm_zero p).neg))

lemma halfGerm_around {p : P} {r : P × HalfCollar → Prop} (h : ∀ᶠ y in halfGerm p, r y) :
    ∀ᶠ y in halfGerm p, ∀ᶠ z in 𝓝 y.2, r (y.1, z) := by
  obtain ⟨u, pu, v, vv, e⟩ := mem_prod_iff.mp h
  obtain ⟨a, ha, b, hb, i⟩ := mem_prod_iff.mp vv
  obtain ⟨c, hc, j⟩ := hb
  have ea : ∀ᶠ y in halfGerm p, a ∈ 𝓝 y.2.1 :=
    (tendsto_fst.comp tendsto_snd).eventually (eventually_eventually_nhds.mpr ha)
  have eb := (halfGerm_zero p).eventually (eventually_eventually_nhds.mpr hc)
  filter_upwards [ea,eb,halfGerm_param p pu] with y ay by' uy
  filter_upwards [(continuous_fst.continuousAt (x := y.2)).tendsto ay,
    ((continuous_subtype_val.comp continuous_snd).continuousAt (x := y.2)).eventually by']
    with z za zb
  exact e ⟨uy, i ⟨za, j zb⟩⟩

lemma halfGerm_visit {p : P} {r : P × PortCoordinates → Prop} (b : Bool)
    (h : ∀ᶠ y in halfGerm p, r (y.1, inc b y.2)) :
    ∀ᶠ y in 𝓝 (p, (0 : PortCoordinates)), (if b then y.2.2 < 0 else 0 < y.2.2) → r y := by
  obtain ⟨u, pu, v, vv, e⟩ := mem_prod_iff.mp h
  obtain ⟨a, ha, d, hb, i⟩ := mem_prod_iff.mp vv
  obtain ⟨c, hc, j⟩ := hb
  let x := (p, (0 : PortCoordinates))
  have m : Tendsto (fun y => if b then -y.2.2 else y.2.2) (𝓝 x) (𝓝 (0 : ℝ)) := by
    have t := ((continuous_snd.comp continuous_snd).continuousAt (x := x)).tendsto
    cases b
    · exact t
    · exact neg_zero (G := ℝ) ▸ t.neg
  filter_upwards [(continuous_fst.continuousAt (x := x)).tendsto pu,
    ((continuous_fst.comp continuous_snd).continuousAt (x := x)).tendsto ha,
    m hc, m (gt_mem_nhds (zero_lt_one' ℝ))] with y uy ay cy yy
  intro hs
  let t : OpenUnit := ⟨if b then -y.2.2 else y.2.2, by split_ifs at * <;> simp_all only [neg_pos], yy⟩
  rw [← show (y.1, inc b (y.2.1, t)) = y by cases b <;> simp [inc, t]]
  exact @e (y.1, y.2.1, t) ⟨uy, i ⟨ay, j cy⟩⟩

lemma halfGerm_merge {p : P} {r : P × PortCoordinates → Prop}
    (seam : ∀ᶠ y in 𝓝 (p, (0 : Plane)), r (y.1, y.2, 0))
    (h : ∀ b, ∀ᶠ y in halfGerm p, r (y.1, inc b y.2)) :
    ∀ᶠ y in 𝓝 (p, (0 : PortCoordinates)), r y := by
  have t : Tendsto (fun y => (y.1, y.2.1)) (𝓝 (p, (0 : PortCoordinates))) (𝓝 (p, (0 : Plane))) :=
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousAt
  filter_upwards [t.eventually seam, halfGerm_visit (r := r) false (h false),
      halfGerm_visit true (h true)]
    with y s a b
  rcases lt_trichotomy y.2.2 0 with d|d|d
  · exact b d
  · exact (show (y.1, y.2.1, (0 : ℝ)) = y from Prod.ext rfl (Prod.ext rfl d.symm)) ▸ s
  · exact a d

lemma IsPortSection.center {s : P → WeightedTangle.Site M} {u} (h : IsPortSection s u) (p : P) :
    pullFrame (Manifold.Collars.euclidean 2).toOpenManifold (u p).chart
      (BoundaryFrame ((s p).fiber (u p).weight)) 0 = .id ℝ Plane := by
  obtain ⟨k, _, e⟩ := h
  rw [e]
  exact (s p).marked _

lemma IsPortSection.seed {s : P → WeightedTangle.Site M} {u} (h : IsPortSection s u) (p : P) :
    BoundaryFrame ((s p).fiber (u p).weight) (u p).center ≠ 0 := by
  intro hz
  have i := h.center p
  rw [pullFrame_mono (b' := 0) hz, pullFrame_zero] at i
  obtain ⟨x, xn⟩ := exists_ne (0 : Plane)
  exact xn (DFunLike.congr_fun i.symm x)

lemma IsPortSection.weightZero {s : P → WeightedTangle.Site M} {u} (h : IsPortSection s u) (p : P) :
    BoundaryFrame ((s p).fiber 0) (u p).center = 0 :=
  by_contra fun k => (u p).ne ((s p).mergesWeights.disjointWeights _ _ _ (h.seed p) k)

lemma fixPiece (t : Topology.AffinePlot.Piece P.s) {ρ} (e : Retracts (s := t.v) ρ) (q : P)
    (hq : q.val ∈ t.v) :
    t.i (ρ q) = q :=
  Subtype.ext (e.fix hq)

lemma absent_sig {f : P → WeightedTangle.Boundary M} (h : BackgroundPlot f) {p : P} {x}
    (a : BoundaryFrame (f p) x = 0) :
    ∀ᶠ y in 𝓝 (p, x), BoundaryFrame (f y.1) y.2 = 0 := by
  apply eventually_prod_of_pieces
  filter_upwards [h] with t ht
  intro hp
  obtain ⟨ρ, e⟩ := exists_retract t.cell.nonempty
  have g := (((ht ρ e).boundary.compatible (p.val, x) hp).regularFrame).off hp
  change ¬ ¬ BoundaryFrame (f (t.i (ρ p))) x = 0 → _ at g
  rw [fixPiece t e p hp] at g
  filter_upwards [(PlotAt.pv (A:=M.bd)).eventually <|
    eventually_nhdsWithin_iff.mp (g (not_not_intro a))] with y hy
  intro i
  rw [← fixPiece t e y.1 i]
  exact not_not.mp (hy i)

lemma absent_act {s : P → WeightedTangle.Boundary M} {f : ∀ p, DecoratedTangle (s p)}
    (h : DecoratedTanglePlot f)
    {p : P} {x} (a : frame (f p) x = 0) :
    ∀ᶠ y in 𝓝 (p, x), frame (f y.1) y.2 = 0 := by
  apply eventually_prod_of_pieces
  filter_upwards [h] with t ht
  intro hp
  obtain ⟨ρ, e⟩ := exists_retract t.cell.nonempty
  have g := (((ht ρ e).compatible (p.val, x) hp).regularFrame).off hp
  change ¬ ¬ frame (f (t.i (ρ p))) x = 0 → _ at g
  rw [fixPiece t e p hp] at g
  filter_upwards [(PlotAt.pv (A:=Inner M)).eventually <|
    eventually_nhdsWithin_iff.mp (g (not_not_intro a))] with y hy
  intro i
  rw [← fixPiece t e y.1 i]
  exact not_not.mp (hy i)

def SitePlot.portSection {s : P → WeightedTangle.Site M} (a : SitePlot s) {p} (i : (s p).ports)
    (q : P) :=
  (s q).port (i.cast (a.count p q))

lemma SitePlot.portSection_runs {s : P → WeightedTangle.Site M} (a : SitePlot s) {p}
    (i : (s p).ports) :
    IsPortSection s (a.portSection i) := ⟨_, fun _ _ => rfl, fun _ => rfl⟩

lemma IsPortSection.eq {s : P → WeightedTangle.Site M} {u v} (h : IsPortSection s u)
    (k : IsPortSection s v) {p}
    (e : (u p).center = (v p).center) : u = v := by
  obtain ⟨i, fi, ei⟩ := h
  obtain ⟨j, fj, ej⟩ := k
  rw [ei, ej] at e
  have z := (s p).injective_center e
  funext q
  rw [ei, ej]; exact congrArg _ (Fin.ext ((fi q p).trans (z ▸ fj p q)))

lemma IsPortSection.center_cont {s : P → WeightedTangle.Site M} {u} (h : IsPortSection s u)
    (a : SitePlot s) (p : P) :
    Tendsto (fun q => (u q).center) (𝓝 p) (𝓝 (u p).center) :=
  ((h.plot a).2 p).tendsto.comp
    (show Tendsto (fun q : P => (q, (0 : Plane))) _ _ from
      (continuous_id.prodMk continuous_const).continuousAt)

lemma IsPortSection.locally_separated {s : P → WeightedTangle.Site M} {u} (h : IsPortSection s u)
    (a : SitePlot s) (p : P) :
    ∀ᶠ y in 𝓝 (p, (u p).center), ∀ c, BoundaryFrame ((s y.1).fiber c) y.2 ≠ 0 →
      c = (u y.1).weight ∧ y.2 = (u y.1).center := by
  let : T2Space M.bd.X := M.orientedBoundary.hausdorff
  have j : ∀ᶠ y in 𝓝 (p, (u p).center), ∀ i : (s p).ports,
      (a.portSection i y.1).center = y.2 → a.portSection i = u := by
    refine eventually_all.mpr ?_
    intro i
    by_cases e : (a.portSection i p).center = (u p).center
    · exact Eventually.of_forall fun _ _ => (a.portSection_runs i).eq h e
    have t := ((a.portSection_runs i).center_cont a p).comp
      (continuous_fst.continuousAt (x := (p, (u p).center)))
    filter_upwards [(t.prodMk_nhds continuous_snd.continuousAt).eventually
        (isClosed_diagonal.isOpen_compl.eventually_mem e)] with _ k
    exact fun h => (k h).elim
  filter_upwards [j, absent_sig (a.fiber 0) (h.weightZero p)] with y k hy
  intro c hc
  obtain ⟨i, e, d⟩ := (s y.1).covers c (by rintro rfl; exact hc hy) y.2 hc
  rw [← k (i.cast (a.count y.1 p)) d]
  exact ⟨e.symm, d.symm⟩

lemma IsPortSection.foot {s : P → WeightedTangle.Site M} {u} (h : IsPortSection s u)
    (a : SitePlot s) (p : P) :
    ∀ᶠ y in 𝓝 (p, (0 : Plane)), ∀ c,
      pullFrame (Manifold.Collars.euclidean 2).toOpenManifold (u y.1).chart
        (BoundaryFrame ((s y.1).fiber c)) y.2 = boundaryAxis (u p).weight c y.2 := by
  have g := (h.plot a).2 p
  filter_upwards [g.tendsto_graph.eventually (h.locally_separated a p),
    g.eventually_inj (u p).pos.regular (continuous_fst.continuousAt (x := (p, (0 : Plane))))
      continuous_snd.continuousAt tendsto_const_nhds]
    with ⟨q, x⟩ qa nd
  intro c
  rw [((h.plot a).1 p q).1]
  by_cases both : (u q).weight = c ∧ x = 0
  · rcases both with ⟨rfl, rfl⟩
    rw [h.center]; simp [boundaryAxis]
  have z : BoundaryFrame ((s q).fiber c) ((u q).chart x) = 0 :=
    by_contra fun nz => both ⟨(qa c nz).1.symm, nd (qa c nz).2⟩
  rw [pullFrame_mono (b' := 0) z, pullFrame_zero]
  simp only [boundaryAxis, indicator_apply, mem_singleton_iff]
  split_ifs <;> first | rfl | grind

lemma port_stripe {s : P → WeightedTangle.Boundary M} {x : ∀ q, DecoratedTangle (s q)}
    (h : DecoratedTanglePlot x) (p : P) (v : P → Plane → M.bd.X) :
    ∀ᶠ y in halfGerm p, let z : M.bd.X × OpenUnit := (v y.1 y.2.1, y.2.2)
      ; pullFrame (CollarDomain M) M.body.innerCollar (frame (x y.1)) z = pullFrame (CollarDomain M) Prod.fst (BoundaryFrame (s y.1)) z := by
  apply eventually_of_pieces (halfGerm_param p)
  filter_upwards [h] with t ht
  intro _
  obtain ⟨ρ, e⟩ := exists_retract t.cell.nonempty
  obtain ⟨d, c⟩ := (ht ρ e).collar
  filter_upwards [halfGerm_zero p (gt_mem_nhds d.prop.1)] with y hy
  intro i
  have a := congrArg Fiber.frame (c (v y.1 y.2.1, y.2.2) hy y.1.val i)
  change pullFrame (CollarDomain M) M.body.innerCollar (frame (x (t.i (ρ y.1)))) _ =
    pullFrame (CollarDomain M) Prod.fst (BoundaryFrame (s (t.i (ρ y.1)))) _ at a
  rwa [fixPiece t e y.1 i] at a

lemma IsPortSection.half_fill {s : P → WeightedTangle.Site M} {u} (h : IsPortSection s u)
    (a : SitePlot s)
    (c : ℝ) {x : ∀ q, DecoratedTangle ((s q).fiber c)} (hx : DecoratedTanglePlot x) (p : P)
      (b : Bool) :
    ∀ᶠ y in halfGerm p, pullFrame HalfSpace (u y.1).half (frame (x y.1)) y.2 =
      pullFrame HalfSpace (B := PortSpace) (inc b) (weightedAxis (u p).weight c) y.2 := by
  filter_upwards [port_stripe hx p (fun q => (u q).chart),
    (halfGerm_port p).eventually ((h.plot a).2 p).smoothGerm,
    (halfGerm_port p).eventually (h.foot a p)]
    with y st ys k
  let z (x : HalfCollar) := ((u y.1).chart x.1, x.2)
  have zs : SmoothAt HalfSpace (CollarDomain M) z y.2 :=
    (PlotAt.post smoothAt_fst ys).pair smoothAt_snd
  have d : LocalDiffeoAt (CollarDomain M) (Inner M) M.body.innerCollar (z y.2) :=
    M.body.innerCollar_local _
  calc
    _ = pullFrame HalfSpace (B := CollarDomain M) z (pullFrame (CollarDomain M) M.body.innerCollar (frame (x y.1))) y.2 :=
      (zs.pullFrame_comp d.smoothAt _).symm
    _ = pullFrame HalfSpace (B := CollarDomain M) z (pullFrame (CollarDomain M) Prod.fst (BoundaryFrame ((s y.1).fiber c))) y.2 :=
      pullFrame_mono st
    _ = pullFrame HalfSpace (B := (Manifold.Collars.euclidean 2).toOpenManifold) Prod.fst
          (pullFrame (Manifold.Collars.euclidean 2).toOpenManifold (u y.1).chart (BoundaryFrame ((s y.1).fiber c))) y.2 :=
      (zs.pullFrame_comp smoothAt_fst _).trans (smoothAt_fst.pullFrame_comp ys _).symm
    _ = _ := by rw [weightedAxis_inc]; exact pullFrame_mono (k c)

lemma eventually_zero {w : Profile M} (h : FiniteWeights w) :
    ∀ᶠ c : ℝ in cofinite, w c = 0 := h

lemma UniformlyFiniteWeights.zero {X : Type} {w : X → Profile M} (h : UniformlyFiniteWeights w) :
    ∀ᶠ c : ℝ in cofinite, ∀ x, w x c = 0 :=
  (show ∀ᶠ c : ℝ in cofinite, (fun x => w x c) = 0 from h).mono
    fun _ e => congrFun e

lemma eventually_forall_of_cofinite {X : Type} {l : Filter X} {r : X → ℝ → Prop}
    (z : ∀ᶠ c in cofinite, ∀ x, r x c)
    (k : ∀ c, ∀ᶠ x in l, r x c) :
    ∀ᶠ x in l, ∀ c, r x c := by
  have j : ({c | ¬∀ x, r x c} : Set ℝ).Finite := z
  filter_upwards [(eventually_all_finite j).mpr (fun c _ => k c)] with x hx
  intro c
  by_cases u : ∀ x, r x c
  · exact u x
  exact hx c u

lemma weightedAxis_zero (c : ℝ) : ∀ᶠ d in cofinite, weightedAxis c d = 0 := by
  filter_upwards [eventually_cofinite_ne c] with d h
  exact ite_eq_right h.symm

namespace ColoredOp

variable {t : ∀ i, WeightedTangle.Site (L i)} {s : WeightedTangle.Site M} (A : ColoredOp t s)

lemma localDiffeoAt (i) (x) : LocalDiffeoAt (Inner (L i)) (Inner M) (A.placements i).f x :=
  (A.placements i).preservesOrientation.regular x

lemma distinct {i k} (h : i ≠ k) (x) :
    (A.placements i).f x ∉ range (A.placements k).f := by
  rw [← A.placements_eq 0]
  exact disjoint_left.mp ((A.fiber 0).disjoint_ranges h) (mem_range_self x)

def applyFiber (a : ∀ i, ColoredTangle (t i)) (c : ℝ) : DecoratedTangle (s.fiber c) :=
  (A.fiber c).insert (fun i => (a i).fiber c)

abbrev fill (a : ∀ i, ColoredTangle (t i)) : Profile M :=
  fun c => frame (A.applyFiber a c)

lemma see (i) (a : ∀ i, ColoredTangle (t i)) (c : ℝ) :
    pullFrame (Inner (L i)) (A.placements i).f (A.fill a c) = (a i).profile c := by
  rw [← A.placements_eq c]
  exact congrArg Field.frame ((A.fiber c).pull_insert (fun i => (a i).fiber c) i)

lemma exterior (a : ∀ i, ColoredTangle (t i)) (c : ℝ) {y}
    (hy : y ∈ Exterior A.placements) :
    A.fill a c y = A.profile c y := by
  rw [← A.out c (fun i => (a i).fiber c), indicator_of_mem hy]
  rfl

lemma orOuter (y : M.inside.X) :
    y ∈ Exterior A.placements ∨ ∃ i x, y = (A.placements i).f x := by
  by_cases h : y ∈ ⋃ i, range (A.placements i).f
  · obtain ⟨i, x, h⟩ := mem_iUnion.mp h
    exact .inr ⟨i, x, h.symm⟩
  exact .inl h

lemma inside (a : ∀ i, ColoredTangle (t i)) (i) (x) (c) :
    A.fill a c ((A.placements i).f x) ≠ 0 ↔ (a i).profile c x ≠ 0 :=
  ((A.localDiffeoAt i x).same (congrFun (A.see i a c) x)).symm

lemma gone (a : ∀ i, ColoredTangle (t i)) {c}
    (h : A.profile c = 0) (k : ∀ i, (a i).profile c = 0) : A.fill a c = 0 := by
  funext y
  rcases A.orOuter y with r|⟨i,x,rfl⟩
  · rw [A.exterior a c r, h]
  exact by_contra fun nz => (A.inside a i x c).mp nz (congrFun (k i) x)

lemma erased (c : ℝ) {y} (hy : y ∉ Exterior A.placements) : A.profile c y = 0 := by
  rw [← A.out c (fun i => (t i).exists_regularTangle.some.fiber c), indicator_of_notMem hy]

lemma occupy (i) (x) : (A.placements i).f x ∉ Exterior A.placements :=
  fun hy => hy (mem_iUnion.mpr ⟨i, mem_range_self _⟩)

def regularOp [Finite I] (a : ∀ i, ColoredTangle (t i)) : ColoredTangle s where
  fiber := A.applyFiber a
  finiteWeights := by
    change ∀ᶠ c in cofinite, A.fill a c = 0
    filter_upwards [eventually_zero A.finiteWeights, eventually_all.mpr
      (fun i => eventually_zero (a i).finiteWeights)] with c h k
    exact A.gone a h k

lemma disjointWeights (a : ∀ i, ColoredTangle (t i)) (h : DisjointWeights A.profile)
    (k : ∀ i, DisjointWeights (a i).profile) :
    DisjointWeights (A.fill a) := by
  intro c d y
  rcases A.orOuter y with r|⟨i,x,rfl⟩
  · rw [A.exterior a c r, A.exterior a d r]
    exact h c d y
  · rw [A.inside, A.inside]
    exact k i c d x

end ColoredOp

variable {s : P → WeightedTangle.Site M} {t : P → ∀ i, WeightedTangle.Site (L i)}
  {A : ∀ p, ColoredOp (t p) (s p)}

lemma ColoredOpPlot.regularOp [Finite I]
    (h : ColoredOpPlot A) {a : ∀ p i, ColoredTangle (t p i)}
    (ha : ∀ i, ColoredTanglePlot (fun p => a p i)) :
    ColoredTanglePlot (fun p => (A p).regularOp (a p)) := by
  constructor
  · intro c
    exact (h.fiber c).insert_plot _ (fun i => (ha i).1 c)
  · change ∀ᶠ c in cofinite, (fun p => (A p).fill (a p) c) = 0
    filter_upwards [h.uniformlyFiniteWeights.zero, eventually_all.mpr
      (fun i => (ha i).2.zero)] with c hc k
    exact funext fun p => (A p).gone _ (hc p) (fun i => k i p)

lemma Seam.resolvedTangle [Finite I] (h : ColoredOpPlot A)
    {p f c} (m : Seam A p f c)
    {a : ∀ p i, ColoredTangle (t p i)} (ha : ∀ i, ColoredTanglePlot (fun p => a p i)) :
    ∀ᶠ y in 𝓝 (p, (0 : PortCoordinates)), ∀ d,
      pullFrame PortSpace (f y.1) ((A y.1).fill (a y.1) d) y.2 = weightedAxis c d y.2 := by
  refine eventually_forall_of_cofinite ?_ ?_
  · filter_upwards [(h.regularOp ha).2.zero, weightedAxis_zero c] with d e g y
    change ∀ p, (A p).fill (a p) d = 0 at e
    rw [e, g, pullFrame_zero]
  intro d
  have old : ∀ᶠ y in 𝓝 (p, (0 : PortCoordinates)), f y.1 y.2 ∈ Exterior (A y.1).placements →
      pullFrame PortSpace (f y.1) ((A y.1).fill (a y.1) d) y.2 = weightedAxis c d y.2 := by
    filter_upwards [m.through] with y hy hx
    rw [← hy hx d]
    exact pullFrame_mono ((A _).exterior _ _ hx)
  apply halfGerm_merge
  · have t :
        Tendsto (fun y => (y.1, y.2, (0 : ℝ))) (𝓝 (p, (0 : Plane)))
          (𝓝 (p, (0 : PortCoordinates))) :=
      (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousAt
    filter_upwards [t.eventually old, m.cut] with y o cut
    exact o cut
  intro b
  rcases m.sides b with j | ⟨i,u,r,we,dir,seat⟩
  · filter_upwards [(halfGerm_inc p b).eventually old, j] with y o cut
    exact o cut
  filter_upwards [
    halfGerm_around seat,
    (halfGerm_inc p b).eventually m.plot.smoothGerm,
    r.half_fill (h.dom i) d ((ha i).1 d) p b,
    (halfGerm_port p).eventually ((r.plot (h.dom i)).2 p).smoothGerm] with y ey sy l uc
  rw [we] at l
  apply (inc_here b y.2).cancel.mp
  rw [(inc_here b y.2).smoothAt.pullFrame_comp sy, ← l]
  have uc' : SmoothAt HalfSpace (Inner (L i)) (u y.1).half y.2 :=
    PlotAt.post ((PlotAt.post smoothAt_fst uc).pair smoothAt_snd)
      (LocalDiffeoAt.smoothAt ((L i).body.innerCollar_local _))
  have eq : ((A y.1).placements i).f ∘ (u y.1).half =ᶠ[𝓝 y.2] f y.1 ∘ inc b := ey
  rw [pullFrame_germ _ eq.symm, ← uc'.pullFrame_comp ((A y.1).localDiffeoAt i _).smoothAt,
      ColoredOp.see]

lemma placement_plotAt (c : ℝ)
    {A : ∀ p, ColoredOp (t p) (s p)} (h : InsertionPlot (fun p => (A p).fiber c)) (i) (p) (x) :
    PlotAt (Inner (L i)) (Inner M) (fun q => ((A q).placements i).f) p x := by
  filter_upwards [h] with t ht
  intro hp
  obtain ⟨ρ, e⟩ := exists_retract t.cell.nonempty
  obtain ⟨g, sg, hg⟩ := (ht ρ e).smooth i (p.val, x) hp
  refine ⟨_, sg, ?_⟩
  filter_upwards [(PlotAt.pv (A := Inner (L i))).eventually <|
    eventually_nhdsWithin_iff.mp hg] with y hy
  intro k
  have z := hy k
  simp only [ColoredOp.placements_eq] at z
  rw [fixPiece t e y.1 k] at z
  exact z

lemma ColoredOpPlot.slot (h : ColoredOpPlot A) (i) (p) (x) :
    PlotAt (Inner (L i)) (Inner M) (fun q => ((A q).placements i).f) p x :=
  placement_plotAt 0 (h.fiber 0) i p x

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

lemma neg_exterior (M : Manifold.Collars.CollaredPiece 2) :
    M.neg.orientedBoundary.orientation = M.orientedBoundary.orientation.neg :=
  Manifold.Cutting.Orientation.boundary_neg ..

def Port.minus (u : Port M) : Port M.neg :=
  ⟨u.weight, u.ne, u.chart, !u.out, by
    rw [neg_exterior, Manifold.TangentOrientation.AtlasOrientation.neg_neg]
    have h := u.pos
    revert h; cases u.out <;> intro h <;> exact h⟩

def Site.minus (s : WeightedTangle.Site M) : WeightedTangle.Site M.neg where
  boundary := s.boundary.opposite
  fiber c := (s.fiber c).opposite
  mergesWeights := s.mergesWeights
  count := s.count
  port i := (s.port i).minus
  injective_center := s.injective_center
  marked := s.marked
  covers := s.covers
  realizable := by
    obtain ⟨a, b⟩ := s.realizable
    exact ⟨fun c => (a c).opposite, b⟩

section obj
variable {s : WeightedTangle.Site M} {t : ∀ i, WeightedTangle.Site (L i)}

def ColoredTangle.minus (x : ColoredTangle s) : ColoredTangle s.minus :=
  ⟨fun c => (x.fiber c).opposite, x.finiteWeights⟩

def RegularTangle.minus (x : RegularTangle s) : RegularTangle s.minus :=
  ⟨x.toColoredTangle.minus, x.disjointWeights⟩

def ColoredOp.minus (A : ColoredOp t s) : ColoredOp (fun i => (t i).minus) s.minus where
  placements i := (A.placements i).neg
  fiber c := (A.fiber c).opposite
  placements_eq c := funext fun i => congrArg Manifold.Collars.OrientedEmbedding.neg (congrFun (A.placements_eq c) i)
  profile := A.profile
  out c _ := A.out c _
  finiteWeights := A.finiteWeights
  nondegenerateInputs := A.nondegenerateInputs

end obj

def inversion (x : PortCoordinates) : PortCoordinates := (x.1, -x.2)

lemma inversion_zero (x : Plane) : inversion (x, 0) = (x, 0) :=
  Prod.ext rfl (neg_zero)

lemma inversion_origin : inversion 0 = 0 := inversion_zero 0

lemma inversion_inc (b : Bool) (x : HalfCollar) :
    inversion (inc (!b) x) = inc b x := by
  cases b
  · exact Prod.ext rfl (neg_neg _)
  · rfl

lemma inversion_here (x : PortCoordinates) : LocalDiffeoAt PortSpace PortSpace inversion x :=
  (localDiffeoAt_id (A := (Manifold.Collars.euclidean 2).toOpenManifold) (x := x.1)).prod
    ((ContinuousLinearEquiv.neg ℝ).toDiffeomorph.isLocalDiffeomorph _)

section plots
variable {s : P → WeightedTangle.Site M} {t : P → ∀ i, WeightedTangle.Site (L i)}
variable {A : ∀ p, ColoredOp (t p) (s p)} {p : P}

lemma PortPlot.minus {u : P → Port M} (h : PortPlot u) :
    PortPlot (fun p => (u p).minus) :=
  ⟨fun p q => ⟨(h.1 p q).1, congrArg Bool.not (h.1 p q).2⟩, h.2⟩

lemma ColoredTanglePlot.minus {x : ∀ p, ColoredTangle (s p)} (h : ColoredTanglePlot x) :
    ColoredTanglePlot (fun p => (x p).minus) :=
  ⟨fun c => (h.1 c).opposite, h.2⟩

lemma RegularTanglePlot.minus {x : ∀ p, RegularTangle (s p)} (h : RegularTanglePlot x) :
    RegularTanglePlot (fun p => (x p).minus) :=
  ColoredTanglePlot.minus h

lemma SitePlot.minus (h : SitePlot s) :
    SitePlot (fun p => (s p).minus) where
  sig := h.sig.opposite
  realizable := by
    obtain ⟨_, a⟩ := h.realizable
    exact ⟨_, a.minus⟩
  count := h.count
  port i m := (h.port i m).minus

lemma IsPortSection.minus {u} (h : IsPortSection s u) :
    IsPortSection (fun p => (s p).minus) (fun p => (u p).minus) := by
  obtain ⟨i, a, b⟩ := h
  exact ⟨i, a, fun p => congrArg Port.minus (b p)⟩

lemma IsPortSection.minus_from {u} (h : IsPortSection (fun p => (s p).minus) u) :
    ∃ v, IsPortSection s v ∧ u = fun p => (v p).minus := by
  obtain ⟨i, a, b⟩ := h
  exact ⟨_, ⟨i, a, fun _ => rfl⟩, funext b⟩

lemma carries.minus {i u v} (h : carries A p i u v) :
    carries (fun p => (A p).minus) p i (fun p => (u p).minus)
      (fun p => (v p).minus) :=
  ⟨h.1, congrArg Bool.not h.2.1, h.2.2⟩

lemma AtInput.minus {f c b i u} (h : AtInput A p f c b i u) :
    AtInput (fun p => (A p).minus) p (fun p => f p ∘ inversion)
      c (!b) i (fun p => (u p).minus) := by
  refine ⟨h.1, congrArg Bool.not h.2.1, ?_⟩
  simp only [comp_apply, inversion_inc]
  exact h.2.2

lemma Seam.minus {f c} (h : Seam A p f c) :
    Seam (fun p => (A p).minus) p (fun p => f p ∘ inversion) c where
  plot := PlotAt.comp (A := PortSpace) (B := PortSpace) (p := p) (x := (0 : PortCoordinates)) (f := fun _ => inversion) (g := f)
    (by rw [inversion_origin]; exact h.plot) (.const (inversion_here _).smoothAt)
  localDiffeoAt := followed (inversion_here _) (by rw [inversion_origin]; exact h.localDiffeoAt)
  cut := by
    simp only [comp_apply, inversion_zero]
    exact h.cut
  through := by
    have t : Tendsto (fun y => (y.1, inversion y.2))
        (𝓝 (p, (0 : PortCoordinates))) (𝓝 (p, (0 : PortCoordinates))) :=
      continuous_fst.continuousAt.tendsto.prodMk_nhds (by
        have ht :=
          ((inversion_here 0).smoothAt.continuous.tendsto.comp
            (continuous_snd.continuousAt (x := (p, (0 : PortCoordinates)))))
        rw [inversion_origin] at ht
        exact ht)
    filter_upwards [t.eventually (h.plot.smoothGerm.and h.through)] with y ⟨s, k⟩
    intro r d
    erw [← (inversion_here y.2).smoothAt.pullFrame_comp s,
      pullFrame_eq, k r d, ← pullFrame_eq (b := weightedAxis c d) (A := PortSpace) (B := PortSpace) (f := inversion) (x := y.2), weightedAxis_eq]
    exact (inversion_here y.2).smoothAt.pullFrame_comp smoothAt_fst _
  sides b := by
    obtain ⟨b, rfl⟩ : ∃ a : Bool, b = !a := ⟨_, (Bool.not_not b).symm⟩
    rcases h.sides b with x|⟨_,_,i,k⟩
    · left
      simp only [InExterior, comp_apply, inversion_inc]
      exact x
    · exact .inr ⟨_, _, i.minus, k.minus⟩

lemma MatchedPorts.minus (h : MatchedPorts A p) : MatchedPorts (fun p => (A p).minus) p where
  input i _ r := by
    obtain ⟨u, m, rfl⟩ := r.minus_from
    rcases h.input i u m with ⟨_,a,b⟩ | ⟨_,a,b⟩
    · exact .inl ⟨_, a.minus, b.minus⟩
    · exact .inr ⟨_, a.minus, b.minus⟩
  output _ r := by
    obtain ⟨u, m, rfl⟩ := r.minus_from
    rcases h.output u m with x|⟨_,_,a,b⟩
    · exact .inl x
    · exact .inr ⟨_, _, a.minus, b.minus⟩
  free_or_seam c x n m := by
    rcases h.free_or_seam c x n m with y|⟨_,a,b⟩
    · exact .inl y
    · exact .inr ⟨_, a.minus, (congrArg _ inversion_origin).trans b⟩

lemma ColoredOpPlot.minus (h : ColoredOpPlot A) : ColoredOpPlot (fun p => (A p).minus) where
  dom i := (h.dom i).minus
  cod := h.cod.minus
  fiber c := (h.fiber c).opposite
  uniformlyFiniteWeights := h.uniformlyFiniteWeights
  clear p := (h.clear p).minus

end plots

def AdmissibleOp.minus {s : WeightedTangle.Site M} {t : ∀ i, WeightedTangle.Site (L i)}
    (A : AdmissibleOp t s) :
    AdmissibleOp (fun i => (t i).minus) s.minus :=
  ⟨A.toColoredOp.minus, A.clear.minus⟩

def RegularOp.minus {s : WeightedTangle.Site M} {t : ∀ i, WeightedTangle.Site (L i)}
    (A : RegularOp t s) :
    RegularOp (fun i => (t i).minus) s.minus :=
  ⟨A.toAdmissibleOp.minus, A.disjointWeights⟩

variable {s : P → WeightedTangle.Site M} {t : P → ∀ i, WeightedTangle.Site (L i)}

lemma AdmissibleOpPlot.minus {A : ∀ p, AdmissibleOp (t p) (s p)} (h : AdmissibleOpPlot A) :
    AdmissibleOpPlot (fun p => (A p).minus) := ColoredOpPlot.minus h

lemma RegularOpPlot.minus {A : ∀ p, RegularOp (t p) (s p)} (h : RegularOpPlot A) :
    RegularOpPlot (fun p => (A p).minus) := AdmissibleOpPlot.minus h

end

end OAI.Geometry.Skein.WeightedTangle
