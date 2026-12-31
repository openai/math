module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalRInfinityLands
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalRInfinityNull
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalRContinuation
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalRReceiver
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Fall -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoGlueLemmas -- internal
import Mathlib.MeasureTheory.Measure.Haar.Unique

-- internal

/-!
# Receivers reaching good horizon patches

## Results
In the setting of `Lands`. We transfer nonemptiness, openness and full measure
properties to the set `landings` of observers reaching a given portion of
the edge. These observers also receive light from late emitter events.

* V R3.1: openness by transversality. For A, almost every observer lands
  (input tip-volume argument); here we show we can even restrict attention
  to a specified full-measure portion of edge.
* V R3.3 (not including redshift): reception of light by these observers
  from all sufficiently late emissions, in the original spacetime.
* Closed case: no full-measure assertions needed, just nonempty and open.
  Also arrival in horizon coordinates of the patch.

## Proofs
See `Fall` for our return map engine. This file applies it, including:
coordinate patches on the edge; transporting edge null sets by the return
map in six parameters. And reception: earliest causal arrival on the falling
observer, hence no timelike shortcut.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global

set_option autoImplicit false

noncomputable section

open Set Filter Topology MeasureTheory

open Fall -- internal

variable {S : ST} {base : Set S} {Λ : ℝ} {J : ℕ} {B : Bridge S}
  {D : Set B.world} {u : S.TanPt}

variable (hS : S.Stage base Λ J) (h : B.Portal base Λ J)

/-! ## Openness and nonemptiness -/

-- begin internal

include hS h in
lemma dock {p} (hp : p ∈ B.edge) :
    ∃ d : Dock B base Λ J, p ∈ d.place '' d.edge := by
  obtain ⟨_, _, _, _, c, x, ⟨hx, n⟩, rfl⟩ := h.level p hp
  exact ⟨⟨hS, h, _, _, _, _, c⟩, x, ⟨hx, (c.edge_at _ hx n).mp hp⟩, rfl⟩

namespace Fall.Dock

variable (d : Dock B base Λ J)

def final (x : X 4) (w : X 3) : d.full.TanPt :=
  ⟨x, Ray.vel (d.G x) 1 w⟩

lemma final_aim {x} (hx : x ∈ d.U) (w) : Aim d.full (d.final x w) :=
  have t := d.chart.temporal _ hx
  ⟨Ray.timelike_vel t zero_lt_one w, Ray.bil_vel t (Ray.radicand_pos t zero_lt_one w).le⟩

end Fall.Dock

-- end internal

namespace Bridge

include h hS

/-- Landings on relatively open portions of edge are relatively open. -/
public theorem Portal.open_landings (hD : RelOpen B.edge D) :
    RelOpen (S.launch base) (B.landings base D) := /-impl-/ by
  refine ⟨fun _ hu => hu.1, fun u hu => ?_⟩
  obtain ⟨e, m, edge, de⟩ := of_lands hS h hu
  obtain ⟨d, x, hx, i⟩ := dock hS h edge
  obtain ⟨b, rfl, rfl⟩ := d.put_surj (e := e) (d.of_edge hx) i
  obtain ⟨v, k, op⟩ := d.open_match hx ((d.put_aim (d.of_edge hx)).mp m.aim)
  obtain rfl := k.unique hS h m
  exact op D (hD.2 _ de)

/-- Every edge point is reached. -/
public theorem Portal.nonempty_landings (hs : D ⊆ B.edge) (hD : D.Nonempty) :
    (B.landings base D).Nonempty := /-impl-/ by
  obtain ⟨p, hp⟩ := hD
  obtain ⟨d, x, hx, rfl⟩ := dock hS h (hs hp)
  obtain ⟨u, m, -⟩ := d.open_match (b := d.final x 0) hx (d.final_aim hx.1 _)
  exact ⟨u, m.lands hS h (hs hp) hp⟩

end Bridge

/-! ## Edge patches

Use d = 0 in the dock coordinates. It's locally a graph,
so we can put the usual three-volume class on the edge.
-/

-- begin internal

namespace Fall

open scoped Accelerate

/-- Shrink around a germ of smooth parametrization with smooth inverse.
(We will use P to carry along smoothness before mapping in.) -/
lemma shrink {m} {M : Atlas m} {s : Set M} {f : X 3 → M} {g : M → X 3} {x} {P : X 3 → Prop}
    (good : M.Good 1) (hs : s ⊆ M.pts)
    (pf : M.PlotAt 1 f univ x)
    (pg : M.FuncAt 1 g (f x))
    (l : ∀ᶠ a in 𝓝 x, f a ∈ s ∧ g (f a) = a ∧ P a)
    (r : ∀ᶠ p in 𝓝[M.pts] (f x), p ∈ s → f (g p) = p) :
    ∃ U V, IsOpen U ∧ f x ∈ V ∧ RelOpen s V ∧ HomeoOn U V f g ∧ (∀ a ∈ U, P a) ∧
      ∀ u ⊆ U, (M.Null 3 (f '' u) ↔ μH[3] u = 0) := by
  have hx := l.self_of_nhds.1
  obtain ⟨c, hc, hd⟩ := good.cover _ (hs hx)
  have cd := good.valid hc
  obtain ⟨o, ho, hm, hb⟩ := exists_relOpen (hs hx)
    (r.and ((pg.eventually good (hs hx)).and (cd.isOpen.nhds hd)))
  -- Shrink U around x so both the parametrization and its local inverse
  -- work on the two patches U, V.
  have plots := pf.eventually good (mem_univ x)
  rw [nhdsWithin_univ] at plots
  obtain ⟨U, hU, op, xu⟩ := mem_nhds_iff.mp
    (l.and (plots.and ((tends pf).eventually (ho.nhds hm))))
  let V := (s ∩ o) ∩ g ⁻¹' U
  have left a (ha : a ∈ U) := (hU ha).1.2.1
  have maps : MapsTo f U V := fun a ha =>
    ⟨⟨(hU ha).1.1, (hU ha).2.2⟩, mem_preimage.mpr (by rwa [left a ha])⟩
  have cg : ContinuousOn g (s ∩ o) := fun _ hp =>
    ((hb hp.2).2.1.continuousWithinAt good (hs hp.1)).mono (inter_subset_left.trans hs)
  have homeo : HomeoOn U V f g :=
    ⟨maps, fun _ hp => hp.2, left, fun _ hp => (hb hp.1.2).1 hp.1.1,
      fun _ ha => (cont (hU ha).2.1).continuousWithinAt, cg.mono inter_subset_left⟩
  have vo : RelOpen s V := (ho.restrict hs).trans
    ((relOpen_of_open op (subset_univ U)).preimage (fun _ _ => trivial) cg)

  -- Push null sets in both directions, using chart c.
  refine ⟨U, V, op, maps xu, vo, homeo, fun _ ha => (hU ha).1.2.2,
    fun u hu => ⟨fun hn => ?_, fun hn => ?_⟩⟩
  · have v := (homeo.maps.mono_left hu).image_subset
    have dom : f '' u ⊆ c.dom := fun _ hp => (hb (v hp).1.2).2.2
    rw [← (homeo.left.mono hu).image_image, ← (cd.left.mono dom).image_image, ← image_comp]
    refine hausdorff_image_null (cd.maps.mono_left dom).image_subset (by norm_num)
      ((good.coord_null hc dom (by norm_num)).mp hn) le_rfl ?_
    rintro _ ⟨p, hp, rfl⟩
    exact (hb (v hp).1.2).2.1 hc (dom hp)
  · exact Atlas.null_image_coord (subset_univ _) (by norm_num) hn le_rfl
      fun _ ha => (hU (hu ha)).2.1.reg

/-- Local graph by implicit function along a transverse direction. -/
lemma graph {d : X 4 → ℝ} {x : X 4} {v : X 4}
    (c : CAt 1 d x) (z : d x = 0) (ne : v 0 ≠ 0) (t : fderiv ℝ d x v ≠ 0) :
    ∃ f : X 3 → X 4, ∃ g : X 4 → X 3, f (g x) = x ∧ CAt 1 f (g x) ∧ CAt 1 g x ∧
      (∀ᶠ a in 𝓝 (g x), d (f a) = 0 ∧ g (f a) = a) ∧
      (∀ᶠ y in 𝓝 x, d y = 0 → f (g y) = y) := by
  let F (p : X 3 × ℝ) := X.cons 0 p.1 + p.2 • v
  let a (y : X 4) := y 0 / v 0
  let g y := X.tail (y - a y • v)
  have cf : ContDiff ℝ 1 F :=
    (X.contDiff_cons.comp (contDiff_const.prodMk contDiff_fst)).add
      (contDiff_snd.smul contDiff_const)
  have ca : CAt 1 a x := (contDiffAt_apply _ _ _ _).div_const _
  have cg : CAt 1 g x :=
    X.contDiff_tail.contDiffAt.comp _ (contDiffAt_id.sub (ca.smul contDiffAt_const))
  have eq y : F (g y, a y) = y := by
    apply add_eq_of_eq_sub
    have zero : (y - a y • v) 0 = 0 := by
      simp [a, ne]
    exact zero ▸ X.cons_tail (y - a y • v)
  have cd : CAt 1 (d ∘ F) (g x, a x) := (show CAt 1 d _ from (eq x).symm ▸ c).comp _ cf.contDiffAt
  have der : HasDerivAt (fun r => F (g x, r)) v (a x) := by
    simpa [F] using (((hasDerivAt_id' (a x)).smul_const v).const_add (X.cons 0 (g x)))
  have deriv : HasDerivAt (fun s => d (F (g x, s))) (fderiv ℝ d x v) (a x) :=
    (c.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq _ der (eq x).symm
  obtain ⟨r, cr, self, sol, m⟩ := cd.implicit_solution_real le_rfl deriv t
  simp only [Function.comp_apply, eq, z] at sol m
  refine ⟨fun b => F (b, r b), g, by simp [self, eq],
    cf.contDiffAt.comp (f := fun b => (b, r b)) _ (contDiffAt_id.prodMk cr), cg, ?_, ?_⟩
  · filter_upwards [sol] with b h
    exact ⟨h, by simp [g, a, F, ne]⟩
  · filter_upwards [(cg.continuousAt.prodMk_nhds ca.continuousAt).eventually m] with y h z
    rw [h.mp (by rwa [eq]), eq]

lemma pos {g : Mat 4} {v} (t : Timelike g dtCov v) : 0 < v 0 := by simpa [dtCov] using t.2

/-- Cover locally by an edge patch; even parametrizing smoothly
in the prolonged chart. -/
lemma patch {foot edge} {U G d place} (r : S.Regular 40)
    (hs : edge ⊆ S.pts) (c : S.EdgeChart foot edge Λ J U G d place)
    {x} (hx : x ∈ U) (z : d x = 0) :
    ∃ f : X 3 → X 4, ∃ g W V, IsOpen W ∧ place x ∈ V ∧ RelOpen edge V ∧
      HomeoOn W V (place ∘ f) g ∧
      (∀ a ∈ W, f a ∈ {y ∈ U | d y = 0} ∧ CAt 1 f a) ∧
      (∀ u ⊆ W, (S.Null 3 ((place ∘ f) '' u) ↔ μH[3] u = 0)) := by
  have v := (c.temporal _ hx).timelike_dual
  obtain ⟨f, g, p, cf, cg, l, j⟩ := graph ((c.reg _ hx).of_le (by decide)) z (pos v).ne'
    (transverse c hx z v).ne'
  let wall := ST.coord {y ∈ U | d y ≤ 0} G
  have w : x ∈ wall.pts := ⟨hx, z.le⟩
  have m := c.piece.openPieceAt w
  obtain ⟨i, n, a, -⟩ := m.exists_inverse c.coord_reg r (by decide) w
  have u : ∀ᶠ y in 𝓝 (g x), f y ∈ U :=
    cf.continuousAt (c.isOpen.mem_nhds (p.symm ▸ hx))
  have pf : wall.PlotAt 1 f univ (g x) := (Atlas.plotAt_euclid (mem_univ _)).mpr
    ⟨((u.and l).mono (fun _ h => ⟨h.1, h.2.1.le⟩)).filter_mono nhdsWithin_le_nhds,
      .of_cAt cf (by decide)⟩
  have pg : wall.FuncAt 1 g x := (Atlas.funcAt_euclid w).mpr (.of_cAt cg (by decide))
  have eq : i (place x) = x := a.self_of_nhdsWithin w
  refine ⟨f, g ∘ i, ?_⟩
  rw [show place x = (place ∘ f) (g x) from by rw [Function.comp_apply, p]]
  refine shrink (r.good.of_le (by decide)) hs ?_ ?_ ?_ ?_
  · have m' : wall.MapAt S.toAtlas 1 place (f (g x)) := by
      rw [p]; exact m.map.of_le (by decide)
    exact m'.comp_plot pf c.coord_reg.good r.good (mem_univ _)
  · rw [Function.comp_apply, p]
    have : wall.FuncAt 1 g (i (place x)) := by rwa [eq]
    exact this.comp (n.map.of_le (by decide)) r.good c.coord_reg.good
      (m.map.mem_pts w)
  · have t := tends pf
    rw [p] at t
    filter_upwards [l, u, t.eventually a, cf.eventually (by decide)] with y ly uy e cy
    exact ⟨(c.edge_at _ uy ly.1.le).mpr ly.1, (congrArg g e).trans ly.2, ⟨uy, ly.1⟩, cy⟩
  · rw [Function.comp_apply, p]
    rw [← m.map_nhdsWithin, eventually_map]
    filter_upwards [a, eventually_mem_nhdsWithin, j.filter_mono nhdsWithin_le_nhds]
      with y ey wy jy e
    change i (place y) = y at ey
    rw [Function.comp_apply, Function.comp_apply, ey, jy ((c.edge_at _ wy.1 wy.2).mp e)]

end Fall

-- end internal

namespace Bridge

/-- Local regular coordinates on the edge. -/
public theorem Window.edge_patch (h : B.Window base Λ J) {p : B.world} (hp : p ∈ B.edge) :
    ∃ U V, ∃ f : X 3 → B.world, ∃ g, IsOpen U ∧ p ∈ V ∧ RelOpen B.edge V ∧ HomeoOn U V f g ∧
      ∀ u ⊆ U, (B.world.Null 3 (f '' u) ↔ μH[3] u = 0) := /-impl-/ by
  obtain ⟨_, _, _, _, c, x, ⟨hx, n⟩, rfl⟩ := h.level _ hp
  obtain ⟨_, _, _, _, o, v, r, k, -, m⟩ := Fall.patch h.reg h.panel.edge_sub c hx
    ((c.edge_at _ hx n).mp hp)
  exact ⟨_, _, _, _, o, v, r, k, m⟩

end Bridge

/-! ## Null-set transport

Within one patch, use six parameters. First triple parametrizes the edge
point; second triple the final state over that point (spatial momentum in
dock coordinates). Locally these states give a C¹ parametrization of
the corresponding launches by our engine.

So if the first triple is restricted to a 3-null set, these launches are
a 6-null set. Apply over patches to transport any edge null set.
-/

-- begin internal

namespace Fall

open scoped Accelerate

lemma cyl {W : Set (X 3)} (n : μH[3] W = 0) :
    μH[6] (W ×ˢ (univ : Set (X 3))) = 0 := by
  have a : (μH[3] : Measure (X 3)).IsAddHaarMeasure := by
    simpa using isAddHaarMeasure_hausdorffMeasure (E := X 3)
  have b : (μH[6] : Measure (X 3 × X 3)).IsAddHaarMeasure := by
    simpa using isAddHaarMeasure_hausdorffMeasure (E := X 3 × X 3)
  apply Measure.absolutelyContinuous_isAddHaarMeasure _ (μH[3].prod μH[3])
  rw [Measure.prod_prod, n, zero_mul]

namespace Dock

variable (d : Dock B base Λ J)

lemma final_surj {a : d.full.TanPt} (hx : a.base ∈ d.U) (h : Aim d.full a) :
    ∃ w, d.final a.base w = a :=
  ⟨_, Atlas.TanPt.ext rfl
    (Ray.vel_tail (d.chart.temporal _ hx) h.2 (pos (g := d.G a.base) h.1).le)⟩

variable {f : X 3 → X 4}

/-- Locally parametrize the matched launches. -/
lemma launch {y : X 3 × X 3} (cf : CAt 1 f y.1)
    (near : ∀ᶠ x in 𝓝 y.1, f x ∈ d.edge) :
    S.tan.PlotAt 1 (fun z => matched B (d.put (d.final (f z.1) z.2))) univ y := by
  have hx := near.self_of_nhds.1
  have G := (d.chart.regular _ hx).lower (show (1:ℕ∞) ≤ 40 from by decide)
  have t := d.chart.temporal _ hx
  have b := cf.comp y contDiffAt_fst
  have v := ((Ray.vel_reg t (Ray.radicand_pos t zero_lt_one y.2)).of_le (by decide)).comp
    (f := fun z => (d.G (f z.1), 1, z.2)) y
    ((G.reg.comp (f := f ∘ Prod.fst) y b).prodMk (contDiffAt_const.prodMk contDiffAt_snd))
  have e := (continuous_fst.continuousAt (x := y)).eventually near
  apply d.plot_match (f := fun z : X 3 × X 3 => d.final (f z.1) z.2)
  · exact (Atlas.plotAt_tan_euclid (thick_of_isOpen d.chart.isOpen) (mem_univ _)).mpr
      ⟨(e.mono fun _ h => h.1).filter_mono nhdsWithin_le_nhds,
        .of_cAt b (by decide), .of_cAt v (by decide)⟩
  · exact e.mono fun _ h => ⟨h, d.final_aim h.1 _⟩

/-- Within one patch, transport a 3-null set. -/
lemma launch_null {W : Set (X 3)} (n : μH[3] W = 0)
    (hf : ∀ a ∈ W, CAt 1 f a ∧ ∀ᶠ x in 𝓝 a, f x ∈ d.edge) :
    S.tan.Null 6 (B.landings base ((d.place ∘ f) '' W)) := by
  have image := Atlas.null_image_coord (subset_univ _) (by norm_num) (cyl n) le_rfl
    (fun z hz => (d.launch (y := z) (hf _ hz.1).1 (hf _ hz.1).2).reg)

  -- Every relevant match is covered.
  apply image.mono
  intro u hu
  obtain ⟨e, l, -, a, ha, eq⟩ := of_lands d.stage d.h hu
  have hx := d.of_edge (hf _ ha).2.self_of_nhds
  obtain ⟨b, hb, rfl⟩ := d.put_surj (e := e) hx eq
  have hb' : b.base ∈ d.closed := by rwa [hb]
  obtain ⟨w, i⟩ := d.final_surj hb'.1 ((d.put_aim hb').mp l.aim)
  rw [hb] at i
  refine ⟨(a, w), ⟨ha, trivial⟩, ?_⟩
  dsimp only
  rw [i, l.matched_eq d.stage d.h]

end Dock
end Fall

-- end internal

namespace Bridge

include h hS

/-- Landings on edge null sets form an observer null set. -/
public theorem Portal.null_landings (hD : B.world.Null 3 D) :
    S.tan.Null 6 (B.landings base D) := /-impl-/ by
  -- Localize at edge points.
  have sub := h.panel.edge_sub
  have := h.sc
  have := (IsEmbedding.inclusion sub).secondCountableTopology
  have hl : IsLindelof B.edge := isLindelof_iff_lindelofSpace.mpr inferInstance
  have loc : ∀ p ∈ B.edge, ∃ V ∈ 𝓝[B.edge] p, S.tan.Null 6 (B.landings base (V ∩ D)) := by
    intro p hp
    obtain ⟨d, x, hx, rfl⟩ := dock hS h hp
    obtain ⟨f, g, W, V, op, xv, rel, k, hf, m⟩ := patch h.reg sub d.chart hx.1 hx.2
    let u := W ∩ (d.place ∘ f) ⁻¹' D
    have hn : μH[3] u = 0 :=
      (m _ inter_subset_left).mp (hD.mono (image_subset_iff.mpr inter_subset_right))
    refine ⟨V, rel.nhds xv, ?_⟩
    rw [← k.image_eq, ← image_inter_preimage]
    exact d.launch_null hn fun a ha =>
      ⟨(hf _ ha.1).2, (op.eventually_mem ha.1).mono fun _ h => (hf _ h).1⟩
  obtain ⟨ι, hι, V, cover, n⟩ := countable_pieces_of_lindelof hl loc
  apply (Atlas.null_iUnion n).mono
  rintro u ⟨l, t, x, v, g, d⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp (cover g.edge)
  exact mem_iUnion.mpr ⟨i, l, t, x, v, g, hi, d⟩

/-- Full-measure variant. -/
public theorem Portal.full_landings (all : S.tan.Null 6 (S.launch base \ B.landings base B.edge))
    (hD : B.world.Null 3 (B.edge \ D)) :
    S.tan.Null 6 (S.launch base \ B.landings base D) := /-impl-/ by
  apply (all.union (h.null_landings hS hD)).mono
  rintro v ⟨hv, no⟩
  by_cases l : v ∈ B.landings base B.edge
  · obtain ⟨_, t, x, w, g, e⟩ := l
    exact Or.inr ⟨hv, t, x, w, g, e, fun d => no ⟨hv, t, x, w, g, d⟩⟩
  · exact Or.inl ⟨hv, l⟩

end Bridge

/-! ## Termination and signals -/

namespace Bridge

-- begin internal

variable {t : ℝ} {x : ℝ → B.world} {v : ℝ → X 4} in
lemma limit (f : B.Flight u t x v) : Tendsto x (𝓝[<] t) (𝓝[B.inside] (x t)) := by
  have a := Ico_mem_nhdsLT f.pos
  exact tendsto_nhdsWithin_iff.mpr
    ⟨(f.geo.cont _ (right_mem_Icc.mpr f.pos.le)).mono_of_mem_nhdsWithin
      (mem_of_superset a Ico_subset_Icc_self),
      (eventually_mem_set.mpr a).mono fun _ hi => f.inside hi⟩

lemma times {t} (stop : S.Halt u t) :
    S.times u.base u.vec ∩ Ici 0 = Ico 0 t :=
  Subset.antisymm (fun _ hs => ⟨hs.2, lt_of_not_ge fun k =>
    stop.2.2 (ST.time_mono hs.1 (mem_uIcc_of_le stop.1.le k))⟩)
    (fun _ hs => ⟨stop.2.1 hs, hs.1⟩)

include hS in
/-- Earliest reception on a fall segment, in S. -/
lemma first_signal {t : ℝ} (stop : S.Halt u t) (l : u ∈ S.launch base)
    {p} (past : p ∈ S.J base)
    (access : ∃ s ∈ Ico 0 t, S.Le p (S.shoot u.base u.vec s))
    (ne : ∀ y ∈ Ico 0 t, p ≠ S.shoot u.base u.vec y) :
    ∃ y ∈ Ico 0 t, 0 < y ∧ S.Le p (S.shoot u.base u.vec y) ∧
      ¬ S.Lt p (S.shoot u.base u.vec y) := by
  let x := S.shoot u.base u.vec
  obtain ⟨s, hs, arrive⟩ := access
  have pre : Icc 0 s ⊆ Ico 0 t := fun _ h => ⟨h.1, h.2.trans_lt hs.2⟩
  have sub := pre.trans stop.2.1
  have r := hS.regular.rOne
  have g := (hS.regular.rTwo.geodesic_shoot u.base u.vec).mono sub
  have cpt : IsCompact {y ∈ Icc 0 s | S.Le p (x y)} :=
    ((hS.cauchy.gh r hS.open_ hS.sc).closed.preimage (f := fun y => (p, x y))
      (fun _ hy => ⟨arrive.left, g.maps hy⟩) (continuousOn_const.prodMk g.cont)).isCompact
        isCompact_Icc
  obtain ⟨y, ⟨hy, py⟩, mn⟩ := cpt.exists_isMinOn ⟨s, right_mem_Icc.mpr hs.1, arrive⟩ continuousOn_id
  have pos : 0 < y := by
    apply hy.1.lt_of_ne
    rintro rfl
    have b : x 0 ∈ base := by simpa [x, ST.shoot_zero l.1] using l.2.1
    obtain ⟨q, hq, qp⟩ := past
    obtain rfl := hS.cauchy.acausal hq b qp py
    exact ne _ (pre hy) (hS.cauchy.acausal.eq hq b py)
  refine ⟨y, pre hy, pos, py, fun lt => ?_⟩
  have left : Icc 0 s ∈ 𝓝[<] y :=
    mem_of_superset (Ico_mem_nhdsLT pos) (fun _ h => ⟨h.1, h.2.le.trans hy.2⟩)
  have c := ((g.tangent y hy).mono_of_mem left).tendsto
  obtain ⟨s, l, hs, ps⟩ := (eventually_mem_nhdsWithin.and ((eventually_mem_set.mpr left).and
    (c.eventually (lt.eventually_right r (r.gated hS.open_))))).exists
  exact (show s < y from l).not_ge (mn ⟨hs, ps.le r⟩)

-- end internal

include h hS

/-- The landing time is exactly the future end of the observer in S. -/
public theorem Portal.halt {t : ℝ} {x : ℝ → B.world} {v : ℝ → X 4} (g : B.Flight u t x v) :
    S.Halt u t ∧ EqOn (S.shoot u.base u.vec) (B.into ∘ x) (Ico 0 t) := /-impl-/ by
  have r := hS.regular.rTwo
  have pre := (ST.geodesic_sub h.reg.rOne (thick h)).mpr
    ⟨g.geo.mono Ico_subset_Icc_self, fun _ ht => (g.inside ht).2⟩
  have seg := pre.iso h.preReg.rOne hS.regular.rOne h.isoEmb.iso
  have agree s (hs : s ∈ Ico 0 t) :=
    let z := left_mem_Ico.mpr g.pos
    And.intro (seg.mem_times ordConnected_Ico z hs) (seg.shoot r ordConnected_Ico z hs)
  simp only [sub_zero, ST.pushAlong, Function.comp_apply, g.base, g.vel] at agree
  refine ⟨⟨g.pos, fun s hs => (agree s hs).1, fun ht => ?_⟩, fun s hs => (agree s hs).2⟩
  -- Time t cannot be included: the edge does not accumulate in S.
  obtain ⟨U, b, n⟩ := h.away _ g.edge _ (ST.shoot_mem ht)
  have c := (r.geodesic_shoot _ _).cont.continuousAt ((r.isOpen_times hS.open_).mem_nhds ht)
  have reach := (c.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio t))).eventually
    (eventually_mem_set.mpr b)
  obtain ⟨s, ns, hs, inU⟩ := (((limit g).eventually n).and
    ((eventually_mem_set.mpr (Ico_mem_nhdsLT g.pos)).and reach)).exists
  exact ns ((agree s hs).2 ▸ inU)

/-- Observers who land receive light in S from all sufficiently late
emissions. Everything takes place in the specified region. -/
public theorem Portal.receives {ev : S → ℝ → Prop} (reach : B.Reaches ev)
    (hu : u ∈ B.landings base D) {region : Set S} (big : B.region ⊆ region) :
    S.Receives region ev u := /-impl-/ by
  obtain ⟨l, t, x, v, f, -⟩ := hu
  obtain ⟨stop, eq⟩ := h.halt hS f
  have stays : MapsTo (S.shoot u.base u.vec) (Ico 0 t) B.region := by
    intro y hy
    rw [eq hy]
    exact ⟨_, f.inside hy, rfl⟩
  refine ⟨by rw [times stop]; exact stays.mono_right big, ?_⟩
  -- Late emissions are off this flight.
  have esc :=
    reach.escapes _ f.geo.maps.image_subset (isCompact_Icc.image_of_continuousOn f.geo.cont)
  obtain ⟨L, o⟩ := eventually_atTop.1 esc
  refine ⟨L, ?_⟩
  intro p τ late emission
  obtain ⟨q, hq, rfl, send⟩ := reach.send _ _ emission
  have out := o τ late q hq emission
  have qr : B.into q ∈ B.region := ⟨q, hq, rfl⟩
  have ne y (pre : y ∈ Ico 0 t) : B.into q ≠ S.shoot u.base u.vec y := by
    rw [eq pre]
    exact fun e => out ⟨y, Ico_subset_Icc_self pre, h.isoEmb.emb.inj (f.inside pre) hq e.symm⟩

  -- Chronological access to flight end gives causal access even before the end.
  have access : ∃ s ∈ Ico 0 t, S.Le (B.into q) (S.shoot u.base u.vec s) := by
    have lim : Tendsto x (𝓝[<] t) (𝓝[B.world.pts] (x t)) :=
      (limit f).mono_right (nhdsWithin_mono _ sdiff_subset)
    have near := lim.eventually ((send _ f.edge).eventually_right h.reg.rOne h.gated)
    obtain ⟨s, lt, hs⟩ := (near.and (eventually_mem_set.mpr (Ico_mem_nhdsLT f.pos))).exists
    exact ⟨s, hs, by rw [eq hs]; exact h.le hS.regular (lt.le h.reg.rOne) (f.inside hs)⟩

  -- Take earliest reception; thus a ray; it stays within the region.
  obtain ⟨y, pre, pos, le, no⟩ := first_signal hS stop l (h.above qr) access ne
  have r := hS.regular.rTwo
  obtain ⟨w, n, one, e⟩ := le.exists_light r hS.open_ no (ne _ pre)
  have sub := ST.time_mono one
  rw [uIcc_of_le zero_le_one] at sub
  have start := ST.shoot_zero le.left w
  refine ⟨y, stop.2.1 pre, pos, _, _, (r.geodesic_shoot ..).mono sub, fun a ha =>
    ⟨r.shoot_lightlike (sub ha) n, big ?_⟩, start, e⟩
  have c := (r.shoot_causal le.left n.future).mono sub
  refine h.region_convex ?_ ?_ (c.le ha.1 (Icc_subset_Icc le_rfl ha.2))
    (c.le ha.2 (Icc_subset_Icc ha.1 le_rfl))
  · rwa [start]
  · change S.exp _ _ ∈ _
    exact e.symm ▸ stays pre

omit h in
/-- In patch coordinates, as needed in Theorem C. -/
public theorem Portal.last_and_receives {P : CollapsePatch S} (ph : P.bridge.Portal base Λ J)
    {ev : S → ℝ → Prop} (reach : P.bridge.Reaches ev)
    {D' : Set P.bridge.world} (hu : u ∈ P.bridge.landings base D') :
    P.Last u ∧ S.Receives P.region ev u := /-impl-/ by
  refine ⟨?_, ph.receives hS reach hu P.bridge_region.subset⟩
  obtain ⟨_, t, x, v, f, _⟩ := hu
  obtain ⟨stop, eq⟩ := ph.halt hS f
  have e := f.edge
  refine ⟨t, f.pos, times stop, x t, e.1, e.2.1, e.2.2, x,
    (limit f).mono_right nhdsWithin_le_nhds, fun s hs => ⟨?_, (eq hs).symm⟩⟩
  rw [← P.bridge_inside]
  exact f.inside hs

end Bridge

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global
