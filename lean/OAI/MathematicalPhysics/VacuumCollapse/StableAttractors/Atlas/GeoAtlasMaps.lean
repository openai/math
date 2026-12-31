module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoAtlasChart

/-!
# Smooth maps

Plots, functions, maps, and composition. For level-independent
operations we usually take arbitrary atlas orders (`m n l`), not
necessarily equal to the smoothness order `k`; when an atlas has to be
good to the full order `k`, we ask for precisely `M.Good k` (use
`hM.of_le`). A few `Good` hypotheses aren't strictly needed,
but are included for uniformity.

Plots play a central role. The `CNearAt` calculus gives regularity
of a function composed with a plot (`FuncAt.comp_plot`); in particular,
of the components of a plot in any compatible chart. Later we view
maps in source charts as plots (`mapAt_iff_plot`). We work primarily
with the local notions (`PlotAt` etc.).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Atlas

open Set Filter
open scoped Topology Accelerate FastAdditive
set_option autoImplicit false

section
variable {P Q : Type*} [TopologicalSpace P] {s : Set P} {t : Set Q} {f g : P → Q} {x : P}

-- Handy aliases.

theorem Extensions.Set.MapsTo.evWithin (h : MapsTo f s t) :
    ∀ᶠ y in 𝓝[s] x, f y ∈ t := /-impl-/
  h.preimage_mem_nhdsWithin

theorem Extensions.Set.EqOn.evWithin (h : EqOn f g s) :
    f =ᶠ[𝓝[s] x] g := /-impl-/
  h.eventuallyEq_nhdsWithin

end

open Atlas.Extensions

variable {d e a : ℕ} {M : Atlas d} {N : Atlas e} {L : Atlas a}
  {k i j m n l : ℕ∞}
  {p : M} {c : Chart d M} {b : Chart e N}
  {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {s : Set E} {x : E}
  {u u' : E → M} {r r' : M → E} {f f' : M → N} {g : N → L}

/-! ## Plots -/

theorem Plot.plotAt (hu : M.Plot k u s) (hx : x ∈ s) : M.PlotAt k u s x := /-impl-/
  ⟨hu.maps.evWithin, hu.cont x hx, hu.reg x hx⟩

theorem plot_iff : M.Plot k u s ↔ ∀ x ∈ s, M.PlotAt k u s x := /-impl-/
  ⟨fun hu _ => hu.plotAt, fun h =>
    ⟨fun x hx => (h x hx).mem.self_of_nhdsWithin hx, fun x hx => (h x hx).cont,
      fun x hx => (h x hx).reg⟩⟩

namespace PlotAt

variable (hu : M.PlotAt k u s x)
include hu

theorem of_le (hi : i ≤ k) : M.PlotAt i u s x := /-impl-/
  ⟨hu.mem, hu.cont, fun _ hc hp => (hu.reg hc hp).of_le hi⟩

theorem tendsto : Tendsto u (𝓝[s] x) (𝓝[M.pts] (u x)) := /-impl-/
  tendsto_nhdsWithin_iff.mpr ⟨hu.cont, hu.mem⟩

theorem mem_pts (hx : x ∈ s) : u x ∈ M.pts := /-impl-/
  hu.mem.self_of_nhdsWithin hx

theorem congr (hx : x ∈ s) (h : u' =ᶠ[𝓝[s] x] u) : M.PlotAt k u' s x := /-impl-/ by
  refine ⟨(h.and hu.mem).mono (fun _ hy => hy.1.symm ▸ hy.2),
    hu.cont.congr_of_eventuallyEq h (h.self_of_nhdsWithin hx), ?_⟩
  intro c hc hp
  rw [h.self_of_nhdsWithin hx] at hp
  exact (hu.reg hc hp).congr (h.fun_comp _)

theorem mono_of_mem {s' : Set E} (h : s ∈ 𝓝[s'] x) : M.PlotAt k u s' x := /-impl-/ by
  have he := nhdsWithin_le_of_mem h
  exact ⟨he hu.mem, hu.cont.tendsto.mono_left he,
    fun _ hc hp => (hu.reg hc hp).mono_of_mem_nhdsWithin h⟩

theorem mono {s' : Set E} (h : s' ⊆ s) : M.PlotAt k u s' x := /-impl-/
  hu.mono_of_mem (mem_of_superset self_mem_nhdsWithin h)

end PlotAt

theorem PlotAt.comp {u : F → M} {t : Set F} {v : E → F}
    (hu : M.PlotAt k u t (v x)) (hv : CNearAt k v s x)
    (hx : x ∈ s) (hm : ∀ᶠ y in 𝓝[s] x, v y ∈ t) : M.PlotAt k (u ∘ v) s x := /-impl-/ by
  have ht := hv.tendsto hx hm
  exact ⟨ht.eventually hu.mem, hu.cont.tendsto.comp ht,
    fun _ hc hp => (hu.reg hc hp).comp hv hx hm⟩

theorem FuncAt.comp_plot {r : M → F} (hr : M.FuncAt k r (u x)) (hu : M.PlotAt k u s x)
    (hM : M.Good m) (hx : x ∈ s) : CNearAt k (r ∘ u) s x := /-impl-/ by
  obtain ⟨c, hc, hp⟩ := hM.cover _ (hu.mem_pts hx)
  have vc := hM.valid hc
  have ht := hu.tendsto
  exact ((hr hc hp).chain (hu.reg hc hp) hx ((vc.coord_tendsto hp).comp ht)).congr
    ((ht.eventually (eventually_mem_set.mpr (vc.dom_mem hp))).mono fun _ hy =>
      congrArg r (vc.left hy).symm)

theorem plot_const (hp : p ∈ M.pts) : M.Plot k (fun _ => p) s := /-impl-/
  ⟨fun _ _ => hp, continuousOn_const, fun _ _ _ _ _ => cNearAt_const⟩

theorem IsChart.funcAt_coord (hc : M.IsChart k c) (hp : p ∈ c.dom) :
    M.FuncAt k c.coord p := /-impl-/
  fun _ ha hpa => (hc.from_compat ha).near hpa hp

theorem IsChart.plot_pt (hc : M.IsChart k c) : M.Plot k c.pt c.box := /-impl-/
  ⟨fun _ => hc.pt_mem, hc.inv_cont,
    fun _ hx _ hb hp => (hc.to_compat hb).near' hc.toValid ⟨hx, hp⟩⟩

/-- It suffices to check plot regularity in a single compatible chart.
No separate continuity verification is needed. -/
theorem PlotAt.of_chart (hc : M.IsChart k c) (hx : x ∈ s) (hm : ∀ᶠ y in 𝓝[s] x, u y ∈ c.dom)
    (h : CNearAt k (c.coord ∘ u) s x) : M.PlotAt k u s x := /-impl-/ by
  have hp := hm.self_of_nhdsWithin hx
  have hp' := hc.plot_pt.plotAt (hc.maps hp)
  exact (hp'.comp (v := c.coord ∘ u) h hx (hm.mono fun _ hy => hc.maps hy)).congr hx
    (hm.mono fun _ hy => (hc.left hy).symm)

theorem PlotAt.in_chart (hu : M.PlotAt k u s x) (hM : M.Good m) (hc : M.IsChart k c) (hx : x ∈ s)
    (hp : u x ∈ c.dom) :
    CNearAt k (c.coord ∘ u) s x := /-impl-/
  (hc.funcAt_coord hp).comp_plot hu hM hx

theorem PlotAt.eventually (hu : M.PlotAt k u s x) (hM : M.Good k) (hx : x ∈ s) :
    ∀ᶠ y in 𝓝[s] x, M.PlotAt k u s y := /-impl-/ by
  obtain ⟨c, hc, hp⟩ := hM.cover _ (hu.mem_pts hx)
  have vc := hM.isChart hc
  have hm := hu.tendsto.eventually (eventually_mem_set.mpr (vc.dom_mem hp))
  filter_upwards [(hu.reg hc hp).eventually, eventually_eventually_nhdsWithin.mpr hm,
    self_mem_nhdsWithin] with y hr hmy hy
  exact .of_chart vc hy hmy hr

theorem Plot.of_le (hu : M.Plot k u s) (hi : i ≤ k) : M.Plot i u s := /-impl-/
  plot_iff.mpr fun _ hx => (hu.plotAt hx).of_le hi

theorem Plot.mono (hu : M.Plot k u s) {s' : Set E} (h : s' ⊆ s) : M.Plot k u s' := /-impl-/
  plot_iff.mpr fun _ hx => (hu.plotAt (h hx)).mono h

theorem Plot.congr (hu : M.Plot k u s) (h : EqOn u' u s) : M.Plot k u' s := /-impl-/
  plot_iff.mpr fun _ hx => (hu.plotAt hx).congr hx h.evWithin

theorem Plot.in_chart (hu : M.Plot k u s) (hM : M.Good m) (hc : M.IsChart k c) (hx : x ∈ s)
    (hp : u x ∈ c.dom) :
    CNearAt k (c.coord ∘ u) s x := /-impl-/
  (hu.plotAt hx).in_chart hM hc hx hp

theorem Plot.of_chart (hc : M.IsChart k c) (hm : MapsTo u s c.dom)
    (h : CNear k (c.coord ∘ u) s) : M.Plot k u s := /-impl-/
  plot_iff.mpr fun x hx => .of_chart hc hx hm.evWithin (h x hx)

theorem Plot.comp {u : F → M} {t : Set F} {v : E → F}
    (hu : M.Plot k u t) (hv : CNear k v s) (hm : MapsTo v s t) :
    M.Plot k (u ∘ v) s := /-impl-/
  plot_iff.mpr fun x hx => (hu.plotAt (hm hx)).comp (hv x hx) hx hm.evWithin

/-! ## Functions -/

theorem Func.funcAt (hr : M.Func k r) (hp : p ∈ M.pts) : M.FuncAt k r p := /-impl-/
  hr _ hp

theorem FuncAt.of_le (hr : M.FuncAt k r p) (hi : i ≤ k) : M.FuncAt i r p := /-impl-/
  fun _ hc hp => (hr hc hp).of_le hi

theorem Func.of_le (hr : M.Func k r) (hi : i ≤ k) : M.Func i r := /-impl-/
  fun p hp => (hr p hp).of_le hi

theorem funcAt_const {v : E} : M.FuncAt k (fun _ => v) p := /-impl-/
  fun _ _ _ => cNearAt_const

theorem func_const {v : E} : M.Func k (fun _ => v) := /-impl-/
  fun _ _ => funcAt_const

theorem Func.comp_plot {r : M → F} (hr : M.Func k r) (hu : M.Plot k u s) (hM : M.Good m) :
    CNear k (r ∘ u) s := /-impl-/
  fun _ hx => (hr _ (hu.maps hx)).comp_plot (hu.plotAt hx) hM hx

theorem FuncAt.continuousWithinAt (hr : M.FuncAt k r p) (hM : M.Good m) (hp : p ∈ M.pts) :
    ContinuousWithinAt r M.pts p := /-impl-/ by
  obtain ⟨a, ha, hpa⟩ := hM.cover _ hp
  have va := hM.valid ha
  exact (va.continuousWithinAt_iff hpa).mpr ((hr ha hpa).continuousWithinAt (va.maps hpa))

theorem FuncAt.tendsto (hr : M.FuncAt k r p) (hM : M.Good m) (hp : p ∈ M.pts)
    (hm : ∀ᶠ q in 𝓝[M.pts] p, r q ∈ s) :
    Tendsto r (𝓝[M.pts] p) (𝓝[s] (r p)) := /-impl-/
  tendsto_nhdsWithin_iff.mpr ⟨hr.continuousWithinAt hM hp, hm⟩

theorem Func.continuousOn (hr : M.Func k r) (hM : M.Good m) : ContinuousOn r M.pts := /-impl-/
  fun p hp => (hr p hp).continuousWithinAt hM hp

theorem FuncAt.congr (hr : M.FuncAt k r p) (hM : M.Good m)
    (h : r' =ᶠ[𝓝[M.pts] p] r) : M.FuncAt k r' p := /-impl-/
  fun _ ha hp => (hr ha hp).congr (((hM.valid ha).pt_tendsto' hp).eventually h)

theorem Func.congr (hr : M.Func k r) (hM : M.Good m) (h : EqOn r' r M.pts) :
    M.Func k r' := /-impl-/
  fun p hp => (hr p hp).congr hM h.evWithin

theorem FuncAt.post_near (hr : M.FuncAt k r p) {v : E → F} (hv : CNearAt k v s (r p))
    (hM : M.Good m) (hm : ∀ᶠ q in 𝓝[M.pts] p, r q ∈ s) :
    M.FuncAt k (v ∘ r) p := /-impl-/ by
  intro a ha hp
  have va := hM.valid ha
  exact hv.chain (hr ha hp) (va.maps hp)
    ((hr.tendsto hM (va.mem hp) hm).comp (va.pt_tendsto' hp))

theorem Func.post_near (hr : M.Func k r) {v : E → F} (hv : CNear k v s)
    (hM : M.Good m) (hm : MapsTo r M.pts s) : M.Func k (v ∘ r) := /-impl-/
  fun p hp => (hr p hp).post_near (hv _ (hm hp)) hM hm.evWithin

theorem FuncAt.in_chart (hr : M.FuncAt k r p) (hM : M.Good m) (hc : M.IsChart k c)
    (hp : p ∈ c.dom) :
    CNearAt k (r ∘ c.pt) c.box (c.coord p) := /-impl-/ by
  have hr' : M.FuncAt k r (c.pt (c.coord p)) := by rwa [hc.left hp]
  exact hr'.comp_plot (hc.plot_pt.plotAt (hc.maps hp)) hM (hc.maps hp)

theorem FuncAt.of_chart (hM : M.Good m) (hc : M.IsChart k c) (hp : p ∈ c.dom)
    (h : CNearAt k (r ∘ c.pt) c.box (c.coord p)) : M.FuncAt k r p := /-impl-/ by
  have ev : ∀ᶠ q in 𝓝[M.pts] p, q ∈ c.dom := hc.dom_mem hp
  exact ((hc.funcAt_coord hp).post_near h hM (ev.mono fun _ hq => hc.maps hq)).congr hM
    (ev.mono fun _ hq => congrArg r (hc.left hq).symm)

theorem Func.in_chart (hr : M.Func k r) (hM : M.Good m) (hc : M.IsChart k c) :
    CNear k (r ∘ c.pt) c.box := /-impl-/
  hr.comp_plot hc.plot_pt hM

-- For members of the given atlas we don't need compatibility at order k.

theorem Func.on_box (hr : M.Func k r) (hM : M.Good m) (hc : c ∈ M.charts) :
    CNear k (r ∘ c.pt) c.box := /-impl-/ by
  have va := hM.valid hc
  exact va.bij.forall.mpr fun _ hp => hr _ (va.mem hp) hc hp

theorem func_iff (hM : M.Good m) :
    M.Func k r ↔ ∀ c ∈ M.charts, CNear k (r ∘ c.pt) c.box := /-impl-/
  ⟨fun hr _ => hr.on_box hM,
    fun h _ _ _ hc hp => h _ hc _ ((hM.valid hc).maps hp)⟩

theorem FuncAt.eventually (hr : M.FuncAt k r p) (hM : M.Good k) (hp : p ∈ M.pts) :
    ∀ᶠ q in 𝓝[M.pts] p, M.FuncAt k r q := /-impl-/ by
  obtain ⟨a, ha, hpa⟩ := hM.cover _ hp
  have va := hM.isChart ha
  filter_upwards [va.dom_mem hpa, (va.coord_tendsto hpa).eventually (hr ha hpa).eventually]
    with q hq h
  exact .of_chart hM va hq h

/-! ### Operations -/

theorem FuncAt.post_local (hr : M.FuncAt k r p) (hM : M.Good m) {v : E → F}
    (hv : ∀ᶠ y in 𝓝 (r p), CAt k v y) : M.FuncAt k (v ∘ r) p := /-impl-/
  hr.post_near (.of_eventually (s := univ) (by rwa [nhdsWithin_univ]))
    hM (Eventually.of_forall fun _ => trivial)

theorem Func.post_local (hr : M.Func k r) (hM : M.Good m) {v : E → F}
    (hv : ∀ p ∈ M.pts, CAt k v (r p)) : M.Func k (v ∘ r) := /-impl-/
  fun p hp _ ha hpa =>
    ((hr p hp) ha hpa).post_of_eventually
      (((hM.valid ha).pt_tendsto' hpa).eventually (eventually_nhdsWithin_of_forall hv))

namespace FuncAt

theorem post (hr : M.FuncAt k r p) {v : E → F} (hv : ContDiff ℝ k v) :
    M.FuncAt k (v ∘ r) p := /-impl-/
  fun _ ha hp => (hr ha hp).post hv

theorem prodMk (hr : M.FuncAt k r p) {v : M → F} (hv : M.FuncAt k v p) :
    M.FuncAt k (fun p => (r p, v p)) p := /-impl-/
  fun _ ha hp => (hr ha hp).prodMk (hv ha hp)

theorem add (hr : M.FuncAt k r p) (hr' : M.FuncAt k r' p) :
    M.FuncAt k (fun p => r p + r' p) p := /-impl-/
  fun _ ha hp => (hr ha hp).add (hr' ha hp)

theorem smul {v : M → ℝ} (hv : M.FuncAt k v p) (hr : M.FuncAt k r p) :
    M.FuncAt k (fun p => v p • r p) p := /-impl-/
  fun _ ha hp => (hv ha hp).smul (hr ha hp)

theorem mul {v r : M → ℝ} (hv : M.FuncAt k v p) (hr : M.FuncAt k r p) :
    M.FuncAt k (fun p => v p * r p) p := /-impl-/
  hv.smul hr

theorem pi {ι : Type} [Fintype ι] {v : M → ι → E}
    (h : ∀ i, M.FuncAt k (fun p => v p i) p) :
    M.FuncAt k v p := /-impl-/
  fun _ ha hp => .pi fun i => h i ha hp

end FuncAt

namespace Func

theorem post (hr : M.Func k r) {v : E → F} (hv : ContDiff ℝ k v) :
    M.Func k (v ∘ r) := /-impl-/
  fun p hp => (hr p hp).post hv

theorem prodMk (hr : M.Func k r) {v : M → F} (hv : M.Func k v) :
    M.Func k (fun p => (r p, v p)) := /-impl-/
  fun p hp => (hr p hp).prodMk (hv p hp)

theorem add (hr : M.Func k r) (hr' : M.Func k r') :
    M.Func k (fun p => r p + r' p) := /-impl-/
  fun p hp => (hr p hp).add (hr' p hp)

theorem smul {v : M → ℝ} (hv : M.Func k v) (hr : M.Func k r) :
    M.Func k (fun p => v p • r p) := /-impl-/
  fun p hp => (hv p hp).smul (hr p hp)

theorem mul {v r : M → ℝ} (hv : M.Func k v) (hr : M.Func k r) :
    M.Func k (fun p => v p * r p) := /-impl-/
  hv.smul hr

theorem pi {ι : Type} [Fintype ι] {v : M → ι → E}
    (h : ∀ i, M.Func k (fun p => v p i)) :
    M.Func k v := /-impl-/
  fun p hp => .pi fun i => h i p hp

end Func

/-! ## Maps -/

theorem Map.mapAt (hf : M.Map N k f) (hp : p ∈ M.pts) : M.MapAt N k f p := /-impl-/
  ⟨hf.maps.evWithin, hf.cont _ hp, fun _ hc hpc => hf.reg hc _ hpc⟩

theorem map_iff (hM : M.Good m) : M.Map N k f ↔ ∀ p ∈ M.pts, M.MapAt N k f p := /-impl-/
  ⟨fun hf _ => hf.mapAt, fun h =>
    ⟨fun p hp => (h p hp).mem.self_of_nhdsWithin hp, fun p hp => (h p hp).cont,
      fun _ hc p hp => (h p ((hM.valid hc).mem hp)).reg hc hp⟩⟩

theorem MapAt.of_le (hf : M.MapAt N k f p) (hi : i ≤ k) : M.MapAt N i f p := /-impl-/
  ⟨hf.mem, hf.cont, fun _ hc hp _ hb hq => (hf.reg hc hp hb hq).of_le hi⟩

theorem Map.of_le (hf : M.Map N k f) (hi : i ≤ k) : M.Map N i f := /-impl-/
  ⟨hf.maps, hf.cont, fun _ hc p hp _ hb hq => (hf.reg hc p hp hb hq).of_le hi⟩

theorem MapAt.tendsto (hf : M.MapAt N k f p) :
    Tendsto f (𝓝[M.pts] p) (𝓝[N.pts] (f p)) := /-impl-/
  tendsto_nhdsWithin_iff.mpr ⟨hf.cont, hf.mem⟩

theorem MapAt.mem_pts (hf : M.MapAt N k f p) (hp : p ∈ M.pts) : f p ∈ N.pts := /-impl-/
  hf.mem.self_of_nhdsWithin hp

/-- Checking the mapping property in source charts. (See `of_plot` and
`comp_pt` below for the single-chart variant.) -/
theorem mapAt_iff_plot (hM : M.Good m) (hp : p ∈ M.pts) :
    M.MapAt N k f p ↔
      ∀ ⦃c⦄, c ∈ M.charts → p ∈ c.dom →
        N.PlotAt k (f ∘ c.pt) c.box (c.coord p) := /-impl-/ by
  constructor
  · intro hf a ha hpa
    have va := hM.valid ha
    refine ⟨(va.eventually_iff hpa).mp hf.mem, (va.continuousWithinAt_iff hpa).mp hf.cont, ?_⟩
    intro b hb hq
    rw [Function.comp_apply, va.left hpa] at hq
    exact hf.reg ha hpa hb hq
  · intro h
    obtain ⟨a, ha, hpa⟩ := hM.cover _ hp
    have va := hM.valid ha
    refine ⟨(va.eventually_iff hpa).mpr (h ha hpa).mem,
      (va.continuousWithinAt_iff hpa).mpr (h ha hpa).cont, ?_⟩
    intro c hc hpc b hb hq
    exact (h hc hpc).reg hb (by rwa [Function.comp_apply, (hM.valid hc).left hpc])

theorem map_iff_plots (hM : M.Good m) :
    M.Map N k f ↔ ∀ c ∈ M.charts, N.Plot k (f ∘ c.pt) c.box := /-impl-/ by
  rw [map_iff hM]
  constructor
  · intro h c hc
    have g := hM.valid hc
    exact plot_iff.mpr (g.bij.forall.mpr fun p hp =>
      (mapAt_iff_plot hM (g.mem hp)).mp (h _ (g.mem hp)) hc hp)
  · intro h p hp
    exact (mapAt_iff_plot hM hp).mpr fun c hc hpc => (h _ hc).plotAt ((hM.valid hc).maps hpc)

theorem mapAt_iff_func :
    M.MapAt N k f p ↔ Tendsto f (𝓝[M.pts] p) (𝓝[N.pts] (f p)) ∧
      ∀ b ∈ N.charts, f p ∈ b.dom → M.FuncAt k (b.coord ∘ f) p := /-impl-/
  ⟨fun h => ⟨h.tendsto, fun _ hb hq _ hc hpc => h.reg hc hpc hb hq⟩,
    fun h => ⟨h.1 self_mem_nhdsWithin, h.1.mono_right nhdsWithin_le_nhds,
      fun _ hc hpc _ hb hq => h.2 _ hb hq hc hpc⟩⟩

theorem MapAt.congr (hf : M.MapAt N k f p) (hM : M.Good m) (hp : p ∈ M.pts)
    (h : f' =ᶠ[𝓝[M.pts] p] f) : M.MapAt N k f' p := /-impl-/
  (mapAt_iff_plot hM hp).mpr fun _ hc hpc =>
    have vc := hM.valid hc
    ((mapAt_iff_plot hM hp).mp hf hc hpc).congr (vc.maps hpc)
      ((vc.pt_tendsto' hpc).eventually h)

theorem Map.congr (hf : M.Map N k f) (hM : M.Good m) (h : EqOn f' f M.pts) :
    M.Map N k f' := /-impl-/
  (map_iff hM).mpr fun _ hp => (hf.mapAt hp).congr hM hp h.evWithin

theorem MapAt.comp_plot (hf : M.MapAt N k f (u x)) (hu : M.PlotAt k u s x) (hM : M.Good m)
    (_hN : N.Good n) (hx : x ∈ s) :
    N.PlotAt k (f ∘ u) s x := /-impl-/ by
  have ht := hu.tendsto
  refine ⟨ht.eventually hf.mem, hf.cont.tendsto.comp ht, ?_⟩
  intro b hb hq
  exact ((mapAt_iff_func.mp hf).2 b hb hq).comp_plot hu hM hx

theorem Map.comp_plot (hf : M.Map N k f) (hu : M.Plot k u s) (hM : M.Good m) (hN : N.Good n) :
    N.Plot k (f ∘ u) s := /-impl-/
  plot_iff.mpr fun _ hx =>
    (hf.mapAt (hu.maps hx)).comp_plot (hu.plotAt hx) hM hN hx

theorem MapAt.comp_pt (hf : M.MapAt N k f p) (hM : M.Good m) (hN : N.Good n) (hc : M.IsChart k c)
    (hp : p ∈ c.dom) :
    N.PlotAt k (f ∘ c.pt) c.box (c.coord p) := /-impl-/ by
  have hf' : M.MapAt N k f (c.pt (c.coord p)) := by rwa [hc.left hp]
  exact hf'.comp_plot (hc.plot_pt.plotAt (hc.maps hp)) hM hN (hc.maps hp)

theorem MapAt.in_chart (hf : M.MapAt N k f p) (hM : M.Good m) (hN : N.Good n)
    (hc : M.IsChart k c) (hb : N.IsChart k b) (hp : p ∈ c.dom) (hq : f p ∈ b.dom) :
    CNearAt k (b.coord ∘ f ∘ c.pt) c.box (c.coord p) := /-impl-/
  (hf.comp_pt hM hN hc hp).in_chart hN hb (hc.maps hp)
    (by rwa [Function.comp_apply, hc.left hp])

theorem Map.in_chart (hf : M.Map N k f) (hM : M.Good m) (hN : N.Good n)
    (hc : M.IsChart k c) (hb : N.IsChart k b) (hp : p ∈ c.dom) (hq : f p ∈ b.dom) :
    CNearAt k (b.coord ∘ f ∘ c.pt) c.box (c.coord p) := /-impl-/
  (hf.mapAt (hc.mem hp)).in_chart hM hN hc hb hp hq

theorem MapAt.of_plot (hM : M.Good m) (hc : M.IsChart k c) (hp : p ∈ c.dom)
    (h : N.PlotAt k (f ∘ c.pt) c.box (c.coord p)) : M.MapAt N k f p := /-impl-/ by
  refine ⟨(hc.eventually_iff hp).mpr h.mem, (hc.continuousWithinAt_iff hp).mpr h.cont, ?_⟩
  intro a ha hpa b hb hq
  have hr : M.FuncAt k (b.coord ∘ f) p :=
    .of_chart hM hc hp (h.reg hb (by rwa [Function.comp_apply, hc.left hp]))
  exact hr ha hpa

/-- Check in a single compatible chart on each side. The map should take a
neighborhood into the target chart, and have regular coordinate expression. -/
theorem MapAt.of_chart (hM : M.Good m) (_hN : N.Good n)
    (hc : M.IsChart k c) (hb : N.IsChart k b) (hp : p ∈ c.dom)
    (hm : ∀ᶠ q in 𝓝[M.pts] p, f q ∈ b.dom)
    (h : CNearAt k (b.coord ∘ f ∘ c.pt) c.box (c.coord p)) :
    M.MapAt N k f p := /-impl-/
  .of_plot hM hc hp (.of_chart hb (hc.maps hp) ((hc.pt_tendsto' hp).eventually hm) h)

theorem MapAt.eventually (hf : M.MapAt N k f p) (hM : M.Good k) (hN : N.Good k) (hp : p ∈ M.pts) :
    ∀ᶠ q in 𝓝[M.pts] p, M.MapAt N k f q := /-impl-/ by
  obtain ⟨c, hc, hpc⟩ := hM.exists_chart hp
  have he := (hf.comp_pt hM hN hc hpc).eventually hN (hc.maps hpc)
  filter_upwards [hc.dom_mem hpc, (hc.coord_tendsto hpc).eventually he] with q hq h
  exact .of_plot hM hc hq h

theorem MapAt.comp (hg : N.MapAt L k g (f p)) (hf : M.MapAt N k f p)
    (hM : M.Good m) (hN : N.Good n) (hL : L.Good l) (hp : p ∈ M.pts) :
    M.MapAt L k (g ∘ f) p := /-impl-/ by
  refine (mapAt_iff_plot hM hp).mpr fun c hc hpc => ?_
  have vc := hM.valid hc
  have hg' : N.MapAt L k g ((f ∘ c.pt) (c.coord p)) := by rwa [Function.comp_apply, vc.left hpc]
  exact hg'.comp_plot ((mapAt_iff_plot hM hp).mp hf hc hpc) hN hL (vc.maps hpc)

theorem FuncAt.comp {v : N → E} (hv : N.FuncAt k v (f p)) (hf : M.MapAt N k f p)
    (hM : M.Good m) (hN : N.Good n) (hp : p ∈ M.pts) : M.FuncAt k (v ∘ f) p := /-impl-/ by
  intro c hc hpc
  have vc := hM.valid hc
  have hv' : N.FuncAt k v ((f ∘ c.pt) (c.coord p)) := by rwa [Function.comp_apply, vc.left hpc]
  exact hv'.comp_plot ((mapAt_iff_plot hM hp).mp hf hc hpc) hN (vc.maps hpc)

theorem PlotAt.comp_func {u : E → N} (hu : N.PlotAt k u s (r p)) (hr : M.FuncAt k r p)
    (hM : M.Good m) (_hN : N.Good n) (hp : p ∈ M.pts)
    (hm : ∀ᶠ q in 𝓝[M.pts] p, r q ∈ s) : M.MapAt N k (u ∘ r) p := /-impl-/ by
  refine (mapAt_iff_plot hM hp).mpr fun c hc hpc => ?_
  have vc := hM.valid hc
  have hu' : N.PlotAt k u s ((r ∘ c.pt) (c.coord p)) := by rwa [Function.comp_apply, vc.left hpc]
  exact hu'.comp (hr hc hpc) (vc.maps hpc) ((vc.pt_tendsto' hpc).eventually hm)

theorem MapAt.coord_comp (hf : M.MapAt N k f p) (hM : M.Good m) (hN : N.Good n)
    (hb : N.IsChart k b) (hp : p ∈ M.pts) (hq : f p ∈ b.dom) :
    M.FuncAt k (b.coord ∘ f) p := /-impl-/
  (hb.funcAt_coord hq).comp hf hM hN hp

theorem MapAt.of_coord (hM : M.Good m) (hN : N.Good n) (hb : N.IsChart k b) (hp : p ∈ M.pts)
    (hm : ∀ᶠ q in 𝓝[M.pts] p, f q ∈ b.dom)
    (h : M.FuncAt k (b.coord ∘ f) p) : M.MapAt N k f p := /-impl-/ by
  have he := hb.plot_pt.plotAt (hb.maps (hm.self_of_nhdsWithin hp))
  exact (he.comp_func (r := b.coord ∘ f) h hM hN hp (hm.mono fun _ hy => hb.maps hy)).congr
    hM hp (hm.mono fun _ hy => (hb.left hy).symm)

theorem Good.map_id (hM : M.Good k) : M.Map M k id := /-impl-/
  ⟨fun _ => id, continuousOn_id, fun _ hc _ hp _ hb hq => (hM.compat hc hb).near hp hq⟩

theorem map_const {q : N} (hq : q ∈ N.pts) : M.Map N k (fun _ => q) := /-impl-/
  ⟨fun _ _ => hq, continuousOn_const, fun _ _ _ _ b _ _ => cNearAt_const (c := b.coord q)⟩

theorem Map.comp (hg : N.Map L k g) (hf : M.Map N k f)
    (hM : M.Good m) (hN : N.Good n) (hL : L.Good l) : M.Map L k (g ∘ f) := /-impl-/
  (map_iff hM).mpr fun _ hp =>
    (hg.mapAt (hf.maps hp)).comp (hf.mapAt hp) hM hN hL hp

theorem Func.comp {v : N → E} (hv : N.Func k v) (hf : M.Map N k f)
    (hM : M.Good m) (hN : N.Good n) : M.Func k (v ∘ f) := /-impl-/
  fun _ hp => (hv _ (hf.maps hp)).comp (hf.mapAt hp) hM hN hp

theorem Plot.comp_func {u : E → N} (hu : N.Plot k u s) (hr : M.Func k r)
    (hM : M.Good m) (hN : N.Good n) (hm : MapsTo r M.pts s) : M.Map N k (u ∘ r) := /-impl-/
  (map_iff hM).mpr fun _ hp =>
    (hu.plotAt (hm hp)).comp_func (hr _ hp) hM hN hp hm.evWithin

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Atlas
