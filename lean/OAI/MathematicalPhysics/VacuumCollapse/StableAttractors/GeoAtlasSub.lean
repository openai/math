module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Atlas.ThickSub
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Atlas.GeoAtlasInverse
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import Mathlib.Analysis.Calculus.ContDiff.Operations

-- internal

/-!
# Restrictions and Euclidean atlases

`M.sub U` restricts to `M.pts ∩ U`; it is good (at a given order) if
`M` is good and `M.ThickSub U`. We use suffix `_dom` for subsetting on the source
and `_cod` for subsetting on the target when ambiguity is possible.

Also `euclid` on subsets of `X d`, with charts themselves viewed as
maps; `FuncAt.exists_chart` constructs a compatible chart given a
sufficiently regular, nonsingular map into Euclidean space.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

open Atlas.Extensions
open _root_.Set Filter
open scoped Topology Accelerate FastAdditive
set_option autoImplicit false

theorem RelOpen.thickSub {d : ℕ} {M : Atlas d} {U : Set M}
    (h : RelOpen M.pts U) : M.ThickSub U := /-impl-/
  fun _ hp => subset_closure ⟨hp.1, h.nhds hp.2⟩

namespace Chart.Valid
variable {d : ℕ} {P : Type} [TopologicalSpace P] {c : Chart d P}
  {s U : Set P} {p : P}

theorem sub_nhds (hc : c.Valid s) (hp : p ∈ c.dom) :
    (c.sub U).box ∈ 𝓝[c.box] (c.coord p) ↔ U ∈ 𝓝[s] p := /-impl-/ by
  rw [← hc.pt_map' hp, mem_map]
  exact ⟨fun h => mem_of_superset h inter_subset_right, inter_mem self_mem_nhdsWithin⟩

theorem sub_homeo (hc : c.Valid s) (U : Set P) :
    HomeoOn (c.sub U).dom (c.sub U).box c.coord c.pt := /-impl-/
  hc.restrict_inter U

end Chart.Valid

namespace Atlas

variable {d e : ℕ} {M : Atlas d} {N : Atlas e}
  {k m n : ℕ∞} {p : M} {c : Chart d M}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s : Set E} {x : E} {u : E → M} {r : M → E} {f : M → N}
  {U : Set M} {V : Set N}

/-! ## Thick subsets -/

theorem sub_pts : (M.sub U).pts = M.pts ∩ U := rfl

theorem sub_chart (hc : c ∈ M.charts) (U : Set M) : c.sub U ∈ (M.sub U).charts := /-impl-/
  ⟨c, hc, rfl⟩

theorem thickSub_of_isOpen (h : IsOpen U) : M.ThickSub U := /-impl-/
  fun _ hp => subset_closure ⟨hp.1, nhdsWithin_le_nhds (h.mem_nhds hp.2)⟩

theorem thickSub_of_relOpen (h : RelOpen M.pts (M.pts ∩ U)) : M.ThickSub U := /-impl-/
  fun _ hp => subset_closure ⟨hp.1, mem_of_superset (h.nhds hp) inter_subset_right⟩

theorem ThickSub.sandwich (hU : M.ThickSub U) {U' : Set M}
    (hs : M.pts ∩ U ⊆ U') (ht : M.pts ∩ U' ⊆ closure (M.pts ∩ U)) :
    M.ThickSub U' := /-impl-/
  ht.trans ((closure_minimal hU isClosed_closure).trans
    (closure_mono fun _ hp =>
      ⟨hp.1, mem_of_superset (inter_mem self_mem_nhdsWithin hp.2) hs⟩))

theorem interior_sub_iff (hM : M.Good m) :
    (M.sub U).Interior p ↔ M.Interior p ∧ U ∈ 𝓝[M.pts] p := /-impl-/ by
  constructor
  · intro hi
    have hx (a) (ha : a ∈ M.charts) (hp : p ∈ a.dom) : a.coord p ∈ interior (a.sub U).box :=
      hi.2 (sub_chart ha U) ⟨hp, hi.1.2⟩
    refine ⟨⟨hi.1.1, fun a ha hp => interior_mono inter_subset_left (hx a ha hp)⟩, ?_⟩
    obtain ⟨a, ha, hp⟩ := hM.cover _ hi.1.1
    exact ((hM.valid ha).sub_nhds hp).mp
      (nhdsWithin_le_nhds (mem_interior_iff_mem_nhds.mp (hx a ha hp)))
  · rintro ⟨hi, hn⟩
    refine ⟨⟨hi.1, mem_of_mem_nhdsWithin hi.1 hn⟩, ?_⟩
    rintro _ ⟨a, ha, rfl⟩ hp
    change a.coord p ∈ _
    rw [mem_interior_iff_mem_nhds, ← nhdsWithin_eq_nhds.mpr
      (mem_interior_iff_mem_nhds.mp (hi.2 ha hp.1))]
    exact ((hM.valid ha).sub_nhds hp.1).mpr hn

-- begin internal

private theorem closure_interior {P : Type} [TopologicalSpace P] {s t : Set P} {p : P}
    (hs : Thick s) (hp : p ∈ s) (ht : t ∈ 𝓝[s] p) : p ∈ closure (interior t) := by
  obtain ⟨u, hu, hp, hut⟩ := exists_relOpen hp ht
  exact closure_mono (interior_mono hut) (hs.relOpen hu hp)

-- end internal

theorem ThickSub.valid (hU : M.ThickSub U) (hc : c.Valid M.pts) :
    (c.sub U).Valid (M.sub U).pts := /-impl-/ by
  refine ⟨hc.sub_homeo U, ?_, ?_, fun _ hp => hc.det _ hp.1⟩
  · obtain ⟨v, ho, he⟩ := relOpen_iff.mp hc.isOpen
    refine relOpen_iff.mpr ⟨v, ho, ?_⟩
    rw [Chart.sub_dom, he, inter_right_comm]
  · intro x hx
    -- Near x we frequently find points of the original box with U a
    -- relative neighborhood. These are in the closure of the required
    -- interior; hence so is x.
    have h : ∃ᶠ p in 𝓝[M.pts] (c.pt x), U ∈ 𝓝[M.pts] p :=
      frequently_nhdsWithin_iff.mpr ((mem_closure_iff_frequently.mp
        (hU ⟨hc.pt_mem hx.1, hx.2⟩)).mono fun _ hp => ⟨hp.2, hp.1⟩)
    rw [← hc.pt_map hx.1, frequently_map] at h
    refine isClosed_closure.mem_of_frequently_of_tendsto ?_
      (tendsto_id'.mpr (nhdsWithin_le_nhds (s := c.box)))
    refine (h.and_eventually eventually_mem_nhdsWithin).mono fun y hy => ?_
    apply closure_interior hc.thick hy.2
    have hn := (hc.sub_nhds (hc.inv_maps hy.2)).mpr hy.1
    rwa [hc.right hy.2] at hn

theorem ThickSub.compat (hU : M.ThickSub U) {b : Chart d M}
    (hc : c.Valid M.pts) (h : c.Compat b k) :
    (c.sub U).Compat (b.sub U) k := /-impl-/ by
  intro p hp hq
  obtain ⟨hr, he⟩ := h p hp.1 hq.1
  have vc := hU.valid hc
  exact ⟨hr.mono inter_subset_left, ((hr.of_le le_sup_left).eJac_mono
    inter_subset_left vc.thick (vc.maps hp)).trans he⟩

/-- Restrict to a thick subset (in particular a relatively open subset). -/
theorem Good.sub (hM : M.Good k) (hU : M.ThickSub U) : (M.sub U).Good k := /-impl-/ by
  constructor
  · intro p hp
    obtain ⟨a, ha, hpa⟩ := hM.cover _ hp.1
    exact ⟨_, sub_chart ha U, ⟨hpa, hp.2⟩⟩
  · rintro _ ⟨a, ha, rfl⟩; exact hU.valid (hM.valid ha)
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact hU.compat (hM.valid ha) (hM.compat ha hb)

theorem Good.sub_rel (hM : M.Good k) (hU : RelOpen M.pts U) : (M.sub U).Good k := /-impl-/
  hM.sub hU.thickSub

theorem IsChart.sub (hc : M.IsChart k c) (hM : M.Good m) (hU : M.ThickSub U) :
    (M.sub U).IsChart k (c.sub U) := /-impl-/ by
  refine ⟨hU.valid hc.toValid, ?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩; exact hU.compat (hM.valid ha) (hc.from_compat ha)
  · rintro _ ⟨a, ha, rfl⟩; exact hU.compat hc.toValid (hc.to_compat ha)

theorem Good.thickSub (h : (M.sub U).Good k) (hM : M.Good m) : M.ThickSub U := /-impl-/ by
  intro p hp
  rw [mem_closure_iff_frequently]
  refine ((h.frequently_interior hp).filter_mono nhdsWithin_le_nhds).mono fun _ hi => ?_
  obtain ⟨hi, hn⟩ := (interior_sub_iff hM).mp hi
  exact ⟨hi.1, hn⟩

theorem open_sub_iff (hM : M.Good m) :
    (M.sub U).Open ↔ ∀ p ∈ M.pts ∩ U, M.Interior p ∧ U ∈ 𝓝[M.pts] p := /-impl-/ by
  constructor
  · intro ho p hp
    refine (interior_sub_iff hM).mp ⟨hp, ?_⟩
    rintro _ ⟨a, ha, rfl⟩ hpa
    rw [(ho _ (sub_chart ha U)).interior_eq]
    exact ((hM.valid ha).sub_homeo U).maps hpa
  · intro h
    have hU : M.ThickSub U := fun _ hp => subset_closure ⟨hp.1, (h _ hp).2⟩
    exact (hM.sub hU).open_iff.mpr fun _ hp => (interior_sub_iff hM).mpr (h _ hp)

theorem Open.sub (ho : M.Open) (hM : M.Good m) (hU : RelOpen M.pts U) :
    (M.sub U).Open := /-impl-/
  (open_sub_iff hM).mpr fun _ hp => ⟨ho.interior hM hp.1, hU.nhds hp.2⟩

/-! ## Maps -/

theorem FuncAt.sub (hr : M.FuncAt k r p) (U : Set M) : (M.sub U).FuncAt k r p := /-impl-/ by
  rintro _ ⟨a, ha, rfl⟩ hp
  exact (hr ha hp.1).mono inter_subset_left

theorem Func.sub (hr : M.Func k r) (U : Set M) : (M.sub U).Func k r := /-impl-/
  fun p hp => (hr p hp.1).sub U

theorem FuncAt.of_sub (hr : (M.sub U).FuncAt k r p) (hM : M.Good m) (hp : p ∈ M.pts)
    (hu : U ∈ 𝓝[M.pts] p) :
    M.FuncAt k r p := /-impl-/
  fun _ ha hpa =>
    (hr (sub_chart ha U) ⟨hpa, mem_of_mem_nhdsWithin hp hu⟩).mono_of_mem_nhdsWithin
      (((hM.valid ha).sub_nhds hpa).mpr hu)

theorem MapAt.sub_dom (hf : M.MapAt N k f p) (U : Set M) :
    (M.sub U).MapAt N k f p := /-impl-/ by
  refine ⟨hf.mem.filter_mono (nhdsWithin_mono _ inter_subset_left),
    hf.cont.mono inter_subset_left, ?_⟩
  rintro _ ⟨a, ha, rfl⟩ hp b hb hq
  exact (hf.reg ha hp.1 hb hq).mono inter_subset_left

theorem Map.sub_dom (hf : M.Map N k f) (U : Set M) : (M.sub U).Map N k f := /-impl-/ by
  refine ⟨fun _ hp => hf.maps hp.1, hf.cont.mono inter_subset_left, ?_⟩
  rintro _ ⟨a, ha, rfl⟩ p hp b hb hq
  exact (hf.reg ha p hp.1 hb hq).mono inter_subset_left

theorem MapAt.of_sub_dom (hf : (M.sub U).MapAt N k f p)
    (hM : M.Good m) (hp : p ∈ M.pts) (hu : U ∈ 𝓝[M.pts] p) : M.MapAt N k f p := /-impl-/ by
  have he : 𝓝[M.pts] p ≤ 𝓝[(M.sub U).pts] p :=
    nhdsWithin_le_of_mem (inter_mem self_mem_nhdsWithin hu)
  exact ⟨he hf.mem, hf.cont.tendsto.mono_left he, fun _ ha hpa _ hb hq =>
    (hf.reg (sub_chart ha U) ⟨hpa, mem_of_mem_nhdsWithin hp hu⟩ hb hq).mono_of_mem_nhdsWithin
      (((hM.valid ha).sub_nhds hpa).mpr hu)⟩

theorem MapAt.sub_cod (hf : M.MapAt N k f p) (hv : ∀ᶠ p in 𝓝[M.pts] p, f p ∈ V) :
    M.MapAt (N.sub V) k f p := /-impl-/ by
  refine ⟨hf.mem.and hv, hf.cont, ?_⟩
  rintro a ha hp _ ⟨b, hb, rfl⟩ hq
  exact (hf.reg ha hp hb hq.1 :)

theorem Map.sub_cod (hf : M.Map N k f) (hv : MapsTo f M.pts V) :
    M.Map (N.sub V) k f := /-impl-/ by
  refine ⟨fun _ hp => ⟨hf.maps hp, hv hp⟩, hf.cont, ?_⟩
  rintro a ha p hp _ ⟨b, hb, rfl⟩ hq
  exact (hf.reg ha p hp hb hq.1 :)

theorem MapAt.of_sub_cod (hf : M.MapAt (N.sub V) k f p)
    (hp : p ∈ M.pts) : M.MapAt N k f p := /-impl-/
  ⟨hf.mem.mono fun _ hx => hx.1, hf.cont, fun _ ha hpa _ hb hq =>
    (hf.reg ha hpa (sub_chart hb V) ⟨hq, (hf.mem_pts hp).2⟩ :)⟩

theorem Map.of_sub_cod (hf : M.Map (N.sub V) k f) (hM : M.Good m) : M.Map N k f := /-impl-/
  (map_iff hM).mpr fun _ hp => (hf.mapAt hp).of_sub_cod hp

/-- Restrict to obtain a `Map`. -/
theorem MapAt.exists_map (hf : M.MapAt N k f p) (hM : M.Good k) (hN : N.Good k) (hp : p ∈ M.pts) :
    ∃ U, RelOpen M.pts U ∧ p ∈ U ∧ (M.sub U).Map N k f := /-impl-/ by
  obtain ⟨U, hU, hp, h⟩ := exists_relOpen hp (hf.eventually hM hN hp)
  exact ⟨U, hU, hp, (map_iff (hM.sub_rel hU)).mpr fun _ hx => MapAt.sub_dom (h hx.2) U⟩

theorem PlotAt.sub (hu : M.PlotAt k u s x) (h : ∀ᶠ y in 𝓝[s] x, u y ∈ U) :
    (M.sub U).PlotAt k u s x := /-impl-/ by
  refine ⟨hu.mem.and h, hu.cont, ?_⟩
  rintro _ ⟨a, ha, rfl⟩ hp
  exact (hu.reg ha hp.1 :)

theorem Plot.sub (hu : M.Plot k u s) (h : MapsTo u s U) : (M.sub U).Plot k u s := /-impl-/
  plot_iff.mpr fun _ hx => (hu.plotAt hx).sub h.evWithin

theorem PlotAt.of_sub (hu : (M.sub U).PlotAt k u s x) (hx : x ∈ s) :
    M.PlotAt k u s x := /-impl-/
  ⟨hu.mem.mono fun _ hy => hy.1, hu.cont, fun _ ha hp =>
    (hu.reg (sub_chart ha U) ⟨hp, (hu.mem_pts hx).2⟩ :)⟩

theorem Plot.of_sub (hu : (M.sub U).Plot k u s) : M.Plot k u s := /-impl-/
  plot_iff.mpr fun _ hx => (hu.plotAt hx).of_sub hx

section
variable {z : ℝ → M} {v : X d} {w : ℝ → X d} {t : ℝ} {I : Set ℝ}

theorem TangentAt.sub (hz : M.TangentAt z v I t) (h : ∀ᶠ s in 𝓝[I] t, z s ∈ U) :
    (M.sub U).TangentAt z v I t := /-impl-/ by
  refine ⟨hz.mem.and h, hz.cont, ?_⟩
  rintro _ ⟨a, ha, rfl⟩ hp
  exact (hz.deriv ha hp.1 :)

theorem Tangent.sub (hz : M.Tangent z w I) (h : MapsTo z I U) :
    (M.sub U).Tangent z w I := /-impl-/
  fun t ht => (hz t ht).sub h.evWithin

theorem TangentAt.of_sub (hz : (M.sub U).TangentAt z v I t) (ht : t ∈ I) :
    M.TangentAt z v I t := /-impl-/
  ⟨hz.mem.mono fun _ hy => hy.1, hz.cont, fun _ ha hp =>
    (hz.deriv (sub_chart ha U) ⟨hp, (hz.mem_pts ht).2⟩ :)⟩

theorem Tangent.of_sub (hz : (M.sub U).Tangent z w I) :
    M.Tangent z w I := /-impl-/
  fun t ht => (hz t ht).of_sub ht

end

/-! ## Differentials -/

theorem diff_incl (hM : M.Good m) (hU : M.ThickSub U) (hp : p ∈ (M.sub U).pts) :
    (M.sub U).diff M id p = Mat.one d := /-impl-/ by
  obtain ⟨a, ha, hpa⟩ := hM.exists_chart hp.1
  have hs := ha.sub hM hU
  have hps : p ∈ (a.sub U).dom := ⟨hpa, hp.2⟩
  have he : a.coord ∘ id ∘ (a.sub U).pt =ᶠ[𝓝[(a.sub U).box] ((a.sub U).coord p)] id :=
    eventually_mem_nhdsWithin.mono hs.right
  have hf := (hM.one.map_id.sub_dom U).mapAt hp
  rw [hf.diff_chart (hM.sub hU) hM hs ha hps hpa, eJac_congr he,
    eJac_id hs.thick (hs.maps hps), Mat.mm_one, id_eq, Chart.sub_jac,
    Mat.inv_mm_self (ha.det _ hpa)]

/-- Inclusion of a thick subset as embedding; the differential is identity. -/
theorem Good.embedding_incl (hM : M.Good k) (hU : M.ThickSub U) :
    (M.sub U).Embedding M k id := /-impl-/ by
  refine ⟨hM.map_id.sub_dom U, injOn_id _, fun _ _ _ _ ht => tendsto_id'.mp ht, fun p hp => ?_⟩
  rw [diff_incl hM hU hp, ← Mat.det_ne_iff, Mat.det_one]
  exact one_ne_zero

theorem MapAt.diff_sub_dom (hf : M.MapAt N 1 f p) (hM : M.Good m) (hN : N.Good n)
    (hU : M.ThickSub U) (hp : p ∈ (M.sub U).pts) :
    (M.sub U).diff N f p = M.diff N f p := /-impl-/ by
  change (M.sub U).diff N (f ∘ id) p = _
  rw [MapAt.diff_comp (M := M.sub U) (N := M) (f := id) hf ((hM.one.embedding_incl hU).mapAt hp)
      (hM.sub hU) hM hN hp, diff_incl hM hU hp, Mat.mm_one, id_eq]

theorem FuncAt.deriv_sub (hr : M.FuncAt 1 r p) (hM : M.Good m)
    (hU : M.ThickSub U) (hp : p ∈ (M.sub U).pts) :
    (M.sub U).deriv r p = M.deriv r p := /-impl-/ by
  funext v
  change (M.sub U).deriv (r ∘ id) p v = _
  rw [FuncAt.deriv_comp (M := M.sub U) (N := M) (f := id) hr ((hM.one.embedding_incl hU).mapAt hp)
      (hM.sub hU) hM hp, diff_incl hM hU hp, Mat.one_mv, id_eq]

theorem FuncAt.grad_sub {r : M → ℝ} (hr : M.FuncAt 1 r p) (hM : M.Good m)
    (hU : M.ThickSub U) (hp : p ∈ (M.sub U).pts) :
    (M.sub U).grad r p = M.grad r p := /-impl-/ by
  unfold grad; rw [hr.deriv_sub hM hU hp]

-- begin internal

private theorem Good.sub_chart_spec (hM : M.Good m) (hp : p ∈ M.pts) (hu : p ∈ U) :
    ∃ c, M.IsChart m c ∧ p ∈ c.dom ∧ (M.sub U).chart p = c.sub U := by
  obtain ⟨a, ha, hpa⟩ := hM.cover _ hp
  have he := chart_spec_of_exists (M := M.sub U) (p := p) ⟨_, sub_chart ha U, ⟨hpa, hu⟩⟩
  obtain ⟨c, hc, hc'⟩ := he.1
  rw [← hc'] at he
  exact ⟨c, hM.isChart hc, he.2.1, hc'.symm⟩

-- end internal

/-- Even for a restriction on target not assumed thick, we get the
same differential at points mapped to that subset: the chosen chart
still comes from the original atlas. -/
theorem MapAt.diff_sub_cod (hf : M.MapAt N 1 f p) (hM : M.Good m) (hN : N.Good n)
    (hp : p ∈ M.pts) (hv : f p ∈ V) :
    M.diff (N.sub V) f p = M.diff N f p := /-impl-/ by
  obtain ⟨b, hb, hq, he⟩ := hN.sub_chart_spec (hf.mem_pts hp) hv
  rw [hf.diff_chart hM hN (hM.chart_isChart hp) hb (hM.chart_dom hp) hq]
  dsimp only [diff]
  rw [he]; rfl

theorem PlotAt.vel_sub (hu : M.PlotAt 1 u s x) (hM : M.Good m)
    (hs : Thick s) (hx : x ∈ s) (hv : u x ∈ U) :
    (M.sub U).vel s u x = M.vel s u x := /-impl-/ by
  obtain ⟨a, ha, hp, he⟩ := hM.sub_chart_spec (hu.mem_pts hx) hv
  funext v
  rw [hu.vel_chart hM ha hs hx hp]
  dsimp only [vel]
  rw [he]; rfl

theorem Embedding.sub_dom (hf : M.Embedding N k f) (hM : M.Good m) (hN : N.Good n)
    (hU : M.ThickSub U) (hk : 1 ≤ k) : (M.sub U).Embedding N k f := /-impl-/ by
  refine ⟨hf.toMap.sub_dom U, hf.inj.mono inter_subset_left, fun p hp l hl =>
    hf.tendsto_inv p hp.1 l (mem_of_superset hl inter_subset_left), fun p hp => ?_⟩
  rw [((hf.mapAt hp.1).of_le hk).diff_sub_dom hM hN hU hp]
  exact hf.immersion p hp.1

theorem Embedding.sub_cod (hf : M.Embedding N k f) (hM : M.Good m) (hN : N.Good n)
    (hv : MapsTo f M.pts V) (hk : 1 ≤ k) : M.Embedding (N.sub V) k f := /-impl-/ by
  refine ⟨hf.toMap.sub_cod hv, hf.inj, hf.tendsto_inv, fun p hp => ?_⟩
  rw [((hf.mapAt hp).of_le hk).diff_sub_cod hM hN hp (hv hp)]
  exact hf.immersion p hp

theorem Embedding.of_sub_cod (hf : M.Embedding (N.sub V) k f)
    (hM : M.Good m) (hN : N.Good n) (hk : 1 ≤ k) : M.Embedding N k f := /-impl-/ by
  have h := hf.toMap.of_sub_cod hM
  refine ⟨h, hf.inj, hf.tendsto_inv, fun p hp => ?_⟩
  rw [← ((h.mapAt hp).of_le hk).diff_sub_cod hM hN hp (hf.maps hp).2]
  exact hf.immersion p hp

/-- A local immersion is an embedding on a neighborhood. -/
theorem MapAt.exists_embedding (hf : M.MapAt N k f p) (hM : M.Good k) (hN : N.Good k)
    (hp : p ∈ M.pts) (hk : 1 ≤ k) (hd : Function.Injective (M.diff N f p).mv) :
    ∃ U, RelOpen M.pts U ∧ p ∈ U ∧ (M.sub U).Embedding N k f := /-impl-/ by
  obtain ⟨U, hU, hpu, h, _, he⟩ := hf.exists_patch hM hN hp hk hd
  have hf' : (M.sub U).Map N k f :=
    (map_iff (hM.sub_rel hU)).mpr fun _ hx => (h _ hx.2).1.sub_dom U
  refine ⟨U, hU, hpu, hf'.embedding_of_homeo (he.restrict inter_subset_right) ?_⟩
  intro x hx
  rw [((h _ hx.2).1.of_le hk).diff_sub_dom hM hN hU.thickSub hx]
  exact (h _ hx.2).2

end Atlas

/-! ## Euclidean atlases -/

variable {d : ℕ}

namespace Chart
variable (t : Set (X d))

@[simp] theorem euclid_dom : (euclid t).dom = t := rfl
@[simp] theorem euclid_box : (euclid t).box = t := rfl
@[simp] theorem euclid_coord : (euclid t).coord = id := rfl
@[simp] theorem euclid_pt : (euclid t).pt = id := rfl
@[simp] theorem euclid_jac : (euclid t).jac = fun _ => Mat.one d := rfl

@[simp] theorem euclid_metric (g) : (euclid t).metric g = g := /-impl-/ by
  funext x; simp [metric]

@[simp] theorem euclid_vec (v) : (euclid t).vec v = v := /-impl-/ by
  funext x; simp [vec]

@[simp] theorem euclid_cov (v) : (euclid t).cov v = v := /-impl-/ by
  funext x; simp [cov]

end Chart

namespace Atlas

variable {k m : ℕ∞} {a e : ℕ} {M : Atlas a} {p : M}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {t : Set (X d)} {y : X d} {u : E → X d} {r : X d → E}
  {s : Set E} {x : E} {f : X d → M} {g : M → X d}

theorem euclid_pts : (euclid t).pts = t := rfl
theorem euclid_mem : Chart.euclid t ∈ (euclid t).charts := rfl

theorem good_singleton {c : Chart a M} (hs : M.charts = {c}) (hd : c.dom = M.pts)
    (hc : c.Valid M.pts) : M.Good k := /-impl-/ by
  constructor
  · intro p hp; exact ⟨c, by rw [hs]; rfl, hd.symm ▸ hp⟩
  · rw [hs]; rintro _ rfl; exact hc
  · rw [hs]; rintro _ rfl _ rfl; exact hc.refl

theorem chart_singleton {c : Chart a M} (hs : M.charts = {c}) (hp : p ∈ c.dom) :
    M.chart p = c := /-impl-/ by
  have h : ∃ b ∈ M.charts, p ∈ b.dom := ⟨c, by rw [hs]; rfl, hp⟩
  have he := (chart_spec_of_exists h).1
  rwa [hs] at he

theorem good_euclid (ht : Thick t) : (euclid t).Good k := /-impl-/
  good_singleton (c := Chart.euclid t) rfl rfl
    ⟨homeoOn_id _, relOpen_self, ht, fun _ _ => by simp⟩

theorem open_euclid (ht : IsOpen t) : (euclid t).Open := /-impl-/ by
  rintro _ rfl; exact ht

theorem interior_euclid : (euclid t).Interior y ↔ y ∈ interior t := /-impl-/ by
  refine ⟨fun h => (h.2 euclid_mem h.1 :), fun h => ⟨interior_subset h, ?_⟩⟩
  rintro _ rfl _; exact h

theorem chart_euclid (hy : y ∈ t) : (euclid t).chart y = Chart.euclid t := /-impl-/
  chart_singleton rfl hy

theorem funcAt_euclid (hy : y ∈ t) : (euclid t).FuncAt k r y ↔ CNearAt k r t y := /-impl-/ by
  refine ⟨fun h => (h euclid_mem hy :), ?_⟩
  rintro h _ rfl _; exact h

theorem func_euclid : (euclid t).Func k r ↔ CNear k r t := /-impl-/
  forall_congr' fun _ => forall_congr' fun hy => funcAt_euclid hy

theorem deriv_euclid (hy : y ∈ t) (v) : (euclid t).deriv r y v = eDeriv t r y v := /-impl-/ by
  simp only [deriv, chart_euclid hy, Chart.euclid_jac, Mat.one_mv]
  rfl

theorem plotAt_euclid (hx : x ∈ s) :
    (euclid t).PlotAt k u s x ↔ (∀ᶠ x in 𝓝[s] x, u x ∈ t) ∧ CNearAt k u s x := /-impl-/ by
  refine ⟨fun h => ⟨h.mem, (h.reg euclid_mem (h.mem_pts hx) :)⟩,
    fun h => ⟨h.1, h.2.continuousWithinAt hx, ?_⟩⟩
  rintro _ rfl _; exact h.2

theorem plot_euclid :
    (euclid t).Plot k u s ↔ MapsTo u s t ∧ CNear k u s := /-impl-/
  ⟨fun h => ⟨h.maps, fun _ hx => ((plotAt_euclid hx).mp (h.plotAt hx)).2⟩,
    fun h => plot_iff.mpr fun _ hx => (plotAt_euclid hx).mpr ⟨h.1.evWithin, h.2 _ hx⟩⟩

theorem vel_euclid (hy : u x ∈ t) (v) :
    (euclid t).vel s u x v = eDeriv s u x v := /-impl-/ by
  dsimp only [vel]
  rw [chart_euclid hy, Chart.euclid_jac, Mat.inv_one, Mat.one_mv]
  rfl

theorem tangentAt_euclid {z : ℝ → X d} {v : X d} {I : Set ℝ} {x : ℝ} (hx : x ∈ I) :
    (euclid t).TangentAt z v I x ↔
      (∀ᶠ y in 𝓝[I] x, z y ∈ t) ∧ HasDerivWithinAt z v I x := /-impl-/ by
  constructor
  · intro h
    have hd := h.deriv euclid_mem (h.mem_pts hx)
    rw [Chart.euclid_jac, Mat.one_mv] at hd
    exact ⟨h.mem, hd⟩
  · refine fun h => ⟨h.1, h.2.continuousWithinAt, ?_⟩
    rintro _ rfl _
    rw [Chart.euclid_jac, Mat.one_mv]
    exact h.2

theorem tangent_euclid {z v : ℝ → X d} {I : Set ℝ} :
    (euclid t).Tangent z v I ↔
      MapsTo z I t ∧ ∀ x ∈ I, HasDerivWithinAt z (v x) I x := /-impl-/
  ⟨fun h => ⟨h.maps, fun _ hx => ((tangentAt_euclid hx).mp (h _ hx)).2⟩,
    fun h _ hx => (tangentAt_euclid hx).mpr ⟨h.1.evWithin, h.2 _ hx⟩⟩

theorem mapAt_from_euclid (hy : y ∈ t) :
    (euclid t).MapAt M k f y ↔ M.PlotAt k f t y := /-impl-/ by
  refine ⟨fun h => ⟨h.mem, h.cont, (h.reg euclid_mem hy :)⟩, fun h => ⟨h.mem, h.cont, ?_⟩⟩
  rintro _ rfl _; exact h.reg

theorem map_from_euclid : (euclid t).Map M k f ↔ M.Plot k f t := /-impl-/ by
  refine ⟨fun h => ⟨h.maps, h.cont, (h.reg euclid_mem :)⟩, fun h => ⟨h.maps, h.cont, ?_⟩⟩
  rintro _ rfl; exact h.reg

theorem diff_from_euclid (hy : y ∈ t) (v) :
    ((euclid t).diff M f y).mv v = M.vel t f y v := /-impl-/ by
  rw [diff_eq_vel (by rw [chart_euclid hy]; rfl), chart_euclid hy, Chart.euclid_jac, Mat.one_mv]
  rfl

theorem mapAt_to_euclid (hM : M.Good m) (hp : p ∈ M.pts) :
    M.MapAt (euclid t) k g p ↔ (∀ᶠ p in 𝓝[M.pts] p, g p ∈ t) ∧ M.FuncAt k g p := /-impl-/ by
  refine ⟨fun h => ⟨h.mem, fun _ ha hpa => (h.reg ha hpa euclid_mem (h.mem_pts hp) :)⟩,
    fun h => ⟨h.1, h.2.continuousWithinAt hM hp, ?_⟩⟩
  rintro a ha hpa _ rfl _; exact h.2 ha hpa

theorem map_to_euclid (hM : M.Good m) :
    M.Map (euclid t) k g ↔ MapsTo g M.pts t ∧ M.Func k g := /-impl-/
  ⟨fun h => ⟨h.maps, fun _ hp => ((mapAt_to_euclid hM hp).mp (h.mapAt hp)).2⟩,
    fun h => (map_iff hM).mpr fun _ hp =>
      (mapAt_to_euclid hM hp).mpr ⟨h.1.evWithin, h.2 _ hp⟩⟩

theorem diff_to_euclid (hq : g p ∈ t) (v) :
    (M.diff (euclid t) g p).mv v = M.deriv g p v := /-impl-/ by
  rw [diff_eq_deriv, chart_euclid hq, Chart.euclid_jac, Mat.inv_one, Mat.one_mv]
  rfl

theorem map_euclid {w : Set (X e)} {f : X d → X e} :
    (euclid t).Map (euclid w) k f ↔ MapsTo f t w ∧ CNear k f t := /-impl-/
  map_from_euclid.trans plot_euclid

theorem diff_euclid {w : Set (X e)} {f : X d → X e} (hy : y ∈ t) (hz : f y ∈ w) :
    (euclid t).diff (euclid w) f y = eJac t f y := /-impl-/ by
  refine Mat.ext_mv fun v => ?_
  rw [diff_from_euclid hy, vel_euclid hz, eJac_mv]

/-! ## Charts as maps -/

variable {c : Chart a M}

theorem IsChart.diff_pt (hc : M.IsChart k c) (hM : M.Good m) {x : X a} (hx : x ∈ c.box) :
    (euclid c.box).diff M c.pt x = (c.jac (c.pt x)).inv := /-impl-/ by
  refine Mat.ext_mv fun v => ?_
  rw [diff_from_euclid hx, hc.vel_pt hM hx]

/-- Each compatible chart gives an embedding via its `pt` map. -/
theorem IsChart.embedding_pt (hc : M.IsChart k c) (hM : M.Good m) :
    (euclid c.box).Embedding M k c.pt := /-impl-/ by
  apply (map_from_euclid.mpr hc.plot_pt).embedding_of_homeo hc.symm
  intro x hx
  rw [hc.diff_pt hM hx, ← Mat.det_ne_iff, Mat.det_inv]
  exact inv_ne_zero (hc.det _ (hc.inv_maps hx))

theorem IsChart.mapAt_coord (hc : M.IsChart k c) (hM : M.Good m) (hp : p ∈ c.dom) :
    M.MapAt (euclid c.box) k c.coord p := /-impl-/
  (mapAt_to_euclid hM (hc.mem hp)).mpr
    ⟨hc.coord_tendsto hp self_mem_nhdsWithin, hc.funcAt_coord hp⟩

theorem IsChart.diff_coord (hc : M.IsChart k c) (hM : M.Good m) (hp : p ∈ c.dom) :
    M.diff (euclid c.box) c.coord p = c.jac p := /-impl-/ by
  refine Mat.ext_mv fun v => ?_
  rw [diff_to_euclid (hc.maps hp), hc.deriv_coord hM hp]

theorem isChart_of_coord (hM : M.Good k) (hc : c.Valid M.pts)
    (h : ∀ p ∈ c.dom, M.FuncAt (max 1 k) c.coord p)
    (hjac : ∀ p ∈ c.dom, ∀ v, M.deriv c.coord p v = (c.jac p).mv v) :
    M.IsChart k c := /-impl-/ by
  refine isChart_of_local hM hc fun p hp => ?_
  obtain ⟨b, hb, hpb⟩ := hM.cover _ (hc.mem hp)
  have vb := hM.isChart hb
  refine ⟨b, vb, hpb, Chart.CompatAt.symm ?_ vb.toValid hc hpb hp⟩
  refine ⟨h p hp hb hpb, Mat.ext_mv fun v => ?_⟩
  rw [Mat.mm_mv, eJac_mv,
    ((h p hp).of_le le_sup_left).eDeriv_chart hM vb hpb, hjac _ hp]

theorem isChart_of_pt (hM : M.Good k) (hc : c.Valid M.pts)
    (h : M.Plot (max 1 k) c.pt c.box)
    (hjac : ∀ x ∈ c.box, ∀ v, M.vel c.box c.pt x v = (c.jac (c.pt x)).inv.mv v) :
    M.IsChart k c := /-impl-/ by
  refine isChart_of_local hM hc fun p hp => ?_
  obtain ⟨b, hb, hpb⟩ := hM.cover _ (hc.mem hp)
  have vb := hM.isChart hb
  have hx := hc.maps hp
  have hy : c.pt (c.coord p) ∈ b.dom := by rwa [hc.left hp]
  refine ⟨b, vb, hpb, h.reg _ hx hb hy, Mat.ext_mv fun v => ?_⟩
  rw [Mat.mm_mv, eJac_mv,
    ((h.plotAt hx).of_le le_sup_left).eDeriv_chart hM vb hc.thick hx hy,
    hjac _ hx, hc.left hp]

theorem thickSub_image {N : Atlas a} {f : M → N} {s : Set M} {n : ℕ∞}
    (hM : M.Good m) (hN : N.Good n) (hs : RelOpen M.pts s)
    (h : ∀ p ∈ s, M.MapAt N 1 f p ∧ (M.diff N f p).det ≠ 0) :
    N.ThickSub (f '' s) := /-impl-/ by
  rintro _ ⟨_, p, hp, rfl⟩
  rw [mem_closure_iff_frequently]
  apply (h p hp).1.cont.tendsto.frequently
  refine ((hM.frequently_interior (hs.mem hp)).and_eventually
    (eventually_mem_set.mpr (hs.nhds hp))).mono fun q hq => ?_
  obtain ⟨hf, hd⟩ := h q hq.2
  exact ⟨hf.mem_pts hq.1.1, hf.onto hM hN hq.1 hd (image_mem_map (hs.nhds hq.2))⟩

theorem thickSub_univ_iff {s : Set (X d)} :
    (euclid univ).ThickSub s ↔ Thick s := /-impl-/ by
  change univ ∩ s ⊆ closure {x ∈ univ | s ∈ 𝓝[univ] x} ↔ _
  simp only [univ_inter, mem_univ, nhdsWithin_univ, ← mem_interior_iff_mem_nhds,
    true_and, ofPred_mem_eq]
  rfl

/-- Local coordinates define a compatible chart. The box is thick
because a nonsingular map is open locally at interior points. -/
theorem FuncAt.exists_chart {f : M → X a} (hf : M.FuncAt k f p)
    (hM : M.Good k) (hk : 1 ≤ k) (hp : p ∈ M.pts)
    (hinj : Function.Injective (M.deriv f p)) :
    ∃ c, M.IsChart k c ∧ p ∈ c.dom ∧ c.coord = f := /-impl-/ by
  let N : Atlas a := euclid univ
  have hN : N.Good k := good_euclid thick_univ
  have hm : M.MapAt N k f p :=
    (mapAt_to_euclid hM hp).mpr ⟨Eventually.of_forall fun _ => trivial, hf⟩
  have hi : Function.Injective (M.diff N f p).mv := by
    rw [funext (diff_to_euclid (mem_univ _))]
    exact hinj
  obtain ⟨s, hs, hps, h, g, he⟩ := hm.exists_patch hM hN hp hk hi
  have hd := fun x hx => Mat.det_ne_iff.mpr (h x hx).2
  have ht := thickSub_image hM hN hs fun x hx => ⟨(h x hx).1.of_le hk, hd x hx⟩
  let b : Chart a M := ⟨s, f '' s, f, g, M.diff N f⟩
  have vb : b.Valid M.pts := ⟨he, hs, thickSub_univ_iff.mp ht, hd⟩
  refine ⟨b, isChart_of_coord hM vb ?_ ?_, hps, rfl⟩
  · rw [max_eq_right hk]
    exact fun _ hx => ((mapAt_to_euclid hM (vb.mem hx)).mp (h _ hx).1).2
  · exact fun _ _ _ => (diff_to_euclid (mem_univ _) _).symm

/-- Chart normalized at a point, with prescribed invertible Jacobian. -/
theorem Good.exists_chart_jac {d} {M : Atlas d} {p : M}
    (hM : M.Good k) (hk : 1 ≤ k) (hp : p ∈ M.pts) {A : Mat d} (hA : A.det ≠ 0) :
    ∃ c, M.IsChart k c ∧ p ∈ c.dom ∧ c.coord p = 0 ∧ c.jac p = A := /-impl-/ by
  obtain ⟨c, hc, hp'⟩ := hM.exists_chart hp
  let L := (A.mm (c.jac p).inv).clm
  let v x := L x - L (c.coord p)
  have hv : ContDiff ℝ (k : WithTop ℕ∞) v := L.contDiff.sub contDiff_const
  have hd : M.deriv (v ∘ c.coord) p = A.mv := by
    funext w
    rw [(hc.one.funcAt_coord hp').deriv_post hM hp
        (hv.of_le (WithTop.coe_le_coe.mpr hk)).contDiffAt,
      hc.deriv_coord hM hp', (L.hasFDerivAt.sub_const _).fderiv]
    rw [Mat.clm_apply, Mat.mm_mv, Mat.inv_mv_mv (hc.det _ hp')]
  obtain ⟨b, hb, hp', he⟩ := ((hc.funcAt_coord hp').post hv).exists_chart hM hk hp
    (hd.symm ▸ Mat.mv_injective hA)
  refine ⟨b, hb, hp', by rw [he]; exact sub_self _, Mat.ext_mv fun w => ?_⟩
  rw [← hb.deriv_coord hM hp', he, hd]

end Atlas

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
