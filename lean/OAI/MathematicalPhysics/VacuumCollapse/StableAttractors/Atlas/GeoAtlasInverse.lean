module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoAtlasChain
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts

-- internal

/-!
# Local inversion and embeddings

Although even in equal dimensions a nonsingular map need not have open
image about a boundary point, it always embeds on some neighborhood; a
map lifts through it smoothly whenever it lifts continuously. We give
the corresponding results for an immersion too. The key input here is
a left inverse in coordinates by ordinary (ambient) inverse function
theory (`CNearAt.exists_inverse`).

Local openness of `f` at `p` can be encoded by
`𝓝[N.pts] (f p) ≤ Filter.map f (𝓝[M.pts] p)`.

Also `MapAt.exists_embedding` in `Sub`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Atlas

open Set Filter
open scoped Topology Accelerate FastAdditive
set_option autoImplicit false

open Atlas.Extensions

variable {d e a : ℕ} {M : Atlas d} {N : Atlas e} {L : Atlas a}
  {k i j m n l : ℕ∞}
  {p : M} {c : Chart d M} {b : Chart e N}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s : Set E} {x : E} {u : E → M} {f f' : M → N} {g : N → L}

/-! ## Immersions -/

-- begin internal

private theorem mv_comp (A : Mat d e) (B : Mat e a) : (A.mm B).mv = A.mv ∘ B.mv :=
  funext (Mat.mm_mv A B)

-- end internal

theorem MapAt.immersion_chart (hf : M.MapAt N 1 f p) (hM : M.Good m) (hN : N.Good n)
    (hc : M.IsChart i c) (hb : N.IsChart j b) (hp : p ∈ c.dom) (hq : f p ∈ b.dom) :
    Function.Injective (M.diff N f p).mv ↔
      Function.Injective (eJac c.box (b.coord ∘ f ∘ c.pt) (c.coord p)).mv := /-impl-/ by
  have hi : (c.jac p).inv.det ≠ 0 := by rw [Mat.det_inv]; exact inv_ne_zero (hc.det _ hp)
  have hbije : Function.Bijective (c.jac p).inv.mv := ⟨Mat.mv_injective hi, Mat.mv_surjective hi⟩
  rw [hf.eJac_chart hM hN hc hb hp hq, mv_comp, mv_comp,
    Function.Injective.of_comp_iff' _ hbije, (Mat.mv_injective (hb.det _ hq)).of_comp_iff]

/-- For an immersion there is a local left inverse into the coordinate
space (not necessarily mapping into the box away from the image). -/
theorem MapAt.left_chart_finite (hf : M.MapAt N k f p) (hM : M.Good m) (hN : N.Good k)
    (hc : M.IsChart k c) (hp : p ∈ c.dom) (hd : Function.Injective (M.diff N f p).mv)
    (hk : 1 ≤ k) (hfin : k ≠ ⊤) :
    ∃ r : N → X d, N.FuncAt k r (f p) ∧ r ∘ f =ᶠ[𝓝[M.pts] p] c.coord := /-impl-/ by
  obtain ⟨b, hb, hq⟩ := hN.exists_chart (hf.mem_pts (hc.mem hp))
  obtain ⟨G, hG⟩ := (hf.in_chart hM hN hc hb hp hq).exists_inverse hc.thick
    (hc.maps hp) (((hf.of_le hk).immersion_chart hM hN hc hb hp hq).mp hd) hk
  have hr := (hG.self_of_nhdsWithin (hc.maps hp)).2
  rw [Function.comp_apply, Function.comp_apply, hc.left hp] at hr
  refine ⟨G ∘ b.coord, (hb.funcAt_coord hq).post_local hN (hr.eventually (by simpa using hfin)), ?_⟩
  rw [EventuallyEq, hc.eventually_iff hp]
  filter_upwards [hG, self_mem_nhdsWithin] with x hx hx'
  rw [hc.right hx']
  exact hx.1

/-- Special case at order one. -/
theorem MapAt.left_chart (hf : M.MapAt N 1 f p) (hM : M.Good m) (hN : N.Good n)
    (hc : M.IsChart i c) (hp : p ∈ c.dom) (hd : Function.Injective (M.diff N f p).mv) :
    ∃ r : N → X d, N.FuncAt 1 r (f p) ∧ r ∘ f =ᶠ[𝓝[M.pts] p] c.coord := /-impl-/
  hf.left_chart_finite hM hN.one hc.one hp hd le_rfl (by simp)

theorem MapAt.deriv_left {r : N → X d} (hf : M.MapAt N 1 f p) (hr : N.FuncAt 1 r (f p))
    (hM : M.Good m) (hN : N.Good n) (hc : M.IsChart i c) (hp : p ∈ c.dom)
    (he : r ∘ f =ᶠ[𝓝[M.pts] p] c.coord) (v) :
    N.deriv r (f p) ((M.diff N f p).mv v) = (c.jac p).mv v := /-impl-/ by
  rw [← hr.deriv_comp hf hM hN (hc.mem hp)]
  rw [deriv_congr hM (hc.mem hp) he, hc.deriv_coord hM hp]

/-- Converse to `left_chart`. -/
theorem MapAt.immersion_of_left {r : N → X d} (hf : M.MapAt N 1 f p) (hr : N.FuncAt 1 r (f p))
    (hM : M.Good m) (hN : N.Good n) (hc : M.IsChart i c) (hp : p ∈ c.dom)
    (he : r ∘ f =ᶠ[𝓝[M.pts] p] c.coord) :
    Function.Injective (M.diff N f p).mv := /-impl-/ by
  have h := hf.deriv_left hr hM hN hc hp he
  exact fun u v huv => Mat.mv_injective (hc.det _ hp) (by rw [← h, ← h, huv])

/-- An immersion embeds locally (version not requiring atlas restriction). -/
theorem MapAt.exists_patch (hf : M.MapAt N k f p) (hM : M.Good k) (hN : N.Good k)
    (hp : p ∈ M.pts) (hk : 1 ≤ k)
    (hd : Function.Injective (M.diff N f p).mv) :
    ∃ s, RelOpen M.pts s ∧ p ∈ s ∧
      (∀ x ∈ s, M.MapAt N k f x ∧ Function.Injective (M.diff N f x).mv) ∧
      ∃ g, HomeoOn s (f '' s) f g := /-impl-/ by
  obtain ⟨c, hc, hpc⟩ := hM.exists_chart hp
  obtain ⟨r, hr, he⟩ := (hf.of_le hk).left_chart hM hN hc hpc hd
  have hn := (hf.eventually hM hN hp).and
    ((hf.tendsto.eventually (hr.eventually hN.one (hf.mem_pts hp))).and
      (he.and (eventually_mem_set.mpr (hc.dom_mem hpc))))
  obtain ⟨s, hs, hps, h⟩ := exists_relOpen hp hn
  have hm : MapsTo f s N.pts := fun _ hx => (h hx).1.mem_pts (hs.mem hx)
  have hl x (hx : x ∈ s) : r (f x) = c.coord x := (h hx).2.2.1
  refine ⟨s, hs, hps, ?_, c.pt ∘ r, .of_left ?_ (fun _ hx => (h hx).1.cont.mono hs.subset)
    (hc.inv_cont.comp ?_ ?_)⟩
  · -- immersion on the patch, by differentiating the left inverse again
    intro x hx
    obtain ⟨hfx, hrx, _, hxc⟩ := h hx
    exact ⟨hfx, (hfx.of_le hk).immersion_of_left hrx hM hN hc hxc
      ((eventually_mem_set.mpr (hs.nhds hx)).mono hl)⟩
  · intro x hx
    rw [Function.comp_apply, hl x hx, hc.left (h hx).2.2.2]
  · rintro _ ⟨x, hx, rfl⟩
    exact ((h hx).2.1.continuousWithinAt hN (hm hx)).mono hm.image_subset
  · rintro _ ⟨x, hx, rfl⟩
    rw [hl x hx]
    exact hc.maps (h hx).2.2.2

theorem MapAt.eventually_immersion (hf : M.MapAt N 1 f p) (hM : M.Good m) (hN : N.Good n)
    (hp : p ∈ M.pts)
    (hd : Function.Injective (M.diff N f p).mv) :
    ∀ᶠ q in 𝓝[M.pts] p, Function.Injective (M.diff N f q).mv := /-impl-/ by
  obtain ⟨_, hs, hps, h, _⟩ := hf.exists_patch hM.one hN.one hp le_rfl hd
  filter_upwards [hs.nhds hps] with x hx using (h x hx).2

theorem MapAt.exists_homeo (hf : M.MapAt N 1 f p) (hM : M.Good m) (hN : N.Good n) (hp : p ∈ M.pts)
    (hd : Function.Injective (M.diff N f p).mv) :
    ∃ s, RelOpen M.pts s ∧ p ∈ s ∧
      MapsTo f s N.pts ∧ ∃ g, HomeoOn s (f '' s) f g := /-impl-/ by
  obtain ⟨s, hs, hps, h, he⟩ := hf.exists_patch hM.one hN.one hp le_rfl hd
  exact ⟨s, hs, hps, fun _ hx => (h _ hx).1.mem_pts (hs.mem hx), he⟩

theorem MapAt.exists_inj (hf : M.MapAt N 1 f p) (hM : M.Good m) (hN : N.Good n) (hp : p ∈ M.pts)
    (hd : Function.Injective (M.diff N f p).mv) :
    ∃ s ∈ 𝓝[M.pts] p, InjOn f s := /-impl-/ by
  obtain ⟨s, hs, hps, _, _, he⟩ := hf.exists_homeo hM hN hp hd
  exact ⟨s, hs.nhds hps, he.inj⟩

theorem MapAt.cancel_eventually (hf : M.MapAt N 1 f p) (hM : M.Good m) (hN : N.Good n)
    (hp : p ∈ M.pts)
    (hd : Function.Injective (M.diff N f p).mv)
    {α : Type*} {l : Filter α} {g g' : α → M}
    (hg : Tendsto g l (𝓝[M.pts] p)) (hg' : Tendsto g' l (𝓝[M.pts] p))
    (he : f ∘ g =ᶠ[l] f ∘ g') : g =ᶠ[l] g' := /-impl-/ by
  obtain ⟨s, hs, hi⟩ := hf.exists_inj hM hN hp hd
  filter_upwards [hg hs, hg' hs, he] with x hx hx' he using hi hx hx' he

theorem MapAt.exists_homeo_open (hf : M.MapAt N 1 f p) (hM : M.Good m) (hN : N.Good n)
    (hp : p ∈ M.pts)
    (hd : Function.Injective (M.diff N f p).mv)
    (ho : 𝓝[N.pts] (f p) ≤ Filter.map f (𝓝[M.pts] p)) :
    ∃ s t, RelOpen M.pts s ∧ p ∈ s ∧ RelOpen N.pts t ∧ ∃ g, HomeoOn s t f g := /-impl-/ by
  obtain ⟨s, hs, hps, hm, g, he⟩ := hf.exists_homeo hM hN hp hd
  obtain ⟨t, ht, hqt, hsub⟩ :=
    exists_relOpen (hm hps) (ho (image_mem_map (hs.nhds hps)))
  exact ⟨_, t, hs.trans (ht.preimage hm he.cont), ⟨hps, hqt⟩, ht, g,
    he.restrict_preimage hsub⟩

theorem MapAt.eventually_onto (hf : M.MapAt N 1 f p) (hM : M.Good m) (hN : N.Good n)
    (hp : p ∈ M.pts)
    (hd : Function.Injective (M.diff N f p).mv)
    (ho : 𝓝[N.pts] (f p) ≤ Filter.map f (𝓝[M.pts] p)) :
    ∀ᶠ q in 𝓝[M.pts] p, 𝓝[N.pts] (f q) ≤ Filter.map f (𝓝[M.pts] q) := /-impl-/ by
  obtain ⟨s, t, hs, hps, ht, _, he⟩ := hf.exists_homeo_open hM hN hp hd ho
  filter_upwards [hs.nhds hps] with q hq
  rw [← hs.nhdsWithin_eq hq, he.map_nhdsWithin hq, ht.nhdsWithin_eq (he.maps hq)]

/-- Lift a plot through an immersion. -/
theorem MapAt.plotAt_of_comp (hf : M.MapAt N k f (u x))
    (hM : M.Good m) (hN : N.Good n) (hx : x ∈ s) (hk : 1 ≤ k)
    (hd : Function.Injective (M.diff N f (u x)).mv)
    (hu : Tendsto u (𝓝[s] x) (𝓝[M.pts] (u x)))
    (h : N.PlotAt k (f ∘ u) s x) : M.PlotAt k u s x := /-impl-/ by
  obtain ⟨b, hb, hq⟩ := hN.cover _ (h.mem_pts hx)
  refine ⟨hu self_mem_nhdsWithin, hu.mono_right nhdsWithin_le_nhds, fun c hc hp => ?_⟩
  have vc := hM.isChart hc
  have hi := ((hf.of_le hk).immersion_chart hM hN vc (hN.isChart hb) hp hq).mp hd
  apply (hf.reg hc hp hb hq).of_immersion vc.thick hx hi hk rfl
    ((vc.coord_tendsto hp).comp hu)
  refine (h.reg hb hq).congr ?_
  filter_upwards [hu (vc.dom_mem hp)] with y hy
  exact congrArg (b.coord ∘ f) (vc.left hy)

theorem MapAt.mapAt_of_comp (hg : N.MapAt L k g (f p))
    (hM : M.Good m) (hN : N.Good n) (hL : L.Good l) (hp : p ∈ M.pts) (hk : 1 ≤ k)
    (hd : Function.Injective (N.diff L g (f p)).mv)
    (hf : Tendsto f (𝓝[M.pts] p) (𝓝[N.pts] (f p)))
    (h : M.MapAt L k (g ∘ f) p) : M.MapAt N k f p := /-impl-/ by
  rw [mapAt_iff_plot hM hp] at h ⊢
  intro c hc hpc
  have vc := hM.valid hc
  have he : (f ∘ c.pt) (c.coord p) = f p := congrArg _ (vc.left hpc)
  exact MapAt.plotAt_of_comp (f := g) (by rwa [he]) hN hL (vc.maps hpc) hk
    (by rwa [he]) (by rw [he]; exact hf.comp (vc.pt_tendsto' hpc)) (h hc hpc)

theorem MapAt.tangentAt_iff {z : ℝ → M} {v : X d} {t : ℝ} {I : Set ℝ}
    (hf : M.MapAt N 1 f (z t)) (hM : M.Good m) (hN : N.Good n) (ht : t ∈ I)
    (hd : Function.Injective (M.diff N f (z t)).mv)
    (hz : Tendsto z (𝓝[I] t) (𝓝[M.pts] (z t))) :
    M.TangentAt z v I t ↔ N.TangentAt (f ∘ z) ((M.diff N f (z t)).mv v) I t := /-impl-/ by
  refine ⟨fun h => hf.comp_tangent h hM hN ht,
    fun h => ⟨hz self_mem_nhdsWithin, hz.mono_right nhdsWithin_le_nhds, fun c hc hp => ?_⟩⟩
  have vc := hM.isChart hc
  obtain ⟨r, hr, he⟩ := hf.left_chart hM hN vc hp hd
  rw [← hf.deriv_left hr hM hN vc hp he]
  have he' := he.symm.comp_tendsto hz
  exact (hr.comp_tangent (z := f ∘ z) h hN ht).congr_of_eventuallyEq he'
    (he'.self_of_nhdsWithin ht)

/-! ## Equal dimensions -/

section

variable {N : Atlas d} {f : M → N} {g : N → M}

theorem MapAt.det_chart (hf : M.MapAt N 1 f p) (hM : M.Good m) (hN : N.Good n)
    (hc : M.IsChart i c) {b : Chart d N} (hb : N.IsChart j b) (hp : p ∈ c.dom) (hq : f p ∈ b.dom) :
    (M.diff N f p).det ≠ 0 ↔
      (eJac c.box (b.coord ∘ f ∘ c.pt) (c.coord p)).det ≠ 0 := /-impl-/ by
  rw [Mat.det_ne_iff, Mat.det_ne_iff, hf.immersion_chart hM hN hc hb hp hq]

theorem MapAt.eventually_det (hf : M.MapAt N 1 f p) (hM : M.Good m) (hN : N.Good n)
    (hp : p ∈ M.pts) (hd : (M.diff N f p).det ≠ 0) :
    ∀ᶠ q in 𝓝[M.pts] p, (M.diff N f q).det ≠ 0 := /-impl-/
  (hf.eventually_immersion hM hN hp (Mat.mv_injective hd)).mono fun _ => Mat.det_ne_iff.mpr

-- begin internal

private theorem open_interior (hf : M.MapAt N 1 f p) (hM : M.Good m) (hN : N.Good n)
    (hi : M.Interior p) (hd : (M.diff N f p).det ≠ 0) :
    N.Interior (f p) ∧ 𝓝[N.pts] (f p) ≤ Filter.map f (𝓝[M.pts] p) := by
  obtain ⟨c, hc, hp⟩ := hM.one.exists_chart hi.1
  obtain ⟨b, hb, hq⟩ := hN.one.exists_chart (hf.mem_pts hi.1)
  have hi' := mem_interior_iff_mem_nhds.mp ((hc.interior_iff hM hp).mp hi)
  have he := (hf.in_chart hM hN hc hb hp hq).map_nhds hc.thick (hc.maps hp)
    ((hf.det_chart hM hN hc hb hp hq).mp hd) hi'
  rw [← nhdsWithin_eq_nhds.mpr hi', Function.comp_apply, Function.comp_apply, hc.left hp,
    ← Function.comp_assoc, ← map_map, hc.pt_map' hp] at he
  have hm := hf.tendsto.eventually (eventually_mem_set.mpr (hb.dom_mem hq))
  constructor
  · rw [hb.interior_iff hN hq, mem_interior_iff_mem_nhds, ← he]
    exact hm.mono fun _ hy => hb.maps hy
  · rw [← hb.pt_map' hq]
    refine (Filter.map_mono nhdsWithin_le_nhds).trans ?_
    rw [← he, map_map]
    exact (map_congr (hm.mono fun _ hy => hb.left hy)).le

-- end internal

theorem MapAt.interior (hf : M.MapAt N 1 f p) (hM : M.Good m) (hN : N.Good n) (hi : M.Interior p)
    (hd : (M.diff N f p).det ≠ 0) :
    N.Interior (f p) := /-impl-/
  (open_interior hf hM hN hi hd).1

/-- Local openness at an interior point in the equal-dimension case. -/
theorem MapAt.onto (hf : M.MapAt N 1 f p) (hM : M.Good m) (hN : N.Good n) (hi : M.Interior p)
    (hd : (M.diff N f p).det ≠ 0) :
    𝓝[N.pts] (f p) ≤ Filter.map f (𝓝[M.pts] p) := /-impl-/
  (open_interior hf hM hN hi hd).2

theorem MapAt.diff_inverse (hf : M.MapAt N 1 f p) (hg : N.MapAt M 1 g (f p))
    (hM : M.Good m) (hN : N.Good n) (hp : p ∈ M.pts) (he : g ∘ f =ᶠ[𝓝[M.pts] p] id) :
    N.diff M g (f p) = (M.diff N f p).inv := /-impl-/ by
  symm
  apply Mat.inv_eq_left_inv
  rw [← hg.diff_comp hf hM hN hM hp, diff_congr hM hp he, diff_id hM hp]

theorem MapAt.det_of_inverse (hf : M.MapAt N 1 f p) (hg : N.MapAt M 1 g (f p))
    (hM : M.Good m) (hN : N.Good n) (hp : p ∈ M.pts) (he : g ∘ f =ᶠ[𝓝[M.pts] p] id) :
    (M.diff N f p).det ≠ 0 := /-impl-/ by
  apply Mat.det_ne_of_left_inv (B := N.diff M g (f p))
  rw [← hg.diff_comp hf hM hN hM hp, diff_congr hM hp he, diff_id hM hp]

theorem MapAt.left_inv (hf : M.MapAt N 1 f p) (hM : M.Good m) (hN : N.Good n) (hp : p ∈ M.pts)
    (hd : (M.diff N f p).det ≠ 0)
    (ht : Tendsto g (𝓝[N.pts] (f p)) (𝓝[M.pts] p))
    (he : f ∘ g =ᶠ[𝓝[N.pts] (f p)] id) :
    g ∘ f =ᶠ[𝓝[M.pts] p] id := /-impl-/
  hf.cancel_eventually hM hN hp (Mat.mv_injective hd) (ht.comp hf.tendsto)
    tendsto_id (he.comp_tendsto hf.tendsto)

theorem MapAt.inverse (hf : M.MapAt N k f p) (hM : M.Good m) (hN : N.Good k) (hp : p ∈ M.pts)
    (hk : 1 ≤ k)
    (hd : (M.diff N f p).det ≠ 0) (ht : Tendsto g (𝓝[N.pts] (f p)) (𝓝[M.pts] p))
    (he : f ∘ g =ᶠ[𝓝[N.pts] (f p)] id) :
    N.MapAt M k g (f p) := /-impl-/ by
  have hq := hf.mem_pts hp
  have hl : g (f p) = p :=
    ((hf.of_le hk).left_inv hM hN hp hd ht he).self_of_nhdsWithin hp
  exact MapAt.mapAt_of_comp (g := f) (by rwa [hl]) hN hM hN hq hk
    (by rw [hl]; exact Mat.mv_injective hd) (by rwa [hl])
    ((hN.map_id.mapAt hq).congr hN hq he)

/-- Local inverse given local openness. -/
theorem MapAt.exists_inverse (hf : M.MapAt N k f p) (hM : M.Good m) (hN : N.Good k)
    (hp : p ∈ M.pts) (hk : 1 ≤ k)
    (hd : (M.diff N f p).det ≠ 0) (ho : 𝓝[N.pts] (f p) ≤ Filter.map f (𝓝[M.pts] p)) :
    ∃ g, N.MapAt M k g (f p) ∧ g ∘ f =ᶠ[𝓝[M.pts] p] id ∧ f ∘ g =ᶠ[𝓝[N.pts] (f p)] id := /-impl-/ by
  obtain ⟨s, t, hs, hps, ht, g, he⟩ :=
    (hf.of_le hk).exists_homeo_open hM hN hp (Mat.mv_injective hd) ho
  have hqt := he.maps hps
  have hr := (eventually_mem_set.mpr (ht.nhds hqt)).mono he.right
  have hg := he.symm.tendsto hqt
  rw [he.left hps, hs.nhdsWithin_eq hps, ht.nhdsWithin_eq hqt] at hg
  exact ⟨g, hf.inverse hM hN hp hk hd hg hr,
    (eventually_mem_set.mpr (hs.nhds hps)).mono he.left, hr⟩

theorem MapAt.interior_iff (hf : M.MapAt N 1 f p) (hM : M.Good m) (hN : N.Good n) (hp : p ∈ M.pts)
    (hd : (M.diff N f p).det ≠ 0)
    (ho : 𝓝[N.pts] (f p) ≤ Filter.map f (𝓝[M.pts] p)) :
    M.Interior p ↔ N.Interior (f p) := /-impl-/ by
  refine ⟨fun hi => hf.interior hM hN hi hd, fun hi => ?_⟩
  obtain ⟨g, hg, hl, _⟩ := hf.exists_inverse hM hN.one hp le_rfl hd ho
  have he : g (f p) = p := hl.self_of_nhdsWithin hp
  rw [← he]
  apply hg.interior hN hM hi
  rw [hf.diff_inverse hg hM hN hp hl, Mat.det_inv]
  exact inv_ne_zero hd

end

/-! ## Embeddings -/

theorem Embedding.of_le (hf : M.Embedding N k f) (hi : i ≤ k) : M.Embedding N i f := /-impl-/
  ⟨hf.toMap.of_le hi, hf.inj, hf.tendsto_inv, hf.immersion⟩

theorem Embedding.congr (hf : M.Embedding N k f) (hM : M.Good m)
    (h : EqOn f' f M.pts) : M.Embedding N k f' := /-impl-/ by
  refine ⟨hf.toMap.congr hM h, hf.inj.congr h.symm, ?_, ?_⟩
  · intro p hp l hl ht
    rw [h hp] at ht
    exact hf.tendsto_inv p hp l hl (ht.congr' ((eventually_mem_set.mpr hl).mono h))
  · intro p hp
    rw [diff_congr hM hp h.evWithin]
    exact hf.immersion p hp

theorem Good.embedding_id (hM : M.Good k) : M.Embedding M k id := /-impl-/ by
  refine ⟨hM.map_id, injOn_id _, fun _ _ _ _ ht => tendsto_id'.mp ht, fun p hp => ?_⟩
  rw [diff_id hM hp, ← Mat.det_ne_iff, Mat.det_one]
  exact one_ne_zero

namespace Embedding

variable (hf : M.Embedding N k f)
include hf

theorem tendsto_of_comp {α : Type*} {l : Filter α} {v : α → M}
    (hp : p ∈ M.pts) (hm : ∀ᶠ a in l, v a ∈ M.pts)
    (ht : Tendsto (f ∘ v) l (𝓝 (f p))) :
    Tendsto v l (𝓝[M.pts] p) := /-impl-/
  tendsto_nhdsWithin_iff.mpr ⟨hf.tendsto_inv p hp _ hm (tendsto_map'_iff.mpr ht), hm⟩

theorem homeo {g : N → M} (hg : LeftInvOn g f M.pts) :
    HomeoOn M.pts (f '' M.pts) f g := /-impl-/ by
  have hm : MapsTo g (f '' M.pts) M.pts := hg.mapsTo (Subset.refl _)
  have hr := continuousOn_id.congr hg.rightInvOn_image.eqOn
  exact .of_left hg hf.cont fun _ hy =>
    (hf.tendsto_of_comp (hm hy) hm.evWithin (hr _ hy)).mono_right nhdsWithin_le_nhds

theorem exists_homeo [Nonempty M] :
    ∃ g, HomeoOn M.pts (f '' M.pts) f g := /-impl-/
  ⟨_, hf.homeo hf.inj.leftInvOn_invFunOn⟩

theorem map_nhdsWithin (hp : p ∈ M.pts) :
    Filter.map f (𝓝[M.pts] p) = 𝓝[f '' M.pts] (f p) := /-impl-/ by
  have : Nonempty M := ⟨p⟩
  obtain ⟨_, he⟩ := hf.exists_homeo
  exact he.map_nhdsWithin hp

theorem onto_of_image (hp : p ∈ M.pts) (h : f '' M.pts ∈ 𝓝[N.pts] (f p)) :
    𝓝[N.pts] (f p) ≤ Filter.map f (𝓝[M.pts] p) := /-impl-/ by
  rw [hf.map_nhdsWithin hp]
  exact nhdsWithin_le_of_mem h

theorem plot_of_comp (hM : M.Good m) (hN : N.Good n) (hk : 1 ≤ k)
    (hu : MapsTo u s M.pts) (h : N.Plot k (f ∘ u) s) : M.Plot k u s := /-impl-/
  plot_iff.mpr fun _ hx =>
    (hf.mapAt (hu hx)).plotAt_of_comp hM hN hx hk (hf.immersion _ (hu hx))
      (hf.tendsto_of_comp (hu hx) hu.evWithin (h.cont _ hx)) (h.plotAt hx)

end Embedding

theorem Embedding.comp (hg : N.Embedding L k g) (hf : M.Embedding N k f)
    (hM : M.Good m) (hN : N.Good n) (hL : L.Good l) (hk : 1 ≤ k) :
    M.Embedding L k (g ∘ f) := /-impl-/ by
  refine ⟨hg.toMap.comp hf.toMap hM hN hL, hg.inj.comp hf.inj hf.maps, ?_, ?_⟩
  · intro p hp l hl ht
    apply hf.tendsto_inv p hp l hl
    exact (hg.tendsto_of_comp (hf.maps hp) (mem_of_superset hl hf.maps) ht).mono_right
      nhdsWithin_le_nhds
  · intro p hp
    rw [(hg.toMap.of_le hk).diff_comp (hf.toMap.of_le hk) hM hN hL hp, mv_comp]
    exact (hg.immersion _ (hf.maps hp)).comp (hf.immersion p hp)

/-- Lift a map through an embedding. -/
theorem Embedding.map_of_comp (hg : N.Embedding L k g)
    (hM : M.Good m) (hN : N.Good n) (hL : L.Good l) (hk : 1 ≤ k)
    (hf : MapsTo f M.pts N.pts) (h : M.Map L k (g ∘ f)) :
    M.Map N k f := /-impl-/
  (map_iff hM).mpr fun _ hp =>
    (hg.mapAt (hf hp)).mapAt_of_comp hM hN hL hp hk (hg.immersion _ (hf hp))
      (hg.tendsto_of_comp (hf hp) hf.evWithin (h.cont _ hp)) (h.mapAt hp)

theorem Map.embedding_of_comp (hg : N.Map L k g) (hf : M.Map N k f)
    (hM : M.Good m) (hN : N.Good n) (hL : L.Good l) (hk : 1 ≤ k)
    (h : M.Embedding L k (g ∘ f)) : M.Embedding N k f := /-impl-/ by
  refine ⟨hf, fun _ hx _ hy he => h.inj hx hy (congrArg g he), ?_, ?_⟩
  · intro p hp l hl ht
    exact h.tendsto_inv p hp l hl
      ((hg.cont _ (hf.maps hp)).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨ht, mem_of_superset hl hf.maps⟩))
  · intro p hp
    have hd := h.immersion p hp
    rw [(hg.of_le hk).diff_comp (hf.of_le hk) hM hN hL hp, mv_comp] at hd
    exact hd.of_comp

theorem Embedding.of_comp (hg : N.Embedding L k g)
    (hM : M.Good m) (hN : N.Good n) (hL : L.Good l) (hk : 1 ≤ k)
    (hf : MapsTo f M.pts N.pts) (h : M.Embedding L k (g ∘ f)) :
    M.Embedding N k f := /-impl-/
  hg.toMap.embedding_of_comp (hg.map_of_comp hM hN hL hk hf h.toMap) hM hN hL hk h

theorem Map.embedding_of_leftInv (hf : M.Map N k f) {g : N → M} (hg : N.Map M 1 g)
    (hM : M.Good m) (hN : N.Good n) (hk : 1 ≤ k) (hl : LeftInvOn g f M.pts) :
    M.Embedding N k f := /-impl-/ by
  have he := hg.embedding_of_comp (hf.of_le hk) hM hN hM le_rfl
    (hM.one.embedding_id.congr hM hl)
  exact ⟨hf, he.inj, he.tendsto_inv, he.immersion⟩

theorem Map.embedding_of_homeo (hf : M.Map N k f) {t : Set N} {g : N → M}
    (hg : HomeoOn M.pts t f g)
    (hd : ∀ p ∈ M.pts, Function.Injective (M.diff N f p).mv) :
    M.Embedding N k f := /-impl-/ by
  refine ⟨hf, hg.inj, ?_, hd⟩
  intro p hp l hl ht
  have hv := (hg.inv_cont _ (hg.maps hp)).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨ht, mem_of_superset hl hg.maps⟩)
  rw [hg.left hp] at hv
  exact tendsto_id'.mp (hv.congr' ((eventually_mem_set.mpr hl).mono hg.left))

theorem Map.embedding_of_compact (hf : M.Map N k f) (hc : IsCompact M.pts) (hi : InjOn f M.pts)
    (hd : ∀ p ∈ M.pts, Function.Injective (M.diff N f p).mv) :
    M.Embedding N k f := /-impl-/ by
  refine ⟨hf, hi, ?_, hd⟩
  intro p hp l hl ht
  refine hc.le_nhds_of_unique_clusterPt hl fun x hx h => hi hx hp ?_
  have hle : 𝓝 x ⊓ l ≤ 𝓝[M.pts] x := inf_le_inf_left _ (le_principal_iff.mpr hl)
  exact tendsto_nhds_unique' h ((hf.cont x hx).mono_left hle) (ht.mono_left inf_le_right)

theorem Map.embedding_of_onto (hf : M.Map N k f) (hi : InjOn f M.pts)
    (hd : ∀ p ∈ M.pts, Function.Injective (M.diff N f p).mv)
    (ho : ∀ p ∈ M.pts, 𝓝[N.pts] (f p) ≤ Filter.map f (𝓝[M.pts] p)) :
    M.Embedding N k f := /-impl-/ by
  refine ⟨hf, hi, ?_, hd⟩
  intro p hp l hl ht
  have ht' := tendsto_nhdsWithin_iff.mpr ⟨ht, mem_of_superset hl hf.maps⟩
  exact ((map_le_map_iff_of_injOn hl self_mem_nhdsWithin hi).mp
    (ht'.trans (ho p hp))).trans nhdsWithin_le_nhds

theorem Map.relOpen_of_onto (hf : M.Map N k f)
    (ho : ∀ p ∈ M.pts, 𝓝[N.pts] (f p) ≤ Filter.map f (𝓝[M.pts] p)) :
    RelOpen N.pts (f '' M.pts) := /-impl-/ by
  refine ⟨hf.maps.image_subset, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact ho p hp (image_mem_map self_mem_nhdsWithin)

section

variable {N : Atlas d} {f : M → N} {g : N → M}

theorem Map.embedding_of_open (hf : M.Map N k f) (hM : M.Good m) (hN : N.Good n) (hk : 1 ≤ k)
    (ho : M.Open) (hi : InjOn f M.pts) (hd : ∀ p ∈ M.pts, (M.diff N f p).det ≠ 0) :
    M.Embedding N k f := /-impl-/
  hf.embedding_of_onto hi (fun p hp => Mat.mv_injective (hd p hp)) fun p hp =>
    ((hf.mapAt hp).of_le hk).onto hM hN (ho.interior hM hp) (hd p hp)

theorem Embedding.det (hf : M.Embedding N k f) (hp : p ∈ M.pts) :
    (M.diff N f p).det ≠ 0 := /-impl-/
  Mat.det_ne_iff.mpr (hf.immersion _ hp)

theorem Embedding.relOpen (hf : M.Embedding N k f) (hM : M.Good m) (hN : N.Good n)
    (hk : 1 ≤ k) (ho : M.Open) : RelOpen N.pts (f '' M.pts) := /-impl-/
  hf.relOpen_of_onto fun _ hp =>
    ((hf.mapAt hp).of_le hk).onto hM hN (ho.interior hM hp) (hf.det hp)

theorem Embedding.inverse (hf : M.Embedding N k f) (hM : M.Good m) (hN : N.Good k)
    (hk : 1 ≤ k) (hs : SurjOn f M.pts N.pts) (hg : LeftInvOn g f M.pts) :
    N.Embedding M k g := /-impl-/ by
  have he := hf.homeo hg
  rw [Subset.antisymm hf.maps.image_subset hs] at he
  exact hf.of_comp hN hM hN hk he.inv_maps (hN.embedding_id.congr hN he.right)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Atlas
