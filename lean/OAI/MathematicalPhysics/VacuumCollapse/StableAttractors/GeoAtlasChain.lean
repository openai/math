module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Atlas.GeoAtlasMaps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import Mathlib.Analysis.Calculus.Deriv.Comp

-- internal

/-!
# Differentials and tangents

The differential chain rules take all atlases good at arbitrary orders,
and smoothness hypotheses at order one. A plot's velocity `vel` is
well-behaved if its domain is thick. For tangents to curves (`TangentAt`)
no thickness or smoothability is needed.

Strategy for differentials: start with chosen charts (`M.chart p`
etc.) and derive chain rules (`FuncAt.eDeriv_comp_plot` is central);
then check that `Chart.jac` gives the chart differential by chart
compatibility, and appeal to the chain rules themselves to obtain all
the frame change formulas.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

open Set Filter
open scoped Topology Accelerate FastAdditive
set_option autoImplicit false

namespace Atlas
open Atlas.Extensions

variable {d e a : ℕ} {M : Atlas d} {N : Atlas e} {L : Atlas a}
  {k i j m n l : ℕ∞}
  {p : M} {c : Chart d M} {b : Chart e N}
  {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {s : Set E} {x : E}
  {u u' : E → M} {r r' : M → E} {f f' : M → N} {g : N → L}

/-! ## Linearity and congruence -/

theorem deriv_zero : M.deriv r p 0 = 0 := /-impl-/ by
  simp [deriv]

theorem deriv_add (v w) : M.deriv r p (v+w) = M.deriv r p v + M.deriv r p w := /-impl-/ by
  simp [deriv, Mat.mv_add]

theorem deriv_smul (a : ℝ) (v) : M.deriv r p (a • v) = a • M.deriv r p v := /-impl-/ by
  simp [deriv]

theorem vel_zero : M.vel s u x 0 = 0 := /-impl-/ by
  simp [vel]

theorem vel_add (v w) : M.vel s u x (v+w) = M.vel s u x v + M.vel s u x w := /-impl-/ by
  simp [vel, Mat.mv_add]

theorem vel_smul (a : ℝ) (v) : M.vel s u x (a • v) = a • M.vel s u x v := /-impl-/ by
  simp [vel]

theorem deriv_congr (hM : M.Good m) (hp : p ∈ M.pts) (h : r =ᶠ[𝓝[M.pts] p] r') :
    M.deriv r p = M.deriv r' p := /-impl-/ by
  have hc := hM.chart_valid hp
  funext v
  dsimp only [deriv]
  rw [eDeriv_congr (h.comp_tendsto (hc.pt_tendsto' (hM.chart_dom hp)))]

theorem grad_congr (hM : M.Good m) (hp : p ∈ M.pts) {r r' : M → ℝ} (h : r =ᶠ[𝓝[M.pts] p] r') :
    M.grad r p = M.grad r' p := /-impl-/ by
  unfold grad; rw [deriv_congr hM hp h]

theorem vel_congr (hx : x ∈ s) (h : u =ᶠ[𝓝[s] x] u') :
    M.vel s u x = M.vel s u' x := /-impl-/ by
  funext v
  dsimp only [vel]
  rw [h.self_of_nhdsWithin hx, eDeriv_congr (h.fun_comp (M.chart (u' x)).coord)]

theorem diff_congr (hM : M.Good m) (hp : p ∈ M.pts) (h : f =ᶠ[𝓝[M.pts] p] f') :
    M.diff N f p = M.diff N f' p := /-impl-/ by
  dsimp only [diff]
  have he := h.comp_tendsto ((hM.chart_valid hp).pt_tendsto' (hM.chart_dom hp))
  rw [h.self_of_nhdsWithin hp, eJac_congr (he.fun_comp (N.chart (f' p)).coord)]

theorem grad_dot {r : M → ℝ} (v) : M.grad r p ⬝ᵥ v = M.deriv r p v := /-impl-/ by
  let L : X d →ₗ[ℝ] ℝ := ⟨⟨M.deriv r p, deriv_add⟩, deriv_smul⟩
  rw [dotProduct_comm]
  have h := congrArg L (pi_eq_sum_univ' v)
  simp only [map_sum, map_smul] at h
  exact h.symm

/-! ## Chain rules -/

theorem PlotAt.vel_mono (hu : M.PlotAt 1 u s x) (hM : M.Good m)
    {s' : Set E} (h : s' ⊆ s) (hs' : Thick s') (hx : x ∈ s') :
    M.vel s' u x = M.vel s u x := /-impl-/ by
  have hp := hu.mem_pts (h hx)
  funext v
  dsimp only [vel]
  rw [(hu.reg (hM.chart_mem hp) (hM.chart_dom hp)).eDeriv_mono h hs' hx]

theorem PlotAt.vel_comp {u : F → M} {t : Set F} {v : E → F}
    (hu : M.PlotAt 1 u t (v x)) (hv : CNearAt 1 v s x)
    (hM : M.Good m) (hs : Thick s) (hx : x ∈ s)
    (hm : ∀ᶠ y in 𝓝[s] x, v y ∈ t) (w) :
    M.vel s (u ∘ v) x w = M.vel t u (v x) (eDeriv s v x w) := /-impl-/ by
  have hp := hu.mem_pts (hm.self_of_nhdsWithin hx)
  dsimp only [vel, Function.comp_apply]
  rw [← Function.comp_assoc,
    (hu.reg (hM.chart_mem hp) (hM.chart_dom hp)).eDeriv_comp hv hs hx hm]
  rfl

theorem FuncAt.deriv_post (hr : M.FuncAt 1 r p) {v : E → F}
    (hM : M.Good m) (hp : p ∈ M.pts) (hv : CAt 1 v (r p)) (w) :
    M.deriv (v ∘ r) p w = fderiv ℝ v (r p) (M.deriv r p w) := /-impl-/ by
  have hc := hM.chart_valid hp
  have hd := hM.chart_dom hp
  dsimp only [deriv]
  rw [Function.comp_assoc, (hr (hM.chart_mem hp) hd).eDeriv_post hc.thick (hc.maps hd)
    (g := v) (by rwa [Function.comp_apply, hc.left hd]), Function.comp_apply, hc.left hd]
  rfl

/-- Function after plot: chain rule through the chosen chart. -/
theorem FuncAt.eDeriv_comp_plot {r : M → F} (hr : M.FuncAt 1 r (u x)) (hu : M.PlotAt 1 u s x)
    (hM : M.Good m) (hs : Thick s) (hx : x ∈ s) (v) :
    eDeriv s (r ∘ u) x v = M.deriv r (u x) (M.vel s u x v) := /-impl-/ by
  have hp := hu.mem_pts hx
  let a := M.chart (u x)
  have ha : a ∈ M.charts := hM.chart_mem hp
  have hd := hM.chart_dom hp
  have va := hM.valid ha
  have ht := hu.tendsto
  have he : r ∘ u =ᶠ[𝓝[s] x] (r ∘ a.pt) ∘ a.coord ∘ u :=
    (ht.eventually (va.dom_mem hd)).mono
      fun _ hy => congrArg r (va.left hy).symm
  rw [eDeriv_congr he,
    (hr ha hd).eDeriv_chain (hu.reg ha hd) hs hx ((va.coord_tendsto hd).comp ht)]
  dsimp only [deriv, vel]
  rw [Mat.mv_inv_mv (va.det _ hd)]
  rfl

/-- Definition in terms of `deriv` (using the chosen target chart). -/
theorem diff_eq_deriv (v) :
    (M.diff N f p).mv v = ((N.chart (f p)).jac (f p)).inv.mv
      (M.deriv ((N.chart (f p)).coord ∘ f) p v) := /-impl-/ by
  dsimp only [diff]
  rw [Mat.mm_mv, Mat.mm_mv, eJac_mv]
  rfl

/-- Definition in terms of `vel` (using the chosen source chart). -/
theorem diff_eq_vel (he : (M.chart p).pt ((M.chart p).coord p) = p) (v) :
    (M.diff N f p).mv v =
      N.vel (M.chart p).box (f ∘ (M.chart p).pt) ((M.chart p).coord p)
        (((M.chart p).jac p).mv v) := /-impl-/ by
  rw [diff_eq_deriv, vel, Function.comp_apply, he]
  rfl

theorem MapAt.vel_comp_plot (hf : M.MapAt N 1 f (u x)) (hu : M.PlotAt 1 u s x)
    (hM : M.Good m) (hN : N.Good n) (hs : Thick s) (hx : x ∈ s) (v) :
    N.vel s (f ∘ u) x v = (M.diff N f (u x)).mv (M.vel s u x v) := /-impl-/ by
  have hp := hu.mem_pts hx
  have hq := hf.mem_pts hp
  have hr := hf.coord_comp hM hN (hN.one.chart_isChart hq) hp (hN.chart_dom hq)
  dsimp only [vel, Function.comp_apply]
  rw [← Function.comp_assoc, hr.eDeriv_comp_plot hu hM hs hx, diff_eq_deriv]
  rfl

theorem FuncAt.deriv_comp {r : N → E} (hr : N.FuncAt 1 r (f p)) (hf : M.MapAt N 1 f p)
    (hM : M.Good m) (hN : N.Good n) (hp : p ∈ M.pts) (v) :
    M.deriv (r ∘ f) p v = N.deriv r (f p) ((M.diff N f p).mv v) := /-impl-/ by
  let c := M.chart p
  have hc := hM.one.chart_isChart hp
  have hd := hM.chart_dom hp
  have hr' : N.FuncAt 1 r ((f ∘ c.pt) (c.coord p)) := by
    rwa [Function.comp_apply, hc.left hd]
  rw [deriv, Function.comp_assoc,
    hr'.eDeriv_comp_plot (hf.comp_pt hM hN hc hd) hN hc.thick (hc.maps hd),
    diff_eq_vel (hc.left hd), Function.comp_apply, hc.left hd]

theorem MapAt.diff_comp (hg : N.MapAt L 1 g (f p)) (hf : M.MapAt N 1 f p)
    (hM : M.Good m) (hN : N.Good n) (hL : L.Good l) (hp : p ∈ M.pts) :
    M.diff L (g ∘ f) p = (N.diff L g (f p)).mm (M.diff N f p) := /-impl-/ by
  have hq := hf.mem_pts hp
  have ha := hg.mem_pts hq
  have hr := hg.coord_comp hN hL (hL.one.chart_isChart ha) hq (hL.chart_dom ha)
  refine Mat.ext_mv fun v => ?_
  rw [diff_eq_deriv, Function.comp_apply, ← Function.comp_assoc, hr.deriv_comp hf hM hN hp,
    Mat.mm_mv, diff_eq_deriv (f := g)]

theorem Map.diff_comp (hg : N.Map L 1 g) (hf : M.Map N 1 f)
    (hM : M.Good m) (hN : N.Good n) (hL : L.Good l) (hp : p ∈ M.pts) :
    M.diff L (g ∘ f) p = (N.diff L g (f p)).mm (M.diff N f p) := /-impl-/
  (hg.mapAt (hf.maps hp)).diff_comp (hf.mapAt hp) hM hN hL hp

theorem FuncAt.grad_comp {r : N → ℝ} (hr : N.FuncAt 1 r (f p)) (hf : M.MapAt N 1 f p)
    (hM : M.Good m) (hN : N.Good n) (hp : p ∈ M.pts) :
    M.grad (r ∘ f) p = (M.diff N f p).tp.mv (N.grad r (f p)) := /-impl-/ by
  funext i
  rw [grad, hr.deriv_comp hf hM hN hp, ← grad_dot, ← Mat.bil_eq_dot, Mat.bil_axis_right]

theorem Func.deriv_comp {r : N → E} (hr : N.Func 1 r) (hf : M.Map N 1 f)
    (hM : M.Good m) (hN : N.Good n) (hp : p ∈ M.pts) (v) :
    M.deriv (r ∘ f) p v = N.deriv r (f p) ((M.diff N f p).mv v) := /-impl-/
  (hr _ (hf.maps hp)).deriv_comp (hf.mapAt hp) hM hN hp v

theorem Func.grad_comp {r : N → ℝ} (hr : N.Func 1 r) (hf : M.Map N 1 f)
    (hM : M.Good m) (hN : N.Good n) (hp : p ∈ M.pts) :
    M.grad (r ∘ f) p = (M.diff N f p).tp.mv (N.grad r (f p)) := /-impl-/
  (hr _ (hf.maps hp)).grad_comp (hf.mapAt hp) hM hN hp

theorem PlotAt.diff_comp_func {u : E → N} (hu : N.PlotAt 1 u s (r p)) (hr : M.FuncAt 1 r p)
    (hM : M.Good m) (hN : N.Good n) (hp : p ∈ M.pts)
    (hm : ∀ᶠ q in 𝓝[M.pts] p, r q ∈ s) (v) :
    (M.diff N (u ∘ r) p).mv v = N.vel s u (r p) (M.deriv r p v) := /-impl-/ by
  have hc := hM.chart_valid hp
  have hd := hM.chart_dom hp
  have hq := hu.mem_pts (hm.self_of_nhdsWithin hp)
  have hb := hu.reg (hN.chart_mem hq) (hN.chart_dom hq)
  have ht := (hr.tendsto hM hp hm).comp (hc.pt_tendsto' hd)
  rw [diff_eq_deriv, Function.comp_apply, ← Function.comp_assoc]
  dsimp only [deriv]
  rw [Function.comp_assoc _ r, hb.eDeriv_chain (hr (hM.chart_mem hp) hd) hc.thick (hc.maps hd) ht]
  rfl

/-! ## Change of chart -/

/-- The prescribed `jac` really is the chart differential. -/
theorem IsChart.deriv_coord (hc : M.IsChart i c) (hM : M.Good m) (hp : p ∈ c.dom) (v) :
    M.deriv c.coord p v = (c.jac p).mv v := /-impl-/ by
  dsimp only [deriv]
  have hq := hc.mem hp
  have hd := hM.chart_dom hq
  rw [← eJac_mv, ((hc.from_compat (hM.chart_mem hq)).compatAt hd hp).eq, Mat.mm_mv,
    Mat.inv_mv_mv ((hM.chart_valid hq).det _ hd)]

theorem PlotAt.eDeriv_chart (hu : M.PlotAt 1 u s x) (hM : M.Good m) (hc : M.IsChart i c)
    (hs : Thick s) (hx : x ∈ s) (hp : u x ∈ c.dom) (v) :
    eDeriv s (c.coord ∘ u) x v = (c.jac (u x)).mv (M.vel s u x v) := /-impl-/ by
  rw [(hc.one.funcAt_coord hp).eDeriv_comp_plot hu hM hs hx, hc.deriv_coord hM hp]

theorem PlotAt.vel_chart (hu : M.PlotAt 1 u s x) (hM : M.Good m) (hc : M.IsChart i c)
    (hs : Thick s) (hx : x ∈ s) (hp : u x ∈ c.dom) (v) :
    M.vel s u x v = (c.jac (u x)).inv.mv (eDeriv s (c.coord ∘ u) x v) := /-impl-/ by
  rw [hu.eDeriv_chart hM hc hs hx hp, Mat.inv_mv_mv (hc.det _ hp)]

theorem IsChart.vel_pt (hc : M.IsChart i c) (hM : M.Good m) {y : X d} (hy : y ∈ c.box) (v) :
    M.vel c.box c.pt y v = (c.jac (c.pt y)).inv.mv v := /-impl-/ by
  have he : c.coord ∘ c.pt =ᶠ[𝓝[c.box] y] id :=
    eventually_mem_nhdsWithin.mono hc.right
  rw [(hc.one.plot_pt.plotAt hy).vel_chart hM hc hc.thick hy (hc.inv_maps hy),
    eDeriv_congr he, eDeriv_id hc.thick hy]
  rfl

theorem FuncAt.eDeriv_chart (hr : M.FuncAt 1 r p) (hM : M.Good m) (hc : M.IsChart i c)
    (hp : p ∈ c.dom) (v) :
    eDeriv c.box (r ∘ c.pt) (c.coord p) v = M.deriv r p ((c.jac p).inv.mv v) := /-impl-/ by
  have hx := hc.maps hp
  have hr' : M.FuncAt 1 r (c.pt (c.coord p)) := by rwa [hc.left hp]
  rw [hr'.eDeriv_comp_plot (hc.one.plot_pt.plotAt hx) hM hc.thick hx,
    hc.vel_pt hM hx, hc.left hp]

theorem FuncAt.deriv_chart (hr : M.FuncAt 1 r p) (hM : M.Good m) (hc : M.IsChart i c)
    (hp : p ∈ c.dom) (v) :
    M.deriv r p v = eDeriv c.box (r ∘ c.pt) (c.coord p) ((c.jac p).mv v) := /-impl-/ by
  rw [hr.eDeriv_chart hM hc hp, Mat.inv_mv_mv (hc.det _ hp)]

theorem MapAt.eJac_chart (hf : M.MapAt N 1 f p) (hM : M.Good m) (hN : N.Good n)
    (hc : M.IsChart i c) (hb : N.IsChart j b) (hp : p ∈ c.dom) (hq : f p ∈ b.dom) :
    eJac c.box (b.coord ∘ f ∘ c.pt) (c.coord p) =
      ((b.jac (f p)).mm (M.diff N f p)).mm (c.jac p).inv := /-impl-/ by
  have hr := hb.one.funcAt_coord hq
  have hm := hc.mem hp
  refine Mat.ext_mv fun v => ?_
  rw [eJac_mv, ← Function.comp_assoc, (hr.comp hf hM hN hm).eDeriv_chart hM hc hp,
    hr.deriv_comp hf hM hN hm, hb.deriv_coord hN hq, Mat.mm_mv, Mat.mm_mv]

/-- Calculate the differential in any pair of compatible charts. -/
theorem MapAt.diff_chart (hf : M.MapAt N 1 f p) (hM : M.Good m) (hN : N.Good n)
    (hc : M.IsChart i c) (hb : N.IsChart j b) (hp : p ∈ c.dom) (hq : f p ∈ b.dom) :
    M.diff N f p =
      ((b.jac (f p)).inv.mm
        (eJac c.box (b.coord ∘ f ∘ c.pt) (c.coord p))).mm (c.jac p) := /-impl-/ by
  refine Mat.ext_mv fun v => ?_
  rw [hf.eJac_chart hM hN hc hb hp hq]
  simp only [Mat.mm_mv, Mat.inv_mv_mv (hc.det _ hp), Mat.inv_mv_mv (hb.det _ hq)]

/-! ## Identity and constants -/

theorem diff_id (hM : M.Good m) (hp : p ∈ M.pts) : M.diff M id p = Mat.one d := /-impl-/ by
  have hc := hM.chart_isChart hp
  have hd := hM.chart_dom hp
  refine Mat.ext_mv fun v => ?_
  rw [diff_eq_deriv, id_eq, Function.comp_id, hc.deriv_coord hM hd,
    Mat.inv_mv_mv (hc.det _ hd), Mat.one_mv]

theorem deriv_const (hM : M.Good m) (hp : p ∈ M.pts) (w : E) (v) :
    M.deriv (fun _ => w) p v = 0 := /-impl-/ by
  have hc := hM.chart_valid hp
  dsimp only [deriv, Function.comp_def]
  rw [eDeriv_const hc.thick (hc.maps (hM.chart_dom hp))]
  rfl

theorem vel_const (hs : Thick s) (hx : x ∈ s) (p : M) (v) :
    M.vel s (fun _ => p) x v = 0 := /-impl-/ by
  dsimp only [vel, Function.comp_def]
  rw [eDeriv_const hs hx, zero_apply, Mat.mv_zero]

theorem diff_const (hM : M.Good m) (hp : p ∈ M.pts) (q : N) :
    M.diff N (fun _ => q) p = 0 := /-impl-/ by
  refine Mat.ext_mv fun v => ?_
  rw [diff_eq_deriv]; dsimp only [Function.comp_def]
  rw [deriv_const hM hp, Mat.mv_zero, Mat.zero_mv]

/-! ## Tangent to a curve -/

variable {I J : Set ℝ} {t : ℝ} {z z' : ℝ → M} {v v' : X d}
  {V : ℝ → X d}

theorem TangentAt.tendsto (hz : M.TangentAt z v I t) :
    Tendsto z (𝓝[I] t) (𝓝[M.pts] (z t)) := /-impl-/
  tendsto_nhdsWithin_iff.mpr ⟨hz.cont, hz.mem⟩

theorem TangentAt.mem_pts (hz : M.TangentAt z v I t) (ht : t ∈ I) :
    z t ∈ M.pts := /-impl-/
  hz.mem.self_of_nhdsWithin ht

theorem TangentAt.congr (hz : M.TangentAt z v I t) (ht : t ∈ I) (h : z' =ᶠ[𝓝[I] t] z) :
    M.TangentAt z' v I t := /-impl-/ by
  have he := h.self_of_nhdsWithin ht
  refine ⟨(h.and hz.mem).mono (fun _ hy => hy.1.symm ▸ hy.2),
    hz.cont.congr_of_eventuallyEq h he, ?_⟩
  intro a ha hp
  rw [he] at hp ⊢
  exact (hz.deriv ha hp).congr_of_eventuallyEq (h.fun_comp _) (congrArg _ he)

theorem TangentAt.mono_of_mem (hz : M.TangentAt z v I t) (h : I ∈ 𝓝[J] t) :
    M.TangentAt z v J t := /-impl-/ by
  have he := nhdsWithin_le_of_mem h
  exact ⟨he hz.mem, hz.cont.tendsto.mono_left he,
    fun _ ha hp => (hz.deriv ha hp).mono_of_mem_nhdsWithin h⟩

theorem TangentAt.mono (hz : M.TangentAt z v I t) (h : J ⊆ I) :
    M.TangentAt z v J t := /-impl-/
  hz.mono_of_mem (mem_of_superset self_mem_nhdsWithin h)

theorem tangentAt_const (hp : p ∈ M.pts) : M.TangentAt (fun _ => p) 0 I t := /-impl-/ by
  refine ⟨Eventually.of_forall fun _ => hp, continuousWithinAt_const, fun _ _ _ => ?_⟩
  rw [Mat.mv_zero]
  exact hasDerivWithinAt_const _ _ _

theorem TangentAt.unique (hz : M.TangentAt z v I t) (hz' : M.TangentAt z v' I t)
    (hM : M.Good m) (ht : t ∈ I) (h : UniqueDiffWithinAt ℝ I t) : v = v' := /-impl-/ by
  obtain ⟨a, ha, hp⟩ := hM.cover _ (hz.mem_pts ht)
  exact Mat.mv_injective ((hM.valid ha).det _ hp)
    (((hz.deriv ha hp).derivWithin h).symm.trans ((hz'.deriv ha hp).derivWithin h))

theorem TangentAt.comp {a : ℝ → ℝ} {d : ℝ} (hz : M.TangentAt z v J (a t))
    (ha : HasDerivWithinAt a d I t)
    (hm : ∀ᶠ s in 𝓝[I] t, a s ∈ J) :
    M.TangentAt (z ∘ a) (d • v) I t := /-impl-/ by
  have he := tendsto_nhdsWithin_iff.mpr ⟨ha.continuousWithinAt, hm⟩
  refine ⟨he.eventually hz.mem, hz.cont.tendsto.comp he, fun c hc hp => ?_⟩
  rw [Mat.mv_smul]
  exact HasDerivAtFilter.scomp (hz.deriv hc hp) ha (he.prodMap (tendsto_pure_pure _ _))

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CNearAt.deriv_comp {w : ℝ → E} {d : E} {g : E → F}
    (hg : CNearAt 1 g s x) (hw : HasDerivWithinAt w d I t)
    (hx : x ∈ s) (he : x = w t) (hm : ∀ᶠ a in 𝓝[I] t, w a ∈ s) :
    HasDerivWithinAt (g ∘ w) (eDeriv s g x d) I t := /-impl-/
  ((hg.hasFDerivWithinAt hx).comp_hasDerivWithinAt_of_eq t
    (hw.mono (inter_subset_left (t := w ⁻¹' s))) (fun _ hx => hx.2) he).mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin hm)

-- begin internal

private theorem deriv_in_chart (hc : c.Valid M.pts) (hp : z t ∈ c.dom)
    (hm : ∀ᶠ s in 𝓝[I] t, z s ∈ c.dom)
    (hd : HasDerivWithinAt (c.coord ∘ z) v I t)
    (hr : CNearAt 1 (r ∘ c.pt) c.box (c.coord (z t))) :
    HasDerivWithinAt (r ∘ z) (eDeriv c.box (r ∘ c.pt) (c.coord (z t)) v) I t :=
  (hr.deriv_comp hd (hc.maps hp) rfl (hm.mono fun _ hy => hc.maps hy)).congr_of_eventuallyEq
    (hm.mono fun _ hy => congrArg r (hc.left hy).symm) (congrArg r (hc.left hp).symm)

-- end internal

/-- Check in one chart. -/
theorem TangentAt.of_chart (hc : M.IsChart i c) (ht : t ∈ I)
    (hm : ∀ᶠ s in 𝓝[I] t, z s ∈ c.dom)
    (hd : HasDerivWithinAt (c.coord ∘ z) ((c.jac (z t)).mv v) I t) :
    M.TangentAt z v I t := /-impl-/ by
  have hp := hm.self_of_nhdsWithin ht
  refine ⟨hm.mono fun _ hy => hc.mem hy, ?_, ?_⟩
  · have he := tendsto_nhdsWithin_iff.mpr
      ⟨hd.continuousWithinAt, hm.mono (fun _ hy => hc.maps hy)⟩
    exact (((hc.pt_tendsto' hp).comp he).mono_right nhdsWithin_le_nhds).congr'
      (hm.mono fun _ hy => hc.left hy)
  · intro a ha hpa
    have ca := hc.one.to_compat ha
    have h := deriv_in_chart hc.toValid hp hm hd (ca.near hp hpa)
    rwa [← eJac_mv, (ca.compatAt hp hpa).eq, Mat.mm_mv, Mat.inv_mv_mv (hc.det _ hp)] at h

theorem FuncAt.comp_tangent (hr : M.FuncAt 1 r (z t)) (hz : M.TangentAt z v I t)
    (hM : M.Good m) (ht : t ∈ I) :
    HasDerivWithinAt (r ∘ z) (M.deriv r (z t) v) I t := /-impl-/ by
  have hp := hz.mem_pts ht
  have hc := hM.chart_mem hp
  have hd := hM.chart_dom hp
  have vc := hM.valid hc
  exact deriv_in_chart vc hd (hz.tendsto (vc.dom_mem hd)) (hz.deriv hc hd) (hr hc hd)

theorem TangentAt.in_chart (hz : M.TangentAt z v I t) (hM : M.Good m) (hc : M.IsChart i c)
    (ht : t ∈ I) (hp : z t ∈ c.dom) :
    HasDerivWithinAt (c.coord ∘ z) ((c.jac (z t)).mv v) I t := /-impl-/ by
  rw [← hc.deriv_coord hM hp]
  exact (hc.one.funcAt_coord hp).comp_tangent hz hM ht

theorem MapAt.comp_tangent (hf : M.MapAt N 1 f (z t)) (hz : M.TangentAt z v I t)
    (hM : M.Good m) (hN : N.Good n) (ht : t ∈ I) :
    N.TangentAt (f ∘ z) ((M.diff N f (z t)).mv v) I t := /-impl-/ by
  refine ⟨hz.tendsto.eventually hf.mem, hf.cont.tendsto.comp hz.tendsto, ?_⟩
  intro b hb hq
  rw [Function.comp_apply] at hq ⊢
  have vb := hN.one.isChart hb
  rw [← vb.deriv_coord hN hq,
    ← (vb.funcAt_coord hq).deriv_comp hf hM hN (hz.mem_pts ht), ← Function.comp_assoc]
  exact ((vb.funcAt_coord hq).comp hf hM hN (hz.mem_pts ht)).comp_tangent hz hM ht

theorem PlotAt.tangentAt_comp {w : ℝ → E} {d : E}
    (hu : M.PlotAt 1 u s (w t)) (hw : HasDerivWithinAt w d I t)
    (hM : M.Good m) (ht : t ∈ I) (hm : ∀ᶠ a in 𝓝[I] t, w a ∈ s) :
    M.TangentAt (u ∘ w) (M.vel s u (w t) d) I t := /-impl-/ by
  have hx := hm.self_of_nhdsWithin ht
  have hp := hu.mem_pts hx
  have hc := hM.chart_mem hp
  have hd := hM.chart_dom hp
  have vc := hM.isChart hc
  have he := hu.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hw.continuousWithinAt, hm⟩)
  refine .of_chart vc ht (he (vc.dom_mem hd)) ?_
  dsimp only [vel, Function.comp_apply]
  rw [Mat.mv_inv_mv (vc.det _ hd)]
  exact (hu.reg hc hd).deriv_comp hw hx rfl hm

/-- A C¹ plot has a tangent; valid even on thin domains
(no uniqueness assertion). -/
theorem PlotAt.tangentAt (hz : M.PlotAt 1 z I t) (hM : M.Good m) (ht : t ∈ I) :
    M.TangentAt z (M.vel I z t 1) I t := /-impl-/
  hz.tangentAt_comp (w := id) (hasDerivWithinAt_id _ _) hM ht eventually_mem_nhdsWithin

theorem Plot.tangent (hz : M.Plot 1 z I) (hM : M.Good m) :
    M.Tangent z (fun t => M.vel I z t 1) I := /-impl-/
  fun _ ht => (hz.plotAt ht).tangentAt hM ht

theorem Tangent.maps (hz : M.Tangent z V I) : MapsTo z I M.pts := /-impl-/
  fun t ht => (hz t ht).mem_pts ht

theorem Tangent.cont (hz : M.Tangent z V I) : ContinuousOn z I := /-impl-/
  fun t ht => (hz t ht).cont

theorem Tangent.mono (hz : M.Tangent z V I) (h : J ⊆ I) : M.Tangent z V J := /-impl-/
  fun t ht => (hz t (h ht)).mono h

theorem Tangent.congr (hz : M.Tangent z V I) {V' : ℝ → X d}
    (h : EqOn z' z I) (hv : EqOn V' V I) : M.Tangent z' V' I := /-impl-/ by
  intro t ht; rw [hv ht]
  exact (hz t ht).congr ht h.evWithin

theorem Map.comp_tangent (hf : M.Map N 1 f) (hz : M.Tangent z V I) (hM : M.Good m) (hN : N.Good n) :
    N.Tangent (f ∘ z) (fun t => (M.diff N f (z t)).mv (V t)) I := /-impl-/
  fun t ht => (hf.mapAt (hz.maps ht)).comp_tangent (hz t ht) hM hN ht

end Atlas

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
