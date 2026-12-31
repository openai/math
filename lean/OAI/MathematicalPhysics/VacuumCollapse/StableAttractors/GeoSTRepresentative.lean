module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoSTIso
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CNear -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore

-- internal

/-!
# Local representatives in charts

Bridge from first-order atlas calculus (e.g. `Atlas.MapAt.pull_chart`)
to higher-order chart calculations. Use regular representatives (local
extensions) in charts, so derivatives are just ordinary derivatives.
This lets us calculate at the boundary with `Geo.Tensor`. For metrics
we ensure the extension is still a metric (pseudo-Riemannian) around
the point. Pullback identities for representatives still need not hold
off the box, but by thickness they can be differentiated.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

open Set Filter
open scoped Topology Accelerate FastAdditive
set_option autoImplicit false

/-! ## Representatives -/

section
variable {d : ℕ} {k : ℕ∞} {x : X d} {s : Set (X d)}

theorem localExt_congr {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {r r' : X d → E}
    (e : r =ᶠ[𝓝[s] x] r') (k) :
    localExt k r s x = localExt k r' s x := /-impl-/ by
  unfold localExt
  congr 1
  funext z
  exact propext (and_congr_left' ⟨fun h => h.trans e, fun h => h.trans e.symm⟩)

theorem RepAt.localExt {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {r R : X d → E}
    (h : RepAt k r s x R) :
    RepAt k r s x (localExt k r s x) := /-impl-/ by
  unfold StableAttractors.localExt
  have hex : ∃ g, g =ᶠ[𝓝[s] x] r ∧ CAt k g x := ⟨R, h.eq, h.reg⟩
  obtain ⟨he, hr⟩ := Classical.epsilon_spec hex
  exact ⟨he, hr⟩

end

section
variable {k i : ℕ∞}
  {E F H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {s : Set E} {x : E} {f f' r : E → F}

theorem CNearAt.exists_repAt (hf : CNearAt k f s x) (hx : x ∈ s) :
    ∃ r, RepAt k f s x r := /-impl-/ by
  obtain ⟨g, hg, hr⟩ := hf.extension hx
  exact ⟨g, hg, hr⟩

namespace RepAt

variable (hf : RepAt k f s x r)
include hf

theorem of_le (h : i ≤ k) : RepAt i f s x r := /-impl-/
  ⟨hf.eq, hf.reg.of_le (WithTop.coe_le_coe.mpr h)⟩

theorem congr (h : f' =ᶠ[𝓝[s] x] f) : RepAt k f' s x r := /-impl-/
  ⟨hf.eq.trans h.symm, hf.reg⟩

theorem eq_at (hx : x ∈ s) : r x = f x := /-impl-/
  hf.eq.self_of_nhdsWithin hx

theorem eventually (hk : k ≠ ⊤) : ∀ᶠ y in 𝓝[s] x, RepAt k f s y r := /-impl-/ by
  filter_upwards [eventually_eventually_nhdsWithin.mpr hf.eq,
    (hf.reg.eventually (by simpa)).filter_mono nhdsWithin_le_nhds]
  exact fun _ he hr => ⟨he, hr⟩

theorem near (hk : k ≠ ⊤) : CNearAt k f s x := /-impl-/
  ⟨r, hf.eq, (hf.eventually hk).mono fun _ h => h.reg⟩

omit hf

theorem comp {g r' : F → H} {t : Set F} (hg : RepAt k g t (f x) r')
    (hf : RepAt k f s x r) (hx : x ∈ s) (h : ∀ᶠ y in 𝓝[s] x, f y ∈ t) :
    RepAt k (g ∘ f) s x (r' ∘ r) := /-impl-/ by
  have ht := hf.reg.continuousAt.continuousWithinAt.congr_of_eventuallyEq_of_mem hf.eq.symm hx
  refine ⟨?_, ContDiffAt.comp x (by rw [hf.eq_at hx]; exact hg.reg) hf.reg⟩
  exact (hf.eq.fun_comp r').trans
    (hg.eq.comp_tendsto (tendsto_nhdsWithin_iff.mpr ⟨ht, h⟩))

theorem eDeriv_eq (hf : RepAt 1 f s x r) (hs : Thick s) (hx : x ∈ s) :
    eDeriv s f x = fderiv ℝ r x := /-impl-/
  StableAttractors.eDeriv_eq hs hx hf.reg hf.eq

end RepAt

variable {d e : ℕ} {u : Set (X d)} {z : X d}

theorem CNearAt.localExt {g : X d → F} (hg : CNearAt k g u z) (hz : z ∈ u) :
    RepAt k g u z (localExt k g u z) := /-impl-/ by
  obtain ⟨_, hr⟩ := hg.exists_repAt hz
  exact hr.localExt

theorem RepAt.eJac_eq {g r : X d → X e} (hg : RepAt 1 g u z r)
    (hu : Thick u) (hz : z ∈ u) :
    eJac u g z = jac r z := /-impl-/
  StableAttractors.eJac_eq hu hz hg.reg hg.eq

end

/-! ## Metric representatives -/

namespace Chart
variable {d : ℕ} {k i : ℕ∞} {P : Type}
  {c : Chart d P} {g : P → Mat d} {G : X d → Mat d} {x : X d}

theorem repMetric_iff : c.RepMetric k g G ↔
    EqOn G (c.metric g) c.box ∧ ∀ x ∈ c.box, MetricAt k G x := /-impl-/
  ⟨fun h => ⟨h.eq, fun x hx => MetricAt.of_ev (h.reg x hx) (h.metric x hx)⟩,
    fun h => ⟨h.1, fun x hx => (h.2 x hx).reg, fun x hx => (h.2 x hx).ev_isMetric⟩⟩

namespace RepMetric
open Atlas.Extensions

variable (hG : c.RepMetric k g G)
include hG

theorem of_le (h : i ≤ k) : c.RepMetric i g G := /-impl-/
  ⟨hG.eq, fun x hx => (hG.reg x hx).lower h, hG.metric⟩

theorem metricAt (hx : x ∈ c.box) : MetricAt k G x := /-impl-/
  (repMetric_iff.mp hG).2 _ hx

theorem repAt (hx : x ∈ c.box) : c.RepMetricAt k g x G := /-impl-/
  ⟨hG.eq.evWithin, hG.metricAt hx⟩

theorem rep_coord [TopologicalSpace P] {s : Set P} {p : P}
    (hc : c.Valid s) (hp : p ∈ c.dom) :
    c.RepMetricAt k g (c.coord p) G := /-impl-/
  hG.repAt (hc.maps hp)

end RepMetric

namespace RepMetricAt

variable (hG : c.RepMetricAt k g x G)
include hG

theorem of_le (h : i ≤ k) : c.RepMetricAt i g x G := /-impl-/
  ⟨hG.eq, hG.metricAt.lower h⟩

theorem reg : CAt k G x := /-impl-/
  hG.metricAt.reg

theorem repAt : RepAt k (c.metric g) c.box x G := /-impl-/
  ⟨hG.eq, hG.reg⟩

theorem eventually (hk : k ≠ ⊤) :
    ∀ᶠ y in 𝓝[c.box] x, c.RepMetricAt k g y G := /-impl-/ by
  filter_upwards [eventually_eventually_nhdsWithin.mpr hG.eq,
    (hG.metricAt.ev hk).filter_mono nhdsWithin_le_nhds]
  exact fun _ h h' => ⟨h, h'⟩

theorem eq_at (hx : x ∈ c.box) : G x = c.metric g x := /-impl-/
  hG.repAt.eq_at hx

end RepMetricAt

theorem RepMetricAt.pull [TopologicalSpace P] {s : Set P} {p : P}
    (hG : c.RepMetricAt k g (c.coord p) G) (hc : c.Valid s) (hp : p ∈ c.dom) :
    (G (c.coord p)).pull (c.jac p) = g p := /-impl-/ by
  rw [hG.eq_at (hc.maps hp), hc.pull_metric hp]

theorem repMetricAt_euclid {s : Set (X d)} (hG : MetricAt k G x) :
    (euclid s).RepMetricAt k G x G := /-impl-/
  ⟨by simp, hG⟩

theorem repMetric_euclid {s : Set (X d)} (hG : ∀ x ∈ s, MetricAt k G x) :
    (euclid s).RepMetric k G G := /-impl-/
  repMetric_iff.mpr ⟨fun _ _ => by simp, hG⟩

end Chart

namespace Atlas

variable {d e : ℕ} {k m n i j : ℕ∞}
  {M : Atlas d} {N : Atlas e}
  {p : M} {c : Chart d M} {b : Chart e N}
  {g : M → Mat d} {h : N → Mat e}
  {G : X d → Mat d} {H : X e → Mat e}
  {r : M → ℝ} {R : X d → ℝ}
  {f : M → N} {F : X d → X e}
  {x : X d} {s : Set (X d)}

/-! ## Existence -/

theorem GoodMetric.of_le (hg : M.GoodMetric k g) (h : i ≤ k) : M.GoodMetric i g := /-impl-/
  ⟨hg.good.of_le (add_le_add_left h 1), hg.metric.of_le h, hg.isMetric⟩

theorem goodMetric_euclid_iff : (euclid s).GoodMetric k G ↔
    Thick s ∧ CNear k G s ∧ ∀ x ∈ s, (G x).IsMetric := /-impl-/
  ⟨fun h => ⟨(h.good.valid euclid_mem).thick, metric_euclid.mp h.metric, h.isMetric⟩,
    fun h => ⟨good_euclid h.1, metric_euclid.mpr h.2.1, h.2.2⟩⟩

/-- Each chart has a global regular representative for the metric:
extend the components, then symmetrize. -/
theorem GoodMetric.repMetric (hg : M.GoodMetric k g) (hc : M.IsChart (k+1) c) :
    c.RepMetric k g (c.repMetric k g) := /-impl-/ by
  obtain ⟨H, he, hr⟩ := (hg.metric.in_chart hg.good hc).extension
  let K (x) := (2 : ℝ)⁻¹ • (H x + (H x).tp)
  have hm (x) (hx : x ∈ c.box) := (hc.metric_isMetric hx).mpr (hg.isMetric _ (hc.pt_mem hx))
  have he' : EqOn K (c.metric g) c.box := by
    intro x hx
    unfold K; rw [he hx, (hm x hx).symm.tp_eq, ← two_smul ℝ, inv_smul_smul₀ (by norm_num)]
  refine Classical.epsilon_spec (p := c.RepMetric k g) ⟨K, Chart.repMetric_iff.mpr
    ⟨he', fun x hx => ⟨?_, Eventually.of_forall (fun y => ?_), ?_⟩⟩⟩
  · exact (CAt.const (2 : ℝ)⁻¹).smul ((hr x hx).add (hr x hx).tp)
  · rw [Mat.symm_iff_tp]
    simp [K, add_comm]
  · rw [he' hx]; exact (hm x hx).det

theorem GoodMetric.repMetricAt (hg : M.GoodMetric k g) (hc : M.IsChart (k+1) c) (hp : p ∈ c.dom) :
    c.RepMetricAt k g (c.coord p) (c.repMetric k g) := /-impl-/
  (hg.repMetric hc).rep_coord hc.toValid hp

/-- Regularity facts for the chosen chart and representative used in definitions. -/
theorem GoodMetric.preferred_chart (hg : M.GoodMetric k g) (hp : p ∈ M.pts) :
    let c := M.chart p
    M.IsChart (k+1) c ∧ p ∈ c.dom ∧
      c.RepMetricAt k g (c.coord p) (c.repMetric k g) := /-impl-/ by
  have hc := hg.good.chart_isChart hp
  have hpc := hg.good.chart_dom hp
  exact ⟨hc, hpc, hg.repMetricAt hc hpc⟩

theorem GoodMetric.metricAt (hg : M.GoodMetric k g) (hc : M.IsChart (k+1) c)
    (hx : x ∈ interior c.box) :
    MetricAt k (c.metric g) x := /-impl-/ by
  have hr := hg.repMetric hc
  exact (hr.metricAt (interior_subset hx)).congr
    (hr.eq.symm.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.mp hx))

theorem GoodMetric.rep_interior (hg : M.GoodMetric k g) (hc : M.IsChart (k+1) c) (hp : p ∈ c.dom)
    (hi : M.Interior p) :
    c.RepMetricAt k g (c.coord p) (c.metric g) := /-impl-/
  ⟨EventuallyEq.refl _ _, hg.metricAt hc ((hc.interior_iff hg.good hp).mp hi)⟩

/-- On a manifold without boundary the actual metric components serve. -/
theorem GoodMetric.rep_open (hg : M.GoodMetric k g) (hc : M.IsChart (k+1) c) (ho : M.Open) :
    c.RepMetric k g (c.metric g) := /-impl-/
  Chart.repMetric_iff.mpr ⟨fun _ _ => rfl, fun _ hx =>
    hg.metricAt hc (by rwa [(hc.open_box hg.good ho).interior_eq])⟩

/-! ## Chart formulas -/

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.RepAt.coord {P E : Type} [TopologicalSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : P} {c : Chart d P} {s : Set P} {u : P → E} {v : X d → E}
    (h : RepAt k (u ∘ c.pt) c.box (c.coord p) v)
    (hc : c.Valid s) (hp : p ∈ c.dom) :
    v (c.coord p) = u p := /-impl-/ by
  rw [h.eq_at (hc.maps hp), Function.comp_apply, hc.left hp]

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.RepAt.coord_map {P Q : Type} [TopologicalSpace P]
    {p : P} {s : Set P} {c : Chart d P} {b : Chart e Q} {f : P → Q}
    (hF : RepAt k (b.coord ∘ f ∘ c.pt) c.box (c.coord p) F)
    (hc : c.Valid s) (hp : p ∈ c.dom) :
    F (c.coord p) = b.coord (f p) := /-impl-/
  hF.coord (u := b.coord ∘ f) hc hp

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Chart.Valid.eventually_coord {P : Type} [TopologicalSpace P]
    {s : Set P} {p : P} {c : Chart d P} (hc : c.Valid s) (hp : p ∈ c.dom)
    {q : X d → Prop} :
    (∀ᶠ x in 𝓝[c.box] (c.coord p), q x) ↔ ∀ᶠ r in 𝓝[s] p, q (c.coord r) := /-impl-/ by
  rw [← hc.coord_map hp, eventually_map]

theorem MapAt.exists_rep (hf : M.MapAt N k f p) (hM : M.Good m) (hN : N.Good n)
    (hc : M.IsChart k c) (hb : N.IsChart k b) (hp : p ∈ c.dom) (hq : f p ∈ b.dom) :
    ∃ F, RepAt k (b.coord ∘ f ∘ c.pt) c.box (c.coord p) F := /-impl-/
  (hf.in_chart hM hN hc hb hp hq).exists_repAt (hc.maps hp)

theorem MapAt.jac_chart (hf : M.MapAt N 1 f p) (hM : M.Good m) (hN : N.Good n)
    (hc : M.IsChart i c) (hb : N.IsChart j b) (hp : p ∈ c.dom) (hq : f p ∈ b.dom)
    (hF : RepAt 1 (b.coord ∘ f ∘ c.pt) c.box (c.coord p) F) :
    jac F (c.coord p) = ((b.jac (f p)).mm (M.diff N f p)).mm (c.jac p).inv := /-impl-/
  (hF.eJac_eq hc.thick (hc.maps hp)).symm.trans (hf.eJac_chart hM hN hc hb hp hq)

theorem MapAt.jac_square (hf : M.MapAt N 1 f p) (hM : M.Good m) (hN : N.Good n)
    (hc : M.IsChart i c) (hb : N.IsChart j b) (hp : p ∈ c.dom) (hq : f p ∈ b.dom)
    (hF : RepAt 1 (b.coord ∘ f ∘ c.pt) c.box (c.coord p) F) :
    (jac F (c.coord p)).mm (c.jac p) = (b.jac (f p)).mm (M.diff N f p) := /-impl-/ by
  rw [hf.jac_chart hM hN hc hb hp hq hF, Mat.mm_assoc, Mat.inv_mm_self (hc.det _ hp), Mat.mm_one]

theorem MapAt.eventually_jac_chart (hf : M.MapAt N 1 f p) (hM : M.Good m) (hN : N.Good n)
    (hc : M.IsChart i c) (hb : N.IsChart j b) (hp : p ∈ c.dom) (hq : f p ∈ b.dom)
    (hF : RepAt 1 (b.coord ∘ f ∘ c.pt) c.box (c.coord p) F) :
    ∀ᶠ q in 𝓝[M.pts] p,
      jac F (c.coord q) = ((b.jac (f q)).mm (M.diff N f q)).mm (c.jac q).inv := /-impl-/ by
  filter_upwards [hf.eventually hM.one hN.one (hc.mem hp),
    hc.dom_mem hp, hf.tendsto (hb.dom_mem hq),
    (hc.coord_tendsto hp).eventually (hF.eventually (by simp))]
  exact fun _ hf hp hq => hf.jac_chart hM hN hc hb hp hq

theorem MapAt.pull_rep (hf : M.MapAt N 1 f p) (hM : M.Good m) (hN : N.Good n)
    (hc : M.IsChart i c) (hb : N.IsChart j b) (hp : p ∈ c.dom) (hq : f p ∈ b.dom)
    (hF : RepAt 1 (b.coord ∘ f ∘ c.pt) c.box (c.coord p) F)
    (hH : b.RepMetricAt k h (b.coord (f p)) H) :
    pullMetric F H (c.coord p) = c.metric (M.pull N f h) (c.coord p) := /-impl-/ by
  rw [pullMetric, hf.pull_chart hM hN hc hb hp hq, hF.coord_map hc.toValid hp,
    hH.eq_at (hb.maps hq), hF.eJac_eq hc.thick (hc.maps hp)]

/-- Agreement for metrics is available on a relative neighborhood. -/
theorem MapAt.pull_rep_eventually (hf : M.MapAt N 1 f p) (hM : M.Good m) (hN : N.Good n)
    (hc : M.IsChart i c) (hb : N.IsChart j b) (hp : p ∈ c.dom) (hq : f p ∈ b.dom)
    (hF : RepAt 1 (b.coord ∘ f ∘ c.pt) c.box (c.coord p) F)
    (hH : b.RepMetricAt k h (b.coord (f p)) H) :
    pullMetric F H =ᶠ[𝓝[c.box] (c.coord p)] c.metric (M.pull N f h) := /-impl-/ by
  rw [EventuallyEq, hc.eventually_coord hp]
  filter_upwards [hf.eventually hM.one hN.one (hc.mem hp),
    hc.dom_mem hp, hf.tendsto (hb.dom_mem hq),
    (hc.coord_tendsto hp).eventually (hF.eventually (by simp)),
    ((hb.coord_tendsto hq).comp hf.tendsto).eventually ((hH.of_le bot_le).eventually (by simp))]
  exact fun _ hf hp hq => hf.pull_rep hM hN hc hb hp hq

theorem FuncAt.deriv_rep {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : M → E} {R : X d → E}
    (hr : M.FuncAt 1 r p) (hM : M.Good m) (hc : M.IsChart i c) (hp : p ∈ c.dom)
    (hR : RepAt 1 (r ∘ c.pt) c.box (c.coord p) R) (v) :
    M.deriv r p v = fderiv ℝ R (c.coord p) ((c.jac p).mv v) := /-impl-/ by
  rw [hr.deriv_chart hM hc hp, hR.eDeriv_eq hc.thick (hc.maps hp)]

theorem FuncAt.grad_rep (hr : M.FuncAt 1 r p) (hM : M.Good m) (hc : M.IsChart i c) (hp : p ∈ c.dom)
    (hR : RepAt 1 (r ∘ c.pt) c.box (c.coord p) R) :
    M.grad r p = (c.jac p).tp.mv (fun i => pd i R (c.coord p)) := /-impl-/ by
  funext i
  rw [grad, hr.deriv_rep hM hc hp hR, fderiv_eq_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (· * pd j R (c.coord p)) (Mat.mv_axis_apply ..)

/-! ## Composing representatives -/

theorem MapAt.comp_rep_func {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : N → E} {R : X e → E}
    (hf : M.MapAt N m f p)
    (hc : c.Valid M.pts) (hb : b.Valid N.pts)
    (hp : p ∈ c.dom) (hq : f p ∈ b.dom)
    (hF : RepAt k (b.coord ∘ f ∘ c.pt) c.box (c.coord p) F)
    (hR : RepAt k (r ∘ b.pt) b.box (b.coord (f p)) R) :
    RepAt k ((r ∘ f) ∘ c.pt) c.box (c.coord p) (R ∘ F) := /-impl-/ by
  have he : ∀ᶠ y in 𝓝[c.box] (c.coord p), f (c.pt y) ∈ b.dom :=
    hf.tendsto.comp (hc.pt_tendsto' hp) (hb.dom_mem hq)
  have hR' : RepAt k (r ∘ b.pt) b.box ((b.coord ∘ f ∘ c.pt) (c.coord p)) R := by
    rwa [Function.comp_apply, Function.comp_apply, hc.left hp]
  exact (hR'.comp hF (hc.maps hp) (he.mono fun _ hy => hb.maps hy)).congr
    (he.mono fun _ hy => (congrArg r (hb.left hy)).symm)

theorem MapAt.comp_rep {a : ℕ} {Q : Type} {u : N → Q}
    {b' : Chart a Q} {L : X e → X a}
    (hf : M.MapAt N m f p)
    (hc : c.Valid M.pts) (hb : b.Valid N.pts)
    (hp : p ∈ c.dom) (hq : f p ∈ b.dom)
    (hF : RepAt k (b.coord ∘ f ∘ c.pt) c.box (c.coord p) F)
    (hL : RepAt k (b'.coord ∘ u ∘ b.pt) b.box (b.coord (f p)) L) :
    RepAt k (b'.coord ∘ (u ∘ f) ∘ c.pt) c.box (c.coord p) (L ∘ F) := /-impl-/
  hf.comp_rep_func (r := b'.coord ∘ u) hc hb hp hq hF hL

/-! ## Isometries -/

namespace MetricIsoAt

variable {N : Atlas d} {b : Chart d N} {f : M → N} {F : X d → X d}
  {h : N → Mat d} {H : X d → Mat d}

/-- Isometry implies pullback identity for arbitrary regular representatives
on a relative neighborhood. -/
theorem pull_rep (hf : M.MetricIsoAt N g h f p) (hM : M.Good m) (hN : N.Good n)
    (hc : M.IsChart i c) (hb : N.IsChart j b) (hp : p ∈ c.dom) (hq : f p ∈ b.dom)
    (hF : RepAt 1 (b.coord ∘ f ∘ c.pt) c.box (c.coord p) F)
    (hG : c.RepMetricAt k g (c.coord p) G)
    (hH : b.RepMetricAt k h (b.coord (f p)) H) :
    pullMetric F H =ᶠ[𝓝[c.box] (c.coord p)] G := /-impl-/ by
  refine ((hf.map.of_le (one_le_step 1)).pull_rep_eventually hM hN hc hb hp hq hF hH).trans
    (EventuallyEq.trans ?_ hG.eq.symm)
  filter_upwards [(hc.pt_tendsto' hp).eventually hf.metric] with y hy
  rw [Chart.metric, hy, Chart.metric]

theorem det_chart (hf : M.MetricIsoAt N g h f p) (hg : M.GoodMetric k g) (hN : N.Good n)
    (hc : M.IsChart i c) (hb : N.IsChart j b) (hp : p ∈ c.dom) (hq : f p ∈ b.dom)
    (hF : RepAt 1 (b.coord ∘ f ∘ c.pt) c.box (c.coord p) F) :
    (jac F (c.coord p)).det ≠ 0 := /-impl-/ by
  rw [(hf.map.of_le (one_le_step 1)).jac_chart hg.good hN hc hb hp hq hF, Mat.det_mm, Mat.det_mm]
  exact mul_ne_zero (mul_ne_zero (hb.det _ hq) (hf.det hg (hc.mem hp))) (hc.det_inv hp)

end MetricIsoAt
end Atlas

/-! ## Spacetime -/

namespace ST

variable {S : ST} {k : ℕ∞} {p : S} {c : Chart 4 S} {x : X 4}

theorem Regular.repMetric (hs : S.Regular k) (hc : S.IsChart (k+1) c) :
    c.RepMetric k S.g (c.repMetric k S.g) := /-impl-/
  hs.goodMetric.repMetric hc

theorem Regular.repMetricAt (hs : S.Regular k) (hc : S.IsChart (k+1) c) (hp : p ∈ c.dom) :
    c.RepMetricAt k S.g (c.coord p) (c.repMetric k S.g) := /-impl-/
  hs.goodMetric.repMetricAt hc hp

theorem Regular.metricAt (hs : S.Regular k) (hc : S.IsChart (k+1) c) (hx : x ∈ interior c.box) :
    MetricAt k (c.metric S.g) x := /-impl-/
  hs.goodMetric.metricAt hc hx

theorem Regular.rep_interior (hs : S.Regular k) (hc : S.IsChart (k+1) c) (hp : p ∈ c.dom)
    (hi : S.Interior p) :
    c.RepMetricAt k S.g (c.coord p) (c.metric S.g) := /-impl-/
  hs.goodMetric.rep_interior hc hp hi

theorem Regular.rep_open (hs : S.Regular k) (hc : S.IsChart (k+1) c) (ho : S.Open) :
    c.RepMetric k S.g (c.metric S.g) := /-impl-/
  hs.goodMetric.rep_open hc ho

end ST

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
