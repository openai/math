module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Radar.Mount
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Radar.Shader
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAxisAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Radar.Weigh
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack

/-!
# Local radar geometry and operator estimates

Here we study the geometry and normalization of radar coordinates, on
a small fixed patch (`Screen`). Also get the estimates on the operator
coefficients, still local. The projection to optical background and
globalization come afterward.

We allow ordinary (constant implicit loss) estimates with `α`, a
slightly enlarged `ε²`, for the slow fields. For the principal part
this is important in two ways: near the axis we want a reliable small
deviation from flat; also we cannot tolerate subpower losses on
macroscopic coefficients for energy propagation.

Always keep the field components in **lab basis**; coordinate changes
on fields act by precomposition. `Ready`, later `Exposed`, record
regularity for exact identities (internal C∞ as opposed to UCAt). The
slow estimates on a `Screen` use conormal symbol norms. Main milestones:

* `M_shift`: normalized mean principal part relative to flat.
* `mode_shift`, `mode_width`: lower order coefficients too, estimated
  by the homogeneous smooth formula for the whole operator.
* `fast_signal`, `glint`: apply the same formula at wavelength scale,
  extracting the oscillatory response to a high frequency perturbation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Radar

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Dominance Est

open ER

open scoped Accelerate FastAdditive Fly Weigh
set_option synthInstance.maxSize 512
open Robust (flat)
open Topology Filter
open scoped ContDiff

/-! ## Fields -/

namespace Scene

variable (S : Scene) (T : Ground)

/-- Lab event, and local inverse `radar`. -/
def lab : Pt → Pt := T.ax.lab ∘ S.old
def radar : Pt → Pt := S.D ∘ T.ax.localize

/-- The base, mean, and actual metrics in radar coordinates. -/
def b : TenF := T.base ∘ S.lab T
def m : TenF := S.F.mean ∘ S.old
def f : TenF := S.g ∘ S.lab T

def J : Pt → Jac := grad4 (S.radar T) ∘ S.lab T
def L : Pt → Hes := hes4 (S.radar T) ∘ S.lab T
def data : Pt → Data ℝ := T.s.data ∘ S.lab T

def unscaled (x : Pt) : Jac := radarMat (S.m x) (S.J T x)

/-- Normalize by principal time-time coefficient at the mean. -/
def factor (x : Pt) : ℝ := (S.unscaled T x 0 0)⁻¹

/-- Inputs, rescaled by a length `ℓ` (treated as fixed). -/
def input (ℓ : ℝ) (σ : ScalF) (u : TenF) (x : Pt) : Canvas :=
  (canvas (S.data T x) (σ x) (S.J T x) (S.L T x) u x).weight ℓ

/-- Normalized linearized operator at a field. -/
def mode (u : TenF) (x : Pt) : Op :=
  shade (canvas (S.data T x) (S.factor T x) (S.J T x) (S.L T x) u x)

def M : Pt → Op := S.mode T S.m
def B : Pt → Op := S.mode T (S.b T)
def actual : Pt → Op := S.mode T (S.f T)

lemma mode_weight (u : TenF) (x : Pt) (ℓ : ℝ) :
    (S.mode T u x).weight ℓ = shade (S.input T ℓ (S.factor T) u x) :=
  (shade_scale ..).symm

lemma M_mat (x : Pt) : (S.M T x).2.2 = S.factor T x • S.unscaled T x := rfl

lemma mode_symm (u : TenF) (x : Pt) (i j : Fin 4) :
    (S.mode T u x).2.2 i j = (S.mode T u x).2.2 j i := shade_symm ..

lemma spark_eq : S.f T - S.m = S.spark T := rfl

end Scene

/-! ## Regularity at the old event -/

variable {T : Ground}

namespace Ground

variable (T : Ground) in
def frameJ : Pt → Jac := grad4 T.ax.localize ∘ T.ax.lab

variable (T : Ground) in
def frameL : Pt → Hes := hes4 T.ax.localize ∘ T.ax.lab

namespace Clean
variable {y : Pt} (h : T.Clean y)
include h

lemma base : CAt ⊤ T.base (T.ax.lab y) := cAt_tensor_iff.mp h.metric.smooth

lemma data : CAt ⊤ T.s.data (T.ax.lab y) :=
  Frozen.data_cAt (by simpa using h.a) h.lam h.f

lemma temporal : Temporal (unpack (T.base (T.ax.lab y))) :=
  h.metric.eventually_temporal.self_of_nhds

lemma lab : CAt ⊤ T.ax.lab y := h.axis.lab_reg

lemma back : CAt ⊤ T.ax.localize (T.ax.lab y) :=
  Axis.GoodAt.localize_reg (x := T.ax.lab y) h.axis

lemma inv_germ : (T.ax.lab ∘ T.ax.localize) =ᶠ[𝓝 (T.ax.lab y)] id := by
  have ht : Tendsto (fun z : Pt => z 0) (𝓝 (T.ax.lab y)) (𝓝 (y 0)) :=
    (continuous_apply 0).continuousAt
  exact (ht.eventually h.axis.near).mono fun _ hh => hh.lab_localize

lemma frameJ : CAt ⊤ T.frameJ y := (grad4_cAt (k := ⊤) h.back).comp _ h.lab
lemma frameL : CAt ⊤ T.frameL y := (hes4_cAt (k := ⊤) h.back).comp _ h.lab

end Clean
end Ground

lemma axis_flat {t : ℝ} (h : T.ax.GoodAt (tensor T.base) t) :
    radarMat (T.base (T.ax.lab (X.cons t 0))) (T.frameJ (X.cons t 0)) = flat := by
  let v := T.base (T.ax.pos t)
  let g : Mat 4 := tensor T.base (T.ax.pos t)
  have ht : Temporal g := h.metric.self_of_nhds.eventually_temporal.self_of_nhds
  unfold Ground.frameJ
  rw [Function.comp_apply, Axis.lab_zero]
  change radarMat v (jac T.ax.localize (T.ax.pos t)).tp = _
  have hr (J : Mat 4) : radarMat v J = normalizer v • g.inv.pull J := by
    funext i j
    simp only [radarMat, warp₂, labMat, invTen_unpack, Mat.pull, Mat.mm, Mat.tp,
      Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => by
      change normalizer v * g.inv m n * _ = _
      ring
  have hn : normalizer v * (g.lapse ^ 2)⁻¹ = -1 := by
    rw [normalizer, invTen_unpack]
    change (g.inv 0 0)⁻¹ * _ = _
    rw [ht.inv_zero, inv_neg, neg_mul, inv_inv,
      mul_inv_cancel₀ (pow_ne_zero 2 ht.lapse_pos.ne')]
  rw [hr, h.jac_localize, ← Mat.inv_pull g g.skyFrame, Oriented.skyFrame_pull ht,
    Mat.inv_smul, mink_inv, smul_smul, hn, neg_one_smul]
  funext i j
  simp only [Pi.neg_apply, mink, flat]
  split_ifs <;> simp

section

variable {S : Scene} {x : Pt}

structure Ready (T : Ground) (S : Scene) (x : Pt) : Prop where
  clean : T.Clean (S.old x)
  chart : Charted S.D
  mean : CAt ⊤ S.F.mean (S.old x)
  actual : CAt ⊤ S.g (S.lab T x)

namespace Ready
variable (h : Ready T S x)
include h

lemma old : CAt ⊤ S.old x := h.chart.old x

lemma lab : CAt ⊤ (S.lab T) x := h.clean.lab.comp _ h.old

lemma b : CAt ⊤ (S.b T) x := h.clean.base.comp (f := S.lab T) x h.lab
lemma m : CAt ⊤ S.m x := h.mean.comp _ h.old
lemma f : CAt ⊤ (S.f T) x := h.actual.comp (f := S.lab T) x h.lab
lemma data : CAt ⊤ (S.data T) x := h.clean.data.comp (f := S.lab T) x h.lab

lemma pre : Depicts T.ax.localize (S.lab T x) (S.old x) (S.radar T) S.D :=
  ⟨h.clean.back, h.clean.axis.localize_lab, h.chart.go _, EventuallyEq.rfl⟩

lemma here : S.radar T (S.lab T x) = x :=
  h.pre.value.trans (S.D.apply_symm_apply x)

lemma radar : CAt ⊤ (S.radar T) (S.lab T x) := h.pre.at_lab

lemma through : (S.lab T ∘ S.radar T) =ᶠ[𝓝 (S.lab T x)] id := by
  filter_upwards [h.clean.inv_germ] with z hz
  simpa [Scene.lab, Scene.radar, Scene.old] using hz

lemma J : CAt ⊤ (S.J T) x := (grad4_cAt (k := ⊤) h.radar).comp _ h.lab
lemma L : CAt ⊤ (S.L T) x := (hes4_cAt (k := ⊤) h.radar).comp _ h.lab

lemma base_depicts : Depicts (S.radar T) (S.lab T x) x T.base (S.b T) :=
  ⟨h.radar, h.here, h.b, h.through.symm.fun_comp T.base⟩

lemma depicts : Depicts (S.radar T) (S.lab T x) x S.g (S.f T) :=
  ⟨h.radar, h.here, h.f, h.through.symm.fun_comp S.g⟩

lemma axis_depicts {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Pt → E} (hu : CAt ⊤ u (S.old x)) :
    Depicts (S.radar T) (S.lab T x) x (u ∘ T.ax.localize) (u ∘ S.old) := by
  refine ⟨h.radar, h.here, hu.comp x h.old, Eventually.of_forall fun z => ?_⟩
  simp [Scene.old, Scene.radar]

end Ready

end

/-! ## Smooth coefficient postcomposition -/

variable {K : Scale}
local notation "k" => (K.val)
local notation "ε" => (a K.val)
variable {S : ℋ Scene} {r : ℝ} {x : ℋ Pt}

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {u v : ℋ (Pt → E)} {f : E → F} {c : ℋ (Fin 4 → ℝ)}

lemma image_bound
    (hu : ordinary.Sym ⊤ u x c 1) (hf : ∀ a, Cv (u x) a → CAt ⊤ f a) :
    ordinary.Sym ⊤ (fun y => f (u y)) x c 1 := by
  obtain ⟨a, ha⟩ := hu.val.exists_cv
  exact hu.drift.post_smooth_cv ha (hf a ha)

lemma image_diff [CompleteSpace F] {r : ℋ ℝ}
    (hu : ordinary.Sym ⊤ u x c 1) (hv : ordinary.Sym ⊤ v x c 1)
    (hd : ordinary.Sym ⊤ (fun y => u y - v y) x c r)
    (fu : ∀ a, Cv (u x) a → CAt ⊤ f a)
    (fv : ∀ a, Cv (v x) a → CAt ⊤ f a) :
    ordinary.Sym ⊤ (fun y => f (u y) - f (v y)) x c r := by
  by_cases hn : Cv r 0
  · obtain ⟨a, ha⟩ := hv.val.exists_cv
    have h := hd.val.cv_zero hn
    have hb : Cv (u x) a := by simpa using h.add ha
    exact hd.compare_cv hu.drift hv.drift hb ha ((fv _ ha).lower le_top)
  rw [cv_zero_iff, not_not] at hn
  exact ((image_bound hu fu).sub (image_bound hv fv)).mono (by dominance [hn])

end

/-! ## Local geometry -/

lemma Ground.Site.germ (hx : T.Site r x) {p : ℋ (Pt → Prop)}
    (h : ∀ z : ℋ Pt, T.Site r z → Ev (p z)) : Ev (∀ᶠ z in 𝓝 x, p z) := by
  obtain ⟨y, hc, hy⟩ := hx
  obtain ⟨d, hd, hl⟩ := widen (p := p) (z := y) (fun z hz => h z ⟨_, hz, hy⟩)
  evt [hl, hc.ev (Metric.ball_mem_nhds y hd)] with hl hx
  exact mem_of_superset (Metric.isOpen_ball.mem_nhds hx) (fun z => hl z)

lemma recover {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : ℋ (Pt → E)} {r : ℋ ℝ} {c : ℋ (Fin 4 → ℝ)} {G : Gauge}
    (hv : G.Sym ⊤ v x c r) (hd : G.Sym ⊤ (fun y => u y - v y) x c r) :
    G.Sym ⊤ u x c r := by
  simpa only [sub_add_cancel] using hd.add hv

lemma jet_one_split {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : Pt → E} {x : Pt} (hu : CAt ⊤ u x) (hv : CAt ⊤ v x) :
    jet 1 u x - jet 1 v x = jet 1 (u-v) x := by
  rw [sub_eq_iff_eq_add, ← jet_add]
  · simp
  · exact (hu.sub hv).of_le (by exact WithTop.coe_le_coe.mpr le_top)
  · est

lemma Ready.view {S : Scene} {x : Pt} (h : Ready T S x) :
    let v y := S.D y - y
    let z := S.old x
    S.J T x - T.frameJ z = chain₁ (T.frameJ z) (grad4 v z) ∧
    S.L T x - T.frameL z = chain₂ (T.frameJ z) (T.frameL z) (grad4 v z) (hes4 v z) := by
  intro v z
  have hs : Depicts T.ax.localize (S.lab T x) z (S.radar T - T.ax.localize) v :=
    ⟨h.pre.smooth, h.pre.here, h.pre.radar.sub contDiffAt_id, EventuallyEq.rfl⟩
  have hd := jet_one_split h.pre.at_lab h.pre.smooth
  rw [jet_one, jet_one, jet_one, hs.grad, hs.hes] at hd
  exact ⟨congrArg (fun j => j.2.1) hd, congrArg (fun j => j.2.2) hd⟩

namespace Panel
variable (P : Panel K T S r) (hx : T.Site r x)
include P hx

lemma ready : Ev (Ready T S x) := by
  evt [P.clean_old hx, P.chart, P.spec.smooth, P.mem hx,
       P.spec.metric _ (P.mem hx)] with hc hD hs hu hg
  exact ⟨hc, hD, hs.mean _ hu, hg⟩

lemma fixed {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Pt → E} (hu : ∀ y, T.Clean y → CAt ⊤ u y) :
    ordinary.Sym ⊤ (u ∘ S.old) x (con k x) 1 := by
  obtain ⟨y, hc, hy⟩ := P.old_site hx
  exact P.pull ((CvJet.fixed (hu y (P.clean y hy)) hc).sym.cost (con_lower K _))

lemma b : ordinary.Sym ⊤ (S.b T) x (con k x) 1 :=
  P.fixed hx (u := T.base ∘ T.ax.lab) fun _ h => h.base.comp _ h.lab

lemma data : ordinary.Sym ⊤ (S.data T) x (con k x) 1 :=
  P.fixed hx (u := T.s.data ∘ T.ax.lab) fun _ h => h.data.comp _ h.lab

lemma ready_near : Ev (∀ᶠ y in 𝓝 x, Ready T S y) :=
  hx.germ fun _ => P.ready

lemma mean_shift : ordinary.Sym ⊤ (S.m - S.b T) x (con k x) S.α :=
  P.pull (P.mean _ (P.mem hx))

lemma m : ordinary.Sym ⊤ S.m x (con k x) 1 :=
  recover (P.b hx) ((P.mean_shift hx).mono (by weigh [P.size]))

lemma frameJ : ordinary.Sym ⊤ (T.frameJ ∘ S.old) x (con k x) 1 :=
  P.fixed hx fun _ h => h.frameJ

lemma frameL : ordinary.Sym ⊤ (T.frameL ∘ S.old) x (con k x) 1 :=
  P.fixed hx fun _ h => h.frameL

/-- Derivatives of the displacement after changing from axes to radar.
First we pull by `S.old` (cost unchanged up to constants). -/
lemma frame_shift :
    ordinary.Sym ⊤ (fun y => S.J T y - T.frameJ (S.old y)) x
      (con k x) (rho k x + S.α) ∧
    ordinary.Sym ⊤ (fun y => S.L T y - T.frameL (S.old y)) x
      (con k x) ((rho k x + S.α) / rho k x) := by
  have hf := P.frameJ hx
  have hl := P.frameL hx
  have hg := P.pull (P.shift (S.old x)).con_grad
  have hh := P.pull (P.shift (S.old x)).con_hes
  unfold Function.comp at hf hl hg hh
  have hr := P.ready_near hx
  constructor
  · refine Gauge.Sym.congr ?_ (hr.mono fun h => h.mono fun _ h => h.view.1)
    unfold chain₁
    est [hf, hg]
    weigh [P.ledger x]
  · refine Gauge.Sym.congr ?_ (hr.mono fun h => h.mono fun _ h => h.view.2)
    unfold chain₂
    est [hf, hl, hg, hh]
    weigh [P.ledger x]

lemma J : ordinary.Sym ⊤ (S.J T) x (con k x) 1 :=
  recover (P.frameJ hx) ((P.frame_shift hx).1.mono (by weigh [P.ledger x]))

lemma L : ordinary.Sym ⊤ (S.L T) x (con k x) ((rho k x + S.α) / rho k x) :=
  recover ((P.frameL hx).mono (by weigh [P.ledger x])) (P.frame_shift hx).2

omit hx in
lemma old_grad (x : ℋ Pt) : ordinary.Sym ⊤ (grad4 S.old) x (con k x) 1 := by
  apply recover (Gauge.Sym.const (a := fun i => axis Pt i) (.const _))
  apply ((P.old_shift x).con_grad.mono (by weigh [P.ledger x])).congr
  evt [P.chart] with h
  exact Eventually.of_forall fun y => funext fun i =>
    (show pd i S.old y - axis Pt i = pd i (fun y => S.old y - y) y from by
      rw [pd_sub (f := S.old) (g := fun y => y) i
        ((h.old y).diff le_top) differentiableAt_id, pd_id])

lemma grad_b : ordinary.Sym ⊤ (grad4 (S.b T)) x (con k x) 1 := by
  let u := T.base ∘ T.ax.lab
  have reg y (hc : T.Clean y) : CAt ⊤ u y := hc.base.comp _ hc.lab
  have hg : ordinary.Sym ⊤ (grad4 u ∘ S.old) x (con k x) 1 :=
    P.fixed hx fun y hc => grad4_cAt (reg y hc)
  unfold Function.comp at hg
  apply Gauge.Sym.congr (f := fun y => chain₁ (grad4 S.old y) (grad4 u (S.old y)))
  · unfold chain₁
    est [P.old_grad x, hg]
    weigh
  exact (P.ready_near hx).mono fun h => h.mono fun y hy => funext fun i =>
    pd_comp (f := S.old) (g := u) i ((reg _ hy.clean).diff le_top) (hy.old.diff le_top)

lemma hes_b : ordinary.Sym ⊤ (hes4 (S.b T)) x (con k x) (rho k x)⁻¹ :=
  ((P.grad_b hx).to_hes (con_to_inv K x)).mono (by weigh)

lemma metrics_cv : ∃ v, Temporal (unpack v) ∧ Cv (S.b T x) v ∧ Cv (S.m x) v ∧ Cv (S.f T x) v := by
  obtain ⟨z, hz, hz'⟩ := P.old_site hx
  have hc := P.clean z hz'
  have hb : Cv (S.b T x) (T.base (T.ax.lab z)) :=
    hz.post (f := T.base ∘ T.ax.lab) (hc.base.comp _ hc.lab).continuousAt
  have hm : Cv (S.m x) (T.base (T.ax.lab z)) :=
    cv_like (K := K) hb ((P.mean_shift hx).of_ordinary.val.trans (by weigh [P.size]))
  exact ⟨T.base (T.ax.lab z), hc.temporal, hb, hm,
    cv_like (K := K) hm ((P.signal hx).fast.val.trans (by weigh [P.ledger x]))⟩

lemma b_temporal {v} (hc : Cv (S.b T x) v) : Temporal (unpack v) := by
  obtain ⟨z, ht, hz, -⟩ := P.metrics_cv hx
  exact tendsto_nhds_unique hz hc ▸ ht

lemma m_temporal {v} (hc : Cv (S.m x) v) : Temporal (unpack v) := by
  obtain ⟨z, ht, -, hz, -⟩ := P.metrics_cv hx
  exact tendsto_nhds_unique hz hc ▸ ht

/-- For a fixed smooth expression whose axis value is constant. -/
lemma on_axis {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : Pt → E) (e : E) (hf : ∀ y, T.Clean y → CAt ⊤ f y)
    (hz : ∀ y : Pt, T.Clean y → f (X.cons (y 0) 0) = e) :
    ordinary.Sym ⊤ (fun y => f (S.old y) - e) x (con k x) (rho k x) := by
  by_cases hr : Cv (rho k x) 0
  swap
  · rw [cv_zero_iff, not_not] at hr
    exact ((P.fixed hx hf).sub (.const (.const e))).mono (by weigh [hr])
  let g : ℋ (Pt → Pt) := fun y => X.cons (S.old y 0) 0
  have hy : ordinary.Sym ⊤ S.old x (con k x) 1 :=
    P.fixed hx (u := id) (fun _ _ => contDiffAt_id)
  have hg : ordinary.Sym ⊤ g x (con k x) 1 := by
    unfold g
    est [hy]
    weigh
  have hd : ordinary.Sym ⊤ (fun y => S.old y - g y) x (con k x) (rho k x) := by
    apply sym_reshape (f' := fun y => X.cons 0 (X.tail (S.old y)))
    · evt []
      funext y
      rw [← X.cons_tail (S.old y - g y), X.tail_sub]
      simp [g]
    have ht := P.pull (sym_tail K (G := ordinary) (P.cap_old hx))
    unfold Function.comp at ht
    est [ht]
    weigh [P.ledger x]
  obtain ⟨z, hc, hz'⟩ := P.old_site hx
  have hc' : Cv (g x) z := by simpa using hc.sub (hd.val.cv_zero hr)
  apply (hd.compare_cv hy.drift hg.drift hc hc' ((hf z (P.clean z hz')).lower le_top)).congr
  evt [P.ready_near hx] with h
  exact h.mono fun y h => by rw [← hz _ h.clean]

/-- Postcomposition with the normalized-in-lab principal coefficient.
Compare with the coefficient at the base, constant on the axis. -/
lemma unscaled_shift :
    ordinary.Sym ⊤ (fun y => S.unscaled T y - flat) x
      (con k x) (rho k x + S.α) := by
  have hr := P.ledger x
  let f : Val × Jac → Jac := fun z => radarMat z.1 z.2
  let u : ℋ (Pt → Val × Jac) := fun y => (S.m y, S.J T y)
  let v : Pt → Val × Jac := fun y => (T.base (T.ax.lab y), T.frameJ y)
  have hv y (hc : T.Clean y) : CAt ⊤ v y :=
    (hc.base.comp _ hc.lab).prodMk hc.frameJ
  have ax := P.on_axis hx (f ∘ v) flat
    (fun y h => (radarMat_reg h.temporal _).comp y (hv y h))
    (fun y h => axis_flat h.axis)
  have hd : ordinary.Sym ⊤ (fun y => u y - (v ∘ S.old) y) x (con k x) (rho k x + S.α) :=
    ((P.mean_shift hx).mono (by weigh [hr])).prodMk (P.frame_shift hx).1
  have hu : ordinary.Sym ⊤ u x (con k x) 1 := (P.m hx).prodMk (P.J hx)
  have step := image_diff (f := f) hu (P.fixed hx hv) hd
    (fun _ hc => radarMat_reg
      (P.m_temporal hx (without_expected_type hc.post continuous_fst.continuousAt)) _)
    (fun _ hc => radarMat_reg
      (P.b_temporal hx (without_expected_type hc.post continuous_fst.continuousAt)) _)
  have h := step.add (ax.mono (by weigh [hr]))
  simp only [Function.comp_apply, sub_add_sub_cancel] at h
  exact h

lemma unscaled : ordinary.Sym ⊤ (S.unscaled T) x (con k x) 1 :=
  recover (.const (.const flat))
    ((P.unscaled_shift hx).mono (by weigh [P.ledger x]))

omit hx in
lemma cv_unscaled (hx : Cv x T.origin) : Cv (S.unscaled T x) flat := by
  have hd := (P.unscaled_shift (.of_cv hx P.pos)).val
  have h := hd.cv_zero (by simpa using (cv_rho K hx).add P.cv_alpha)
  simpa using h.add (tendsto_const_nhds (x := flat))

end Panel

/-! ## Normalization -/

variable (K) in
/-- Patch small enough to handle the time-time normalization. -/
structure Screen (T : Ground) (S : ℋ Scene) (r : ℝ) : Prop extends Panel K T S r where
  factor_bound {x : ℋ Pt} : T.Site r x → Ev (|S.factor T x - 1| ≤ 1/2)

lemma Panel.screen (P : Panel K T S r) : ∃ r', Screen K T S r' := by
  have he (x : ℋ Pt) (hx : Cv x T.origin) : Ev (|S.factor T x - 1| ≤ 1/2) := by
    have h : Cv (S.unscaled T x 0 0) 1 :=
      (P.cv_unscaled hx).post (f := fun M => M 0 0)
        ((continuous_apply _).comp (continuous_apply _)).continuousAt
    have hi : Cv (S.factor T x) 1 := by simpa [Scene.factor] using h.inv₀ one_ne_zero
    simpa only [Real.dist_eq] using hi.ev (Metric.closedBall_mem_nhds 1 (by norm_num : (0:ℝ)<1/2))
  obtain ⟨d, hd, hl⟩ := widen (p := fun x => |S.factor T x - 1| ≤ 1/2) he
  refine ⟨min d r, P.shrink (lt_min hd P.pos) (min_le_right ..), fun hx => ?_⟩
  evt [hx.norm, hl] with hn hl
  exact hl _ (by rw [dist_eq_norm]; exact (lt_min_iff.mp hn).1)

namespace Screen
open scoped Price
variable (P : Screen K T S r) (hx : T.Site r x)
include P hx

lemma scale_lower : Ev (1 / 2 ≤ S.unscaled T x 0 0) := by
  evt [P.factor_bound hx] with h
  rw [← inv_inv (S.unscaled T x 0 0)]
  change 1 / 2 ≤ (S.factor T x)⁻¹
  rw [le_inv_comm₀] <;> price only [h]

lemma ne : Ev (S.unscaled T x 0 0 ≠ 0) := by
  weigh [P.scale_lower hx]

lemma factor : ordinary.Sym ⊤ (S.factor T) x (con k x) 1 :=
  ((((P.unscaled hx).apply 0).apply 0).inv (by weigh [P.scale_lower hx]) (P.ne hx)).mono
    (by weigh)

lemma M_shift : ordinary.Sym ⊤ (fun y => (S.M T y).2.2 - flat) x (con k x) (rho k x + S.α) := by
  let d : ℋ (Pt → Jac) := fun y => S.unscaled T y - flat
  have hd : ordinary.Sym ⊤ d x (con k x) (rho k x + S.α) := P.unscaled_shift hx
  apply Gauge.Sym.congr (f := fun y => S.factor T y • (d y - d y 0 0 • flat))
  · est [P.factor hx, hd]
    weigh
  evt [hx.germ (p := fun y => S.unscaled T y 0 0 ≠ 0) (fun _ => P.ne)] with h
  filter_upwards [h] with y h
  rw [Scene.M_mat]
  simp only [d, Pi.sub_apply, show flat 0 0 = 1 from rfl, sub_smul, one_smul,
    sub_sub_sub_cancel_right, smul_sub, smul_smul, Scene.factor, inv_mul_cancel₀ h]

end Screen

section
variable {S : Scene} {x : Pt}

/-- Regularity at a radar point. -/
structure Exposed (T : Ground) (S : Scene) (x : Pt) : Prop extends Ready T S x where
  bt : Temporal (unpack (S.b T x))
  mt : Temporal (unpack (S.m x))
  ft : Temporal (unpack (S.f T x))
  ne : S.unscaled T x 0 0 ≠ 0

namespace Exposed
variable (h : Exposed T S x)
include h

lemma factor : CAt ⊤ (S.factor T) x := by
  have hu : CAt ⊤ (S.unscaled T) x :=
    ContDiffAt.comp (f := fun y => (S.m y, S.J T y)) (g := fun p : Val × Jac => radarMat p.1 p.2) x
      (radarMat_reg h.mt _) (h.m.prodMk h.J)
  unfold Scene.factor
  est [hu]
  exact h.ne

lemma mode {u : TenF} (hu : CAt ⊤ u x) (ht : Temporal (unpack (u x))) :
    CAt ⊤ (S.mode T u) x := by
  have hc : CAt ⊤ (fun y => canvas (S.data T y) (S.factor T y) (S.J T y) (S.L T y) u y) x := by
    unfold canvas
    simp only [jet_one]
    unfold grad4 hes4
    est [hu, h.factor, h.data, h.J, h.L]
  exact ContDiffAt.comp (g := shade) x (shade_reg ht) hc

lemma M : CAt ⊤ (S.M T) x := h.mode h.m h.mt
lemma B : CAt ⊤ (S.B T) x := h.mode h.b h.bt
lemma active : CAt ⊤ (S.actual T) x := h.mode h.f h.ft

lemma equation {u : TenF} (hu : CAt ⊤ u x) :
    (S.actual T x).run (jet 1 u x) =
    S.factor T x • T.s.linF S.g (u ∘ S.radar T) (S.lab T x) :=
  shade_wave T.s (S.factor T x) h.depicts h.ft ⟨h.radar, h.here, hu, EventuallyEq.rfl⟩

end Exposed
end

lemma Screen.exposed (P : Screen K T S r) (hx : T.Site r x) : Ev (Exposed T S x) := by
  obtain ⟨v, ht, hb, hm, hf⟩ := P.metrics_cv hx
  have he := temporal_eventually ht
  evt [P.ready hx, hb.ev he, hm.ev he, hf.ev he, P.ne hx] with h hb hm hf hn
  exact ⟨h, hb, hm, hf, hn⟩

/-! ## Nondimensional estimates

We rescale the coefficient formulas by a length `ℓ`, at most on
the order of `rho`. This works even with `ℓ` determined by the site
`x`; all symbolic derivatives are taken with `ℓ` held fixed.
-/

def stamped (ℓ : ℝ) (u : TenF) (y : Pt) : Canvas :=
  (0, (jet 1 u y).weight ℓ)

lemma Scene.input_sub {S : Scene} {x : Pt} {u v : TenF}
    (hu : CAt ⊤ u x) (hv : CAt ⊤ v x) (ℓ : ℝ) (σ : ScalF) :
    S.input T ℓ σ u x - S.input T ℓ σ v x = stamped ℓ (u-v) x := by
  unfold stamped input
  rw [← jet_one_split hu hv]
  simp [canvas, Canvas.weight, Jet.weight, smul_sub]

lemma Scene.input_zero (S : Scene) (σ : ScalF) (u : TenF) (x : Pt) :
    S.input T 0 σ u x = ice (u x) (σ x) (S.J T x) :=
  Canvas.weight_zero (canvas ..)

lemma sym_dweight {ℓ : ℋ ℝ} {d : ℋ (Pt → Data ℝ)} {c : ℋ (Fin 4 → ℝ)}
    (hℓ : ordinary.Dom ℓ 1) (hd : ordinary.Sym ⊤ d x c 1) :
    ordinary.Sym ⊤ (fun y => dweight ℓ (d y)) x c ℓ := by
  apply Gauge.Sym.pi
  intro i
  unfold dweight
  exact ((Gauge.Sym.const (a := ℓ ^ i.weight) .refl).mul (hd.apply i)).mono (by
    cases i <;> simp only [IdD.weight] <;> dominance [hℓ])

namespace Panel
variable (P : Panel K T S r) (hx : T.Site r x)
include P hx

lemma ice_bound {σ : ℋ ScalF}
    (hσ : ordinary.Sym ⊤ σ x (con k x) 1) :
    ordinary.Sym ⊤ (S.input T 0 σ (S.b T)) x (con k x) 1 := by
  apply sym_reshape (f' := fun y => ice (S.b T y) (σ y) (S.J T y))
  · evt []; exact funext fun y => Scene.input_zero ..
  unfold ice plain
  est [P.J hx, P.b hx, hσ]
  weigh

lemma thaw {ℓ : ℋ ℝ} (hℓ : ordinary.Dom ℓ (rho k x))
    (σ : ℋ ScalF) :
    ordinary.Sym ⊤
      (fun y => S.input T ℓ σ (S.b T) y - S.input T 0 σ (S.b T) y) x (con k x)
      (ℓ * ((rho k x + S.α) / rho k x)) := by
  have hr := P.ledger x
  have hd := sym_dweight (hℓ.trans (by weigh [hr])) (P.data hx)
  simp only [Scene.input, canvas, jet_one, Canvas.weight, Jet.weight,
    dweight_zero, zero_pow (by decide : 2 ≠ 0), zero_smul, Prod.mk_sub_mk, sub_self, sub_zero]
  est [hd, P.L hx, P.grad_b hx, P.hes_b hx, show ordinary.Dom ℓ ℓ from .refl]
  weigh [hr, hℓ]

lemma melt {ℓ : ℋ ℝ} (hℓ : ordinary.Dom ℓ (rho k x))
    (σ : ℋ ScalF) :
    ordinary.Sym ⊤
      (fun y => S.input T ℓ σ S.m y - S.input T ℓ σ (S.b T) y) x (con k x) S.α := by
  apply Gauge.Sym.congr (f := stamped ℓ (S.m - S.b T))
  · have h := P.mean_shift hx
    unfold stamped
    simp only [jet_one, Jet.weight]
    est [h, h.con_grad, h.con_hes]
    weigh [P.ledger x]
  exact (P.ready_near hx).mono fun h => h.mono fun _ h => Scene.input_sub h.m h.b ℓ σ

lemma input_base {ℓ : ℋ ℝ} (hℓ : ordinary.Dom ℓ (rho k x))
    {σ : ℋ ScalF} (hσ : ordinary.Sym ⊤ σ x (con k x) 1) :
    ordinary.Sym ⊤ (S.input T ℓ σ (S.b T)) x (con k x) 1 :=
  recover (P.ice_bound hx hσ) ((P.thaw hx hℓ σ).mono (by weigh [P.ledger x, hℓ]))

lemma input_mean {ℓ : ℋ ℝ} (hℓ : ordinary.Dom ℓ (rho k x))
    {σ : ℋ ScalF} (hσ : ordinary.Sym ⊤ σ x (con k x) 1) :
    ordinary.Sym ⊤ (S.input T ℓ σ S.m) x (con k x) 1 :=
  recover (P.input_base hx hℓ hσ) ((P.melt hx hℓ σ).mono (by weigh [P.size]))

lemma shade_base (ℓ : ℋ ℝ) (σ : ℋ ScalF)
    (z : Canvas) (hz : Cv (S.input T ℓ σ (S.b T) x) z) :
    CAt ⊤ shade z := by
  apply shade_reg
  apply P.b_temporal hx
  exact without_expected_type hz.post (continuous_fst.comp continuous_snd).continuousAt

lemma shade_mean (ℓ : ℋ ℝ) (σ : ℋ ScalF)
    (z : Canvas) (hz : Cv (S.input T ℓ σ S.m x) z) :
    CAt ⊤ shade z := by
  apply shade_reg
  apply P.m_temporal hx
  exact without_expected_type hz.post (continuous_fst.comp continuous_snd).continuousAt

end Panel

lemma unload {G : Gauge} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℋ (Fin 4 → ℝ)} {f : ℋ (Pt → E)} {a r : ℋ ℝ}
    (ha : Ev (a ≠ 0)) (hf : G.Sym ⊤ (fun y => a • f y) x c r) :
    G.Sym ⊤ f x c (r / a) := by
  apply sym_reshape (f' := fun y => a⁻¹ • a • f y)
  · evt [ha]; funext; rw [inv_smul_smul₀ ha]
  exact ((Gauge.Sym.const (a := a⁻¹) .refl).smul hf).mono (by dominance)

namespace Screen
variable (P : Screen K T S r) (hx : T.Site r x)
include P hx

lemma base_bound : ordinary.Sym ⊤ (fun y => (S.B T y).weight (rho k x)) x (con k x) 1 := by
  simp only [Scene.B, Scene.mode_weight]
  exact image_bound (P.input_base hx .refl (P.factor hx)) (P.shade_base hx _ _)

/-- Operator shift from base to mean. -/
lemma mode_shift :
    ordinary.Sym ⊤
      (fun y => (S.M T y).weight (rho k x) - (S.B T y).weight (rho k x))
      x (con k x) S.α := by
  simp only [Scene.M, Scene.B, Scene.mode_weight]
  exact image_diff (P.input_mean hx .refl (P.factor hx)) (P.input_base hx .refl (P.factor hx))
    (P.melt hx .refl _) (P.shade_mean hx _ _) (P.shade_base hx _ _)

/-- Shift also comparing to the bare principal part. -/
lemma mode_width :
    ordinary.Sym ⊤
      (fun y => (S.M T y).weight (rho k x) - (S.B T y).weight 0)
      x (con k x) (rho k x + S.α) := by
  have hr := P.ledger x
  have h : ordinary.Sym ⊤ (fun y => (S.B T y).weight (rho k x) - (S.B T y).weight 0)
      x (con k x) (rho k x + S.α) := by
    simp only [Scene.B, Scene.mode_weight]
    exact image_diff (P.input_base hx .refl (P.factor hx)) (P.ice_bound hx (P.factor hx))
      ((P.thaw hx .refl _).mono (by weigh)) (P.shade_base hx _ _) (P.shade_base hx _ _)
  have hg := ((P.mode_shift hx).mono (by weigh [hr])).add h
  simpa only [sub_add_sub_cancel] using hg

lemma potential :
    ordinary.Sym ⊤ (fun y => (S.M T y).1) x (con k x) ((rho k x + S.α) / rho k x ^ 2) := by
  have h := (P.mode_width hx).fst
  simp only [Op.weight, Prod.fst_sub, zero_pow (by decide : 2 ≠ 0), zero_smul, sub_zero] at h
  exact unload (by weigh [P.ledger x]) h

lemma first :
    ordinary.Sym ⊤ (fun y => (S.M T y).2.1) x (con k x) ((rho k x + S.α) / rho k x) := by
  have h := (P.mode_width hx).snd.fst
  simp only [Op.weight, Prod.fst_sub, Prod.snd_sub, zero_smul, sub_zero] at h
  exact unload (by weigh [P.ledger x]) h

end Screen

/-! ## The oscillatory operator -/

namespace Scene

variable (S : Scene) (T : Ground)

/-- Fast coefficient perturbation, nondimensional at length `1/l`. -/
def foil (l : ℝ) (y : Pt) : Op :=
  (S.actual T y).weight l⁻¹ - (S.M T y).weight l⁻¹

/-- Fast perturbation on `jet l`. -/
def fast (l : ℝ) (y : Pt) : Op :=
  l^2 • S.foil T l y

lemma fast_eq {l : ℝ} (hl : l ≠ 0) (y : Pt) :
    S.fast T l y = (S.actual T y).tune l - (S.M T y).tune l := by
  rw [fast, foil, smul_sub, Op.tune_eq hl, Op.tune_eq hl]

lemma mode_factor (ℓ : ℝ) (χ : ScalF) (u : TenF) (y : Pt) :
    shade (S.input T ℓ (χ * S.factor T) u y) =
      χ y • (S.mode T u y).weight ℓ := by
  rw [mode_weight]
  exact shade_factor ..

end Scene

lemma Exposed.fast {S : Scene} {x : Pt} (h : Exposed T S x) (l : ℝ) :
    CAt ⊤ (S.fast T l) x := by
  unfold Scene.fast Scene.foil Op.weight
  est [h.M, h.active]

lemma Ready.lit_diff {S : Scene} {x : Pt} (h : Ready T S x) (l : ℝ) (σ : ScalF) :
    S.input T l⁻¹ σ (S.f T) x - S.input T l⁻¹ σ S.m x = (0, jet l (S.spark T) x) := by
  rw [Scene.input_sub h.f h.m, Scene.spark_eq, stamped, jet_weight]

namespace Screen
variable (P : Screen K T S r) (hx : T.Site r x)
include P hx

lemma lit_delta (σ : ℋ ScalF) :
    Signal K (fun y => S.input T k⁻¹ σ (S.f T) y - S.input T k⁻¹ σ S.m y)
      x (ε * k⁻¹ / rho k x) := by
  apply ((Signal.zero ..).pair (P.signal hx).jets).congr
  · exact (P.ready_near hx).mono fun h => h.mono fun _ h => h.lit_diff ..
  · exact (P.ready_near (hx.next (next_back ..))).mono fun h => h.mono fun _ h => h.lit_diff ..

lemma foil_signal
    {χ : ℋ ScalF} (hχ : ∀ y : ℋ Pt, ordinary.Sym ⊤ χ y (con k y) 1) :
    Signal K (fun y => χ y • S.foil T k y) x (ε * k⁻¹ / rho k x) := by
  let σ : ℋ ScalF := χ * S.factor T
  have hv {y : ℋ Pt} (hy : T.Site r y) :
      ordinary.Sym ⊤ (S.input T k⁻¹ σ S.m) y (con k y) 1 :=
    P.input_mean hy (by weigh [P.ledger y]) (((hχ y).mul (P.factor hy)).mono (by weigh))
  obtain ⟨z, hz⟩ := (hv hx).val.exists_cv
  have h := post_signal (v := S.input T k⁻¹ σ S.m) (P.shade_mean hx _ _ z hz)
    (fun _ hy => ((hv (hx.next hy)).of_ordinary.cost (next_con hy))) hz
    (P.lit_delta hx σ) (by weigh [P.ledger x]) (P.cap hx)
  simp only [add_sub_cancel, σ, Scene.mode_factor, ← smul_sub] at h
  exact h

lemma fast_signal
    {χ : ℋ ScalF} (hχ : ∀ y : ℋ Pt, ordinary.Sym ⊤ χ y (con k y) 1) :
    Signal K (fun y => χ y • S.fast T k y) x (ε * k / rho k x) := by
  have e (s l : ℝ) (b : Op) : s • l^2 • b = l^2 • s • b := smul_comm ..
  simp only [Scene.fast, e]
  exact ((P.foil_signal hx hχ).scale _).mono (by weigh)

end Screen

/-! ### First-order approximation of the oscillatory coefficients -/

def Scene.glint (S : Scene) (T : Ground) (x : Pt) : Jet Val →L[ℝ] Op :=
  Radar.glint (ice (S.b T x) (S.factor T x) (S.J T x))

lemma Screen.glint (P : Screen K T S r) (hx : T.Site r x) {j : ℋ (Jet Val)}
    (he : K.g.Dom (jet k (S.spark T) x - j) (ε * k⁻¹ / rho k x * err k x)) :
    K.g.Dom (S.foil T k x - S.glint T x j)
      (ε * k⁻¹ / rho k x * err k x) := by
  let σ : ℋ ScalF := S.factor T
  let u : ℋ Canvas := S.input T k⁻¹ σ (S.f T) x
  let v : ℋ Canvas := S.input T k⁻¹ σ S.m x
  let z : ℋ Canvas := S.input T 0 σ (S.b T) x
  let d : ℋ Canvas := (0, j)
  have hr := P.ledger x
  have hd : K.g.Dom (u-v) (ε * k⁻¹ / rho k x) := (P.lit_delta hx σ).fast.val
  have he' : K.g.Dom (u-v-d) (ε * k⁻¹ / rho k x * err k x) := by
    apply reshape (y := (0, jet k (S.spark T) x - j))
    · evt [P.ready hx] with h
      simp only [u, v, d, h.lit_diff, Prod.mk_sub_mk, sub_self]
    exact Gauge.Dom.prodMk .zero he
  have hv : K.g.Dom (v-z) (ε^2) := by
    have hl : ordinary.Dom k⁻¹ (rho k x) := by weigh [hr]
    have h := ((P.melt hx hl σ).of_ordinary.val.trans P.sharp).add
      ((P.thaw hx hl σ).of_ordinary.val.trans (by weigh [hr, P.sharp]))
    simp only [sub_add_sub_cancel] at h
    exact h
  obtain ⟨e, hz⟩ := (P.ice_bound hx (P.factor hx)).val.exists_cv
  change Cv z _ at hz
  have cv : Cv v e := cv_like hz (hv.trans (by weigh))
  have cu : Cv u e := cv_like cv (hd.trans (by weigh [hr]))
  apply reshape
  · evt []
    simp only [Scene.foil, Scene.actual, Scene.M, Scene.mode_weight, Scene.glint,
      Radar.glint, ContinuousLinearMap.comp_apply, ← Scene.input_zero]
    rfl
  exact post_first (P.shade_base hx _ _ e hz) cu cv hz hd (hd.trans (by weigh [hr]))
    (hv.trans (by weigh [hr])) he'

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Radar
