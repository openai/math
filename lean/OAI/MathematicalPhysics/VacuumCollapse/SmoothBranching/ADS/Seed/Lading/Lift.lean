module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.APIRig
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Division.ManDivision
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsMetricBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsQuot
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManWeyl
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanBridgeExtra

/-!
# Compact end lifts through scri

For RigAPI and LadingAPI (ADS cap/tube). Here is the common lift,
pointwise and germ-local; estimates are separate.

Key verification: the divided field `d` defined by the rectangle
prescription really is compact Weyl divided by the defining function.
Hence, over a physical solution, the lifted fields are genuine through
scri, by conformal covariance, density and the Cartan bridge.
No stationarity required.

* `Regular`, `Perfect`: local assumptions on an end metric.
* `Floats`, `Rides`: with chart, threading. Deliver regular/exact
  lifts respectively.
* `hung_mink`, `Span.hung`: flat and rectangle verifying parity.
* `rect_zero`: rectangle lift agrees with flat lift for mass-zero
  model rectangle.
* Also record the Weyl slot and convergence in smooth topology through
  rescaling; used for continuous families in RigAPI.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Lading

set_option autoImplicit false

set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter _root_.Matrix Ultra CEFE
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open Cartan

/-! ## End germs -/

abbrev Metric := V 4 → Mat 4 4

/-- Requirements in the end chart; for use throughout a neighborhood. -/
structure EndAt (g : Metric) (z : V 4) : Prop where
  radius : 0 < rad (sp z)
  cd : ContDiffAt ℝ ∞ g z
  lorentz : Lorentz (g z)
  vanishes : Align.v z = 0 → Coord.weyl g z = 0

def EndRic (κ : ℝ) (g : Metric) (z : V 4) : Prop :=
  Align.v z ≠ 0 →
    Coord.ricci (Align.endPhys g) z = (-3 * κ) • Align.endPhys g z

abbrev Regular (g : Metric) (z : V 4) : Prop := ∀ᶠ y in 𝓝 z, EndAt g y

structure Perfect (κ : ℝ) (g : Metric) (z : V 4) : Prop where
  regular : Regular g z
  ric : ∀ᶠ y in 𝓝 z, EndRic κ g y

variable {g : Metric} {x z : V 4} {κ : ℝ}

lemma Perfect.eventually (h : Perfect κ g z) :
    ∀ᶠ y in 𝓝 z, Perfect κ g y :=
  (h.regular.eventually_nhds.and h.ric.eventually_nhds).mono fun _ p => ⟨p.1,p.2⟩

lemma regular_metric (h : Regular g z) : Coord.IsMetricAt ∞ g z :=
  ⟨h.self_of_nhds.cd, h.mono (fun _ a => a.lorentz.isSymm), h.self_of_nhds.lorentz.det_ne⟩

lemma cd_weyl (h : Regular g z) : ContDiffAt ℝ ∞ (Coord.weyl g) z :=
  (regular_metric h).weyl_contDiffAt le_rfl

lemma v_radial [Align.EndAPI] (hz : 0 < rad (sp z)) :
    fderiv ℝ Align.v z (tx 0 (dir (sp z))) = 1 := by
  rw [Align.EndAPI.fderiv_v hz, sp_tx, ← rad_sq, rad_dir (rad_pos_iff.mp hz), one_pow]

lemma v_noncritical [Align.EndAPI] (hz : 0 < rad (sp z)) :
    fderiv ℝ Align.v z ≠ 0 := by
  intro e
  simpa [e] using v_radial hz

lemma rescaled_eq_quot [Align.EndAPI] (h : Regular g z) :
    rescaled g z = Division.quot Align.v (Coord.weyl g) z := by
  unfold rescaled
  split
  next he =>
    have hr := h.self_of_nhds.radius
    rw [Division.fderiv_eq_smul_quot
        ((Align.EndAPI.smooth_v hr).of_le (by decide)) he (v_noncritical hr)
        ((cd_weyl h).differentiableAt (by decide)) (h.mono fun _ a => a.vanishes),
      v_radial hr, one_smul]
  next he => rw [Division.quot, ite_eq_right he]

lemma cd_rescaled [Align.EndAPI] (h : Regular g z) :
    ContDiffAt ℝ ∞ (rescaled g) z := by
  have hr := h.self_of_nhds.radius
  exact (Division.contDiffAt_quot le_rfl (Align.EndAPI.smooth_v hr)
    (cd_weyl h) (v_noncritical hr) (h.mono fun _ a => a.vanishes)
    ).congr_of_eventuallyEq (h.eventually_nhds.mono fun _ => rescaled_eq_quot)

lemma EndAt.weyl (h : EndAt g z) :
    Coord.weyl g z = Align.v z • rescaled g z := by
  by_cases e : Align.v z = 0
  · rw [h.vanishes e, e, zero_smul]
  · rw [rescaled, ite_eq_right e, smul_inv_smul₀ e]

/-! ## A lift criterion -/

/-- Sliced metric with timelike coordinate lines. -/
def Threads (g : Mat 4 4) : Prop := Sliced g ∧ g 0 0 < 0

lemma Threads.open {G : Mat 4 4} (h : Threads G) :
    ∀ᶠ g in 𝓝 G, g.IsSymm → Threads g := by
  filter_upwards [h.1.eventually_symm, (tendsto_id.matrix_elem 0 0).eventually
      (gt_mem_nhds h.2)] with g h₁ h₂
  exact fun hs => ⟨h₁ hs, h₂⟩

private lemma thread_vertical (a : Raw) (ha : TimeFrame a.cof) :
    Thread a.cof 0 ↔ a.metric 0 0 < 0 := by
  have e : (tx 1 0 : V 4) = Pi.single 0 1 := by
    ext i
    cases i using Fin.cases <;> simp
  rw [ha.thread_iff, e]
  simp [bil, Raw.metric]

lemma threads_of_thread {a : Raw} (h : Thread a.cof 0) : Threads a.metric :=
  ⟨h.toTimeFrame.sliced, (thread_vertical a h.toTimeFrame).mp h⟩

lemma scale_metric {f : V 4 → ℝ}
    (h : Coord.IsMetricAt ∞ g x)
    (hf : ContDiffAt ℝ ∞ f x) (hne : f x ≠ 0) :
    Coord.IsMetricAt ∞ (fun y => f y • g y) x where
  contDiffAt := hf.smul h.contDiffAt
  eventually_isSymm := h.eventually_isSymm.mono fun _ a => a.smul _
  det_ne := by rw [det_smul]; exact mul_ne_zero (pow_ne_zero _ hne) h.det_ne

/-- A regular cap with the right divided field and good slicing. -/
structure Sized (c : Cap) (x : V 4) : Prop where
  metric : Coord.IsMetricAt ∞ c.g x
  threads : Threads (c.g x)
  cd_omega : ContDiffAt ℝ ∞ c.Ω x
  cd_div : ContDiffAt ℝ ∞ c.d x
  weyl : Coord.weyl c.g x = c.Ω x • c.d x

/-- Criterion for an exact lift (use throughout). -/
structure Fits (κ : ℝ) (c : Cap) (x : V 4) : Prop extends Sized c x where
  ric : c.Ω x ≠ 0 → Coord.ricci c.physical x = (-3 * κ) • c.physical x
  dense : x ∈ closure {z | c.Ω z ≠ 0}

variable {c : Cap}

lemma Sized.sliced (h : Sized c x) :
    ∀ᶠ y in 𝓝 x, Sliced (c.g y) :=
  h.metric.contDiffAt.continuousAt.tendsto.eventually_sliced
    h.threads.1 h.metric.eventually_isSymm

lemma Sized.cof (h : Sized c x) :
    (makeVac c x).cof = sliceCoframe (c.g x) :=
  make_cof (m := sliceCoframe ∘ c.g) h.threads.1.det_sliceCoframe_pos.ne' _

lemma Sized.metric_made (h : Sized c x) :
    (makeVac c x).metric = c.g x := by
  rw [Raw.metric, h.cof, h.threads.1.sliceCoframe_pull]

lemma Sized.fine [BridgeAPI] (h : Sized c x) : FineAt (makeVac c) x where
  cd := cd_makeVac h.metric.contDiffAt h.cd_omega h.cd_div h.sliced
  thread := (thread_vertical _ (makeVac_timeFrame h.threads.1)).mpr
    (h.metric_made.symm ▸ h.threads.2)

private lemma defect_eq_weyl (h : Coord.IsMetricAt ∞ g x)
    (he : Coord.ricci g x = (-3 * κ) • g x) :
    defect κ g x = Coord.weyl g x := by
  rw [Coord.weyl, (h.schouten_eq_iff _).mpr he]
  ext
  simp only [defect, Pi.sub_apply, kulkarni, Matrix.smul_apply, smul_eq_mul]
  ring

lemma Fits.divided [ConformalAPI] (h : Fits κ c x) (hn : c.Ω x ≠ 0) :
    c.d x = c.Ω x • defect κ c.physical x := by
  have hp : Coord.IsMetricAt ∞ c.physical x :=
    scale_metric h.metric ((h.cd_omega.inv hn).pow _) (pow_ne_zero _ (inv_ne_zero hn))
  rw [defect_eq_weyl hp (h.ric hn)]
  apply smul_right_injective _ hn
  beta_reduce
  rw [← h.weyl, smul_smul, ← sq]
  apply (h.metric.of_le (by decide)).conformal_weyl (hp.of_le (by decide))
    (h.cd_omega.of_le (by decide)) hn
  filter_upwards [h.cd_omega.continuousAt.eventually_ne hn] with y hy
  rw [Cap.physical, inv_pow, smul_inv_smul₀ (pow_ne_zero _ hy)]

lemma true_of_fits [BridgeAPI] [ConformalAPI]
    (h : ∀ᶠ y in 𝓝 x, Fits κ c y) :
    TrueAt κ (makeVac c) x ∧ Made (makeVac c) c x := by
  have hx := h.self_of_nhds
  have hc : x ∈ physEqClosure c κ 0 := by
    rw [physEqClosure, mem_closure_iff_frequently]
    refine ((mem_closure_iff_frequently.mp hx.dense).and_eventually h.eventually_nhds).mono ?_
    rintro y ⟨hy,hr⟩
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [hr, hr.self_of_nhds.cd_omega.continuousAt.eventually_ne hy] with z hz hn
    exact (physEq_zero_iff hz.metric.isSymm hz.metric.det_ne).mpr
      ⟨hn, hz.divided hn, hz.ric hn⟩
  obtain ⟨hm, he⟩ := makeVac_exact (hx.metric.contDiffAt.of_le (by decide))
    (hx.cd_omega.of_le (by decide)) (hx.cd_div.of_le (by decide)) hx.sliced hc
  exact ⟨⟨hx.fine,he⟩,hm⟩

lemma hung_of_fits [BridgeAPI] [ConformalAPI] [CurvatureAPI]
    [GeometryAPI] [GaugeAPI] [TransformAPI]
    {S : Set (V 4)} (ht : MapsTo turn S S)
    (h : ∀ᶠ y in 𝓝ˢ S, Fits 0 c y)
    (hp : ∀ᶠ y in 𝓝ˢ S, pull (c.g (turn y)) parityQ = c.g y)
    (ho : ∀ y, c.Ω (turn y) = c.Ω y) :
    Hung S c where
  solves := h.eventually_nhdsSet.mono fun _ h => (true_of_fits h).1
  made := h.eventually_nhdsSet.mono fun _ h => (true_of_fits h).2
  parity := by
    have ht' := (cd_turn.continuous.tendsto_nhdsSet ht).eventually h
    filter_upwards [hp.eventually_nhdsSet, h.eventually_nhdsSet, ht'.eventually_nhdsSet]
      with x px hx tx
    have fx := hx.self_of_nhds
    have fy := tx.self_of_nhds
    apply parity_makeVac (κ := 0)
      (fy.metric.contDiffAt.of_le (by decide))
      (fy.cd_omega.of_le (by decide)) fy.sliced
      fy.cd_div.continuousAt fx.cd_div.continuousAt (px.mono fun _ h => h.symm)
      (.of_forall fun _ => (ho _).symm)
    refine ((mem_closure_iff_frequently.mp fx.dense).and_eventually (hx.and tx)).mono ?_
    rintro y ⟨hy,f,g⟩
    exact ⟨hy, f.divided hy, g.divided (by rwa [ho])⟩

section Charts

/-- Ricci equation under change of chart. -/
lemma ric_change [CurvatureAPI] {h : Metric} {f : V 4 → V 4} {a : ℝ}
    (hg : Coord.IsMetricAt ∞ g (f x))
    (hf : ContDiffAt ℝ ∞ f x) (hn : (jacmat f x).det ≠ 0)
    (hr : Coord.ricci g (f x) = a • g (f x))
    (he : h =ᶠ[𝓝 x] Coord.pullback f g) :
    Coord.ricci h x = a • h x := by
  rw [Coord.ricci_congr he, he.eq_of_nhds,
    (hg.of_le (by decide)).ricci_pullback (hf.of_le (by decide)) hn,
    Coord.pullback, hr, smul_pull]
  rfl

lemma cd_pull4 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    {d : E → T4 4} {m : E → Mat 4 4}
    (hd : ContDiffAt ℝ ∞ d x) (hm : ContDiffAt ℝ ∞ m x) :
    ContDiffAt ℝ ∞ (fun y => pull4 (d y) (m y)) x := by
  -- As in Cartan.CapAPI.
  simp only [pull4, eval4, contDiffAt_pi] at hd ⊢
  intro i j k l
  iterate 4 apply ContDiffAt.sum; intro _ _
  exact ((((hd _ _ _ _).mul (hm.matrix_elem _ _)).mul (hm.matrix_elem _ _)).mul
    (hm.matrix_elem _ _)).mul (hm.matrix_elem _ _)

private lemma smul_pull4 (r : ℝ) (d : T4 4) (m : Mat 4 4) :
    pull4 (r • d) m = r • pull4 d m := by
  ext
  simp only [pull4, eval4, Pi.smul_apply, smul_eq_mul]
  iterate 4
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => ?_
  simp only [mul_assoc]

private lemma zero_pull4 (m : Mat 4 4) : pull4 0 m = 0 := by
  ext; simp [pull4, eval4]

variable {f : V 4 → V 4} {u : V 4 → ℝ}

private lemma metric_change (hg : Coord.IsMetricAt ∞ g (f x))
    (hf : ContDiffAt ℝ ∞ f x) (hn : (jacmat f x).det ≠ 0)
    (hu : ContDiffAt ℝ ∞ u x) (hp : u x ≠ 0) :
    Coord.IsMetricAt ∞ (fun y => u y ^ 2 • Coord.pullback f g y) x :=
  scale_metric (hg.pullback hf hn) (hu.pow 2) (pow_ne_zero 2 hp)

lemma weyl_change [CurvatureAPI] [ConformalAPI]
    (hg : Coord.IsMetricAt ∞ g (f x))
    (hf : ContDiffAt ℝ ∞ f x) (hn : (jacmat f x).det ≠ 0)
    (hu : ContDiffAt ℝ ∞ u x) (hp : u x ≠ 0) :
    Coord.weyl (fun y => u y ^ 2 • Coord.pullback f g y) x =
      u x ^ 2 • pull4 (Coord.weyl g (f x)) (jacmat f x) := by
  rw [← (hg.of_le (by decide)).weyl_pullback (hf.of_le (by decide)) hn]
  exact ((metric_change hg hf hn hu hp).of_le (by decide)).conformal_weyl
    ((hg.pullback hf hn).of_le (by decide)) (hu.of_le (by decide)) hp (.of_forall fun _ => rfl)

private lemma parity_change
    (hf : ∀ y, f (turn y) = turn (f y)) (hu : u (turn x) = u x)
    (hc : ContDiffAt ℝ ∞ f x) (hc' : ContDiffAt ℝ ∞ f (turn x))
    (hg : pull (g (turn (f x))) parityQ = g (f x)) :
    pull (u (turn x) ^ 2 • Coord.pullback f g (turn x)) parityQ =
      u x ^ 2 • Coord.pullback f g x := by
  have ht (x) : jacmat turn x = parityQ := jacmat_parityMap x
  have h := congrArg (jacmat · x) (show f ∘ turn = turn ∘ f from funext hf)
  simp only [jacmat_comp (hc'.differentiableAt (by decide)) (cd_turn.differentiable (by decide) x),
    jacmat_comp (cd_turn.differentiable (by decide) _) (hc.differentiableAt (by decide)), ht] at h
  rw [hu, smul_pull, Coord.pullback, ← pull_mul, h, pull_mul, hf, hg]
  rfl

end Charts

/-! ## Flat model -/

section Mink

variable {D : Deck} (d : D.Geometry)

private lemma metric_eta (x : V 4) : Coord.IsMetricAt ∞ (fun _ => eta 4) x :=
  ⟨contDiffAt_const, .of_forall (fun _ => (lorentz_eta 4).isSymm), (lorentz_eta 4).det_ne⟩

include d

omit d in
private lemma flat_eq (D : Deck) :
    D.flat = fun y => D.factor y ^ 2 • Coord.pullback D.base (fun _ => eta 4) y := by
  unfold Deck.flat Coord.pullback
  rfl

lemma metric_flat (x : V 4) : Coord.IsMetricAt ∞ D.flat x := by
  rw [flat_eq]
  exact metric_change (metric_eta _) (d.base x).cd (d.base x).det
    d.cd_factor.contDiffAt (d.factor_pos x).ne'

lemma lorentz_flat (x : V 4) : Lorentz (D.flat x) :=
  ((lorentz_eta 4).pull (d.base x).det).smul (pow_pos (d.factor_pos x) _)

private lemma parity_flat (x : V 4) :
    pull (D.flat (turn x)) parityQ = D.flat x := by
  rw [flat_eq]
  exact parity_change D.base_turn (D.factor_turn x) (d.base x).cd (d.base _).cd parityQ_iso

lemma weyl_flat [CurvatureAPI] [ConformalAPI] (x : V 4) :
    Coord.weyl D.flat x = 0 := by
  rw [flat_eq, weyl_change (metric_eta _) (d.base x).cd (d.base x).det
      d.cd_factor.contDiffAt (d.factor_pos x).ne', Coord.weyl_const, Pi.zero_apply,
      zero_pull4, smul_zero]

omit d in
lemma omg_ne (h : D.defining x ≠ 0) : D.omg x ≠ 0 :=
  right_ne_zero_of_mul h

private lemma fits_flat [CurvatureAPI] [ConformalAPI] (ht : Threads (D.flat x)) :
    Fits 0 D.minkCap x where
  metric := metric_flat d x
  threads := ht
  cd_omega := d.cd_defining.contDiffAt
  cd_div := contDiffAt_const
  weyl := by change Coord.weyl D.flat x = _ • 0; rw [smul_zero, weyl_flat d]
  ric ho := by
    have hc := d.native (omg_ne ho)
    apply ric_change (metric_eta _) hc.cd hc.det
    · rw [Coord.ricci_const, Pi.zero_apply, mul_zero, zero_smul]
    · filter_upwards [d.cd_defining.continuous.continuousAt.eventually_ne ho] with y hy
      change (D.defining y)⁻¹ ^ 2 • D.flat y = _
      rw [← d.model.native_flat (omg_ne hy), Deck.fromNative,
        inv_pow, inv_smul_smul₀ (pow_ne_zero 2 hy)]
  dense := d.dense _

lemma hung_mink [BridgeAPI] [ConformalAPI] [CurvatureAPI]
    [GeometryAPI] [GaugeAPI] [TransformAPI] :
    Hung slab D.minkCap := by
  refine hung_of_fits (fun x h => (turn_mem_slab x).mpr h)
    ?_ (.of_forall (parity_flat d)) D.defining_turn
  refine eventually_nhdsSet_iff_forall.mpr fun x hx => ?_
  filter_upwards [(metric_flat d x).contDiffAt.continuousAt.eventually
      (Threads.open (d.model.positive hx))] with y hy
  exact fits_flat d (hy (metric_flat d y).isSymm)

end Mink

/-! ## The rectangle lift -/

def radius (D : Deck) (x : V 4) : ℝ := D.factor x * R x

section Rect

variable {D : Deck} (d : D.Geometry)
include d

lemma radius_pos (hx : x ∈ D.domain) :
    0 < radius D x :=
  mul_pos (d.factor_pos x) hx.1

lemma defining_eq (hx : x ∈ D.domain) :
    D.defining x = radius D x * Align.v (D.port x) := by
  rw [Deck.defining, d.port_v hx, Deck.depth, radius, mul_assoc, mul_div_cancel₀ _ hx.1.ne']

lemma cd_radius (hx : x ∈ D.domain) : ContDiffAt ℝ ∞ (radius D) x :=
  d.cd_factor.contDiffAt.mul ((contDiffAt_rad (rad_pos_iff.mp hx.1)).comp x contDiffAt_id.sp)

lemma fromEnd_metric (hx : x ∈ D.domain) (hg : Regular g (D.port x)) :
    Coord.IsMetricAt ∞ (D.fromEnd g) x :=
  metric_change (regular_metric hg) (d.port hx).cd (d.port hx).det
    (cd_radius d hx) (radius_pos d hx).ne'

lemma rect_sized [Align.EndAPI] [CurvatureAPI] [ConformalAPI]
    (hx : x ∈ D.domain) (hg : Regular g (D.port x))
    (ht : Threads (D.fromEnd g x)) :
    Sized (D.rectCap g) x where
  metric := fromEnd_metric d hx hg
  threads := ht
  cd_omega := d.cd_defining.contDiffAt
  cd_div := (cd_radius d hx).smul (cd_pull4 ((cd_rescaled hg).comp _ (d.port hx).cd)
    ((d.port hx).cd.jacmat le_rfl))
  weyl := by
    refine (weyl_change (regular_metric hg) (d.port hx).cd (d.port hx).det
      (cd_radius d hx) (radius_pos d hx).ne').trans ?_
    change _ = D.defining x • radius D x • _
    rw [defining_eq d hx, hg.self_of_nhds.weyl, smul_pull4, smul_smul, smul_smul,
      sq, mul_right_comm]

private lemma rect_phys_eq (hx : x ∈ D.domain) :
    (D.rectCap g).physical x = Coord.pullback D.port (Align.endPhys g) x := by
  change (D.defining x)⁻¹ ^ 2 • radius D x ^ 2 • Coord.pullback D.port g x = _
  rw [defining_eq d hx, inv_pow, mul_pow, _root_.mul_inv_rev, smul_smul,
    inv_mul_cancel_right₀ (pow_ne_zero 2 (radius_pos d hx).ne')]
  unfold Coord.pullback Align.endPhys
  rw [smul_pull]

omit d in
lemma endPhys_metric [Align.EndAPI] (hg : Regular g z) (hv : Align.v z ≠ 0) :
    Coord.IsMetricAt ∞ (Align.endPhys g) z :=
  scale_metric (regular_metric hg)
    (((Align.EndAPI.smooth_v hg.self_of_nhds.radius).pow _).inv (pow_ne_zero _ hv))
    (inv_ne_zero (pow_ne_zero _ hv))

lemma rect_fits [Align.EndAPI] [CurvatureAPI] [ConformalAPI]
    (hx : x ∈ D.domain) (hg : Perfect κ g (D.port x))
    (ht : Threads (D.fromEnd g x)) :
    Fits κ (D.rectCap g) x where
  toSized := rect_sized d hx hg.regular ht
  dense := d.dense x
  ric he := by
    rw [show (D.rectCap g).Ω = D.defining from rfl, defining_eq d hx] at he
    have hv := right_ne_zero_of_mul he
    exact ric_change (endPhys_metric hg.regular hv) (d.port hx).cd (d.port hx).det
      (hg.ric.self_of_nhds hv)
      ((d.open_domain.eventually_mem hx).mono fun _ => rect_phys_eq d)

end Rect

/-- Data sufficient for the rectangle lift through x. -/
structure Floats (D : Deck) (g : Metric) (x : V 4) : Prop where
  chart : x ∈ D.domain
  regular : Regular g (D.port x)
  thread : Threads (D.fromEnd g x)

structure Rides (D : Deck) (κ : ℝ) (g : Metric) (x : V 4) : Prop extends Floats D g x where
  perfect : Perfect κ g (D.port x)

section
variable {D : Deck} (d : D.Geometry)
include d

lemma Floats.eventually (h : Floats D g x) : ∀ᶠ y in 𝓝 x, Floats D g y := by
  have hm := fromEnd_metric d h.chart h.regular
  filter_upwards [d.open_domain.eventually_mem h.chart,
    (d.port h.chart).cd.continuousAt.eventually h.regular.eventually_nhds,
    hm.contDiffAt.continuousAt.eventually h.thread.open,
    hm.eventually_isSymm] with _ a b c e
  exact ⟨a, b, c e⟩

lemma Rides.eventually (h : Rides D κ g x) : ∀ᶠ y in 𝓝 x, Rides D κ g y := by
  filter_upwards [h.toFloats.eventually d,
    (d.port h.chart).cd.continuousAt.eventually h.perfect.eventually] with _ a b
  exact ⟨a,b⟩

lemma rect_parity (hx : x ∈ D.domain)
    (hg : pull (g (turn (D.port x))) parityQ = g (D.port x)) :
    pull ((D.rectCap g).g (turn x)) parityQ = (D.rectCap g).g x := by
  have htx : turn x ∈ D.domain := by
    simpa [Deck.domain, Deck.p, Deck.depth, R_turn, Deck.omg_turn, Deck.T_turn] using hx
  simp only [Deck.rectCap, Deck.fromEnd]
  exact parity_change (u := fun y => D.factor y * R y) D.port_turn
    (by rw [D.factor_turn, R_turn]) (d.port hx).cd (d.port htx).cd hg

variable [Align.EndAPI] [CurvatureAPI] [ConformalAPI]

lemma Floats.sized (h : Floats D g x) : Sized (D.rectCap g) x :=
  rect_sized d h.chart h.regular h.thread

lemma Rides.fits (h : Rides D κ g x) : Fits κ (D.rectCap g) x :=
  rect_fits d h.chart h.perfect h.thread

lemma Rides.trueAt [BridgeAPI] (h : Rides D κ g x) :
    TrueAt κ (D.rectRaw g) x :=
  (true_of_fits ((h.eventually d).mono fun _ hy => hy.fits d)).1

end

/-! ## Locality -/

lemma rescaled_congr {g' : Metric} (h : g =ᶠ[𝓝 z] g') :
    rescaled g z = rescaled g' z := by
  have he : Coord.weyl g =ᶠ[𝓝 z] Coord.weyl g' :=
    h.eventuallyEq_nhds.mono fun _ => Coord.weyl_congr
  unfold rescaled
  rw [he.fderiv_eq, he.eq_of_nhds]

lemma regular_congr {g' : Metric} (he : g' =ᶠ[𝓝 z] g) (h : Regular g z) :
    Regular g' z := by
  filter_upwards [h, he.eventuallyEq_nhds] with y hy h
  exact ⟨hy.radius, hy.cd.congr_of_eventuallyEq h, h.eq_of_nhds.symm ▸ hy.lorentz,
    fun e => (Coord.weyl_congr h).trans (hy.vanishes e)⟩

lemma Perfect.congr {g' : Metric} (h : Perfect κ g z) (he : g' =ᶠ[𝓝 z] g) :
    Perfect κ g' z := by
  have hp : Align.endPhys g' =ᶠ[𝓝 z] Align.endPhys g :=
    he.mono fun _ => congrArg (_ • ·)
  refine ⟨regular_congr he h.regular, ?_⟩
  filter_upwards [h.ric, hp.eventuallyEq_nhds] with y hy h
  intro hv
  rw [Coord.ricci_congr h, h.eq_of_nhds]
  exact hy hv

lemma makeVac_eq [BridgeAPI] {c' : Cap} (h : c.g =ᶠ[𝓝 x] c'.g) (ho : c.Ω =ᶠ[𝓝 x] c'.Ω)
    (hd : c.d x = c'.d x) : makeVac c x = makeVac c' x :=
  make_congr h ho hd (h.fun_comp sliceCoframe) rfl

lemma rect_congr [BridgeAPI] {D : Deck} (d : D.Geometry)
    {g' : Metric} (hx : x ∈ D.domain) (he : g =ᶠ[𝓝 (D.port x)] g') :
    D.rectRaw g =ᶠ[𝓝 x] D.rectRaw g' := by
  have hc := (d.port hx).cd.continuousAt
  have h : (D.rectCap g).g =ᶠ[𝓝 x] (D.rectCap g').g := by
    filter_upwards [hc.eventually he] with y h
    simp only [Deck.rectCap, Deck.fromEnd, Coord.pullback, h]
  filter_upwards [h.eventuallyEq_nhds, hc.eventually he.eventuallyEq_nhds] with y a b
  exact makeVac_eq a .rfl (by simp only [Deck.rectCap, rescaled_congr b])

/-! ## Compatibility with the flat lift

The mass-zero end metric is itself a conformal pull of the
flat model. In particular the candidate rescaled tensor is zero too.
-/

section Zero

variable {D : Deck} (d : D.Geometry)
include d

lemma fromEnd_zero (hx : x ∈ D.domain) :
    D.fromEnd (vaidyaEnd 0) x = D.flat x := by
  rw [d.model.end_vaidya 0 hx]
  simp [Deck.vaidya, Deck.coeff, Deck.flat]

private lemma port_nhd {P : V 4 → Prop} (hx : x ∈ D.domain)
    (h : ∀ y ∈ D.domain, P (D.port y)) :
    ∀ᶠ z in 𝓝 (D.port x), P z := by
  have hc := d.port hx
  have hm : Tendsto D.dock (𝓝 (D.port x)) (𝓝 x) :=
    by simpa only [hc.eq] using hc.cd_inv.continuousAt.tendsto
  filter_upwards [hc.right, hm.eventually (d.open_domain.eventually_mem hx)] with z hz hd
  exact (show D.port (D.dock z) = z from hz) ▸ h _ hd

private lemma port_jac (hx : x ∈ D.domain) :
    jacmat D.port x * jacmat D.dock (D.port x) = 1 := by
  have hc := d.port hx
  have hp : DifferentiableAt ℝ D.port (D.dock (D.port x)) := by
    rw [hc.eq]
    exact hc.cd.differentiableAt (by decide)
  have h := hc.right.jacmat_eq
  rwa [jacmat_comp hp (hc.cd_inv.differentiableAt (by decide)), hc.eq, jacmat_id] at h

private lemma endZero_formula (hx : x ∈ D.domain) :
    vaidyaEnd 0 =ᶠ[𝓝 (D.port x)]
      fun z => (radius D (D.dock z))⁻¹ ^ 2 • Coord.pullback D.dock D.flat z := by
  refine port_nhd d hx fun y hy => ?_
  beta_reduce
  rw [Coord.pullback, (d.port hy).eq, ← fromEnd_zero d hy,
    Deck.fromEnd, smul_pull, Coord.pullback, ← pull_mul, port_jac d hy,
    pull_one, inv_pow]
  exact (inv_smul_smul₀ (pow_ne_zero 2 (radius_pos d hy).ne') _).symm

variable [CurvatureAPI] [ConformalAPI]

private lemma endZero_properties (hx : x ∈ D.domain) :
    EndAt (vaidyaEnd 0) (D.port x) ∧ Coord.weyl (vaidyaEnd 0) (D.port x) = 0 := by
  have hz : 0 < rad (sp (D.port x)) := by
    rw [← Align.one_add_v, d.port_v hx]
    linarith [hx.2.2]
  have hc := d.port hx
  have hd : (jacmat D.dock (D.port x)).det ≠ 0 := by
    intro h
    simpa [det_mul, h] using congrArg Matrix.det (port_jac d hx)
  have hy : D.dock (D.port x) ∈ D.domain := by rwa [hc.eq]
  have hu := (radius_pos d hy).ne'
  have hr : ContDiffAt ℝ ∞ (fun z => (radius D (D.dock z))⁻¹) (D.port x) :=
    ((cd_radius d hy).comp _ hc.cd_inv).inv hu
  have ho := inv_ne_zero hu
  have he := endZero_formula d hx
  have hw : Coord.weyl (vaidyaEnd 0) (D.port x) = 0 := by
    rw [Coord.weyl_congr he, weyl_change (metric_flat d _) hc.cd_inv hd hr ho,
      weyl_flat d, zero_pull4, smul_zero]
  refine ⟨⟨hz, ?_, ?_, fun _ => hw⟩, hw⟩
  · exact ((metric_change (metric_flat d _) hc.cd_inv hd hr ho).congr he).contDiffAt
  · rw [he.eq_of_nhds]
    exact ((lorentz_flat d _).pull hd).smul (sq_pos_of_ne_zero ho)

lemma regular_zero (hx : x ∈ D.domain) :
    Regular (vaidyaEnd 0) (D.port x) :=
  port_nhd d hx fun _ hy => (endZero_properties d hy).1

lemma rect_zero [BridgeAPI] (hx : x ∈ D.domain) :
    D.rectRaw (vaidyaEnd 0) =ᶠ[𝓝 x] D.mink := by
  filter_upwards [d.open_domain.eventually_mem hx] with y hy
  have hw : Coord.weyl (vaidyaEnd 0) =ᶠ[𝓝 (D.port y)] 0 :=
    port_nhd d hy fun _ hx => (endZero_properties d hx).2
  have h : rescaled (vaidyaEnd 0) (D.port y) = 0 := by
    simp [rescaled, hw.fderiv_eq, hw.eq_of_nhds]
  exact makeVac_eq ((d.open_domain.eventually_mem hy).mono fun _ => fromEnd_zero d)
    .rfl (by simp only [Deck.rectCap, h, zero_pull4, smul_zero]; rfl)

end Zero

/-! ## On sectors -/

lemma open_harbor {w : ℝ} : IsOpen (harbor w) :=
  (isOpen_Ioo.preimage (continuous_apply _)).inter
    (isOpen_Ioo.preimage Align.continuous_v)

lemma radius_harbor {w : ℝ} (hz : z ∈ harbor w) : 0 < rad (sp z) := by
  rw [← Align.one_add_v]
  linarith [hz.2.1]

lemma sails_perfect {w : ℝ} (h : Sails w g) (hz : z ∈ harbor w) :
    Perfect 0 g z := by
  have he := open_harbor.eventually_mem hz
  refine ⟨he.mono (fun _ hy => ⟨radius_harbor hy, h.cd hy, h.lorentz hy, h.weyl hy⟩),
    he.mono fun _ hy hv => ?_⟩
  rw [h.ricci hy hv, mul_zero, zero_smul]

/-- A sector a suitable width for using rectangles. -/
structure Span (D : Deck) (u : ℝ) : Prop where
  good : D.Good
  pos : 0 < u
  small : u < D.δ / 2

section Sector

variable {D : Deck} {u v w : ℝ} (s : Span D u)

lemma turn_sector : MapsTo turn (D.sector u) (D.sector u) := by
  intro y hy
  simpa only [Deck.sector, mem_ofPred_eq, turn_mem_slab, D.phase_turn] using hy

variable [SlabAPI]

lemma compact_sector (d : D.Good) : IsCompact (D.sector u) :=
  SlabAPI.compact_slab.inter_right
    (isClosed_le d.geometry.continuous_phase continuous_const)

lemma closed_late (d : D.Good) : IsClosed (D.late u) :=
  SlabAPI.compact_slab.isClosed.inter
    (isClosed_le continuous_const d.geometry.continuous_phase)

namespace Span

include s

omit [SlabAPI] in lemma lo : u ∈ Ioi (-4) := lt_trans (by norm_num) s.pos

lemma mono (h : u ≤ w) : D.sector u ⊆ D.sector w :=
  fun _ hx => ⟨hx.1, hx.2.trans (SlabAPI.mono_label.monotoneOn s.lo (lt_of_lt_of_le s.lo h) h)⟩

lemma early (hx : x ∈ D.sector u) : x ∈ D.early := s.mono s.small.le hx

lemma facts (hx : x ∈ D.sector u) : D.EarlyFacts x :=
  s.good.geometry.early (s.early hx)

lemma chart (hx : x ∈ D.sector u) : x ∈ D.domain := (s.facts hx).domain

lemma in_harbor (hx : x ∈ D.sector u) (hw : u < w) : D.port x ∈ harbor w := by
  have hr := s.good.geometry.label_ret (s.chart hx).2.1
  apply (s.facts hx).harbor
  apply lt_of_le_of_lt _ hw
  rw [← SlabAPI.mono_label.le_iff_le hr.1 s.lo, hr.2]
  exact hx.2

lemma late (hx : x ∈ D.sector u) (hy : x ∈ D.late v) (hv : -4 < v) :
    v ≤ D.port x 0 := by
  have hr := s.good.geometry.label_ret (s.chart hx).2.1
  change v ≤ D.ret x
  rw [← SlabAPI.mono_label.le_iff_le hv hr.1, hr.2]
  exact hy.2

lemma rides (h : Sails w g) (hw : u < w)
    (hx : x ∈ D.sector u) (ht : Threads (D.fromEnd g x)) : Rides D 0 g x :=
  let hp := sails_perfect h (s.in_harbor hx hw)
  ⟨⟨s.chart hx, hp.regular, ht⟩, hp⟩

variable [BridgeAPI]

lemma hung [Align.EndAPI] [CurvatureAPI] [ConformalAPI]
    [GeometryAPI] [GaugeAPI] [TransformAPI]
    (h : Wake w g) (hw : u < 10 * w)
    (ht : ∀ x ∈ D.sector u, Threads (D.fromEnd g x)) :
    Hung (D.sector u) (D.rectCap g) := by
  have d := s.good.geometry
  refine hung_of_fits turn_sector ?_ ?_ D.defining_turn
  · refine eventually_nhdsSet_iff_forall.mpr fun x hx => ?_
    exact ((s.rides h.toSails hw hx (ht x hx)).eventually d).mono fun _ hy => hy.fits d
  · refine eventually_nhdsSet_iff_forall.mpr fun x hx => ?_
    filter_upwards [d.open_domain.eventually_mem (s.chart hx),
      (d.port (s.chart hx)).cd.continuousAt.eventually
        (open_harbor.eventually_mem (s.in_harbor hx hw))] with y hy hz
    exact rect_parity d hy (h.parity hz)

lemma before (h : Sails w g) (hw : u < w) (hx : x ∈ slab) (he : D.phase x < 0) :
    D.rectRaw g =ᶠ[𝓝 x] D.rectRaw Align.schwEnd := by
  have lo : (0 : ℝ) ∈ Ioi (-4) := by norm_num
  have he' : D.phase x < label 0 := by rwa [show label 0 = 0 by norm_num [label]]
  have hx : x ∈ D.sector u := ⟨hx, (he'.trans (SlabAPI.mono_label lo s.lo s.pos)).le⟩
  have ht : D.port x 0 < 0 := by
    have hr := s.good.geometry.label_ret (s.chart hx).2.1
    change D.ret x < 0
    rwa [← SlabAPI.mono_label.lt_iff_lt hr.1 lo, hr.2]
  apply rect_congr s.good.geometry (s.chart hx)
  filter_upwards [open_harbor.eventually_mem (s.in_harbor hx hw),
    (continuous_apply 0).continuousAt.eventually (gt_mem_nhds ht)] with _ hz ht
  exact h.before hz ht

end Span
end Sector

/-! ## Schwarzschild

If we have a rectangle, its exactness before u=0 doubles as a way
to avoid a second curvature calculation.
-/

private def earlier (t : ℝ) (z : V 4) : V 4 := z + tx t 0

section

variable {t w : ℝ}

private lemma sp_earlier : sp (earlier t z) = sp z := by simp [earlier, sp_add]
private lemma v_earlier : Align.v (earlier t z) = Align.v z := by simp [Align.v, sp_earlier]
private lemma sch_earlier : Align.schwEnd (earlier t z) = Align.schwEnd z := by
  simp [Align.schwEnd, sp_earlier, v_earlier]

private lemma jacmat_earlier : jacmat (earlier t) z = 1 := by
  trans jacmat (id : V 4 → V 4) z
  · unfold earlier; simp [jacmat, pd, fderiv_add_const]
  · exact jacmat_id

private lemma cd_earlier : ContDiffAt ℝ ∞ (earlier t) z := contDiffAt_id.add contDiffAt_const

variable [Align.EndAPI] [CurvatureAPI]

private lemma sch_earlier_perfect (hp : Perfect 0 Align.schwEnd (earlier t z)) :
    EndAt Align.schwEnd z ∧ EndRic 0 Align.schwEnd z := by
  have hr : 0 < rad (sp z) := by simpa [sp_earlier] using hp.regular.self_of_nhds.radius
  have hd : (jacmat (earlier t) z).det ≠ 0 := by simp [jacmat_earlier]
  refine ⟨⟨hr, Align.EndAPI.smooth_schwEnd hr, Align.EndAPI.lorentz_schwEnd hr, ?_⟩, ?_⟩
  · intro hv
    have he : Coord.pullback (earlier t) Align.schwEnd = Align.schwEnd := by
      funext; rw [Coord.pullback, jacmat_earlier, pull_one, sch_earlier]
    have h := ((regular_metric hp.regular).of_le (by decide)).weyl_pullback
      (cd_earlier.of_le (by decide)) hd
    rw [he, jacmat_earlier, pull4_one] at h
    exact h.trans (hp.regular.self_of_nhds.vanishes (by rwa [v_earlier]))
  · intro hv
    have hv' : Align.v (earlier t z) ≠ 0 := by rwa [v_earlier]
    refine ric_change (endPhys_metric hp.regular hv') cd_earlier hd
      (hp.ric.self_of_nhds hv') (.of_forall fun y => ?_)
    rw [Coord.pullback, jacmat_earlier, pull_one, Align.endPhys, Align.endPhys, v_earlier,
      sch_earlier]

lemma sch_perfect (h : Sails w g) (hw : 0 < w) (hz : z ∈ harbor w) :
    Perfect 0 Align.schwEnd z := by
  let t := -1 - z 0
  have ht : earlier t z 0 = -1 := by simp [earlier, t]
  have hx : earlier t z ∈ harbor w :=
    ⟨by rw [ht]; exact ⟨by norm_num, by linarith⟩, by rw [v_earlier]; exact hz.2⟩
  have hp : Perfect 0 Align.schwEnd (earlier t z) := by
    apply (sails_perfect h hx).congr
    filter_upwards [open_harbor.eventually_mem hx,
      (continuous_apply 0).continuousAt.eventually
        (gt_mem_nhds (show earlier t z 0 < 0 by rw [ht]; norm_num))] with _ hy ht
    exact (h.before hy ht).symm
  have hn := (cd_earlier.continuousAt.eventually hp.eventually).mono (fun _ => sch_earlier_perfect)
  exact ⟨hn.mono fun _ => And.left, hn.mono fun _ => And.right⟩

end

lemma sch_fromEnd {D : Deck} (d : D.Geometry) (hx : x ∈ D.domain) :
    D.fromEnd Align.schwEnd x = D.vaidya 1 x := by
  have he : vaidyaEnd 1 = Align.schwEnd := by
    funext; simp [vaidyaEnd, tailEnd]
  exact he ▸ d.model.end_vaidya 1 hx

lemma sch_thread {D : Deck} (d : D.Geometry) (hx : x ∈ D.early) :
    Threads (D.fromEnd Align.schwEnd x) := by
  rw [sch_fromEnd d (d.early hx).domain]
  exact d.model.vaidya hx ⟨zero_le_one, le_rfl⟩

lemma Span.rides_sch [SlabAPI] [Align.EndAPI] [CurvatureAPI]
    {D : Deck} {u w : ℝ} (s : Span D u)
    (h : Sails w g) (hw : u < w) (hx : x ∈ D.sector u) :
    Rides D 0 Align.schwEnd x :=
  let hp := sch_perfect h (s.pos.trans hw) (s.in_harbor hx hw)
  ⟨⟨s.chart hx, hp.regular, sch_thread s.good.geometry (s.early hx)⟩, hp⟩

/-! ## Changing to the end chart -/

lemma scri_perfect [Align.EndAPI] [CurvatureAPI] (hv : 0 < Align.v z)
    (h : ∀ᶠ p in 𝓝 (Align.ef z),
      ContDiffAt ℝ ∞ g p ∧ Lorentz (g p) ∧
      Coord.ricci g p = (-3 * κ) • g p) :
    Perfect κ (Align.scriPull g) z := by
  have hm : ∀ᶠ p in 𝓝 (Align.ef z), Coord.IsMetricAt ∞ g p := by
    filter_upwards [h.eventually_nhds] with p hp
    exact ⟨hp.self_of_nhds.1, hp.mono (fun _ a => a.2.1.isSymm), hp.self_of_nhds.2.1.det_ne⟩
  have hc := (Align.EndAPI.smooth_ef hv).continuousAt
  have hn := Align.continuous_v.continuousAt.eventually (lt_mem_nhds hv)
  constructor
  · filter_upwards [hn, hc.eventually h, hc.eventually hm] with y hy hp hg
    have hr := Align.radius_of_v hy.le
    have hd := Align.EndAPI.det_ef_ne_zero hy
    have hm := metric_change hg (Align.EndAPI.smooth_ef hy) hd (Align.EndAPI.smooth_v hr) hy.ne'
    exact ⟨hr, hm.contDiffAt, (hp.2.1.pull hd).smul (pow_pos hy _), fun he => (hy.ne' he).elim⟩
  · filter_upwards [hn.eventually_nhds, hc.eventually h, hc.eventually hm] with y hns hp hg
    have hy := hns.self_of_nhds
    exact fun _ => ric_change hg (Align.EndAPI.smooth_ef hy)
      (Align.EndAPI.det_ef_ne_zero hy) hp.2.2
      (hns.mono fun _ hv => Align.endPhys_scriPull _ hv.ne')

/-! ## Weyl as a smooth operator -/

abbrev WeylInputs := Mat 4 4 × T3 4 × Frm (T3 4)

def upAlg (p : WeylInputs) : T4 4 :=
  let c := p.2.1
  let b := p.2.2
  fun i j k l => b k i l j - b l i k j +
    ∑ a, (c i k a * c a l j - c i l a * c a k j)

/-- From g, christ, ∂christ. -/
def weylAlg : WeylInputs → T4 4 :=
  fun p =>
    let g := p.1
    let r := upAlg p
    let R : T4 4 := fun i j k l => ∑ a, g i a * r a j k l
    let ric := Matrix.of fun j l => ∑ i, r i j i l
    let s := ∑ i, ∑ j, g⁻¹ i j * ric i j
    R - kulkarni g ((1/2:ℝ) • (ric - (s/6) • g))

lemma weylAlg_eq (g : Metric) (x : V 4) :
    weylAlg (g x, Coord.christ g x, parts (Coord.christ g) x) =
      Coord.weyl g x := rfl

lemma christAlg_eq (g : Metric) (x : V 4) :
    Coord.christAlg (g x, parts g x) = Coord.christ g x := rfl

lemma cd_weylAlg {p : WeylInputs} (hd : p.1.det ≠ 0) :
    ContDiffAt ℝ ∞ weylAlg p := by
  have c : ContDiffAt ℝ ∞ (fun y => y.2.1) p := contDiffAt_id.snd.fst
  have b : ContDiffAt ℝ ∞ (fun y => y.2.2) p := contDiffAt_id.snd.snd
  simp only [contDiffAt_pi] at c b
  have g : ContDiffAt ℝ ∞ (fun y => y.1) p := contDiffAt_id.fst
  have r (i j k l) : ContDiffAt ℝ ∞ (fun y => upAlg y i j k l) p :=
    ((b _ _ _ _).sub (b _ _ _ _)).add (ContDiffAt.sum fun _ _ =>
      ((c _ _ _).mul (c _ _ _)).sub ((c _ _ _).mul (c _ _ _)))
  let ric (y : WeylInputs) := Matrix.of fun j l => ∑ i, upAlg y i j i l
  have hr : ContDiffAt ℝ ∞ ric p :=
    contDiffAt_matrix.mpr fun j l => by
      change ContDiffAt ℝ ∞ (fun y => ∑ i, upAlg y i j i l) p
      exact .sum fun _ _ => r _ _ _ _
  have hs : ContDiffAt ℝ ∞ (fun y => ∑ i, ∑ j, y.1⁻¹ i j * ric y i j) p :=
    .sum fun _ _ => .sum fun _ _ => ((g.matrix_inv hd).matrix_elem _ _).mul (hr.matrix_elem _ _)
  refine ContDiffAt.sub ?_ (g.kulkarni
    ((contDiffAt_const (c := (1 / 2 : ℝ))).smul (hr.sub ((hs.div_const 6).smul g))))
  simp only [contDiffAt_pi]
  exact fun _ _ _ _ => .sum fun _ _ => (g.matrix_elem _ _).mul (r _ _ _ _)

section Tends
variable {P : Type} [TopologicalSpace P] {p : P}

lemma tends_parts {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : P → V 4 → E}
    (h : TendsCAt ∞ (𝓝 p) f (f p) z) :
    TendsCAt ∞ (𝓝 p) (fun i => parts (f i)) (parts (f p)) z :=
  .pi fun _ => (h.fderiv_right le_rfl).clm_apply tendsCAt_fixed

variable {G : P → Metric}

lemma tends_weyl (h : TendsCAt ∞ (𝓝 p) G (G p) z) (hd : (G p z).det ≠ 0) :
    TendsCAt ∞ (𝓝 p) (fun i => Coord.weyl (G i)) (Coord.weyl (G p)) z :=
  let c := h.christ (k := ∞) le_rfl hd
  (h.prodMk (c.prodMk (tends_parts c))).post (cd_weylAlg hd)

lemma tends_rescaled [Align.EndAPI] {w : ℝ}
    (hz : z ∈ harbor w) (hs : ∀ i, Sails w (G i))
    (h : TendsCAt ∞ (𝓝 p) G (G p) z) :
    TendsCAt ∞ (𝓝 p) (fun i => rescaled (G i)) (rescaled (G p)) z := by
  have hr := radius_harbor hz
  have he := open_harbor.eventually_mem hz
  have eq i y (hy : y ∈ harbor w) :=
    (rescaled_eq_quot (sails_perfect (hs i) hy).regular).symm
  exact (((Align.EndAPI.smooth_v hr).tendsCAt).quot
    (tends_weyl h ((hs p).lorentz hz).det_ne)
    le_rfl (fun _ => v_noncritical hr)
    ((tendsto_snd.eventually he).mono fun a => (hs a.1).weyl)
    (he.mono fun _ => (hs p).weyl)).congr
      ((tendsto_snd.eventually he).mono fun _ => eq _ _)
      (he.mono fun _ => eq p _)

lemma tends_fromEnd {D : Deck} (d : D.Geometry) (hx : x ∈ D.domain)
    (h : TendsCAt ∞ (𝓝 p) G (G p) (D.port x)) :
    TendsCAt ∞ (𝓝 p) (fun i => D.fromEnd (G i)) (D.fromEnd (G p)) x := by
  have hc := (d.port hx).cd
  exact ((cd_radius d hx).pow 2).tendsCAt.smul
    (((hc.tendsCAt.andThen h).prodMk (hc.jacmat le_rfl).tendsCAt).post
      (contDiffAt_id.fst.pull contDiffAt_id.snd))

lemma tends_d [Align.EndAPI] {D : Deck} (d : D.Geometry) {w : ℝ} (hx : x ∈ D.domain)
    (hz : D.port x ∈ harbor w) (hs : ∀ i, Sails w (G i))
    (h : TendsCAt ∞ (𝓝 p) G (G p) (D.port x)) :
    TendsCAt ∞ (𝓝 p) (fun i => (D.rectCap (G i)).d) (D.rectCap (G p)).d x := by
  have hc := (d.port hx).cd
  have ht := hc.tendsCAt.andThen (tends_rescaled hz hs h)
  exact (cd_radius d hx).tendsCAt.smul
    ((ht.prodMk (hc.jacmat le_rfl).tendsCAt).post
      (cd_pull4 contDiffAt_id.fst contDiffAt_id.snd))

end Tends

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Lading
