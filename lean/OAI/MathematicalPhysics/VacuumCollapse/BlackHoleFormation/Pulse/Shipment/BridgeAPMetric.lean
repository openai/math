module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.PhysicalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Ferry.BridgeBasin
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.KBound
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Shipment.BridgeShipment
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.TankBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cone
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Basic

/-!
# The compact AP metric
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Shipment

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

/-!
## AP geometry in the P chart

The AP formula canonically orients a metric, and at scri the
depth differential is nonnegative on its future cone. We collect
a germ form of this and of the AP vacuum criterion: hypotheses in
one spin frame suffice (use a local section).
-/

section
open Kerr Ferry AP
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
sb_fix_matrix

variable {z : V 4} {g m : V 4 → Mat 4 4}

structure Ink (G : Mat 4 4) (z : V 4) : Prop where
  domain : x z < 2
  lor : Lorentz G
  affine : ∃ L : ℝ, 0 < L ∧ ∀ w, bil G (depthVec z) w = -(L * w 0)
  past : x z = 0 → ∀ v, bil G v v < 0 → 0 < v 0 → 0 ≤ fderiv ℝ x z v

structure Color (g : V 4 → Mat 4 4) (z : V 4) : Prop extends Ink (g z) z where
  vacuum : 0 < x z → Coord.ricci (unitMetric (oriented g)) z = 0

lemma Color.congr (h : Color g z) (he : m z = g z) (hp : 0 < x z → m =ᶠ[𝓝 z] g) :
    Color m z := by
  refine ⟨he ▸ h.toInk, fun hz => Eq.trans (Coord.ricci_congr ?_) (h.vacuum hz)⟩
  exact (hp hz).mono fun y hy => congrArg ((x y ^ 2)⁻¹ • ·) hy

lemma oriented_cone_congr (he : g z = m z) :
    (oriented g).cone z = (oriented m).cone z := by
  exact congrArg (fun G => Cone.mk G (fun v => bil G v v < 0 ∧ 0 < v 0)) he

variable [PhysicalAPI]

lemma Ink.good (h : Ink (g z) z) : ((oriented g).cone z).Good := by
  obtain ⟨_, hl, he⟩ := h.affine
  exact (good_oriented h.domain h.lor hl he).1

lemma Ink.incoming (h : Ink (g z) z) : Incoming (oriented g) z := by
  obtain ⟨_, hl, he⟩ := h.affine
  exact ⟨(good_oriented h.domain h.lor hl he).2, h.affine⟩

lemma Ink.weak (h : Ink (g z) z) (hx : x z = 0) : WeakAt (oriented g) x z := by
  refine weak_flat (contDiffAt_x h.domain) (fun v hv => ?_)
    ((dx_inward h.domain).symm ▸ one_ne_zero)
  refine (isClosed_le continuous_const (fderiv ℝ x z).continuous).closure_subset_iff.mpr
    (show {v | ((oriented g).cone z).time v} ⊆ _ from fun w hw => h.past hx w hw.1 hw.2) ?_
  exact h.good.closure_time.symm ▸ hv

lemma color_port (h : ∀ᶠ y in 𝓝 z, Color g y ∧ ContDiffAt ℝ 40 g y) :
    Port (oriented g) z := by
  filter_upwards [h, h.eventually_nhds] with y hy he
  exact ⟨hy.1.good, cont_oriented hy.1.domain (he.mono fun _ h => h.1.good)
    hy.2.continuousAt, hy.2.of_le (by decide), fun hx => ⟨hy.2, hy.1.vacuum hx⟩⟩

variable {p : Pt}

lemma ink_gmat {l : ℝ} {s : State} (hu : p.u ≠ 0) (hw : p.w < 2)
    (hg : s.Good p.w l) : Ink (gmat l s p) (event p) := by
  have he := x_event hu hw
  refine ⟨he.trans_lt hw, lorentz_gmat hu hw hg, ⟨l, hg.1, bil_gmat_depthVec _ _ hu hw⟩,
    fun hx v hhv hv => ?_⟩
  have h : xval s p v = fderiv ℝ x (event p) v := by
    rw [xval, vrow_polar hu hw, he.symm.trans hx]
    simp [pair, State.x, X]
  rw [bil_gmat, gval, h, mul_comm (zval s p v), ← Complex.normSq_eq_conj_mul_self,
      Complex.ofReal_re] at hhv
  have he' : 0 ≤ yval l v * fderiv ℝ x (event p) v := by
    linarith only [hhv, Complex.normSq_nonneg (zval s p v)]
  exact nonneg_of_mul_nonneg_right he' (mul_pos hg.1 hv)

/-- Equations and high finite regularity in one frame. -/
structure Tinted (l : Pt → ℝ) (u : Pt → State) (p : Pt) : Prop where
  valid : p.u ≠ 0
  domain : p.w < 2
  full : FullAt 1 l u p
  lapse : ContDiffAt ℝ ∞ l p
  field : ContDiffAt ℝ 40 u p

variable {l : Pt → ℝ} {u : Pt → State}

/-- Local AP ⇒ geometry in P. -/
lemma Tinted.color (h : Tinted l u p)
    (hp : 0 < p.w → ∀ᶠ q in 𝓝 p, Tinted l u q) (hl : IsInv l) (hu : IsEquiv u) :
    Color (cg l u) (event p) := by
  refine ⟨?_, fun hx => ?_⟩
  · rw [cg_event h.valid h.domain (hl _ h.valid) (hu _ h.valid)]
    exact ink_gmat h.valid h.domain h.full.good
  · have he : unitMetric (oriented (cg l u)) = pg l u := by
      funext z; rw [pg, inv_pow]; rfl
    rw [x_event h.valid h.domain] at hx
    rw [he]
    exact ricci_pg h.valid h.domain hx.ne' (h.lapse.of_le (by decide))
      (h.field.of_le (by decide))
      ((hp hx).mono fun _ h => ⟨hl _ h.valid, hu _ h.valid, h.full⟩)

/-- Transfer openness from a spin frame to events. -/
lemma event_open (hu : p.u ≠ 0) (hw : p.w < 2) {P : V 4 → Prop}
    (h : ∀ᶠ q in 𝓝 p, P (event q)) :
    ∀ᶠ z in 𝓝 (event p), P z := by
  obtain ⟨f, c, e, he⟩ := event_section hu hw
  filter_upwards [he, (e ▸ c.continuousAt.tendsto).eventually h] with z hz h
  exact hz ▸ h

omit [PhysicalAPI] in
section
lemma cont_v : ContinuousAt Pt.v p := continuous_fst.fst.continuousAt
lemma cont_w : ContinuousAt Pt.w p := continuous_fst.snd.continuousAt
lemma cont_u : ContinuousAt Pt.u p := continuous_snd.continuousAt

lemma valid_near (hu : p.u ≠ 0) : ∀ᶠ q in 𝓝 p, q.u ≠ 0 := cont_u.eventually_ne hu

lemma parameters_near (hu : p.u ≠ 0) (hw : p.w < 2) :
    ∀ᶠ q in 𝓝 p, q.u ≠ 0 ∧ q.w < 2 :=
  (valid_near hu).and (cont_w.eventually (eventually_lt_nhds hw))
end

lemma cont_event (hu : p.u ≠ 0) : ContinuousAt event p :=
  (cd_event (k := 0) hu).continuousAt

omit [PhysicalAPI] in
@[elab_without_expected_type]
lemma cd_then {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {x : E} {k : ℕ∞ω}
    {f : E → F} {g : F → G} (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g (f x)) :
    ContDiffAt ℝ k (g ∘ f) x :=
  hg.comp x hf

lemma joint_cg_cd {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {a : P} {u : P → Pt → State}
    (hu : p.u ≠ 0) (hw : p.w < 2)
    (hl : IsInv l) (he : ∀ᶠ b in 𝓝 a, IsEquiv (u b))
    (hc : ContDiffAt ℝ ∞ l p) (hd : ContDiffAt ℝ 40 (Function.uncurry u) (a, p)) :
    ContDiffAt ℝ 40 (fun y => cg l (u y.1) y.2) (a, event p) := by
  let g (q : P × Pt) := gmat (l q.2) (u q.1 q.2) q.2
  have hg : ContDiffAt ℝ 40 g (a, p) :=
    cd_then (((hc.of_le (by decide)).comp (a, p) contDiffAt_snd).prodMk (hd.prodMk contDiffAt_snd))
      (cd_gmat _ _ hu hw)
  obtain ⟨f, cf, ef, hf⟩ := event_section hu hw
  have c : ContDiffAt ℝ 40 (fun y : P × V 4 => (y.1, f y.2)) (a, event p) :=
    contDiffAt_fst.prodMk ((cf.of_le (by decide)).comp (a, event p) contDiffAt_snd)
  rw [← ef] at hg
  refine (cd_then c hg).congr_of_eventuallyEq ?_
  have near := (ef ▸ cf.continuousAt.tendsto).eventually (parameters_near hu hw)
  filter_upwards [continuousAt_snd.eventually hf, continuousAt_snd.eventually near,
    continuousAt_fst.eventually he] with y e v he
  dsimp only [g, Function.comp_apply]
  exact (congrArg _ e.symm).trans (cg_event v.1 v.2 (hl _ v.1) (he _ v.1))

end

/-!
## Uniformity up to compact sets

Near the early P part, including through the departure cut, we
can use local representatives smooth jointly with parameters.
This technique serves both the uniform curvature bound and
joint regularity at positive depth. Agreement of representatives
is only needed at nonnegative depth.
-/

section
open Kerr Ferry AP
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
sb_fix_matrix

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {g : P → V 4 → Mat 4 4} {p : P} {z : V 4}

def Livery (g : P → V 4 → Mat 4 4) (p : P) (z : V 4) : Prop :=
  ∃ m : P → V 4 → Mat 4 4, ContDiffAt ℝ 40 (Function.uncurry m) (p, z) ∧
    ∀ᶠ q in 𝓝 (p, z), 0 ≤ x q.2 → g q.1 q.2 = m q.1 q.2 ∧ Color (m q.1) q.2

namespace Livery
open SmoothBranching.Extensions

lemma positive (h : Livery g p z) (hx : 0 < x z) :
    ∀ᶠ q in 𝓝 (p, z), ContDiffAt ℝ 40 (Function.uncurry g) q ∧ Color (g q.1) q.2 := by
  obtain ⟨m, c, h⟩ := h
  have he : ∀ᶠ q in 𝓝 (p, z), g q.1 q.2 = m q.1 q.2 ∧ Color (m q.1) q.2 := by
    filter_upwards [h, (continuous_x.comp continuous_snd).continuousAt.eventually
      (eventually_ge_nhds hx)] with q h hx
    exact h hx
  filter_upwards [c.eventually (by decide), he.eventually_nhds] with q c h
  exact ⟨c.congr_of_eventuallyEq (h.mono fun _ h => h.1),
    h.self_of_nhds.2.congr h.self_of_nhds.1 fun _ =>
      (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (h.mono fun _ h => h.1)⟩

lemma port [PhysicalAPI] (h : Livery g p z) (hx : 0 < x z) :
    Port (oriented (g p)) z := by
  apply color_port
  filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (h.positive hx)]
    with y hy
  exact ⟨hy.2, cd_then (contDiffAt_const.prodMk contDiffAt_id) hy.1⟩

lemma incoming [PhysicalAPI] (h : Livery g p z) (hx : 0 < x z) :
    Incoming (oriented (g p)) z :=
  (h.positive hx).self_of_nhds.2.incoming

omit [NormedSpace ℝ P] in
private lemma bounded {f : P × V 4 → ℝ} (h : ContinuousAt f (p, z)) :
    ∀ᶠ t in (atTop : Filter ℝ) ×ˢ 𝓝 (p, z), f t.2 ≤ t.1 := by
  obtain ⟨R, hR⟩ := exists_gt (f (p, z))
  filter_upwards [tendsto_fst.eventually (eventually_ge_atTop R),
    tendsto_snd.eventually (h.eventually (eventually_le_nhds hR))] with t ht h
  exact h.trans ht

private lemma cd_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : P → V 4 → E} {n k : ℕ∞ω} (hk : k + 1 ≤ n)
    (h : ContDiffAt ℝ n (Function.uncurry m) (p, z)) :
    ContDiffAt ℝ k (Function.uncurry (fun p => fderiv ℝ (m p))) (p, z) := by
  apply ContDiffAt.fderiv (f := fun q => m q.1) _ contDiffAt_snd hk
  exact cd_then (x := ((p, z), z)) (contDiffAt_fst.fst.prodMk contDiffAt_snd) h

variable [KBoundAPI]

private lemma local_bound (h : Livery g p z) (hx : 0 ≤ x z) :
    ∃ C, ∀ᶠ q in 𝓝 (p, z), 0 < x q.2 →
      |Coord.K (unitMetric (oriented (g q.1))) q.2| ≤ C := by
  obtain ⟨m, c, h⟩ := h
  have c₁ := cd_deriv (k := 1) (by decide) c
  have c₂ := cd_deriv (k := 0) (by decide) c₁
  have lor := (h.self_of_nhds hx).2
  have cx := contDiffAt_x (k := 2) lor.domain
  have x₁ := cx.fderiv_right (m := 1) (by decide)
  have x₂ := x₁.fderiv_right (m := 0) (by decide)
  have cx' : ContinuousAt (fun q : P × V 4 => x q.2) (p, z) :=
    (continuous_x.comp continuous_snd).continuousAt
  have ev := (bounded c.continuousAt.norm).and <|
    (bounded (c.continuousAt.matrix_inv lor.lor.det_ne).norm).and <|
    (bounded (cx'.mul c₁.continuousAt.norm)).and <|
    (bounded ((cx'.pow 2).mul c₂.continuousAt.norm)).and <|
    (bounded (p := p) (x₁.continuousAt.norm.comp continuousAt_snd)).and
      (bounded (cx'.mul (x₂.continuousAt.norm.comp continuousAt_snd)))
  obtain ⟨M, b⟩ := ev.curry.exists
  obtain ⟨C, hC⟩ := K_bound M
  refine ⟨C, ?_⟩
  filter_upwards [b, h.eventually_nhds, c.eventually (by decide)] with q hb h c
  intro hx
  have he : ∀ᶠ y in 𝓝 q.2, g q.1 y = m q.1 y ∧ Color (m q.1) y := by
    filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually h,
      continuous_x.continuousAt.eventually (eventually_ge_nhds hx)] with y h hx
    exact h hx
  have a := he.self_of_nhds.2
  have eq : (oriented (g q.1)).cone =ᶠ[𝓝 q.2] (oriented (m q.1)).cone :=
    he.mono fun _ h => oriented_cone_congr h.1
  refine (congrArg abs (K_congr (eq_unitMetric eq))).trans_le ?_
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hb
  exact hC ⟨(cd_then (contDiffAt_const.prodMk contDiffAt_id) c).of_le (by decide),
      he.mono fun _ h => h.2.lor.isSymm, a.lor.det_ne⟩
    (contDiffAt_x a.domain) hx h₁ h₂ h₃ h₄ h₅ h₆

lemma uniform {K : Set (P × V 4)} (hc : IsCompact K)
    (h : ∀ q ∈ K, 0 ≤ x q.2 ∧ Livery g q.1 q.2) :
    ∃ C, ∀ q ∈ K, 0 < x q.2 → |Coord.K (unitMetric (oriented (g q.1))) q.2| ≤ C := by
  refine (eventually_forall_compact (l := atTop) hc ?_).exists
  intro q hq
  obtain ⟨hx, hl⟩ := h q hq
  obtain ⟨C, b⟩ := hl.local_bound hx
  filter_upwards [tendsto_fst.eventually (eventually_ge_atTop C),
    tendsto_snd.eventually b] with y hy b
  exact fun h => (b h).trans hy

end Livery

end

/-!
## Compact metric

We produce the static compact formula on the P side. Through
the starting cut use the old geometry. Agreement on the slightly
later side of this cut, for nonnegative depths, will come from
characteristic uniqueness in AP.
-/

open Kerr Ferry AP AP.Scri
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
sb_fix_matrix

variable (s : Shipment)

/-- Metric from the tank at or after the starting slice. -/
def inside (p : Param) := cg (lapse s.t.L) (s.c p).u

/-- Use the old geometry just before the starting slice. -/
def old := cg (lapse s.t.L) s.e.u

def skin (p : Param) (z : V 4) :=
  if s.t.a ≤ z 0 then s.inside p z else s.old z

abbrev tub := s.t.box s.Z

abbrev primed (p : Param) := s.t.LoadAt 40 s.e.inlet s.c s.tub p

variable {s} {p : Param} {z : V 4} {q : Pt}

lemma skin_eq (hz : s.t.a ≤ z 0) : s.skin p z = s.inside p z := ite_eq_left hz

lemma tinted (r : s.primed p) (h : q ∈ s.tub.set) :
    Tinted (lapse s.t.L) (s.c p).u q where
  valid := h.2.2
  domain := h.2.1.2.trans_lt (r.top_bound h.1)
  full := r.slab.full _ h
  lapse := r.slab.live.cd_lapse h.1.1 h.2.2
  field := r.slab.cd _ h

lemma lapse_one {L : Tilt} (h : L q.v = level q.v) : lapse L q = 1 :=
  congrArg (fun b => aim b (n q.u)) h |>.trans (lapse_level q)

lemma cg_one {L : Tilt} {u : Pt → State} (h : L (z 0) = level (z 0)) :
    cg (lapse L) u z = cg 1 u z :=
  congrArg (fun a => gmat a _ _) (lapse_one (q := liftPt z) h)

lemma lapse_eq_one {L : Tilt} (h : L =ᶠ[𝓝 q.v] level) : lapse L =ᶠ[𝓝 q] 1 :=
  (cont_v.eventually h).mono fun _ => lapse_one

def atrium (s : Shipment) : Set (V 4) :=
  {z | z 0 ∈ Ioo s.t.a s.Z ∧ x z < s.t.W (z 0)}

lemma atrium_lt (r : s.primed p) (h : z ∈ s.atrium) : x z < 2 :=
  h.2.trans (r.top_bound (Ioo_subset_Icc_self h.1))

lemma atrium_tinted [PhysicalAPI] (r : s.primed p) (h : event q ∈ s.atrium)
    (hw : q.w ∈ Ico 0 2) (hu : q.u ≠ 0) :
    Tinted (lapse s.t.L) (s.c p).u q :=
  tinted r ⟨Ioo_subset_Icc_self h.1, ⟨hw.1, ((x_event hu hw.2).symm.trans_lt h.2).le⟩, hu⟩

lemma atrium_mem [PhysicalAPI] (r : s.primed p) (h : z ∈ s.atrium) (hx : 0 ≤ x z) :
    liftPt z ∈ s.tub.set :=
  ⟨Ioo_subset_Icc_self h.1, ⟨hx, h.2.le⟩, liftPt_ne (atrium_lt r h)⟩

lemma inside_affine [PhysicalAPI] (hz : x z < 2) (e : s.t.L (z 0) = level (z 0)) (w) :
    bil (s.inside p z) (depthVec z) w = -(w 0) := by
  rw [inside, cg_one e]
  simpa only [event_liftPt hz, cg, Pi.one_apply, one_mul] using
    bil_gmat_depthVec 1 ((s.c p).u (liftPt z)) (liftPt_ne hz) hz w

namespace Good

variable (gs : s.Good)
include gs

lemma neg : s.t.a < 0 := gs.runs.neg

lemma aZ : s.t.a < s.Z := gs.runs.good.time

lemma big : 10 < s.Z := by unfold Z; linarith only [gs.size]

lemma near (hp : p ∈ params) : ∀ᶠ p in 𝓝 p, s.primed p :=
  nhds_le_nhdsSet hp gs.runs.near

lemma ready (hp : p ∈ params) : s.primed p := gs.runs.at hp

lemma live (hp : p ∈ params) : Live s.t.L (s.c p).S (Ici s.t.a) :=
  (gs.ready hp).slab.live

lemma even {v : ℝ} (hv : 0 < v) : s.t.L =ᶠ[𝓝 v] level :=
  (eventually_gt_nhds hv).mono fun _ h => gs.runs.flat_end h

lemma depth {v} (hv : v ∈ Icc s.t.a s.Z) : 0 < s.t.W v := gs.runs.good.depth _ hv

lemma atrium_open : IsOpen s.atrium := by
  refine isOpen_iff_mem_nhds.mpr fun z h => ?_
  have c := (continuous_apply 0).continuousAt (x := z)
  have d := (gs.runs.good.cd_top _ (Ioo_subset_Icc_self h.1)).self_of_nhds.continuousAt
  exact inter_mem (c (isOpen_Ioo.mem_nhds h.1))
    (continuous_x.continuousAt.eventually_lt (d.tendsto.comp c.tendsto) h.2)

end Good

lemma open_color [PhysicalAPI] {l : Pt → ℝ} {u : Pt → State}
    (hl : IsInv l) (hu : IsEquiv u) (h : ∀ᶠ y in 𝓝 z, ∀ q : Pt,
      event q = y → q.w ∈ Ico 0 2 → q.u ≠ 0 → Tinted l u q)
    (hx : x z ∈ Ico 0 2) : Color (cg l u) z := by
  have he := event_liftPt hx.2
  have t := h.self_of_nhds _ he hx (liftPt_ne hx.2)
  have hc : Tendsto event (𝓝 (liftPt z)) (𝓝 z) :=
    by simpa only [he] using (cont_event t.valid).tendsto
  rw [← he]
  refine t.color (fun hw => ?_) hl hu
  filter_upwards [hc.eventually h, parameters_near t.valid t.domain,
    cont_w.eventually (eventually_ge_nhds hw)] with q h hq hw
  exact h q rfl ⟨hw, hq.2⟩ hq.1

lemma Good.inside_color [PhysicalAPI] (gs : s.Good) (r : s.primed p)
    (h : z ∈ s.atrium) (hx : 0 ≤ x z) : Color (s.inside p) z := by
  refine open_color (isInv_lapse _) r.slab.equiv ?_ ⟨hx, atrium_lt r h⟩
  filter_upwards [gs.atrium_open.mem_nhds h] with y hy q e
  exact atrium_tinted r (e ▸ hy)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Shipment
