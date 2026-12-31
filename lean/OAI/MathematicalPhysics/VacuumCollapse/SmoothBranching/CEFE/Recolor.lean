module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.CapAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanInitialAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth

/-!
# Vacuum cap recoloring

Normalize the lifted CEFE fields (on all slices); on the initial slice,
by density and the ADM dictionary the spatial traces agree. Recolor in a
threading for the target cap. The required map and gauge solve a Cartan ODE
along the threads. With connection components on these threads now matched
and Cauchy traces still matched, use local threading-gauge uniqueness.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.Recolor

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open Matrix
open Cartan
section
open SmoothBranching.Extensions

variable {x : V 3} {z : V 4} {c c' : Cap} {k : ℕ∞ω}

lemma tx0 : Tendsto (tx 0) (𝓝 x) (𝓝 (tx 0 x)) :=
  continuousAt_const.tx continuousAt_id

/-! ## Lift -/

structure Lift (u : V 4 → Raw) (c : Cap) (k : ℕ∞ω) (z : V 4) : Prop where
  cd : ContDiffAt ℝ k u z
  exact : Exact u 0 z 0
  made : Made u c z
  sliced : Sliced (c.g z)
  cof : (u z).cof = sliceCoframe (c.g z)
  norm : Normalized (u z).spatial

def field (c : Cap) : V 4 → Raw :=
  gaugeRaw (makeVac c) fun z => fixGauge (makeVac c z).spatial

lemma lift [BridgeAPI] [TransformAPI] [InitialAPI] (hk : 1 ≤ k)
    (hc : c.Vacuum (k+3) z) : Lift (field c) c k z := by
  obtain ⟨hm,he⟩ := makeVac_of_vacuum (hc.of_le (add_le_add_left hk 3))
  let H := fun p => fixGauge (makeVac c p).spatial
  have hg : ∀ᶠ p in 𝓝 z, IsGauge (H p) := .of_forall fun p => (future_fixGauge _).gauge
  have hf : factor (H z) = 1 := factor_fixGauge _
  have hQ : quotientMap (H z) = 1 := parabolic_quotientMap ..
  have kū : k+1+2 ≤ k+3 := by rw [add_assoc]; exact le_rfl
  have h1 : k+1 ≠ 0 := by simp
  have cd : ContDiffAt ℝ (k+1) (makeVac c) z :=
    cd_makeVac (hc.cd_g.of_le kū) (hc.cd_Ω.of_le kū)
      (hc.cd_d.of_le (le_trans le_self_add kū)) hc.sliced
  have s := hc.sliced.self_of_nhds
  have cof : (makeVac c z).cof = sliceCoframe (c.g z) :=
    make_cof (m := fun z => sliceCoframe (c.g z)) s.det_sliceCoframe_pos.ne' _
  have can := canonical_of_cof s cof fun _ =>
    make_lam (Framed.slice (hc.cd_g.of_le (hk.trans le_self_add)) hc.sliced) _ _
  have ca := rawSpCL.contDiff.comp_contDiffAt z cd
  have ch : ContDiffAt ℝ (k+1) H z := (cd_fixGauge can.spacelike).comp (g := fixGauge) z ca
  have dh := ch.differentiableAt h1
  change Lift (gaugeRaw _ H) _ _ _
  refine ⟨cd_gaugeRaw (cd.of_le le_self_add) ch hg.self_of_nhds,
    he.gauge_vac (cd.differentiableAt h1) (ch.of_le (add_le_add_left hk 1)) hg, ?_, s, ?_, ?_⟩
  · constructor
    · rw [gaugeRaw_metric _ dh hg, hf, one_pow, one_smul, hm.metric]
    · rw [gaugeRaw_I, gaugeI_Ω _ hg.self_of_nhds, hf, one_mul, hm.omega]
    · rw [gaugeRaw_d dh hg, hf, one_smul, hm.divided]
  · rw [gaugeRaw_cof _ dh hg, cof, gaugeM, hf, hQ, one_smul, one_mul]
  · obtain ⟨t,x,rfl⟩ : ∃ t x, tx t x = z := ⟨_,_,tx_sp z⟩
    change Normalized (cutSp (gaugeRaw (makeVac c) H) t x)
    rw [cut_gaugeRaw _ dh]
    exact normalized_fixGauge ((cd_cutSp cd).differentiableAt h1) can

variable {u u' : V 4 → Raw}

lemma Lift.time (h : Lift u c k z) : TimeFrame (u z).cof := by
  rw [h.cof]; exact timeFrame_sliceCoframe h.sliced

lemma scale (h : ∀ᶠ p in 𝓝 z, Lift u c k p) : ContinuousAt c.Ω z :=
  (cd_rawIΩ h.self_of_nhds.cd).continuousAt.congr (h.mono fun _ hp => hp.made.omega)

lemma slice [InitialAPI] [SecondAPI] (hk : 2 ≤ k)
    (h : ∀ᶠ p in 𝓝 (tx 0 x), Lift u c k p) (ho : c.Ω (tx 0 x) ≠ 0) :
    cutSp u 0 x = normADM 0 (c.Ω ∘ tx 0) (Coord.sliceData c.physical 0) x := by
  have h₀ := h.self_of_nhds
  have pc : PhysicalCut u 0 0 x :=
    ⟨h₀.cd.of_le hk, h₀.time, by rwa [h₀.made.omega],
      (tx0.eventually h).mono fun _ hp => ⟨_,hp.exact⟩⟩
  have ph : (cap u).physical =ᶠ[𝓝 (tx 0 x)] c.physical :=
    Cap.physical_congr (h.mono fun _ hp => hp.made.metric) (h.mono fun _ hp => hp.made.omega)
  exact (pc.eq_norm_of ((tx0.eventually h).mono fun _ hp => hp.norm)).trans
    (normADM_congr
      ((tx0.eventually h).mono fun _ hp => hp.made.omega)
      ((tx0.eventually ph.eventuallyEq_nhds).mono fun _ hp => Coord.sliceData_congr hp) 0)

lemma data [InitialAPI] [SecondAPI] (hk : 2 ≤ k)
    (h : ∀ᶠ p in 𝓝 (tx 0 x), Lift u c k p)
    (h' : ∀ᶠ p in 𝓝 (tx 0 x), Lift u' c' k p)
    (hd : ∀ᶠ a in 𝓝 x, a ∈ closure {b | c.Ω (tx 0 b) ≠ 0})
    (ho : (c.Ω ∘ tx 0) =ᶠ[𝓝 x] (c'.Ω ∘ tx 0))
    (hm : ∀ᶠ b in 𝓝 x, c.Ω (tx 0 b) ≠ 0 →
       Coord.sliceData c.physical 0 b = Coord.sliceData c'.physical 0 b) :
    cutSp u 0 =ᶠ[𝓝 x] cutSp u' 0 := by
  have eq : ∀ᶠ b in 𝓝 x, c.Ω (tx 0 b) ≠ 0 → cutSp u 0 b = cutSp u' 0 b := by
    filter_upwards [tx0.eventually h.eventually_nhds, tx0.eventually h'.eventually_nhds,
      ho.eventuallyEq_nhds, hm.eventually_nhds] with b hb hb' ho hm hne
    have hne' : c'.Ω (tx 0 b) ≠ 0 := ne_of_eq_of_ne ho.eq_of_nhds.symm hne
    rw [slice hk hb hne, slice hk hb' hne']
    apply normADM_congr ho
    filter_upwards [hm, tx0.eventually ((scale hb).eventually_ne hne)] with _ hm hn using hm hn
  filter_upwards [tx0.eventually h, tx0.eventually h', hd, eq.eventually_nhds]
    with a ha ha' hd eq
  apply tendsto_nhds_unique_of_frequently_eq
    (cd_cutSp ha.cd).continuousAt (cd_cutSp ha'.cd).continuousAt
  exact (mem_closure_iff_frequently.mp hd).mp eq

/-! ## Characteristics -/

/-- Along `(1,v)`, recolor `A` into gauge component `B`. -/
structure March where
  k : ℕ∞ω
  hk : 1 ≤ k
  hk' : k ≠ ω
  v : V 4 → V 3
  A : Conn
  B : V 4 → Mat 6 6

namespace March

variable (m : March)

structure Src (y : V 4) : Prop where
  cd : ContDiffAt ℝ m.k m.A y
  good : Good (m.A y)

structure Dst (z : V 4) : Prop where
  cdv : ContDiffAt ℝ m.k m.v z
  cd : ContDiffAt ℝ m.k m.B z
  skew : Cartan.skew (m.B z)

def base : Set (ℝ × V 3) :=
  {p | tx p.1 p.2 ∈ interior {z | m.Dst z}}

lemma open_base : IsOpen m.base :=
  isOpen_interior.preimage (continuous_fst.tx continuous_snd)

def baseField (p : ℝ × V 3) : V 3 := m.v (tx p.1 p.2)

lemma cd_base : ContDiffOn ℝ m.k m.baseField m.base := by
  intro p hp
  have hd : m.Dst (tx p.1 p.2) := interior_subset hp
  exact (hd.cdv.comp (f := fun p => tx p.1 p.2) p
    (contDiffAt_id.fst.tx contDiffAt_id.snd)).contDiffWithinAt

def line := ode m.base m.baseField

lemma line_good : m.line.Good := ode_good_of_contDiffOn m.open_base (m.cd_base.of_le m.hk)

lemma line_cd : ContDiffOn ℝ m.k m.line.flowMap m.line.flowSet :=
  Evolution.Good.contDiffOn_flowMap m.line_good m.hk m.hk' m.cd_base

def foot (z : V 4) : V 3 :=
  m.line.flow (z 0) (sp z) 0

def Reaches (z : V 4) : Prop := m.line.Lives (z 0) (sp z) 0

lemma cd_time : ContDiffAt ℝ k (fun z => z 0) z :=
  contDiffAt_pi.mp contDiffAt_id 0

lemma cd_foot (hl : m.Reaches z) : ContDiffAt ℝ m.k m.foot z :=
  (m.line_cd.contDiffAt (m.line_good.isOpen_flowSet.mem_nhds hl)).comp
    (f := fun z : V 4 => (z 0,sp z,0)) z
    (cd_time.prodMk (contDiffAt_id.sp.prodMk contDiffAt_const))

lemma ev_reaches (hl : m.Reaches z) : ∀ᶠ p in 𝓝 z, m.Reaches p :=
  ((cd_time (k := 0)).prodMk
    (contDiffAt_id.sp.prodMk (contDiffAt_const (c := (0:ℝ))))).continuousAt
      (m.line_good.isOpen_flowSet.mem_nhds hl)

lemma foot_zero (x : V 3) : m.foot (tx 0 x) = x := by
  simp [foot, Evolution.flow_self]

abbrev State := V 3 × V 4 × Mat 6 6

def region : Set (ℝ × State) :=
  {p | (p.1,p.2.1) ∈ m.base ∧ p.2.2.1 ∈ interior {y | m.Src y}}

lemma open_region : IsOpen m.region :=
  (m.open_base.preimage (continuous_fst.prodMk continuous_snd.fst)).inter
    (isOpen_interior.preimage continuous_snd.snd.fst)

def lifted (p : ℝ × State) : State :=
  let z := tx p.1 p.2.1
  (m.v z, cartanField (m.A p.2.2.1) (m.B z) p.2.2.2)

def reach := ode m.region m.lifted

lemma cd_lifted : ContDiffOn ℝ m.k m.lifted m.region := by
  intro p hp
  have hd : m.Dst (tx p.1 p.2.1) := interior_subset hp.1
  have hs : m.Src p.2.2.1 := interior_subset hp.2
  have cz : ContDiffAt ℝ m.k (fun p : ℝ × State => tx p.1 p.2.1) p :=
    contDiffAt_id.fst.tx contDiffAt_id.snd.fst
  apply ContDiffAt.contDiffWithinAt
  exact (hd.cdv.comp p cz).prodMk
    (cd_cartanField (hs.cd.comp p contDiffAt_id.snd.snd.fst) hs.good.det_coframe
      (hd.cd.comp p cz) contDiffAt_id.snd.snd.snd)

lemma good : m.reach.Good :=
  ode_good_of_contDiffOn m.open_region (m.cd_lifted.of_le m.hk)

lemma cd : ContDiffOn ℝ m.k m.reach.flowMap m.reach.flowSet :=
  Evolution.Good.contDiffOn_flowMap m.good m.hk m.hk' m.cd_lifted

def start (x : V 3) : State := (x,tx 0 x,1)

def path (x : V 3) (t : ℝ) : State :=
  m.reach.flow 0 (start x) t

def life (x : V 3) : Set ℝ := m.reach.life 0 (start x)

lemma init : m.path x 0 = start x := m.reach.flow_self ..

def Y (z : V 4) := (m.path (m.foot z) (z 0)).2.1

def H (z : V 4) := (m.path (m.foot z) (z 0)).2.2

lemma Y_zero (x : V 3) : m.Y (tx 0 x) = tx 0 x := by simp [Y, foot_zero, init, start]

lemma H_zero (x : V 3) : m.H (tx 0 x) = 1 := by simp [H, init, start]

variable {t : ℝ}

lemma path_dom (hl : t ∈ m.life x) : (t,m.path x t) ∈ m.region :=
  m.good.finish hl

lemma life_zero (hl : t ∈ m.life x) : (0:ℝ) ∈ m.life x :=
  m.good.lives_refl (m.good.start hl)

lemma connected : IsPreconnected (m.life x) := m.good.isPreconnected_life _ _

lemma path_deriv (hl : t ∈ m.life x) :
    HasDerivAt (m.path x) (m.lifted (t,m.path x t)) t :=
  Evolution.Good.hasDerivAt m.good hl

def point (x : V 3) (t : ℝ) := tx t (m.path x t).1

lemma point_deriv (hl : t ∈ m.life x) :
    HasDerivAt (m.point x) (tx 1 (m.v (m.point x t))) t :=
  (hasDerivAt_id t).tx (m.path_deriv hl).fst

lemma line_sol : m.line.Sol (fun t => (m.path x t).1) (m.life x) :=
  fun _ hl => ⟨(m.path_dom hl).1, (m.path_deriv hl).hasDerivWithinAt.fst⟩

lemma foot_point (hl : t ∈ m.life x) : m.foot (m.point x t) = x := by
  simpa [foot, point, init, start] using
    m.line_good.eq_of_sol m.connected m.line_sol hl (m.life_zero hl)

lemma point_foot (hr : m.Reaches z) (hl : z 0 ∈ m.life (m.foot z)) :
    m.point (m.foot z) (z 0) = z := by
  have h := m.line_good.eq_of_sol m.connected m.line_sol (m.life_zero hl) hl
  simp only [init, start] at h
  rw [point, ← h, show m.line.flow 0 (m.foot z) (z 0) = sp z from m.line_good.flow_back hr,
    tx_sp]

lemma path_gauge [GaugeAPI] (hl : t ∈ m.life x) : IsGauge (m.path x t).2.2 := by
  have src (r) (hr : r ∈ m.life x) : m.Src (m.path x r).2.1 :=
    interior_subset (m.path_dom hr).2
  have dst (r) (hr : r ∈ m.life x) : m.Dst (m.point x r) :=
    interior_subset (m.path_dom hr).1
  refine isGauge_of_ode m.connected.ordConnected (a := fun r => m.A (m.path x r).2.1)
    (B := fun r => m.B (m.point x r)) (H := fun r => (m.path x r).2.2)
    ?_ ?_ (fun _ hr => (src _ hr).good) (fun _ hr => (dst _ hr).skew) ?_
    (m.life_zero hl) (by simpa [init,start] using isGauge_one) t hl
  · exact fun r hr => ((src r hr).cd.continuousAt.comp
      (f := fun r => (m.path x r).2.1) (m.path_deriv hr).continuousAt.snd.fst).continuousWithinAt
  · exact fun r hr => ((dst r hr).cd.continuousAt.comp
      (m.point_deriv hr).continuousAt).continuousWithinAt
  · exact fun _ hr => (m.path_deriv hr).hasDerivWithinAt.snd.snd

def footArgs (z : V 4) : ℝ × State × ℝ := (0, start (m.foot z), z 0)

lemma cd_footArgs (hr : m.Reaches z) : ContDiffAt ℝ m.k m.footArgs z :=
  contDiffAt_const.prodMk (((m.cd_foot hr).prodMk
    ((contDiffAt_const.tx (m.cd_foot hr)).prodMk contDiffAt_const)).prodMk cd_time)

structure Runs (z : V 4) : Prop where
  cdy : ContDiffAt ℝ m.k m.Y z
  cdh : ContDiffAt ℝ m.k m.H z
  gauge : IsGauge (m.H z)
  deriv : fderiv ℝ m.H z (tx 1 (m.v z)) =
    m.H z * evalOne (m.A (m.Y z)) (fderiv ℝ m.Y z (tx 1 (m.v z))) - m.B z * m.H z

lemma along_deriv (hl : t ∈ m.life x) :
    HasDerivAt (fun r => (m.Y (m.point x r), m.H (m.point x r)))
      (cartanField (m.A (m.path x t).2.1) (m.B (m.point x t)) (m.path x t).2.2) t := by
  have h : HasDerivAt (fun r => (m.path x r).2)
      (cartanField (m.A (m.path x t).2.1) (m.B (m.point x t)) (m.path x t).2.2) t :=
    (m.path_deriv hl).snd
  apply h.congr_of_eventuallyEq
  have op : IsOpen (m.life x) := m.good.isOpen_life _ _
  filter_upwards [op.mem_nhds hl] with r hr
  simp [Y, H, m.foot_point hr, show m.point x r 0 = r from rfl]

lemma runs [GaugeAPI] (hr : m.Reaches z) (hl : z 0 ∈ m.life (m.foot z)) : m.Runs z := by
  have cd : ContDiffAt ℝ m.k (m.reach.flowMap ∘ m.footArgs) z :=
    (m.cd.contDiffAt (m.good.isOpen_flowSet.mem_nhds hl)).comp z (m.cd_footArgs hr)
  have cy : ContDiffAt ℝ m.k m.Y z := cd.snd.fst
  have ch : ContDiffAt ℝ m.k m.H z := cd.snd.snd
  refine ⟨cy,ch,m.path_gauge hl,?_⟩
  have p := m.point_deriv hl
  have d := m.along_deriv hl
  rw [m.point_foot hr hl] at p d
  have hk : m.k ≠ 0 := (lt_of_lt_of_le zero_lt_one m.hk).ne'
  have both := (cy.differentiableAt hk).hasFDerivAt.prodMk (ch.differentiableAt hk).hasFDerivAt
  have d' := both.comp_hasDerivAt_of_eq (z 0) p (m.point_foot hr hl).symm
  have e : (fderiv ℝ m.Y z (tx 1 (m.v z)), fderiv ℝ m.H z (tx 1 (m.v z))) =
      cartanField (m.A (m.Y z)) (m.B z) (m.H z) := d'.unique d
  unfold cartanField at e
  simp only [Prod.mk.injEq] at e
  rw [e.1]; exact e.2

lemma ev_runs [GaugeAPI] (hs : ∀ᶠ p in 𝓝 (tx 0 x), m.Src p)
    (hd : ∀ᶠ p in 𝓝 (tx 0 x), m.Dst p) :
    ∀ᶠ p in 𝓝 (tx 0 x), m.Runs p := by
  have hb : ((0,x) : ℝ × V 3) ∈ m.base := mem_interior_iff_mem_nhds.mpr hd
  have hr : m.Reaches (tx 0 x) := by
    simpa [Reaches] using m.line_good.lives_refl hb
  have hh : m.footArgs (tx 0 x) ∈ m.reach.flowSet := by
    rw [footArgs, foot_zero]
    exact m.good.lives_refl ⟨hb, mem_interior_iff_mem_nhds.mpr hs⟩
  filter_upwards [m.ev_reaches hr, (m.cd_footArgs hr).continuousAt
    (m.good.isOpen_flowSet.mem_nhds hh)] with _ hr hl
  exact m.runs hr hl

end March

/-! ## Comparing in threading gauge -/

variable {Y : V 4 → V 4} {H : V 4 → Mat 6 6}

lemma eval_change (A : Conn) (v : V 4) :
    evalOne (changeGauge A H z) v =
      (H z * evalOne (A z) v - fderiv ℝ H z v) * (H z)⁻¹ := by
  simp only [evalOne, changeGauge, fderiv_apply_eq_sum_pd, Matrix.mul_sum,
    Matrix.mul_smul, ← Finset.sum_sub_distrib, ← smul_sub, Matrix.sum_mul, Matrix.smul_mul]

lemma mat_apply (a : Raw) (v : V 3) :
    (applyT v a.A).mat = evalOne a.conn (tx 1 v) := by
  rw [evalOne, Fin.sum_univ_succ, applyT, sum3_eq]
  change TAlg.matCL _ = _
  simp only [map_add, map_sum, map_smul, tx_zero, tx_succ, one_smul]
  rfl

lemma gauge {v : V 3}
    (dh : DifferentiableAt ℝ H z)
    (hg : ∀ᶠ p in 𝓝 z, IsGauge (H p))
    (d : fderiv ℝ H z (tx 1 v) =
      H z * evalOne (rawConn u (Y z)) (fderiv ℝ Y z (tx 1 v))
      - evalOne (u' z).conn (tx 1 v) * H z) :
    applyT v (u' z).A = applyT v (gaugeRaw (pullRaw u Y) H z).A := by
  apply TAlg.mat_injective
  rw [mat_apply, mat_apply, gaugeRaw_conn _ dh hg, eval_change, pullRaw_conn,
    evalOne_pullback, jacmat_mulVec, d, sub_sub_cancel, mul_assoc,
    mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg.self_of_nhds.det_ne), mul_one]

lemma pull_spatial (a : Raw) (P : Mat 4 4)
    (hp : ∀ (i : Fin 3) j, P j i.succ = (1 : Mat 4 4) j i.succ) :
    (pullRawAt P a).spatial = a.spatial := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · funext i
    change pull₁ P a.A i.succ = a.A i.succ
    simp [pull₁, CEFE.push, sum4_eq, hp, Matrix.one_apply]
  · have e (i j : Fin 3) :
        (pull₂ P a.r).get i.succ j.succ = a.r.get i.succ j.succ := by
      simp [pull₂_get, hp, Matrix.one_apply, sum4_eq]
    funext i
    fin_cases i
    · exact e 1 2
    · exact e 2 0
    · exact e 0 1

lemma paint_cut [InitialAPI] (dy : DifferentiableAt ℝ Y (tx 0 x))
    (dh : DifferentiableAt ℝ H (tx 0 x)) (y0 : ∀ b, Y (tx 0 b) = tx 0 b)
    (h0 : ∀ b, H (tx 0 b) = 1) :
    cutSp (gaugeRaw (pullRaw u Y) H) 0 x = cutSp u 0 x := by
  rw [cut_gaugeRaw _ dh]
  simp only [h0, gaugeSp_one, cutSp, pullRaw, y0]
  apply pull_spatial
  intro i j
  rw [jacmat_apply, ← pd_tx_right dy]
  simp [y0, pd_tx_right', Pi.single_apply, Matrix.one_apply]

lemma paint_unsplit [TransformAPI] (cu : ContDiffAt ℝ 1 u (Y z))
    (he : Exact u 0 (Y z) 0)
    (cy : ContDiffAt ℝ 2 Y z)
    (ch : ContDiffAt ℝ 2 H z)
    (hg : ∀ᶠ p in 𝓝 z, IsGauge (H p)) :
    unsplitAt (gaugeRaw (pullRaw u Y) H) z 0 = 0 := by
  have dp := (cd_pullRaw cu cy).differentiableAt (by decide)
  have p := unsplit_pullRaw (cu.differentiableAt (by decide)) cy 0
  rw [pull₃_zero_current, he.eqn, (linear_pullRes _).map_zero] at p
  rw [← gaugeCurrent_zero (H z), unsplit_gaugeRaw dp ch hg, p,
    (linear_gaugeRes _).map_zero]

lemma paint_made [TransformAPI] (hu : Made u c (Y z))
    (dh : DifferentiableAt ℝ H z)
    (hg : ∀ᶠ p in 𝓝 z, IsGauge (H p))
    (h : u' z = gaugeRaw (pullRaw u Y) H z) :
    Made u' (c.pull Y (factor ∘ H)) z := by
  constructor
  · rw [h, gaugeRaw_metric _ dh hg, pullRaw_metric, hu.metric]
    rfl
  · rw [h, gaugeRaw_I, gaugeI_Ω _ hg.self_of_nhds, pullRaw_I, hu.omega]
    rfl
  · rw [h, gaugeRaw_d dh hg, pullRaw, pullRawAt_d, hu.divided]
    rfl

lemma paint_pos (hu : Lift u c k (Y z)) (hu' : Lift u' c' k z)
    (dh : DifferentiableAt ℝ H z) (hh : H z = 1)
    (hg : ∀ᶠ p in 𝓝 z, IsGauge (H p))
    (h : u' z = gaugeRaw (pullRaw u Y) H z) :
    0 < jacmat Y z 0 0 := by
  have e := hu'.cof
  rw [h, gaugeRaw_cof _ dh hg, pullRaw_cof, hh, gaugeM_one, one_mul, hu.cof] at e
  have e' := congrFun (congrFun e 0) 0
  simp [Matrix.mul_apply, sliceCoframe_zero, Pi.single_apply] at e'
  apply pos_of_mul_pos_right _ hu.sliced.lapse_pos.le
  rw [e']; exact hu'.sliced.lapse_pos

/-! ## Putting it together -/

def velocity (u : V 4 → Raw) (z : V 4) := -sliceShift (u z).metric

def plan (u u' : V 4 → Raw) (hk : 4 ≤ k) (hk' : k ≠ ω) : March where
  k := k
  hk := le_trans (by decide) hk
  hk' := hk'
  v := velocity u'
  A := rawConn u
  B p := evalOne (u' p).conn (tx 1 (velocity u' p))

lemma Lift.cd_velocity (h : Lift u c k z) : ContDiffAt ℝ k (velocity u) z :=
  ((cd_rawmetric h.cd).sliceShift h.time.sliced).neg

structure Stage (k : ℕ∞ω) (u u' : V 4 → Raw) (c c' : Cap)
    (Y : V 4 → V 4) (H : V 4 → Mat 6 6) (z : V 4) : Prop where
  src : Lift u c k (Y z)
  dst : Lift u' c' k z
  cdy : ContDiffAt ℝ k Y z
  cdh : ContDiffAt ℝ k H z
  gauge : ∀ᶠ p in 𝓝 z, IsGauge (H p)
  threaded : applyT (velocity u' z) (u' z).A =
    applyT (velocity u' z) (gaugeRaw (pullRaw u Y) H z).A

lemma stage [GaugeAPI] (hk : 4 ≤ k) (hk' : k ≠ ω)
    (h : ∀ᶠ p in 𝓝 (tx 0 x), Lift u c k p)
    (h' : ∀ᶠ p in 𝓝 (tx 0 x), Lift u' c' k p) :
    let m := plan u u' hk hk'
    ∀ᶠ p in 𝓝 (tx 0 x), Stage k u u' c c' m.Y m.H p := by
  intro m
  have hs : ∀ᶠ p in 𝓝 (tx 0 x), m.Src p :=
    h.mono fun p hp => ⟨cd_rawconn hp.cd, Raw.good_conn hp.time.det⟩
  have hd : ∀ᶠ p in 𝓝 (tx 0 x), m.Dst p :=
    h'.mono fun p hp => ⟨hp.cd_velocity,
      cd_evalOne (cd_rawconn hp.cd) (contDiffAt_const.tx hp.cd_velocity),
      skew_evalOne _ (u' p).skew_conn _⟩
  have hr := m.ev_runs hs hd
  have hy := hr.self_of_nhds.cdy.continuousAt.tendsto
  rw [m.Y_zero] at hy
  have hg : ∀ᶠ p in 𝓝 (tx 0 x), IsGauge (m.H p) := hr.mono fun _ r => r.gauge
  have h0 : k ≠ 0 := (lt_of_lt_of_le (by decide) hk).ne'
  filter_upwards [hr, hy.eventually h, h', hg.eventually_nhds] with p r a b g
  exact ⟨a,b,r.cdy,r.cdh,g, gauge (r.cdh.differentiableAt h0) g r.deriv⟩

lemma same [TransformAPI] [InitialAPI] [CoreAPI] (hk : 4 ≤ k)
    (y0 : ∀ b, Y (tx 0 b) = tx 0 b) (h0 : ∀ b, H (tx 0 b) = 1)
    (hs : ∀ᶠ p in 𝓝 (tx 0 x), Stage k u u' c c' Y H p)
    (data : cutSp u 0 =ᶠ[𝓝 x] cutSp u' 0) :
    u' =ᶠ[𝓝 (tx 0 x)] gaugeRaw (pullRaw u Y) H := by
  have a3 : 3 ≤ k := le_trans (by decide) hk
  have a2 : 2 ≤ k := le_trans (by decide) hk
  have a1 : 1 ≤ k := le_trans (by decide) hk
  have a0 : k ≠ 0 := (lt_of_lt_of_le zero_lt_one a1).ne'
  have s := hs.self_of_nhds
  apply CoreAPI.unique (s.dst.cd.of_le a3) _ (s.dst.cd_velocity.of_le a3)
    s.dst.time.thread (hs.mono fun _ s => s.dst.exact.eqn) _
    (hs.mono fun _ s => s.threaded)
  · filter_upwards [tx0.eventually hs, data] with b s d
    exact d.symm.trans (paint_cut (s.cdy.differentiableAt a0)
      (s.cdh.differentiableAt a0) y0 h0).symm
  · exact cd_gaugeRaw (cd_pullRaw (s.src.cd.of_le a3) (s.cdy.of_le hk))
      (s.cdh.of_le hk) s.gauge.self_of_nhds
  · exact hs.mono fun _ s => paint_unsplit (s.src.cd.of_le a1) s.src.exact
      (s.cdy.of_le a2) (s.cdh.of_le a2) s.gauge

lemma cap_same [TransformAPI] [InitialAPI] [CoreAPI] (hk : 4 ≤ k) {j : ℕ∞ω} (hj : j ≤ k)
    (y0 : ∀ b, Y (tx 0 b) = tx 0 b) (h0 : ∀ b, H (tx 0 b) = 1)
    (hs : ∀ᶠ p in 𝓝 (tx 0 x), Stage k u u' c c' Y H p)
    (data : cutSp u 0 =ᶠ[𝓝 x] cutSp u' 0) :
    let h := factor ∘ H
    ∀ᶠ z in 𝓝 (tx 0 x),
      ContDiffAt ℝ j Y z ∧ 0 < jacmat Y z 0 0 ∧ ContDiffAt ℝ j h z ∧
      (c.pull Y h).g z = c'.g z ∧
      (c.pull Y h).Ω z = c'.Ω z ∧
      (c.pull Y h).d z = c'.d z := by
  have he := same hk y0 h0 hs data
  have s := hs.self_of_nhds
  have a1 : 0+1 ≤ k := le_trans (by decide) hk
  have a0 : k ≠ 0 := (lt_of_lt_of_le (by decide) a1).ne'
  have pos := paint_pos s.src s.dst (s.cdh.differentiableAt a0) (h0 x) s.gauge he.self_of_nhds
  have cp := ((s.cdy.jacmat a1).matrix_elem 0 0).continuousAt
  filter_upwards [hs, he, cp.eventually (lt_mem_nhds pos)] with z s e p
  have m := paint_made s.src.made (s.cdh.differentiableAt a0) s.gauge e
  exact ⟨s.cdy.of_le hj,p,cd_factor (s.cdh.of_le hj) s.gauge.self_of_nhds.factor_ne,
    m.metric.symm.trans s.dst.made.metric,
    m.omega.symm.trans s.dst.made.omega, m.divided.symm.trans s.dst.made.divided⟩

theorem provider [TransformAPI] [InitialAPI] [CoreAPI] [GaugeAPI] [BridgeAPI]
    [SecondAPI] : RecolorAPI where
  recolor := by
    intro k hk hk' B _ c c' h h' hd ho hm
    have hk4 : 4 ≤ k+3 := le_trans (by decide) (add_le_add_left hk 3)
    have hk1 : 1 ≤ k+3 := le_trans (by decide) hk4
    have hkω : k+3 ≠ ω := by
      apply ne_of_lt
      exact lt_of_le_of_lt (add_le_add_left hk' 3) (by decide)
    have hk6 : k+3+3 ≤ k+6 := by rw [add_assoc]; exact le_rfl
    let m := plan (field c) (field c') hk4 hkω
    refine ⟨m.Y,factor ∘ m.H, fun x hx => ⟨Eventually.of_forall fun b => ⟨m.Y_zero _, ?_⟩, ?_⟩⟩
    · rw [Function.comp_apply, m.H_zero, factor_one]
    · have ha := (h x hx).mono fun _ hp => lift hk1 (hp.of_le hk6)
      have hb := (h' x hx).mono fun _ hp => lift hk1 (hp.of_le hk6)
      have he := data (le_trans (by decide) hk4) ha hb (hd x hx) (ho x hx) (hm x hx)
      exact cap_same hk4 (add_le_add_right (by decide) k)
        m.Y_zero m.H_zero (stage hk4 hkω ha hb) he

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CEFE.Recolor.provider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.Recolor
