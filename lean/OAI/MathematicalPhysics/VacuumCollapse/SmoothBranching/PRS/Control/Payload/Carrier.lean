module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Payload.Pierce
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Payload.Ports
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Stage.Setup
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlOpticPrismField
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlBankSpot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar.SolveJoint
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Payload.Sender
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Site.ControlOpticPlotFacts
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.PrismAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shard.Adj

/-!
# Pinned channel in the exchange

Converting macro corrections between chamber and Cartesian coordinates,
with confinement, twist, price, and the wave equation. Here the response
is pinned; in particular all sources are in the region of the affine
coordinate change in field space.

This is the mediator for pinned jobs in PRS III.E and IV.C. On
the one hand we use the zoom conversion (`View`) for the interior
receipt; on the other, we need a return to the exterior. For the return
we will match forces, waves, accelerations and emission densities,
including on all echoes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Payload

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false
set_option maxHeartbeats 50000

noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

open Filter Set Matrix Cyl Optic Replay Ultra WJ Shard
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

section

/-! ## Pin conversions -/

variable (s : Site) (c : Bool) (z : ℂ)

/-- Transmit force to chamber. -/
def transmit (f : Duo Fabric) : CF :=
  Cx.pair (s.ch c (f false)) (s.ch c (f true))

lemma transmit_probe (f : Duo Fabric) (b : Bool) :
    transmit s c f (probe b) = s.ch c (f b) := by
  cases b
  · exact Cx.pair_re ..
  · exact Cx.pair_im ..

lemma transmit_zero : transmit s c 0 = 0 :=
  Cx.ext_pair ((transmit_probe s c 0 false).trans (map_zero _))
    ((transmit_probe s c 0 true).trans (map_zero _))

/-- Field returned. -/
def takeback (F : CF) : Duo Fabric :=
  fun b => s.back c (F (probe b))

/-- Convert residual into stress tape to erase it. -/
def erase (F : CF) : Duo Fabric :=
  fun b x => -(s.mint.back 0 x *ᵥ takeback s c F b x)

/-- Pin support constraint including puncture. -/
def Keeps (f : Fabric) : Prop := Function.support f ⊆ zone c 0.12

structure Tinted (f : Duo Fabric) : Prop where
  keeps (b) : Keeps c (f b)
  twist : Twist s z X f

variable {s c z}

lemma Keeps.off {f : Fabric} (h : Keeps c f) {x}
    (hx : x ∉ zone c 0.12) : f x = 0 :=
  of_not_not fun hn => hx (h hn)

lemma Keeps.sleep {f : Fabric} (h : Keeps c f) {x} (hx : x ∈ X)
    (hne : x ∉ zone c 0.12) : f =ᶠ[𝓝 x] 0 := by
  filter_upwards [(isOpen_diff_zone c 0.12).mem_nhds ⟨hx, hne⟩] with y hy using h.off hy.2

lemma takeback_keeps {F : CF} (h : Interlace s.period z F) (b) :
    Keeps c (takeback s c F b) :=
  s.back_support c (getAt_putAt c) _ (h.support _)

lemma erase_zero {F : CF} {b x} (he : takeback s c F b x = 0) : erase s c F b x = 0 := by
  rw [erase, he, mulVec_zero, neg_zero]

lemma off {f : Fabric} (h : Confined f) {y}
    (hy : ¬rad (sp y) ≤ 0.12) : f y = 0 :=
  of_not_not fun hn => hy (h _ hn)

lemma sleep {f : Fabric} (h : Confined f) {y}
    (hy : ¬rad (sp y) ≤ 0.12) : f =ᶠ[𝓝 y] 0 := by
  have hc : Continuous fun y : V 4 => rad (sp y) := continuous_rad.comp continuous_sp
  filter_upwards [hc.continuousAt (Ioi_mem_nhds (not_le.mp hy))] with v hv
  exact off h (not_le.mpr hv)

abbrev Op := V 4 → LC (Fin 10) ℝ

lemma act_confined (P : Op) {f : Fabric} (h : Confined f) : Confined (act P f) := by
  intro y
  contrapose!
  intro hy
  rw [act_congr rfl (sleep h (not_le.mpr hy)), act_zero]; rfl

/-- Ordinary hypotheses throughout the conversion. -/
structure Clock (s : Site) : Prop where
  dom : s.mint.Domain
  echo : s.mint.Echo s.ticks

namespace Clock
open SmoothBranching.Extensions

variable [Bank.API] (h : Clock s)
include h

omit [Bank.API] in
lemma here {y} (hy : rad (sp y) ≤ 0.12) : s.mint.Here c y :=
  ⟨h.dom, le_trans hy (by norm_num)⟩

lemma det (y) (hy : rad (sp y) ≤ 0.12) : (s.mint.T c y).det ≠ 0 :=
  (h.here hy).laws.T_det

lemma via {y} (hy : rad (sp y) ≤ 0.12) : s.mint.via c y = (s.mint.T c y)⁻¹ := by
  let a := (h.here (c := c) hy).laws
  rw [a.via_eq, Bank.Mint.D, a.ratio_core (le_trans hy (by norm_num)) a.sound, one_smul]

lemma T_shift {y} (hy : rad (sp y) ≤ 0.12) :
    s.mint.T c (y + tx s.period 0) = s.mint.T c y := by
  have hy' : rad (sp (y + tx s.period 0)) ≤ 0.12 := by rwa [sp_add, sp_tx, add_zero]
  rw [← (h.here hy).laws.link_zero, ← (h.here hy').laws.link_zero, Site.period,
    h.echo.echoes.frame]

lemma ch_back {f : Fabric} (hf : Confined f) : s.ch c (s.back c f) = f :=
  s.ch_back c (getAt_putAt c) h.det _ hf

lemma back_ch {f : Fabric} (hf : Keeps c f) : s.back c (s.ch c f) = f :=
  s.back_ch c (getAt_putAt c) h.det _ hf

lemma back_ch_put {f : Fabric} (hf : Confined f) (y) :
    s.mint.T c y *ᵥ s.back c f (putAt c y) = f y := by
  rw [← s.ch_put c (getAt_putAt c) _ (s.back_support c (getAt_putAt c) _ hf), h.ch_back hf]

lemma transmit_interlace {f : Duo Fabric} (hf : Tinted s c z f)
    (cd : ∀ b, ∀ x ∈ X, ContDiffAt ℝ ∞ (f b) x) :
    Interlace s.period z (transmit s c f) := by
  have conf (b) : Confined (s.ch c (f b)) := s.ch_confined _ (getAt_putAt _) _ (hf.keeps _)
  have off' (v y) (hy : ¬rad (sp y) ≤ 0.12) : transmit s c f v y = 0 := by
    rw [transmit, Cx.pair_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, off (conf _) hy,
      off (conf _) hy, smul_zero, smul_zero, sub_zero]
  refine ⟨?_, fun v y hn => of_not_not fun hy => hn (off' v _ hy), ?_⟩
  · intro v
    rw [transmit, Cx.pair_apply]
    have cg (b) : ContDiff ℝ ∞ (s.ch c (f b)) := by
      refine contDiff_iff_contDiffAt.mpr fun y => ?_
      by_cases hy : rad (sp y) ≤ 0.12
      · rw [funext (s.ch_put c (getAt_putAt c) _ (hf.keeps b))]
        exact (h.here hy).laws.T_cd.matrix_mulVec
          ((cd _ _ (putAt_ne _ _)).comp y (contDiff_putAt c).contDiffAt)
      · exact contDiffAt_const.congr_of_eventuallyEq (sleep (conf _) hy)
    exact (contDiff_const.smul (cg _)).sub (contDiff_const.smul (cg _))
  · intro v y
    by_cases hy : rad (sp y) ≤ 0.12
    · have e (b) :
          transmit s c f (probe b) (y + tx s.period 0) = transmit s c f (probe b * z) y := by
        rw [transmit_probe, transmit, Cx.pair_apply]
        simp only [Pi.sub_apply, Pi.smul_apply, s.ch_put c (getAt_putAt c) _ (hf.keeps _)]
        rw [h.T_shift hy, Site.period, putAt_dy, hf.twist _ (putAt_ne _ _), rotate,
          mulVec_sub, mulVec_smul, mulVec_smul]
      let a := Cx.map (LinearMap.proj (y + tx s.period 0)) (transmit s c f)
      let b := Cx.map (LinearMap.proj y) (z • transmit s c f)
      have eq : a = b := Cx.ext_pair (e false) (e true)
      exact DFunLike.congr_fun eq v
    · rw [off' _ y hy, off' _ _ (by rwa [sp_add, sp_tx, add_zero])]

lemma takeback_tinted {F : CF} (hf : Interlace s.period z F) :
    Tinted s c z (takeback s c F) := by
  have hk : ∀ b, Keeps c (takeback s c F b) := takeback_keeps hf
  refine ⟨hk, fun x _ b => ?_⟩
  by_cases hx : x ∈ zone c 0.12
  · obtain ⟨y, hy, rfl⟩ := hx
    rw [takeback, ← putAt_dy]
    simp only [rotate, takeback, s.back_put c (getAt_putAt c) _ (hf.support _)]
    change (s.mint.T c (y + tx s.period 0))⁻¹ *ᵥ F (probe b) (y + tx s.period 0) = _
    rw [h.T_shift hy, hf.twist, F.formula (probe b * z),
      Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, mulVec_sub, mulVec_smul, mulVec_smul]
    rfl
  · rw [(hk _).off (dy_mem_zone.not.mpr hx), rotate,
      (hk _).off hx, (hk _).off hx, smul_zero, smul_zero, sub_zero]

lemma erase_tinted {F : CF} (hf : Interlace s.period z F) :
    Tinted s c z (erase s c F) := by
  let hk := h.takeback_tinted (c := c) hf
  have hb : Echo s.ticks (s.mint.back 0) := by
    let f := fun p : Bank.Cell × Bank.Charge => Bank.backing p.1 p.2 0
    refine ((h.echo.echoes.cell.prodMk (Bank.charge_echo _)).post f).congr ?_
    intro x hx
    rw [Bank.Mint.back, puncture, indicator_of_mem (show x ∈ ({0}ᶜ : Set (V 4)) from hx)]
    rfl
  refine ⟨fun b x hn => hk.keeps _ (fun he => hn (erase_zero he)), fun x hx b => ?_⟩
  rw [erase, hb x, hk.twist _ hx]
  simp only [rotate, mulVec_sub, mulVec_smul, erase, smul_neg, neg_sub_neg, neg_sub]

lemma back_cd {f : Fabric} (hf : Confined f) (cd : ContDiff ℝ ∞ f) {x} (hx : x ∈ X) :
    ContDiffAt ℝ ∞ (s.back c f) x := by
  by_cases hz : x ∈ zone c 0.12
  · obtain ⟨y, hy, rfl⟩ := hz
    have hd : ContDiffAt ℝ ∞ (fun z => (s.mint.T c z)⁻¹ *ᵥ f z)
        (getAt c (putAt c y)) := by
      rw [getAt_putAt]
      exact ((h.here hy).laws.T_cd.matrix_inv (h.det _ hy)).matrix_mulVec cd.contDiffAt
    refine (hd.comp _ (contDiffAt_getAt (putAt_mem ..))).congr_of_eventuallyEq ?_
    filter_upwards [zone_nhds (putAt_mem_zone.mpr hy) (by norm_num : (0.12 : ℝ) < 0.121)]
      with z hz
    rw [Site.back_apply, ite_eq_left hz]
    rfl
  · have hk : Keeps c (s.back c f) := s.back_support c (getAt_putAt c) _ hf
    exact contDiffAt_const.congr_of_eventuallyEq (hk.sleep hx hz)

/-- Exact intertwining for confined waves, for any extension P. -/
lemma lin_back {f : Fabric} (hf : Confined f) (cd : ContDiff ℝ ∞ f) {P : Op}
    (hP : ∀ y, rad (sp y) ≤ 0.12 → P y = s.mint.lc c y) {x} (hx : x ∈ X) :
    s.Lin (s.back c f) 0 0 x = s.back c (act P f) x := by
  have hu := h.back_cd (c := c) hf cd hx
  rw [Site.Lin, neg_zero]
  by_cases hz : x ∈ zone c 0.12
  · obtain ⟨y, hy, rfl⟩ := hz
    let a := (h.here (c := c) hy).laws
    rw [a.baseLin_zero hu, a.lc (hu.comp y (contDiff_putAt c).contDiffAt),
      h.via hy, s.back_put c (getAt_putAt c) _ (act_confined _ hf)]
    simp only [Function.comp_apply, h.back_ch_put hf, act, hP _ hy]
  · have hk : Keeps c (s.back c f) := s.back_support c (getAt_putAt c) _ hf
    have hk' : Keeps c (s.back c (act P f)) :=
      s.back_support c (getAt_putAt c) _ (act_confined _ hf)
    obtain ⟨d, y, hy, rfl⟩ := zone_cover hx
    have hh : s.mint.Here d y := ⟨h.dom, le_trans hy (by norm_num)⟩
    rw [hk'.off hz, hh.laws.baseLin_zero hu]
    have he : s.back c f ∘ putAt d =ᶠ[𝓝 y] 0 :=
      (hk.sleep hx hz).comp_tendsto (contDiff_putAt d).continuous.continuousAt
    exact (act_congr (p := s.mint.localOp d) rfl he).trans (congrFun (act_zero _) _)

lemma lin_erase (g : Fabric) (F : CF) (b) {x} (hx : x ∈ X) :
    s.Lin g 0 (erase s c F b) x = s.Lin g 0 0 x - takeback s c F b x := by
  have hd : (s.mint.back 0 x).det ≠ 0 := by
    obtain ⟨d, y, hy, rfl⟩ := zone_cover hx
    have hh : s.mint.Here d y := ⟨h.dom, le_trans hy (by norm_num)⟩
    exact hh.laws.back_det (u := 0) hh.laws.sound
  have hn : x ∈ ({0}ᶜ : Set (V 4)) := hx
  simp only [Site.Lin, Bank.Mint.baseLin, puncture, indicator_of_mem hn, Pi.neg_apply, erase,
    Pi.zero_apply, neg_neg, neg_zero, sub_zero]
  rw [mulVec_sub, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd), one_mulVec]

lemma lc_shift (c : Bool) (y) : s.mint.lc c (y + tx s.period 0) = s.mint.lc c y := by
  let a := fun x => (s.mint.par c x).canon
  let b := s.mint.base c
  have ha : a (y + tx s.period 0) = a y :=
    congrArg Bank.Param.canon (h.echo.echoes.par c y)
  have hb : (fun x => b (x + tx s.period 0)) = b :=
    funext fun x => congrArg EAlg.Reduced.encode (h.echo.g_echo.gout c x)
  let F := EAlg.Reduced.form.lin
  change F (a _, j2 b (y + tx s.period 0)) = F (a _, j2 b _)
  rw [ha, ← j2_translate, hb]

end Clock

/-! ## Echoing the exterior equation -/

/-- A twisted residual pair, without regularity requirements. -/
structure Chain (s : Site) (z : ℂ) (F : CF) : Prop where
  support (v : ℂ) : Confined (F v)
  twist (v : ℂ) (y : V 4) : F v (y + tx s.period 0) = F (v * z) y

lemma chain {F : CF} (hf : Interlace s.period z F) : Chain s z F :=
  ⟨hf.support, hf.twist⟩

lemma Chain.smul {F : CF} (hf : Chain s z F) (q : ℂ) : Chain s z (q • F) := by
  refine ⟨fun _ => hf.support _, fun v y => ?_⟩
  rw [Cx.smul_apply, Cx.smul_apply, hf.twist, mul_right_comm v q z]

lemma Chain.sub {F G : CF} (hf : Chain s z F) (hg : Chain s z G) :
    Chain s z (F - G) := by
  refine ⟨fun v y hn => of_not_not fun hy => hn ?_, fun v y => ?_⟩
  · rw [Cx.sub_apply, Pi.sub_apply, off (hf.support _) hy, off (hg.support _) hy, sub_self]
  · rw [Cx.sub_apply, Cx.sub_apply, Pi.sub_apply, Pi.sub_apply, hf.twist, hg.twist]

lemma act_chain [Bank.API] (h : Clock s) {F : CF} (hf : Interlace s.period z F)
    {P : Op} (hP : ∀ y, rad (sp y) ≤ 0.12 → P y = s.mint.lc c y) :
    ∃ A, Chain s z A ∧ ∀ v, A v = act P (F v) := by
  let A : CF := Cx.ofLinear {
    toFun v := act P (F v)
    map_add' v w := by
      rw [map_add]
      have cd u : ContDiff ℝ 2 (F u) := (hf.cd u).of_le (by decide)
      exact funext fun x => act_add _ (cd _).contDiffAt (cd _).contDiffAt
    map_smul' r v := by rw [map_smul, act_smul]; rfl
  }
  have hs (v) : Confined (A v) := act_confined _ (hf.support _)
  refine ⟨A, ⟨hs, fun v y => ?_⟩, fun _ => rfl⟩
  by_cases hy : rad (sp y) ≤ 0.12
  · change act P (F v) _ = act P (F (v * z)) _
    rw [← act_translate, funext (hf.twist v)]
    refine act_congr ?_ .rfl
    have hy' : rad (sp (y + tx s.period 0)) ≤ 0.12 := by rwa [sp_add, sp_tx, add_zero]
    rw [hP _ hy, hP _ hy', h.lc_shift]
  · rw [off (hs _) hy, off (hs _) (by rwa [sp_add, sp_tx, add_zero])]

lemma Chain.twist_pow {F : CF} (hf : Chain s z F) (hz : z ≠ 0)
    (k : ℤ) (v) (y) :
    F v (y + tx (shift (k * s.ticks)) 0) = F (v * z ^ k) y := by
  have e (j : ℤ) :
      y + tx (shift ((j + 1) * s.ticks)) 0 =
      y + tx (shift (j * s.ticks)) 0 + tx s.period 0 := by
    rw [add_mul, one_mul, add_assoc, Site.period, ← tx_add, add_zero, shift_add]
  induction k using Int.induction_on generalizing v with
  | zero => simp
  | succ k ih =>
    rw [e, hf.twist, ih, zpow_add₀ hz, zpow_one, mul_comm (z ^ _) z, mul_assoc]
  | pred k ih =>
    have d : v * z⁻¹ * z = v := by rw [mul_assoc, inv_mul_cancel₀ hz, mul_one]
    rw [← d, ← hf.twist, ← e, sub_add_cancel, ih, d, zpow_sub₀ hz, zpow_one, div_eq_mul_inv,
      mul_right_comm v z⁻¹ _, mul_assoc]

/-- Exact carry-over of a chamber residual. -/
structure Relays (s : Site) (c : Bool) (z : ℂ) (band : Band) (p : Duo Fabric)
    (v : Voice) (δ : Duo Fabric) : Prop where
  support (b) : Confined (δ b)
  echo (k : ℤ) (b y) :
    δ b (y + tx (shift (k * s.ticks)) 0) = rotate (z ^ k) (fun b' => δ b' y) b
  eqn (b x) (hx : x ∈ X) :
    s.Lin (takeback s c v.w b) 0 (erase s c v.E b) x - p b x - s.post c z band v.q b x =
      s.back c (δ b) x

lemma Clock.relays [Bank.API] (h : Clock s) {F : Form} (hd : F.d = s.period)
    (hP : ∀ y, rad (sp y) ≤ 0.12 → F.P y = s.mint.lc c y)
    {band : Band} {p : Duo Fabric} (hp : ∀ b, Keeps c (p b)) (hz : z ≠ 0)
    (hf : Interlace s.period z (transmit s c p))
    (hr : Interlace s.period z (roll s.period z band.column))
    {v : Voice} (hw : Interlace s.period z v.w) (he : Interlace s.period z v.E) :
    Relays s c z band p v (v.delta F z band (transmit s c p)) := by
  obtain ⟨A, ha, ha'⟩ := act_chain h hw hP
  let R := A - transmit s c p - v.q • roll s.period z band.column - v.E
  have hR : Chain s z R := ((ha.sub (chain hf)).sub ((chain hr).smul _)).sub (chain he)
  have eq (b) : v.delta F z band (transmit s c p) b = R (probe b) := by
    simp only [Voice.delta, hd, R, Cx.sub_apply, ha', Cx.smul_apply]
  constructor
  · intro b; rw [eq]; exact hR.support _
  · intro k b y
    simp only [eq]
    rw [hR.twist_pow hz, Cx.formula, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply]
    rfl
  · intro b x hx
    rw [h.lin_erase _ _ _ hx, takeback, takeback,
      h.lin_back (hw.support _) (hw.cd _) hP hx,
      Site.post_apply, Voice.delta, transmit_probe, hd,
      map_sub, map_sub, map_sub, h.back_ch (hp _),
      Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, sub_right_comm _ (s.back c _ x),
      sub_right_comm _ (s.back c _ x)]

/-! ## Costs -/

/-- Price within a fundamental slab. -/
def Fee (w : Theater) (c : Bool) (A : Hy ℝ) (f : Hy (Duo Fabric)) : Prop :=
  ∀ b : Bool, ∀ y : Hy (V 4), Ev (rad (sp y) ≤ 0.12) → Ev (y 0 ∈ Icc 0 w.site.period) →
    SmoothJetAt w.scale.sub A (f b ∘ putAt c) y

/-- Conversion hypotheses in a pinned job. -/
structure Frequency (w : Theater) (j : Job) : Prop where
  pin : j.pin
  clock : Ev (Clock w.site)
  T (y : Hy (V 4)) : Ev (rad (sp y) ≤ 0.12) →
    SmoothJetAt w.scale.sub 1 (w.site.mint.T j.side) y
  invT (y : Hy (V 4)) : Ev (rad (sp y) ≤ 0.12) →
    SmoothJetAt w.scale.sub 1 (fun x => (w.site.mint.T j.side x)⁻¹) y
  backing (y : Hy (V 4)) : Ev (rad (sp y) ≤ 0.12) →
    SmoothJetAt w.scale.sub 1 (w.site.mint.back 0 ∘ putAt j.side) y
  cd (f : Hy (Duo Fabric)) : Wide w (.reply j) f →
    Ev (∀ b, ∀ x ∈ X, ContDiffAt ℝ ∞ (f b) x)
  price {A : Hy ℝ} {f : Hy (Duo Fabric)} :
    Ev (Tinted w.site j.side j.z f) →
    (Price w (.reply j) X A f ↔ Fee w j.side A f)

variable {w : Theater} {j : Job} {A : Hy ℝ} {F : Hy CF} {f : Hy (Duo Fabric)}

lemma mv {β : Budget} {y : Hy (V 4)} {M : Hy (V 4 → Mat 10 10)} {g : Hy Fabric}
    (hm : SmoothJetAt β 1 M y) (hg : SmoothJetAt β A g y) :
    SmoothJetAt β A (fun x => M x *ᵥ g x) y := by
  simpa only [one_mul, mulVecB_apply] using hm.bilinear mulVecB hg

lemma cx {β : Budget} {y : Hy (V 4)} (v : Hy ℂ) (hv : ‖v‖ ≲[β] 1)
    (h : ∀ b, SmoothJetAt β A (F (probe b)) y) :
    SmoothJetAt β A (F v) y := by
  have hr : ‖v.re‖ ≲[β] 1 :=
    .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (Complex.abs_re_le_norm _))) hv
  have hi : ‖v.im‖ ≲[β] 1 :=
    .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (Complex.abs_im_le_norm _))) hv
  simp only [Cx.formula]
  simpa only [one_mul] using!
    ((JAt.const hr).smul (h false)).sub ((JAt.const hi).smul (h true))

namespace Frequency

variable (h : Frequency w j)
include h

lemma shape : (Ask.reply j).cue.shape = zone j.side 0.12 :=
  ite_eq_left h.pin

lemma tinted (hf : Wide w (.reply j) f) : Ev (Tinted w.site j.side j.z f) := by
  filter_upwards [hf.support, hf.puncture, hf.twist] with a hs hp ht
  rw [h.shape] at hs
  refine ⟨fun b x hn => of_not_not fun hx => hn ?_, ht⟩
  by_cases hz : x = 0
  · exact hz ▸ hp b
  · exact hs _ hz hx _

lemma wide (hf : Ev (Tinted w.site j.side j.z f)) (hf' : Fee w j.side 1 f) :
    Wide w (.reply j) f := by
  refine ⟨⟨hf.mono (fun t => t.twist), ?_, ?_⟩, ?_⟩
  · rw [h.shape]
    exact hf.mono (fun t x _ hx b => (t.keeps b).off hx)
  · intro b x hx
    simpa only [one_mul] using (h.price hf).mpr hf' b x hx
  · exact hf.mono (fun t b => (t.keeps b).off (fun hz => zone_subset hz rfl))

variable [Bank.API]

/-- Force field conversion for a pinned request. Twist exact in real/imaginary
probes, translated fee enough on fundamental period. -/
lemma transmit_twined (hf : Wide w (.reply j) f) :
    Twined w.scale w.site.period j.z (transmit w.site j.side f) := by
  have ht := h.tinted hf
  have hi : Ev (Interlace w.site.period j.z (transmit w.site j.side f)) := by
    filter_upwards [ht, h.cd f hf, h.clock] with a ht hc hk
    exact hk.transmit_interlace ht hc
  have fee : Fee w j.side 1 f :=
    (h.price ht).mp fun b y hy => by simpa only [one_mul] using hf.jets b y hy
  refine ⟨hi, fun n v y hv hy => ?_⟩
  suffices SmoothJetAt w.scale.sub 1 (transmit w.site j.side f v) y from (this.jet n).bound
  by_cases hr : Ev (rad (sp y) ≤ 0.12)
  · refine cx (F := transmit w.site j.side f) v (.of_le (.of_forall (norm_nonneg _)) hv) ?_
    intro b
    refine (mv (h.T y hr) (fee b y hr hy)).congr ?_
    filter_upwards [ht] with a ht
    refine Eventually.of_forall fun x => ?_
    rw [transmit_probe]
    exact w.site.ch_put _ (getAt_putAt _) _ (ht.keeps b) x
  · refine JAt.zero.congr ?_
    filter_upwards [hi, ev_not.mpr hr] with a hi hr
    exact sleep (hi.support v) hr

end Frequency

lemma reply_jet (hf : Twined w.scale w.site.period j.z F)
    (y : Hy (V 4)) (hy : Ev (y 0 ∈ Icc 0 w.site.period)) (b : Bool) :
    SmoothJetAt w.scale.sub 1 (F (probe b)) y :=
  ⟨fun n => ⟨hf.interlace.mono
      (fun h => ((h.cd _).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt),
             hf.jets n (probe b) y (.of_forall (norm_probe b).le) hy⟩,
    fun _ => hf.interlace.mono (fun h => (h.cd _).contDiffAt)⟩

lemma amplify (hf : Twined w.scale w.site.period j.z F)
    {q : Hy ℂ} (hq : ‖q‖ ≲[w.scale.sub] 1) :
    Twined w.scale w.site.period j.z (q • F) := by
  constructor
  · filter_upwards [hf.interlace] with a hi
    let t := (chain hi).smul q
    exact ⟨fun v => hi.cd (v * q), t.support, t.twist⟩
  · intro n v y hv hy
    have hvq : ‖v * q‖ ≲[w.scale.sub] 1 := by
      simp only [norm_mul]
      exact .mul_left (.of_le (.of_forall (norm_nonneg _)) hv) hq
    have h := cx (F := F) (v * q) hvq (reply_jet hf y hy)
    exact (h.jet n).bound

lemma faint_jet (hf : Vanishing w.scale w.site.period j.z F) (n : ℕ)
    (y : Hy (V 4)) (hy : Ev (y 0 ∈ Icc 0 w.site.period)) (b : Bool) :
    SmoothJetAt w.scale.sub (w.scale.a ^ n) (F (probe b)) y := by
  let h := reply_jet hf.toTwined y hy b
  refine ⟨fun m => ⟨(h.jet m).cd, .of_abs_le ?_⟩, fun _ => h.sm⟩
  have hz := hf.negl m (probe b) y (.of_forall (norm_probe b).le) hy
  have hz' : jnorm m (F (probe b)) y ≺[w.scale.poly] w.scale.a ^ n := by
    have ha : 1 ≲[w.scale.poly] w.scale.a ^ n := by
      simpa only [one_pow] using w.scale.a_poly.2.pow n
    exact fun h => hz (ha.trans h)
  exact hz'.strict.lt.mono fun hz => hz.le

namespace Frequency

variable (h : Frequency w j)
include h

lemma takeback_fee (hi : Ev (Interlace w.site.period j.z F))
    (hj : ∀ y : Hy (V 4), Ev (y 0 ∈ Icc 0 w.site.period) →
      ∀ b, SmoothJetAt w.scale.sub A (F (probe b)) y) :
    Fee w j.side A (takeback w.site j.side F) := by
  intro b y hr ht
  refine (mv (h.invT y hr) (hj y ht b)).congr ?_
  filter_upwards [hi] with a hi
  exact Eventually.of_forall (w.site.back_put _ (getAt_putAt _) _ (hi.support _))

lemma erase_fee (hF : Fee w j.side A (takeback w.site j.side F)) :
    Fee w j.side A (erase w.site j.side F) :=
  fun b y hr ht => (mv (h.backing y hr) (hF b y hr ht)).neg

variable [Bank.API]

lemma takeback_wide (hf : Twined w.scale w.site.period j.z F) :
    Wide w (.reply j) (takeback w.site j.side F) :=
  h.wide ((h.clock.and hf.interlace).mono fun a => a.1.takeback_tinted a.2)
    (h.takeback_fee hf.interlace (reply_jet hf))

/-- Residual converted to tape of negligible size. No error made in conversion. -/
lemma erase_faint (hf : Vanishing w.scale w.site.period j.z F) :
    Wide w (.reply j) (erase w.site j.side F) ∧ Faint w (.reply j) (erase w.site j.side F) := by
  have ht : Ev (Tinted w.site j.side j.z (erase w.site j.side F)) :=
    (h.clock.and hf.interlace).mono fun a => a.1.erase_tinted a.2
  exact ⟨h.wide ht (h.erase_fee (h.takeback_fee hf.interlace (reply_jet hf.toTwined))),
    fun n => (h.price ht).mpr (h.erase_fee (h.takeback_fee hf.interlace (faint_jet hf n)))⟩

end Frequency

/-! ## Reserves -/

/-- Quiet throughout echo diamonds on pin side. -/
def quiet (s : Site) (c : Bool) (F : CF) : Prop :=
  ∀ i, s.has i → c = i.origin →
    ∀ y ∈ s.way.diamond i (15 * Way.L), ∀ v, F v y = 0

def SmallDiamonds (s : Site) : Prop :=
  ∀ i, s.has i → ∀ y ∈ s.way.diamond i (15 * Way.L), rad (sp y) ≤ 0.12

variable {p : Settle} {pinned : Prop} {R : CF}

/-- On the pin side quiet is preserved; on opposite side vanishing automatic
by disjointness. -/
lemma takeback_quiet (hd : SmallDiamonds p.site) (hp : pinned)
    (h : Interlace p.site.period z R) (hq : quiet p.site c R)
    (x) (hx : x ∈ p.reserve pinned) (b) :
    takeback p.site c R b x = 0 := by
  rw [Settle.reserve, ite_eq_left (Or.inl hp)] at hx
  obtain ⟨i, hi, y, hy, rfl⟩ := hx
  by_cases he : c = i.origin
  · subst c
    rw [takeback, Site.back_put _ _ (getAt_putAt _) _ (h.support _),
      hq _ hi rfl _ hy, mulVec_zero]
  · refine (takeback_keeps h b).off ?_
    have hr := hd _ hi _ hy
    have hc : c = !i.origin := by revert he; cases c <;> cases i.origin <;> decide
    rw [hc, zone_other (by constructor <;> norm_num)]
    exact not_le.mpr (hr.trans_lt (by norm_num))

namespace Frequency

variable [Bank.API] (h : Frequency w j) (hd : Ev (SmallDiamonds w.site))
include h hd

lemma takeback_tape (hf : Twined w.scale w.site.period j.z F) (hq : Ev (quiet w.site j.side F)) :
    Tape w (.reply j) (takeback w.site j.side F) := by
  refine ⟨h.takeback_wide hf, ?_⟩
  filter_upwards [hf.interlace, hd, hq] with a hi hd hq
  exact takeback_quiet hd h.pin hi hq

lemma erase_tape (hf : Vanishing w.scale w.site.period j.z F)
    (hq : Ev (quiet w.site j.side F)) :
    Tape w (.reply j) (erase w.site j.side F) := by
  refine ⟨(h.erase_faint hf).1, ?_⟩
  filter_upwards [(h.takeback_tape hd hf.toTwined hq).quiet] with a he x hx b
  exact erase_zero (he x hx b)

lemma post (hf : Twined w.scale w.site.period j.z (roll w.site.period j.z j.band.column))
    (hq : Ev (quiet w.site j.side (roll w.site.period j.z j.band.column)))
    (q : Hy ℂ) (hb : ‖q‖ ≲[w.scale.sub] 1) :
    Tape w (.reply j) (w.site.post j.side j.z j.band q) :=
  h.takeback_tape hd (amplify hf hb)
    (hq.mono fun h i hi he y hy v => h i hi he y hy (v * q))

end Frequency

end

section

open Stab.Laser Stab.Laser.Ray EAlg

/-! ## Reconstructing emission on echoes -/

variable {s : Site} {z : ℂ} {Z : Script} {c : Bool} {i : UnitID}

/-- Zoom-label density at all packets in scope. We extend from the
fundamental interval by echo rotation. -/
def flakes (s : Site) (z : ℂ) (Z : Script) : Games.Multi UnitID GlobalK.Density :=
  fun k =>
    let j := k.1.reduce s.ticks
    rotate (z ^ k.1.epoch s.ticks) (fun b => Z j b ∘ s.way.relabel j) k.2

lemma flakes_home (hi : i.Home s.ticks) (b) :
    flakes s z Z (i, b) = Z i b ∘ s.way.relabel i := by
  dsimp only [flakes]
  rw [UnitID.reduce_eq hi, Tag.epoch_eq_zero hi, zpow_zero, rotate_one]

lemma flakes_echo (hp : 0 < s.ticks) (hi : i.Home s.ticks) (k : ℤ) (b) :
    flakes s z Z (i.shift (k * s.ticks), b) =
      rotate (z ^ k) (fun b => Z i b ∘ s.way.relabel i) b := by
  dsimp only [flakes]
  rw [i.reduce_shift_mul, UnitID.reduce_eq hi, i.epoch_shift_mul _ hp,
    Tag.epoch_eq_zero hi, zero_add]

lemma flakes_repeats (hp : 0 < s.ticks) : Repeats s c z (flakes s z Z) := by
  intro i hi _ k b
  rw [flakes_echo hp hi.2]
  simp only [flakes_home hi.2]

lemma emit_rotate (W : Way) (i : UnitID) (z : ℂ) (Z : Bool → Label → ℝ)
    (m : ℝ) (y) (b) :
    rotate z (fun b => m • W.emission i (Z b) y) b =
      m • W.emission i (rotate z Z b) y := by
  unfold rotate Way.emission
  dsimp only
  split
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    module
  · simp only [smul_zero, sub_self]

/-- δ is the chamber residual, sprayed only on outgoing lanes;
there is a precise law at the fundamental ones. -/
structure Sprays (s : Site) (c : Bool) (z : ℂ) (Z : Script) (δ : Duo Fabric) : Prop where
  good : s.way.Good
  packet (b y) : y ∈ s.way.exterior c → δ b y ≠ 0 →
    ∃ i l, s.way.On c i l y ∧ s.way.Out c i l (y 0)
  lane (b y i l) : y ∈ s.way.exterior c → i ∈ s.fund c →
    s.way.On c i l y → s.way.Out c i l (y 0) →
    δ b y = veil (i.slot + s.wait i) (y 0) ^ 2 • s.way.emission i (Z i b) y
  narrow (i b l) : i ∈ s.fund c → Z i b l ≠ 0 → s.way.size i l < 10
  watch (i : UnitID) : s.has i → ∀ k : ℤ, s.wait (i.shift (k * s.ticks)) = s.wait i
  echo (k : ℤ) (b y) :
    δ b (y + tx (shift (k * s.ticks)) 0) = rotate (z ^ k) (fun b' => δ b' y) b

namespace Sprays
variable {δ : Duo Fabric} (h : Sprays s c z Z δ)
include h

lemma pos : 0 < s.ticks := lt_of_lt_of_le (by decide) h.good.ticks_two

/-- Law for the residual on ALL echoed lanes, with reconstructed densities. -/
lemma all_lane (b) {i : UnitID} {l y} (hy : y ∈ s.way.exterior c)
    (ha : s.way.On c i l y) (ho : s.way.Out c i l (y 0)) :
    (δ b y ≠ 0 → s.way.size i l < 10) ∧
      δ b y = (veil (i.slot + s.wait i) (y 0) ^ 2 *
        s.way.flux c y * flakes s z Z (i, b) (s.way.zoomLabel i l)) •
        Reduced.emit (s.mint.base c y) (s.way.k c y) := by
  obtain ⟨i, k, hf, rfl⟩ : ∃ i₀ k, i₀ ∈ s.fund c ∧ i₀.shift (k * s.ticks) = i :=
    ⟨i.reduce s.ticks, _, (Site.mem_fund (i := i.reduce s.ticks)).mpr
      ⟨ha.has, i.reduce_home h.pos, ho.1⟩, i.shift_reduce _⟩
  obtain ⟨hi, hh, rfl⟩ := Site.mem_fund.mp hf
  obtain ⟨x, rfl⟩ : ∃ x, x + tx (shift (k * s.ticks)) 0 = y := ⟨_, sub_add_cancel ..⟩
  have R : s.way.Repeat (k * s.ticks) := h.good.repeat_echo k
  have hr := (R.out hi).mp ho
  have law (a) := h.lane a x i l (R.exterior.mp hy) hf (R.on.mp ha) hr
  rw [h.echo, funext law, emit_rotate, ← R.emission hi]
  have e := h.good.emission_on ha ho.2
  rw [e, R.size hi]
  constructor
  · contrapose!
    intro hn
    have hz (a) : Z i a l = 0 := of_not_not fun hz => (h.narrow _ _ _ hf hz).not_ge hn
    simp only [rotate, Pi.sub_apply, Pi.smul_apply, hz, smul_zero, sub_self, mul_zero, zero_smul]
  · rw [flakes_echo h.pos hh, R.zoomLabel hi, h.watch _ hi]
    rw [show (i.shift _).slot = _ from i.toTag.shift_slot (k * s.ticks),
      add_right_comm i.slot, Pi.add_apply, tx_zero, veil_add, smul_smul, mul_assoc]
    simp only [rotate, Pi.sub_apply, Pi.smul_apply, Function.comp_apply,
      h.good.relabel_zoomLabel hi]
    rfl

lemma dust [Bank.API] (hk : Clock s) (b) {d : Fabric}
    (he : EqOn d (s.back c (δ b)) X) :
    Dust s c b (flakes s z Z) d := by
  have p := Site.plotted h.good
  constructor
  · intro x hx hd
    rw [he (p.exterior_X hx), Site.back_apply] at hd
    split at hd
    · rename_i hz
      obtain ⟨y, hy, rfl⟩ := hz
      rw [getAt_putAt] at hd
      have hn : δ b y ≠ 0 := fun e => hd (by rw [e, mulVec_zero])
      change rad (sp y) ≤ 0.121 at hy
      have hm := (p.exterior_iff (lt_of_le_of_lt hy (by norm_num))).mp hx
      obtain ⟨i, l, ha, ho⟩ := h.packet _ _ hm hn
      exact ⟨y, i, l, rfl, ha, ho, (h.all_lane b hm ha ho).1 hn⟩
    · exact (hd rfl).elim
  · intro y i l hx _ ha ho
    obtain rfl := ho.1
    have hr := h.good.out_rad ha.has ha.small ho.2.le
    rw [ha.eq] at hr
    have hm := (p.exterior_iff (hr.trans (by norm_num))).mp hx
    rw [he (putAt_ne _ _), Site.back_apply,
      ite_eq_left (putAt_mem_zone.mpr (hr.le.trans (by norm_num))), getAt_putAt,
      (h.all_lane b hm ha ho).2, hk.via (hr.le.trans (by norm_num))]

end Sprays

variable {a : Bool → ℝ} {band : Band} {p : Duo Fabric}
variable {y : Script} {v : ℂ} {R : Voice}

/-- Return the regular wave; the tape clears the chamber error.
Remaining exterior residual is exactly the required emission. -/
lemma carry [Bank.API] (h : Clock s) (G : s.way.Good) (reg : s.Regular) (hz : z ≠ 0)
    (L : Law (s.form a c) z band (transmit s c p) y v R)
    (hp : ∀ b, Keeps c (p b)) (hf : Interlace s.period z (transmit s c p))
    (hr : Interlace s.period z (roll s.period z band.column))
    (hw : Interlace s.period z R.w) (he : Interlace s.period z R.E)
    (hn : ∀ i b l, i ∈ s.fund c → R.Z i b l ≠ 0 → s.way.size i l < 10)
    (b) :
    Dust s c b (flakes s z R.Z)
      (s.Lin (takeback s c R.w b) 0 (erase s c R.E b) - p b - s.post c z band R.q b) := by
  have hP (x) (hx : rad (sp x) ≤ 0.12) : (s.form a c).P x = s.mint.lc c x :=
    Boiler.Pof_apply _ _ _ (hx.trans (by norm_num))
  have t := h.relays rfl hP hp hz hf hr hw he
  exact Sprays.dust
    ⟨G, L.support, L.lane, hn, reg.wait, t.echo⟩ h b (fun x hx => t.eqn b x hx)

lemma small_diamonds (g : s.way.Good) : SmallDiamonds s := by
  intro i hi y hy
  have hh : ‖s.way.zoom i y‖ ≤ 1 :=
    g.diamond_tile hi (by norm_num [Way.maxT, Way.L]) hy
  exact (g.near hi y (hh.trans (by norm_num))).le.trans (by norm_num)

end

section

open Stab.Laser Stab.Laser.Ray EAlg Stab.Port.Control

/-! ## Return -/

structure Receiver (w : Theater) (j : Job) (a : Hy (Bool → ℝ)) : Prop
    extends Frequency w j where
  replay : Replay.Good w.scale (w.site.form a j.side) j.z j.band j.defect
  z : Ev (j.z ≠ 0)
  good : Ev w.site.way.Good
  reg : Ev w.site.Regular
  narrow (i : Hy UnitID) : Ev (i ∈ w.site.fund j.side) →
    Ev (∀ l ∈ duty (w.site.width i) (w.site.width i), w.site.way.size i l < 1)

namespace Receiver

variable {w : Theater} {j : Job} {a : Hy (Bool → ℝ)} {p : Hy (Duo Fabric)}
    {y : Hy Script} {v : Hy ℂ}

local notation "F" => w.site.form a j.side
local notation "f" => transmit w.site j.side p

variable [Bank.API] (h : Receiver w j a)
include h

lemma post (q : Hy ℂ) (hb : ‖q‖ ≲[w.scale.sub] 1) :
    Tape w (.reply j) (w.site.post j.side j.z j.band q) :=
  h.toFrequency.post (h.good.mono small_diamonds) h.replay.rolled h.replay.quiet q hb

/-- Key invocation of chamber playback `Good.voice` and return to exterior.
This does not yet need receipts. -/
lemma responds (special : Prop) (hp : Wide w (.reply j) p)
    (hy : Balanced w.scale (F) y)
    (hv : Ev (‖v‖ ≤ 1 ∧ (¬j.band.active → v = 0)))
    (t : special → Ev (p = 0 ∧ y = 0 ∧ v = 1)) :
    ∃ R : Hy Voice,
      Reply w.scale (F) j.z j.band (f) y v R ∧
      Return w j special p v
        (takeback w.site j.side R.w) (erase w.site j.side R.E) R.q (flakes w.site j.z R.Z) := by
  have ht := h.transmit_twined hp
  obtain ⟨R, r, g⟩ := h.replay.voice _ y v ht hy
    (.of_le (.of_forall (norm_nonneg _)) (hv.mono fun h => h.1))
    (hv.mono fun h he => h.2 (by simp only [he]; decide))

  refine ⟨R, r, h.takeback_wide r.wave,
    h.erase_tape (h.good.mono small_diamonds) r.error (r.law.mono fun l => l.quiet),
    (h.erase_faint r.error).2, r.size,
    r.law.mono (fun l hn => l.inactive (by simpa using hn)), ?_, ?_, ?_, ?_⟩
  · intro s
    filter_upwards [g, t s] with k hg ht
    exact hg (by rw [ht.1, transmit_zero]) ht.2.1 ht.2.2
  · filter_upwards [r.law, r.wave.interlace, h.clock] with k hl hi hc b
    rw [Site.listen_apply, takeback, hc.ch_back (hi.support _), hl.peek]
  · exact h.reg.mono fun hr => flakes_repeats (lt_of_lt_of_le (by decide) hr.ticks)
  · have hn : Ev (∀ i, i ∈ w.site.fund j.side → ∀ b l, R.Z i b l ≠ 0 →
        w.site.way.size i l < 10) :=
      ev_forall.mpr fun i => ev_imp.mpr fun hi => eventually_all.mpr fun b =>
        ((r.emits i b hi).support.and (h.narrow i hi)).mono
          fun ⟨hs, hn⟩ l hl => (hn l (hs hl)).trans (by norm_num)
    filter_upwards [h.clock, h.good, h.reg, h.z, r.law, h.tinted hp, ht.interlace,
      h.replay.rolled.interlace, r.wave.interlace, r.error.interlace, hn] with k
      hc G hr hz L hp ht hi hw he hn
    exact carry hc G hr hz L hp.keeps ht hi hw he fun i b l hi => hn i hi b l

end Receiver

/-! ## Mediator -/

open Games
open Stab.Laser.GlobalK hiding Slot Receipt Exchange Delivery Mediates

def stems (w : Theater) (a : Hy (Bool → ℝ)) (q : HSlot UnitID) : Games.Receipt :=
  receipt (w.venue.harbor q.idx)
    (w.site.width q.idx / w.site.way.ζ q.idx) (w.site.width q.idx)
    (Flint.device (w.site.width q.idx)) (w.site.power a q.idx)

structure Dispatch (w : Theater) (j : Job) (a : Hy (Bool → ℝ)) : Prop extends Receiver w j a where
  pane (i : Hy UnitID) : Ev (i ∈ w.site.fund j.side) →
    Pane w.scale w.site.way w.site.T (w.site.form a j.side).P i (w.site.width i)
  nice (i : Hy UnitID) : Ev (i ∈ w.site.fund j.side) →
    Ev ((Flint.device (w.site.width i)).Nice (w.site.width i))

def sheet (s : Site) (φ₀ φₚ : Multi UnitID PhaseFn) : Script :=
  fun i b => offset s.way s.T i (φ₀ (i, b)) (φₚ (i, b))

def splint (s : Site) (R : Voice) : Multi UnitID MeanFn :=
  fun k => s.way.load k.1 (R.p k.1 k.2)

lemma lift_load {s : Site} (i : UnitID) (f : Fabric) (hf : Keeps i.origin f) :
    s.way.liftU i f = s.way.load i (s.ch i.origin f) := by
  funext X
  rw [Way.load, Way.liftU, Way.link, s.ch_put _ (getAt_putAt _) _ hf, mulVec_mulVec]
  rfl

namespace Dispatch

variable {w : Theater} {j : Job} {a : Hy (Bool → ℝ)} (d : Dispatch w j a)
include d

set_option backward.isDefEq.respectTransparency.types false in
lemma active (q : HSlot UnitID) : Active w j q ↔ Ev (q.idx ∈ w.site.fund j.side) := by
  simp only [Active, Optic.Cue.uses, Ask.cue, d.pin, ite_true, Site.mem_fund, Site.home,
    and_assoc, eq_comm (a := j.side)]

variable {special : Prop} {T : ℝ} {f : Hy (Multi UnitID MeanFn)}
    {φ₀ φₚ φ : Hy (Multi UnitID PhaseFn)} {p : Hy (Duo Fabric)} {v : Hy ℂ}

local notation "s" => w.site
local notation "F" => w.site.form a j.side
local notation "τ" => transmit w.site j.side p

/-- Choose phase offsets; special job requests identically zero offsets
(even on unused labels), so the playback applies the border test. -/
lemma choose_sheet [Polar.Reef.Tram] (hT : Games.Range Way.L T)
    (r : Request w j special T f p φ₀ v)
    (hp : ∀ q : HSlot UnitID, Active w j q →
      TameOn w.scale.sub (((s).inlet q.idx).overlap T ∩ ((s).inlet q.idx).lane .back 12)
        (φₚ q.val))
    (hs : special → ∀ q : HSlot UnitID, Active w j q → Ev (φₚ q.val = 0)) :
    ∃ y : Hy Script, Replay.Balanced w.scale (F) y ∧
      (special → Ev (p = 0 ∧ y = 0 ∧ v = 1)) ∧
      (∀ q : HSlot UnitID, Active w j q → Ev (y q.idx q.bit = sheet s φ₀ φₚ q.idx q.bit)) := by
  by_cases h : special
  · refine ⟨0, Replay.Balanced.zero, fun _ => (r.test h).mono (fun hh => ⟨hh.1, rfl, hh.2⟩), ?_⟩
    intro q hq
    filter_upwards [r.test_phase h q hq, hs h q hq] with k h₁ h₂
    unfold HSlot.val at h₁ h₂
    funext l
    simp only [sheet, offset, h₁, h₂, sub_self, Pi.zero_apply, mul_zero]
  · refine ⟨sheet s φ₀ φₚ, fun i hi b => ?_, fun e => (h e).elim, fun _ _ => .of_forall rfl⟩
    let q : HSlot UnitID := ⟨i, b⟩
    have hq := (d.active q).mpr hi
    exact (d.pane i hi).offset_tame hT (r.tame q hq) (hp q hq)

variable [Bank.API]
variable {y : Hy Script} {R : Hy Voice} {q : HSlot UnitID}

local notation "i" => q.idx
local notation "b" => q.bit
local notation "U" => takeback w.site j.side R.w
local notation "m" => probe q.bit

lemma load_eq (hq : Active w j q) (g : Twined w.scale (s).period j.z R.w) :
    Ev ((s).way.liftU i (U b) = (s).way.load i (R.w m)) := by
  filter_upwards [(d.active _).mp hq, g.interlace, d.clock] with k hi gt hc
  have he := (Site.mem_fund.mp hi).2.2
  have hs : Keeps (i).origin (U b) := by
    rw [← he]; exact takeback_keeps gt b
  rw [lift_load _ _ hs, ← he, takeback, hc.ch_back (gt.support _)]

omit [Bank.API] in
lemma wave_tame (hq : Active w j q) (g : Twined w.scale (s).period j.z R.w) :
    TameOn w.scale.sub ((s).way.tile i) (R.w m) := by
  intro x hx
  refine reply_jet g x ?_ b
  filter_upwards [hx, (d.active _).mp hq, d.good] with k hx hi G
  obtain ⟨h, hm, -⟩ := Site.mem_fund.mp hi
  exact Ioo_subset_Icc_self (Antenna.in_slot (W := (s).way) hm (G.tile_slot h hx))

lemma cue (hq : Active w j q) (r : Request w j special T f p φ₀ v)
    (g : Reply w.scale (F) j.z j.band (τ) y v R)
    (hy : Ev (y i b = sheet s φ₀ φₚ i b))
    (hp : Pays w j φ₀ (U) φ) :
    Ev (Cue (s).way i (s).T (F).P (Flint.device ((s).width i))
      ((s).power a i) ((s).width i) T ((τ) m) (f q.val)
      (φ₀ q.val) (φₚ q.val) (φ q.val) (R.w m) (R.p i b) (R.Z i b)) := by
  filter_upwards [(d.active _).mp hq, g.law, g.wave.interlace, hy, hp q hq, r.f_match q hq,
      d.tinted r.wide, d.clock, d.good] with k hm L hw hy hp hm' ht hc G
  have he := (Site.mem_fund.mp hm).2.2
  have cd := hw.cd m
  refine ⟨cd, ?_, L.chamber b i hm,
    fun _ hl => edible G (Site.mem_fund.mp hm).1 hl cd.continuous, ?_, ?_⟩
  · have hd := L.demands i b hm
    rw [hy] at hd; exact hd
  · intro X hx
    have hk : Keeps (i).origin (p b) := by rw [← he]; exact ht.keeps b
    rw [transmit_probe, he, ← hm' hx, Way.liftR, lift_load _ _ hk]
    rfl
  · intro l hl
    unfold Site.inlet at hp
    rw [hp l hl, takeback, hc.ch_back (hw.support _)]
    rw [he]

variable [Bank.ZoomAPI]

lemma receipt (hq : Active w j q) (hT : Games.Range Way.L T)
    (r : Request w j special T f p φ₀ v)
    (g : Reply w.scale (F) j.z j.band (τ) y v R)
    (hy : Ev (y i b = sheet s φ₀ φₚ i b))
    (hp : Pays w j φ₀ (U) φ) :
    stems w a q T (f q.val) (φₚ q.val)
      (delivery s (U) (splint s R) (flakes s j.z R.Z) φ q.val) := by
  have hm := (d.active q).mp hq
  exact (d.pane i hm).receives hT (d.nice i hm) (d.cue hq r g hy hp)
    (d.wave_tame hq g.wave) (g.pole i b hm) (g.emits i b hm)
    (d.load_eq hq g.wave)
    (hm.mono fun h => flakes_home (Site.mem_fund.mp h).2.1 b)

/-- Mediation: choose offsets, invoke chamber solver, get exterior's phases,
settle receipts with the same wave. -/
theorem mediates [Polar.Reef.Tram] :
    Games.Mediates (w.venue.set ((Ask.reply j).cue.uses s)) special
      (stems w a) (exchange w j special) := by
  rintro T hT f φₚ post _ hp hs ⟨p, φ₀, v, r, respond⟩
  obtain ⟨y, hy, t, hq⟩ := d.choose_sheet hT r hp fun h q hq =>
    (hs h q hq).mono (fun h => h.2)
  obtain ⟨R, g, hr⟩ := d.responds special r.wide hy r.value t
  obtain ⟨φ, hp, h⟩ := respond _ _ _ _ hr
  exact ⟨_, h (splint s R), fun q h => d.receipt h hT r g (hq q h) hp⟩

end Dispatch

end

/-! ## Assembly -/

open Stab.Laser
variable {w : Theater} {j : Job} {d : Hy (Bool → ℝ)}

lemma post_unpinned (h : Proper w (.reply j) d) (hp : ¬j.pin) (q : Hy ℂ) :
    Tape w (.reply j) (w.site.post j.side j.z j.band q) := by
  apply Tape.zero.congr
  filter_upwards [(h.valid j rfl).ctrl hp] with k h
  rw [h.2.1, Site.post_blank]
  rfl

lemma wind (h : Proper w (.reply j) d) (hp : j.pin) : Wind w (.reply j) := by
  have f := h.online.climate.toFair
  have g := (h.valid j rfl).challenge hp
  refine ⟨f, ?_, g.upper⟩
  filter_upwards [h.online.cert.one_le_toll, f.regular, g.lower] with k ht hr hl
  exact (Real.one_le_exp (mul_nonneg (zero_le_one.trans ht)
    (zero_le_one.trans hr.one_le_period))).trans hl

lemma price [FieldAPI] (v : Wind w (.reply j)) {A : Hy ℝ} {f : Hy (Duo Fabric)}
    (h : Ev (Tinted w.site j.side j.z f)) :
    Price w (.reply j) X A f ↔ Fee w j.side A f :=
  v.price_zone _ (by norm_num)
    (h.mono (fun h x _ hx b => (h.keeps b).off hx)) (h.mono (fun h => h.twist))

variable {i : Hy UnitID}

lemma aperture (h : w.Online) (hi : Ev (w.site.has i)) :
    Aperture w.scale.sub w.site.way i (w.site.width i) :=
  ⟨(h.climate.w _ hi).1, w.toLoc.level_le_sub, h.climate.rig.fare hi,
    (h.climate.width _ hi).2.1⟩

lemma nice [Stage.Setup] [Flint.API] (h : w.Online) (hi : Ev (w.site.has i)) :
    Ev ((Flint.device (w.site.width i)).Nice (w.site.width i)) := by
  have t := (Stage.Setup.ready h hi).width
  filter_upwards [t.pos, t.tiny.lt] with k hp ht
  exact Flint.API.sound.nice hp ((le_abs_self _).trans (ht.le.trans abs_one.le))

variable [Stage.Setup] [Bank.SpotAPI]

lemma pane (h : w.Online) {side : Bool} (hi : Ev (w.site.has i)) (hs : Ev (side = i.origin)) :
    Pane w.scale w.site.way w.site.T (w.site.form d side).P i (w.site.width i) := by
  refine ⟨aperture h hi, ?_, ?_, Stage.Setup.core h hi,
    (h.seat hi).H.mono w.toLoc.level_le_sub, (h.seat hi).Hinv.mono w.toLoc.level_le_sub⟩
  · filter_upwards [hi, h.climate.rig.good, h.equipped] with k hi G e
    exact ⟨G, hi, e.effective hi, e.wet hi⟩
  · filter_upwards [hs] with k hs x hx
    rw [hs]
    exact Boiler.Pof_apply _ _ _ (hx.trans (by norm_num))

public theorem buildPierce [Polar.JointSolver] [Polar.JointTheory] [Polar.Reef.Tram]
    [Bank.ZoomAPI] : Pierce where
  armed _ _ _ h hp :=
    arsenal h.climate.rig (.of_forall (Site.funds _ _ _)) hp (fun _ hi hs => pane h hi hs)
      fun _ hi => (h.climate.H_huge hi).one_lt.mono fun h => h.le

variable [Bank.SafeAPI] [FieldAPI]

omit [Stage.Setup] [Bank.SpotAPI] in
lemma backing (h : w.Online) (c : Bool) (y : Hy (V 4)) (hy : Ev (rad (sp y) ≤ 0.12)) :
    SmoothJetAt w.scale.sub 1 (w.site.mint.back 0 ∘ putAt c) y := by
  have zero (k) : IsCd k (0 : Fabric) := ⟨rfl, fun _ => contDiffAt_const⟩
  have z : House.CdAll (E := EAlg.Ten ℝ) w.scale.sub 0 :=
    fun _ => ⟨0, .of_forall ⟨zero _, le_rfl, fun _ => jnorm_zero_fun.le⟩, .zero⟩
  have p := h.safe.paid w.toLoc.level_le_sub z
    (by intro; simp only [Pi.zero_apply, norm_zero]; ugrow [])
  apply (FieldAPI.cj_put (hy.mono fun h => h.trans (by norm_num))).mp
  apply (cj_iff (.of_forall (putAt_ne _ _))).mpr
  refine ⟨(p.back_cd (.of_forall (zero _))).mono (fun h => h.contDiffAt (putAt_ne _ _)), ?_⟩
  intro n
  obtain ⟨a, ha, hb⟩ := p.back n
  exact .trans (.of_le (.of_forall (jnorm_nonneg ..)) (ha.mono fun h => h.bound (putAt_ne _ _))) hb

omit [Stage.Setup] [Bank.SpotAPI] in
lemma frequency (h : Proper w (.reply j) d) (hp : j.pin) : Frequency w j := by
  have g := h.online.safe
  have q (y : Hy (V 4)) (hy : Ev (rad (sp y) ≤ 0.12)) :=
    g.chamber j.side (hy.mono fun h => h.trans (by norm_num))
  exact ⟨hp, (g.domain.and g.echo).mono (fun ⟨h₁, h₂⟩ => ⟨h₁, h₂⟩),
    fun y hy => (q y hy).T.mono_budget w.toLoc.level_le_sub,
    fun y hy => (q y hy).Tinv.mono_budget w.toLoc.level_le_sub,
    backing h.online _,
    fun _ f => f.sm.mono fun h b x hx => h x hx hx b,
    price (wind h hp)⟩

variable [Flint.API]

lemma dispatch (h : Proper w (.reply j) d) (hp : j.pin) : Dispatch w j d := by
  have t (i : Hy UnitID) (hi : Ev (i ∈ w.site.fund j.side)) := hi.mono Site.mem_fund.mp
  have a i hi := (t i hi).mono fun h => h.1
  exact ⟨⟨frequency h hp, ((h.valid j rfl).challenge hp).replay,
    (wind h hp).ne, h.online.climate.rig.good, h.online.climate.regular,
    fun i hi => (aperture h.online (a i hi)).inner⟩,
    fun i hi => pane h.online (a i hi) ((t i hi).mono fun h => h.2.2),
    fun i hi => nice h.online (a i hi)⟩

public theorem buildPorts [Bank.API] [Bank.ZoomAPI] [Polar.Reef.Tram] : Ports where
  post _ j _ q h hq := by
    by_cases hp : j.pin
    · exact (dispatch h hp).post q hq
    · exact post_unpinned h hp q
  mediates _ _ _ _ h hp := (dispatch h hp).mediates

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Control.Payload.buildPierce
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Control.Payload.buildPorts

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Payload
