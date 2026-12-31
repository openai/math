module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeVirtual
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SkeinRoom.ThirdWedgeMirror -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SkeinRoom.ThirdWedgeInstallation -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.VelocityAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Motion -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Variation -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTapeFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Flow -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Sym -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Linear -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Box -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.BracketAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstCLM -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Dom.CalcOrdinaryUniform -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Growth -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EpochSubpower

-- internal

/-!
# Virtual alignment estimates

Continuation of `Mirror` (ECouple.2); statement `virtualFacts` below.
This file focuses on the virtual solve, `Spool.Virtual`.

* The nudge is zero at the parameter center, so the relative slot solve
  `diff` flows trivially there. Given our regularity, this suffices to get solutions
  as germs, even of the full slot equations.
* For estimates we also need a growth bound (`growth`), but only in this
  reference solution. Via block-triangularity of the Jacobian we get
  rate 2κ on intervals of subpower length.
* Now one moving box serves all orders (`box`, `diff_est`). Its width
  grows at rate 2κ from a small power of K (negative exponent);
  this width is both the inverse cost (in the slot variable) and
  the size of the slot difference `diff` in joint estimates.
  Thus on our window `diff` is still power-small.
* Deviation bounds from the plot center by discounting.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

noncomputable section

open ER

@[simp] public theorem Draft.virtual_zero [Epoch] [Cur] (x : Draft) (B : TenF) (start : ℝ) :
    x.virtual B start 0 (station.law .inner).base = x.trim.slots := /-impl-/ by
  funext t
  unfold virtual
  rw [Ode.flow_zero, add_zero]
  intro r _
  simp [virtualRhs, virtualLab, piece]

-- begin internal

namespace SkeinRoom
open Wedge Cyl ER Gauge Set Topology Filter Function
open scoped Accelerate

variable [Epoch]
namespace Mirror
open StableAttractors.Extensions
open scoped EvRW Price
variable {S : Spool} (m : Mirror S)

def diff : ℋ (X m.n → ℝ → Source.Slots cfg) :=
  fun q t ↦ Ode.flow (m.v q) m.start t 0

def virtual : ℋ (X m.n → ℝ → Source.Slots cfg) :=
  m.slots + m.diff

/-- Linearized slot RHS at center. -/
def jac : ℋ (ℝ → Source.Slots cfg →L[ℝ] Source.Slots cfg) :=
  fun t ↦ fderiv ℝ (m.v m.p t) 0

def amp (s t : ℝ) := Real.exp (2 * rates.κ * (t - s))

theorem amp_trans (s r t : ℝ) : amp r t * amp s r = amp s t := by
  unfold amp
  rw [← Real.exp_add]
  ring_nf

def width : ℋ (ℝ → ℝ) :=
  fun t ↦ width₀ * amp m.start t

def Window (t : ℋ ℝ) : Prop :=
  Ev (t ∈ Icc m.start (m.start + virtualLength))

variable [Setup]
attribute [local instance] Setup.ready Setup.ladder Setup.stock

/-! ## Solve at parameter center, and around it -/

omit [Setup] in
theorem center : Ev (∀ t, m.v m.p t 0 = 0 ∧ m.diff m.p t = 0) := by
  evt [m.same] with e
  have h t : m.v m.p t 0 = 0 := by rw [v_eq, add_zero, e.1, e.2, sub_self]
  exact fun t ↦ ⟨h t, Ode.flow_zero (fun r _ ↦ h r)⟩

theorem reg : Ev (∀ t,
    CAt 1 (uncurry fun q ↦ uncurry (m.v q)) (m.p, t, 0) ∧
    CAt 1 (uncurry (m.v m.p)) (t, 0)) := by
  refine Ev.forall_iff.mpr fun t ↦ ?_
  evt [(m.stock t).val.view.uc 1 le_top] with h
  exact ⟨h, h.chain (f := fun z ↦ (m.p, z)) (contDiffAt_const.prodMk contDiffAt_id)⟩

theorem flows : Ev (∀ t, Ode.Flows (m.v m.p) m.start t 0) := by
  evt [m.center, m.reg] with h r
  intro t
  refine Ode.Sol.flows (y := fun _ ↦ 0) (fun u _ ↦
    ⟨Ode.regular_of_contDiffAt (r u).2 (by simp), ?_⟩)
  rw [(h u).1]
  exact (hasDerivAt_const ..).hasDerivWithinAt

theorem past : Ev (∀ᶠ q in 𝓝 m.p, ∀ t < m.start + 1, m.diff q t = 0) := by
  evt [m.nudge.past, m.body.seat] with hp hs
  filter_upwards [hs (m.start + 1)] with q hq t ht
  apply Ode.flow_zero
  intro r hr
  have h : r < m.start + 1 := hr.2.trans_lt (max_lt (lt_add_one _) ht)
  let x := (m.slots q r).pose.event r
  have past : ∀ᶠ y : X 4 in 𝓝 x, y 0 < m.start + 1 :=
    (continuous_apply 0).continuousAt.eventually (gt_mem_nhds h)
  have hf : (m.f q).data =ᶠ[𝓝 x] f₀.data := past.mono fun y hy ↦ (hp q y hy).2
  have hg : m.g q =ᶠ[𝓝 x] m.piece q := by
    filter_upwards [past] with y hy
    apply sub_eq_zero.mp
    change (m.g - m.piece) q y = 0
    rw [g_sub]
    exact (hp q ((m.desk q).psi y) hy).1
  have u : Source.Usable cfg.arity f₀ (m.piece q) rates r (m.slots q r) :=
    (hq r h.le).2.usable
  have u' : Source.Usable cfg.arity (m.f q) (m.g q) rates r (m.slots q r) := by
    refine ⟨u.good, u.valid, ?_, u.reg.congr hg, u.data.congr hf⟩
    change Temporal (unpack (m.g q x))
    rw [hg.self_of_nhds]
    exact u.temporal
  rw [v_eq, add_zero, Source.velocity_eq u', Source.velocity_eq u,
    tape_congr hg, tape_congr hf, sub_self]

/-- Flows really solve the slot difference ODE in a neighborhood, through any time. -/
theorem solution :
    Ev (∀ t, CAt 1 (uncurry m.diff) (m.p, t) ∧
      ∀ᶠ z in 𝓝 (m.p, t), HasDerivAt (m.diff z.1) (m.v z.1 z.2 (m.diff z.1 z.2)) z.2) := by
  evt [m.flows, m.reg, m.center] with flow reg center
  intro t
  obtain ⟨hd, hf⟩ := Ode.contDiffAt_flow_param (v := m.v) le_rfl (flow t) (fun r _ ↦ by
    change ContDiffAt _ _ _ (_, _, m.diff m.p r)
    rw [(center r).2]
    exact (reg r).1)
  have hi : CAt 1 (fun z ↦ (z.1, m.start, z.2, (0 : Source.Slots cfg))) (m.p, t) :=
    contDiffAt_fst.prodMk (contDiffAt_const.prodMk (contDiffAt_snd.prodMk contDiffAt_const))
  exact ⟨hd.comp (m.p, t) (f := fun z ↦ (z.1, m.start, z.2, 0)) hi,
    (hi.continuousAt.eventually hf).mono fun _ h ↦ h.hasDerivAt⟩

/-! ## Linearization growth

Reference solution: metric `G` and frame `z` at parameter center;
`speed` is frame velocity. Full slot Jacobian `jac` is triangular.
Diagonal blocks:
* `A` raw frame linearization; passes at propagator level to
  `Bmat` by frame action. There obtain the desired growth bound.
* `C` voices; even stable.

Thus `growth` via `jac_bd` + Duhamel.
-/

def z : ℋ (ℝ → Source.Frame cfg) := fun t ↦ (m.slots m.p t).1
def G : ℋ GField := tensor (m.piece m.p)
def speed : ℋ (ℝ → Source.Frame cfg → Source.Frame cfg) :=
  Source.frameVel m.G rates
def Bmat : ℋ (ℝ → Source.Frame cfg →L[ℝ] Source.Frame cfg) :=
  fun t ↦ (m.z t).coeff m.G rates t

def A : ℋ (ℝ → Source.Frame cfg →L[ℝ] Source.Frame cfg) := fun t ↦
  fderiv ℝ (m.speed t) (m.z t)

def C : ℋ (ℝ → Source.Voices cfg →L[ℝ] Source.Voices cfg) := fun t ↦
  Source.voiceLin f₀ (m.piece m.p) rates t (m.slots m.p t).1

structure Sound [Cur] : Prop where
  usable (t : ℝ) : Source.Usable cfg.arity f₀ (m.piece m.p) rates t (m.slots m.p t)
  flow (t : ℝ) : HasDerivAt m.z (m.speed t (m.z t)) t

theorem sound : Ev m.Sound := by
  evt [m.body.seat] with seat
  have h t := ((seat t).self_of_nhds t le_rfl).2
  exact ⟨fun t ↦ (h t).usable, fun t ↦ (h t).exact.slots.fst_val⟩

section
variable {m}
omit [Setup] in
theorem Sound.valid [Cur] (h : m.Sound) (t : ℝ) : (m.z t).Valid := (h.usable t).valid

omit [Setup] in
theorem Sound.reg [Cur] (h : m.Sound) (t : ℝ) : CAt 0 m.z t :=
  (contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun t ↦ (h.flow t).continuousAt)).contDiffAt

theorem Sound.temporal [Cur] (h : m.Sound) (t : ℝ) :
    TemporalAt ((cfg.N : ℕ∞) + 2) m.G ((m.z t).1.event t) :=
  Swatch.temporal (h.usable t) (by room)

theorem Sound.speed [Cur] (h : m.Sound) (t : ℝ) :
    CAt 1 (uncurry m.speed) (t, m.z t) :=
  (Source.frameVel_reg (h.valid t) rates (Swatch.temporal (h.usable t) (by room))).chain
    (f := fun v ↦ (rates, v)) (contDiffAt_const.prodMk contDiffAt_id)

end

theorem triangle :
    Ev (∀ t x, (m.jac t x).1 = m.A t x.1 ∧ (m.jac t (0, x.2)).2 = m.C t x.2) := by
  evt [m.sound, m.reg, m.same] with d r e
  intro t x
  have hv : CAt 1 (m.v m.p t) 0 :=
    (r t).2.chain (f := fun v ↦ (t, v)) (contDiffAt_const.prodMk contDiffAt_id)
  have hs : CAt 1 (m.speed t) (m.z t) :=
    (d.speed t).chain (f := fun v ↦ (t, v)) (contDiffAt_const.prodMk contDiffAt_id)
  have dv := (hv.diff le_rfl).along_line
  constructor
  · have h (y) : (m.v m.p t y).1 = m.speed t (m.z t + y.1) - m.speed t (m.z t) := by
      rw [v_eq, e.1, e.2]
      rfl
    apply (dv x).fst_val.unique
    simp only [zero_add, h, Prod.smul_fst]
    exact ((hs.diff le_rfl).along_line x.1).sub_const _
  · refine (dv (0, x.2)).snd_val.unique ?_
    have g (y) : (m.v m.p t (0, y)).2 = m.C t y := by
      let s := m.slots m.p t
      have hu := d.usable t
      rw [v_eq, e.1, e.2, show m.slots m.p t + (0, y) = (s.1, s.2 + y) by
        apply Prod.ext <;> simp [s]]
      change Source.voiceVel _ _ _ _ _ - Source.voiceVel _ _ _ _ _ = _
      rw [Source.voiceVel_eq hu, Source.voiceVel_eq (hu.change _)]
      simp [s, C]
    simpa [Prod.smul_mk, g] using (hasDerivAt_id' (0 : ℝ)).smul_const (m.C t x.2)

theorem jac_reg (s t : ℋ ℝ) : Ev (Ode.Coeff m.jac s t) :=
  m.reg.mono fun r u _ ↦ (r u).2.fderiv (f := m.v m.p) (g := fun _ ↦ 0)
    contDiffAt_const (by simp)

theorem jac_bd (t : ℋ ℝ) : ordinary.Dom (m.jac t) 1 := by
  apply Dom.of_columns
  intro i
  refine ((m.stock t).clean [Sum.inr i] le_rfl).tame.congr ?_
  evt [m.reg] with r
  exact (pds_right [i] (r t).2).symm

/-! ### Frame block -/

theorem safe_z (t : ℋ ℝ) : ordinary.Safe {z : Source.Frame cfg | z.Valid} (m.z t) :=
  Safe.preimage ((m.body.slots_pace t).stock.val.fst.safe) continuous_fst (m.body.pose t)

theorem B_bd (t : ℋ ℝ) : ordinary.Dom (m.Bmat t) 1 := by
  let T := Tape (Fin 4) (Mat 4) (cfg.N + 2)
  let b : ℋ T := tape (cfg.N + 2) m.G (m.ray t)
  have h := m.body.original (m.body.zoned t)
  have hu : ordinary.Safe {g | Temporal g} (m.G (m.ray t)) :=
    h.temporal.map continuous_unpack.continuousOn (fun _ h ↦ h)
  have hs : (m.meter t).Stock (cfg.N + 2) (fun q ↦ tensor (m.piece q)) (m.ray t) :=
    (h.metric.lower (by room)).clm unpackCLM
  have hb : ordinary.Safe {b : T | Temporal (Tape.value b)} b :=
    Safe.preimage (f := Tape.value) (Meter.stock_tape (n := cfg.N + 2) (j := 0) hs).val.safe
      (continuous_apply _) hu
  refine ((hb.prod ((Safe.const (mem_univ rates)).prod (m.safe_z t))).dom_of_continuousOn
    (f := fun p ↦ Source.coeffTape p.1 p.2.1 p.2.2) (fun p h ↦
      (Source.smooth_coeffTape h.2.2 h.1 _).continuousAt.continuousWithinAt)).congr ?_
  evt [m.sound] with d
  exact (Source.Frame.coeff_eq (d.valid t) rates (d.temporal t)).symm

theorem many : 2 ≤ cfg.N := (by norm_num : 2 ≤ 10^6).trans Setup.good.many

/-- Apply growth theorem (`Second.Source.Growth`), using good rates and
the ordinary bounds on `Bmat`. -/
theorem prop_B (s t : ℋ ℝ) (h : Ev (s ≤ t)) :
    ordinary.Dom (Ode.prop m.Bmat s t) (amp s t) := by
  obtain ⟨C, -, hb⟩ := Dom.uniform_ordinary_one (p := fun _ ↦ True) (x := m.Bmat)
    (fun r _ ↦ m.B_bd r)
  refine ⟨Source.growthCost cfg C rates.κ, ?_⟩
  evt [m.sound, h, hb] with d h hb
  have reg : COn 0 m.Bmat (uIcc s t) :=
    Source.cont_coeff (fun r _ ↦ d.valid r) (fun r _ ↦ d.reg r)
      (fun r _ ↦ d.temporal r) rates
  simpa only [amp, abs_of_nonneg (sub_nonneg.mpr h), abs_of_pos (Real.exp_pos _)] using
    Source.FrameMatrix.growth reg (fun r _ ↦
      ⟨_, (Source.Frame.aligned (d.valid r) rates (d.temporal r)).matrix many⟩)
      Setup.good (fun r _ ↦ hb r trivial) Setup.good.pos le_rfl

/-- Pull growth bound back to raw frame variables, by action conjugacy;
action and its inverse are bounded by frame safety. -/
theorem prop_A (s t : ℋ ℝ) (h : Ev (s ≤ t)) :
    ordinary.Dom (Ode.prop m.A s t) (amp s t) := by
  let w : ℋ ℝ := amp s t
  apply Dom.of_clm
  intro x hx
  have ha : ordinary.Dom ((m.z s).action x) 1 :=
    ((m.safe_z s).prod hx.safe_univ_ord).dom_of_continuousOn
      (f := uncurry Source.Frame.action) fun _ h ↦
        (Source.Frame.Valid.smooth_frameAction h.1 _).continuousAt.continuousWithinAt
  have hb : ordinary.Dom (Ode.prop m.Bmat s t) w := m.prop_B s t h
  let y : ℋ (Source.Frame cfg) := w⁻¹ • Ode.prop m.Bmat s t ((m.z s).action x)
  have hy : ordinary.Dom y 1 := by
    simpa [y, w, amp, Real.exp_ne_zero] using (Dom.refl (a := w⁻¹)).smul (hb.eval ha)
  have hz : ordinary.Dom ((m.z t).unaction y) 1 :=
    ((m.safe_z t).prod hy.safe_univ_ord).dom_of_continuousOn
      (f := uncurry Source.Frame.unaction) fun _ h ↦
        (Source.Frame.Valid.smooth_frameUnaction h.1 _).continuousAt.continuousWithinAt
  have h' : ordinary.Dom (w • (m.z t).unaction y) w := by
    simpa using (Dom.refl (a := w)).smul hz
  apply h'.congr
  evt [m.sound] with d
  have eq : (m.z t).action (Ode.prop m.A s t x) =
      Ode.prop m.Bmat s t ((m.z s).action x) :=
    Source.prop_action (fun r _ ↦ d.valid r) (fun r _ ↦ d.reg r)
      (fun r _ ↦ d.temporal r) many (fun r _ ↦ d.flow r) _
  unfold y w amp
  rw [← eq, ← (d.valid t).frameIso_apply, ← map_smul, (d.valid t).frameIso_apply,
    (d.valid t).frameUnaction_action, smul_inv_smul₀ (Real.exp_ne_zero _)]

/-! ### Full Jacobian via cascade -/

theorem prop_first (s t : ℋ ℝ) (le : Ev (s ≤ t)) {x : ℋ (Source.Slots cfg)} (hx : K.g.Dom x 1) :
    K.g.Dom (Ode.prop m.jac s t x).1 (amp s t) := by
  have d := (m.prop_A s t le).of_ordinary.eval (hx.clm (.fst ..))
  simp only [mul_one] at d
  refine d.congr ?_
  evt [m.sound, m.jac_reg s t, m.triangle] with h c tri
  have a : Ode.Coeff m.A s t :=
    fun u _ ↦ (h.speed u).fderiv (f := m.speed) (g := m.z) (h.reg u) (by simp)
  have e := a.eq_prop_apply (f := fun r ↦ (Ode.prop m.jac s r x).1)
    (fun r hr ↦ by
      rw [← (tri r _).1]
      exact ((c.mono left_mem_uIcc hr).hasDerivAt_apply x).fst_val.hasDerivWithinAt)
  simpa using e.symm

/-- Frame block was estimated above. Propagate in voices with
source given by coupling to frame. -/
theorem growth (s t : ℋ ℝ) (le : Ev (s ≤ t)) (short : K.g.Dom (t - s) 1) :
    K.g.Dom (Ode.prop m.jac s t) (amp s t) := by
  obtain ⟨c, δ, hδ, stable⟩ : Ode.UStable K.g m.C t := m.body.part_stable t
  have C (r : ℋ ℝ) (hr : Ev (r ≤ t)) : K.g.Dom (Ode.prop m.C r t) (amp r t) := by
    apply (stable t (Ev.all le_rfl) r hr).trans
    apply Dom.of_le
    evt [hr]
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by linarith only [Setup.good.pos, hδ]) (sub_nonneg.mpr hr))).trans (le_abs_self _)
  apply Dom.of_clm
  intro x hx
  let y : ℋ (ℝ → Source.Slots cfg) := fun r ↦ Ode.prop m.jac s r x
  let f : ℋ (ℝ → Source.Voices cfg) := fun r ↦ (m.jac r ((y r).1, 0)).2
  have mass := Ode.Mass.one short
  -- Estimate the coupling integrand, propagating at the same rate on both legs.
  have source (r : ℋ ℝ) (hr : Ev (r ∈ uIcc s t)) :
      K.g.Dom (Ode.prop m.C r t (f r)) (1 * amp s t) := by
    have ⟨l, u⟩ : Ev (s ≤ r) ∧ Ev (r ≤ t) := by
      rw [← Ev.and_iff]
      evt [le, hr]
      rwa [uIcc_of_le le] at hr
    have d := (m.jac_bd r).of_ordinary.eval ((m.prop_first s r l hx).prodMk Dom.zero)
    apply ((C r u).eval (d.clm (.snd ..))).congr_right
    evt []
    rw [one_mul, one_mul, amp_trans]
  have init := (C s le).eval (hx.clm (.snd ..))
  simp only [mul_one] at init
  -- The desired bound is now immediate by Duhamel.
  refine (m.prop_first s t le hx).prodMk ((init.add (mass.dom_integral
    (f := fun r ↦ Ode.prop m.C r t (f r)) source)).congr ?_)
  -- Verify that the voice projection is precisely given by this Duhamel formula.
  evt [le, m.jac_reg s t, m.triangle, c] with le jac tri c
  have b : Ode.Coeff m.C s t :=
    fun r hr ↦ c r ((uIcc_of_le le ▸ hr : r ∈ Icc s t).2)
  have hy : ContinuousOn y (uIcc s t) := jac.continuousOn_prop.clm_apply continuousOn_const
  have hf : ContinuousOn f (uIcc s t) := (jac.cont.clm_apply
    (hy.fst.prodMk continuousOn_const)).snd
  have e := b.duhamel hf.intervalIntegrable (f := fun r ↦ (y r).2) (fun r hr ↦ by
    dsimp [f]
    rw [← (tri r _).2, ← Prod.snd_add, ← map_add]
    simpa [y] using ((jac.mono left_mem_uIcc hr).hasDerivAt_apply x).snd_val.hasDerivWithinAt)
  simpa [y] using e.symm

/-! ## Moving box -/
variable {t : ℋ ℝ}

omit [Setup] in
theorem width_pos [Cur] (r : ℝ) : 0 < m.width r :=
  mul_pos (Real.rpow_pos_of_pos K.pos _) (Real.exp_pos _)

omit [Setup] in
theorem width_ne [Cur] (r : ℝ) : m.width r ≠ 0 := (m.width_pos r).ne'

theorem sizes (ht : m.Window t) :
    K.g.Dom width₀ (m.width t) ∧ K.g.Dom (m.width t) (K.val ^ (-0.0005 : ℝ)) := by
  have hk := Setup.good.pos
  have : Ladder := inferInstance
  have hp : 8 * Ep.p ≤ 0.0003 := by price
  constructor
  · apply Dom.of_le
    evt [ht] with h
    rw [width, amp, abs_mul, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs]
    exact le_mul_of_one_le_right (abs_nonneg _)
      (Real.one_le_exp (mul_nonneg (by positivity) (sub_nonneg.mpr h.1)))
  · apply Dom.of_le
    evt [ht] with h
    have bound : 2 * rates.κ * (t-m.start) ≤ Real.log K.val * 0.0003 := calc
      _ ≤ 2 * rates.κ * virtualLength := by gcongr; exact sub_le_iff_le_add'.mpr h.2
      _ = Real.log K.val * (8 * Ep.p) := by unfold virtualLength; field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hp (Real.log_nonneg K.one_lt.le)
    rw [Real.norm_of_nonneg (m.width_pos t).le, width, amp, width₀]
    apply le_trans _ (le_abs_self _)
    rw [Real.rpow_def_of_pos K.pos, Real.rpow_def_of_pos K.pos, ← Real.exp_add, Real.exp_le_exp]
    linarith only [bound]

omit [Epoch] [Setup] in
/-- Subspace criterion: symbol on the subspace, transverse derivative symbols
in the full space (with appropriate sizes), joint regularity in full space. -/
private theorem reprice {E L F α β : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E α]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [Axes L β]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {σ : α → β} {A : E → L} (hA : AxisMap (fun i ↦ some (σ i)) A)
    {x : ℋ E} {c : ℋ (β → ℝ)} {s : ℋ ℝ} {g : ℋ (L → F)}
    (hc : UCAt ⊤ g (A x))
    (hf : K.g.Sym ⊤ (fun y ↦ g (A y)) x (c ∘ σ) s)
    (hd : ∀ i, i ∉ range σ → K.g.Sym ⊤ (pd i g) (A x) c (s * c i)) :
    K.g.Sym ⊤ g (A x) c s := by
  classical
  refine ⟨hc, fun w _ _ ↦ ?_⟩
  by_cases h : ∀ i ∈ w, i ∈ range σ
  · let : CanLift β α σ (· ∈ range σ) := ⟨fun _ h ↦ h⟩
    lift w to List α using h with v
    simp only [List.map_map]
    refine (hf.bound v le_top).congr ?_
    evt [hc v.length le_top] with r
    simpa using hA.pds_eq v r
  · push Not at h
    obtain ⟨i, hi, he⟩ := h
    have p := List.perm_cons_erase hi
    refine (((hd i he).bound (w.erase i) le_top).congr_right ?_).congr ?_
    · evt []
      rw [(p.map c).prod_eq, List.map_cons, List.prod_cons, ← mul_assoc]
    evt [hc w.length le_top] with r
    rw [pds_perm (p.trans (List.perm_append_comm (l₁ := [i]))) r, pds_append _ [i]]
    rfl

theorem narrow (ht : m.Window t) : K.g.Dom S.R (m.width t)⁻¹ := by
  have b : K.Bd 0.0001 S.R := by
    simpa using rate m.body.ok (n := 1) (by room)
  have h := (b.mul (Scale.Bd.of_dom (m.sizes ht).2)).mono (by norm_num : _ ≤ (0 : ℝ))
  have d := h.dom.mul_right (m.width t)⁻¹
  simpa [mul_assoc, width_ne] using d

/-- Reprice in the slot variable, to the box width. At zero slot displacement,
the slot RHS is tiny enough (`error`); slot derivatives are clean, as needed
for `reprice` since the slot cost (inverse width) balances the target size. -/
theorem sharpen (ht : m.Window t) :
    m.Joint t (Sum.elim (fun _ ↦ S.R) (fun _ ↦ (m.width t)⁻¹))
      (fun q ↦ uncurry (m.v q)) (t, 0) (m.width t) := by
  have hs := m.stock t
  let A : (X m.n × ℝ) →L[ℝ] (X m.n × Swatch.Node) :=
    (ContinuousLinearMap.id ℝ _).prodMap (.inl ..)
  refine reprice (σ := Sum.map id Sum.inl)
    (AxisMap.of_linear A (by rintro (i | i) <;> rfl)) (x := (m.p, t))
    hs.val.view.uc ?_ ?_
  · exact ((m.error t).mono (m.sizes ht).1).cost (by rintro (i | i) <;> exact Dom.refl)
  · rintro (i | i | i) hi
    · exact (hi ⟨Sum.inl i, rfl⟩).elim
    · exact (hi ⟨Sum.inr i, rfl⟩).elim
    simp only [Sum.elim_inr, mul_inv_cancel₀, width_ne, ne_eq, not_false_eq_true]
    refine ((hs.clean [Sum.inr i] le_rfl).view.cost ?_).congr ?_
    · rintro (i | i | i)
      · exact Dom.refl
      · exact Dom.refl
      exact m.narrow ht
    evt [hs.val.view.uc 1 le_top] with h
    filter_upwards [h.ev_nat] with q hq
    exact (pds_right [Sum.inr i] hq).symm

omit [Setup] in
theorem short (ht : m.Window t) : K.g.Dom (t - m.start) 1 := by
  have d : K.g.Dom (Real.log K.val) 1 := by simpa using K.log_mag.bd.dom
  have v : K.g.Dom virtualLength 1 := by
    simpa [virtualLength, div_eq_mul_inv] using
      ((Dom.const (4 * Ep.p)).mul d).mul (Dom.const rates.κ⁻¹)
  apply v.mono_left
  evt [ht] with h
  rw [Real.norm_of_nonneg (sub_nonneg.mpr h.1)]
  exact (sub_le_iff_le_add'.mpr h.2).trans (le_abs_self _)

omit [Setup] in
theorem Window.segment {m : Mirror S} (ht : m.Window t)
    (r : ℋ ℝ) (hr : Ev (r ∈ uIcc m.start t)) :
    m.Window r ∧ Ev (r ≤ t) ∧ K.g.Dom (t-r) 1 := by
  obtain ⟨h, le⟩ : m.Window r ∧ Ev (r ≤ t) := by
    unfold Window
    rw [← Ev.and_iff]
    evt [ht, hr] with h hr
    rw [uIcc_of_le h.1] at hr
    exact ⟨⟨hr.1, hr.2.trans h.2⟩, hr.2⟩
  exact ⟨h, le, by simpa using (m.short ht).sub (m.short h)⟩

/-- One box from start through t, with unit mass **density**.
Repricing from local `sharpen` to end parameter prices costs subpower by
soft weight and short duration. Box-to-box propagation by `growth`. -/
theorem box (ht : m.Window t) :
    Ode.BoxField K.g ⊤ m.v m.p (m.diff m.p) m.start t (m.pc t)
      (fun r _ ↦ (m.width r)⁻¹) (fun _ ↦ S.R) ⊤ := by
  have e : Ev (m.diff m.p = fun _ ↦ 0) := m.center.mono fun h ↦ funext fun r ↦ (h r).2
  evrw [e]
  apply Ode.BoxField.of_drift (.one (m.short ht))
  · intro r hr
    obtain ⟨hw, hle, d⟩ := ht.segment r hr
    refine ⟨m.body.coverR, fun i ↦ ⟨?_, ?_⟩⟩
    · exact ((m.sharpen hw).coord i).val.trans (by
        simpa using m.body.coverR.mul_right (m.width r))
    simp only [div_inv_eq_mul, one_mul]
    apply ((m.sharpen hw).coord i).drift.cost
    rintro (j | j)
    · exact (m.body.weight j).short hle d
    · exact Dom.refl
  · simp only [inv_inv]
    apply Ode.BoxProp.iso
    intro r hr u hu
    obtain ⟨_, le, sh⟩ := (ht.segment r hr).1.segment u hu
    refine ((Dom.refl (a := m.width u)).smul (m.growth u r le sh)).congr_right (Ev.all ?_)
    intro
    unfold width
    rw [mul_comm _ (amp u r), mul_left_comm, amp_trans]

/-- Slot difference within box (in symbol sense) via ODE estimate. -/
theorem diff_est (ht : m.Window t) : m.AtT m.diff t (m.width t) := by
  have := (m.box ht).drift_ivp (x := fun _ ↦ 0) le_top ((m.flows).mono fun h ↦ h t)
  have d : K.g.Drift ⊤ (uncurry m.diff) (m.p, t)
      (Sum.elim (m.pc t) (fun _ ↦ S.R)) (m.width t) := by
    apply Drift.of_coord
    intro i
    simpa only [inv_inv] using! this (fun _ ↦ .const _) i
  refine d.sym (Dom.of_le ?_)
  evt [m.center] with h
  simp [(h t).2]

/-! ## Putting it together -/

theorem close (t : ℋ ℝ) (ht : Ev (t ≤ m.start + virtualLength)) :
    m.AtT (m.virtual - m.slots) t (K.val ^ (-0.0005 : ℝ)) := by
  simp only [virtual, add_sub_cancel_left]
  by_cases hw : m.Window t
  · exact (m.diff_est hw).mono (m.sizes hw).2
  · refine Sym.zero.congr ?_
    rw [Window, ← Ev.not_iff] at hw
    evt [hw, ht, m.past] with h ht hp
    have le : t < m.start := lt_of_not_ge (fun e ↦ h ⟨e, ht⟩)
    filter_upwards [continuousAt_fst.eventually hp, continuousAt_snd.eventually
      (gt_mem_nhds (le.trans (lt_add_one _)))] with q hq h
    exact hq q.2 h

omit [Setup] in
theorem half : (m.discount 50).Body 10 := by
  have h := m.reserve.discount (i := 50) (by norm_num)
  norm_num at h
  exact h.lower (by norm_num)

/-- Deviation bound: the nudge contribution is amply small; the
reference contribution gains from discounting, since we test with
the full reserve. -/
theorem dev {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {c : ℋ (ι → ℝ)} {t : ℋ ℝ}
    {f g : ℋ (X m.n → E → F)} {y : ℋ E} {b : ℝ}
    (hf : (m.discount 50).Joint t c f y 1)
    (hg : m.Joint t c (g-f) y (K.val ^ b)) (hb : b ≤ -0.0005) :
    m.Joint t c (fun q ↦ g q - f m.p) y trimOut := by
  have h : K.g.Dom (K.val ^ b) trimOut := by
    simp only [trimOut, H_pow]
    have : Ladder := inferInstance
    exact ((K.pow_mag _).bd.mono (hb.trans (by price))).dom
  have d : m.Joint t c (fun q ↦ f q - f m.p) y trimOut := by
    simpa [chip.output] using! m.discount_dev (by norm_num) hf
  exact ((hg.mono h).add d).congr
    (Ev.all (Eventually.of_forall fun _ ↦ (sub_add_sub_cancel ..).symm))

theorem result : S.Virtual m.pc m.p m.x m.B m.start m.b m.f where
  germ := by
    evt [m.body.seat, m.usable, m.solution, m.past, m.center] with seat usable sol past center
    intro t _
    obtain ⟨reg, der⟩ := sol t
    have tend : Tendsto (fun z ↦ (z.1, z.2, uncurry m.diff z))
        (𝓝 (m.p, t)) (𝓝 (m.p, t, 0)) := by
      rw [← (center t).2]
      exact continuousAt_fst.prodMk (continuousAt_snd.prodMk reg.continuousAt)
    filter_upwards [tend.eventually (usable t), continuousAt_fst.eventually (seat (t + 1)),
      continuousAt_snd.eventually (gt_mem_nhds (lt_add_one t)),
      continuousAt_fst.eventually past, reg.ev_nat, der] with ⟨q, r⟩ hu s le hp hr d
    have b := (s r le.le).2
    -- Add the relative slot derivative to that of the seated reference.
    have hd : HasDerivAt (m.virtual q)
        (Source.velocity (m.f q) (m.g q) rates r (m.virtual q r)) r := by
      rw [v_eq] at d
      have bd : HasDerivAt (m.slots q)
          (Source.velocity f₀ (m.piece q) rates r (m.slots q r)) r := b.exact.slots
      simpa using! bd.add d
    refine ⟨hu, hd, Swatch.skew_zero hu hd ?_, fun h ↦ ?_⟩
    · have dc : CAt 1 (m.diff q) r :=
        hr.chain (f := fun r ↦ (q, r)) (contDiffAt_const.prodMk contDiffAt_id)
      exact (b.pose.lower (by room)).add dc.fst.fst
    · change m.slots q r + m.diff q r = _
      rw [hp r h, add_zero]
      rfl
  close t ht := m.close t ht
  slot_dev t ht := m.dev (f := m.slots) (m.half.slots t) (m.close t ht) le_rfl
  lab_dev y hz := by
    simp only [Swatch.back_eq] at hz
    simp only [Swatch.piece_eq]
    exact m.dev (f := m.piece) ((m.half.original hz).metric.val.view)
      ((m.delta hz).1.val) (by norm_num)

end Mirror

theorem virtual [Setup] : VirtualFacts where
  virtual {_ n pc p x B start b f} hs hp hn :=
    Mirror.result ⟨⟨n, pc, p, x, B⟩, start, b, f, Swatch.Body.of_plot hs hp, hn⟩
  lift {S w x B d} hs hx hw hd := by
    simp only [chip.input] at hx
    have h : (Swatch.single S x B).Body 10 :=
      (Swatch.Body.single hs hx).lower (by norm_num)
    exact h.lift hw hd

end SkeinRoom

-- end internal

/-- Virtual solution estimates + first-order lift of prescribed frame error. -/
public theorem virtualFacts : Usually VirtualFacts := /-impl-/
  SkeinRoom.Setup.usually.mono fun _ ↦ SkeinRoom.virtual

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
