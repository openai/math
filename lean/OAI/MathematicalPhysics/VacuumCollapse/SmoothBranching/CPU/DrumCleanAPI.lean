module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumTuned
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumCoreAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationStock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CodeCalendarParam
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Reduced.ReducedAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.GeometryAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar

/-!
# Clean drum API

Analytic control of station coefficients and their direction formulas
on the whole time axis. The sensors needed
at an event are always covered by `InEar`.

* `DrumClean`: contract for stationary drums, at any tiny request.
* `CleanAt`: in the slightly enlarged disk of a clean ticket. Includes
  direction estimates: `Voice` is the input condition.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Stab Ultra Param EAlg WJ
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

lemma jet_of_lim [Scale] {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : Hy ℕ} {f : Hy (E → F)} {x : Hy E}
    (h : JetAt (Budget.level YY) k 1 f x) : Jet k 0 0 f x := by
  rw [Jet.zero_iff]
  simpa only [Real.rpow_zero] using h.mono_budget level_le_sub

section
variable [Scale]

/-- Field jet cost at possible sensors. -/
def Heard (a : Hy ℝ) (m : Hy Fld) (x : Hy (V 4)) :=
  ∀ y : Hy (V 4), InEar x y → Jet 1 0 a m y

/-- Direction at an event (for through `k` output derivatives). -/
structure Voice (k : Hy ℕ) (a : Hy ℝ) (m : Hy Fld) (x : Hy (V 4)) : Prop where
  le : Ev (k ≤ health + 100)
  jet : Jet (k + 2) 0 a m x
  heard : Heard a m x

lemma Voice.std {k : Hy ℕ} {a : Hy ℝ} {m : Hy Fld} {x : Hy (V 4)}
    (h : Voice k a m x) : Std YY k :=
  (std_health.map (· + 100)).of_le h.le

variable [Fact Scale.Ok] {k k' : Hy ℕ} {a b : Hy ℝ} {f g : Hy Fld} {x : Hy (V 4)}

namespace Voice

lemma zero (l : Ev (k ≤ health + 100)) : Voice k a 0 x :=
  ⟨l, Jet.zero, fun _ _ => Jet.zero⟩

variable (h : Voice k a f x)
include h

omit [Fact Scale.Ok] in
lemma of_le (l : Ev (k' ≤ k)) : Voice k' a f x :=
  ⟨(l.and h.le).mono fun g => g.1.trans g.2, h.jet.of_le (l.mono fun g => by omega), h.heard⟩

lemma mono_cost (e : Ev (b ≤ a)) : Voice k b f x :=
  ⟨h.le, h.jet.mono_cost e, fun y hy => (h.heard y hy).mono_cost e⟩

lemma add (h' : Voice k a g x) : Voice k a (f + g) x :=
  ⟨h.le, h.jet.add h'.jet, fun y hy => (h.heard y hy).add (h'.heard y hy)⟩

omit [Fact Scale.Ok] in
lemma congr (ex : Ev (g =ᶠ[𝓝 x] f)) (e : ∀ y : Hy (V 4), InEar x y → Ev (g =ᶠ[𝓝 y] f)) :
    Voice k a g x :=
  ⟨h.le, h.jet.congr ex, fun y hy => (h.heard y hy).congr (e y hy)⟩

omit [Fact Scale.Ok] in
lemma jet_two : Jet 2 0 a f x := h.jet.of_le (.of_forall (by omega))

end Voice

end

variable [Cal.Device] [Cal.Program] [Bench] [Stock]

/-- Ticket at a tiny request. -/
def CleanTicket (tk : Hy Station) : Prop :=
  ∃ q : Hy Req, IsTiny q ∧ Ev (tk = factory q)

lemma cleanTicket {q : Hy Req} (h : IsTiny q) : CleanTicket (factory q) :=
  ⟨q, h, .of_forall rfl⟩

structure CleanAt (tk : Hy Station) (x : Hy (V 4)) : Prop where
  ticket : CleanTicket tk
  radius : Ev (rad (sp x) ≤ 0.13295)

lemma CleanTicket.atPoint {tk : Hy Station} (h : CleanTicket tk) {x : Hy (V 4)}
    (hx : Ev (rad (sp x) ≤ 0.13295)) : CleanAt tk x :=
  ⟨h, hx⟩

variable [Scope]

class DrumClean : Prop where
  field {tk : Hy Station} {x : Hy (V 4)} : CleanAt tk x →
    JetAt (Budget.level YY) (health + 200) 1 (uT tk) x
  good {tk : Hy Station} {x : Hy (V 4)} : CleanAt tk x →
    Warm Reduced.Good (uT tk x)
  env_bound {tk : Hy Station} (h : CleanTicket tk) (x : Hy (V 4)) {k : Hy ℕ} :
    Std YY k → JetAt (Budget.level YY) k 1 (envT tk) x
  denv_typed [Scale] [Fact Scale.Ok] {tk : Hy Station} {x : Hy (V 4)} {a : Hy ℝ} {m : Hy Fld} :
    CleanTicket tk → Heard a m x → Typed 0 a (denvT tk m) x
  env_sub [Scale] [Fact Scale.Ok] {tk tk' : Hy Station} {x : Hy (V 4)} {a : Hy ℝ} :
    CleanTicket tk → CleanTicket tk' → Heard a (uT tk - uT tk') x →
    Typed 0 a (envT tk - envT tk') x
  denv_sub [Scale] [Fact Scale.Ok] {tk tk' : Hy Station} {x : Hy (V 4)} {a b : Hy ℝ}
      {m : Hy Fld} :
    CleanTicket tk → CleanTicket tk' → Heard a (uT tk - uT tk') x → Heard b m x →
    Typed 0 (a + b) (denvT tk m - denvT tk' m) x
  env_cd {tk : Hy Station} (h : CleanTicket tk) :
    Ev (ContDiff ℝ ∞ (envT tk))
  denv_cd {tk : Hy Station} (h : CleanTicket tk) (m : Hy Fld) :
    Ev (ContDiff ℝ ∞ (denvT tk m))
  period {tk : Hy Station} (h : CleanTicket tk) : Ev (Scope.P tk = cal.P)
  periodic_u {tk : Hy Station} (h : CleanTicket tk) :
    Ev (Function.Periodic (uT tk) (tx (Scope.P tk) 0))
  periodic_state {tk : Hy Station} (h : CleanTicket tk) :
    Ev (Function.Periodic (stateT tk) (tx (Scope.P tk) 0))
  span_lim {tk : Hy Station} (h : CleanTicket tk) :
    Lim (sceneT tk).setup.span
  extends_touch {tk : Hy Station} (h : CleanTicket tk) :
    Ev (∀ m x, Touche tk m x → dstateExtT tk m x = dstateT tk m x)

namespace CleanTicket
export DrumClean (env_bound denv_typed env_sub denv_sub env_cd denv_cd period periodic_u
  periodic_state span_lim extends_touch)
end CleanTicket

namespace CleanAt
export DrumClean (field good)
end CleanAt

variable [DrumClean] {tk : Hy Station} {x : Hy (V 4)}

lemma CleanTicket.periodic_lin (h : CleanTicket tk) :
    Ev (Function.Periodic (linT tk) (tx (Scope.P tk) 0)) :=
  h.periodic_state.mono fun e => e.comp _

lemma CleanTicket.env_typed [Scale] (h : CleanTicket tk) :
    Typed 0 0 (envT tk) x :=
  fun _ sk => jet_of_lim (h.env_bound _ sk)

namespace CleanAt
open scoped Ultra.UPar
variable (h : CleanAt tk x)
include h

lemma firm : Firm (uT tk) x :=
  have b : JetAt (Budget.level YY) 2 1 (uT tk) x := h.field.of_le (by upar)
  ⟨b.cd, (b.j2 (k := 0)).val, h.good⟩

lemma warm : Warm State.Good (stateT tk x) :=
  warm_state (h.ticket.env_bound _ (.const 0)).val h.firm.lim h.good

lemma state_bound : JetAt (Budget.level YY) (health + 100) 1 (stateT tk) x :=
  (h.ticket.env_bound _ (by upar)).prodMk ((h.field.of_le (by upar)).j2)

lemma transform_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Hy (State → E)} (s : Std YY F)
    (e : Ev (∀ z, State.Good z → ContDiffAt ℝ ∞ F z)) :
    JetAt (Budget.level YY) (health + 100) 1 (fun y => F (stateT tk y)) x :=
  h.state_bound.comp_left
    (h.warm.jetAt s (by upar) (e.mono fun b z g => (b z g).of_le
      (WithTop.coe_le_coe.mpr le_top)))
    (Budget.level_powers _ (by upar))

lemma accel_bound : JetAt (Budget.level YY) (health + 100) 1 (accelT tk) x :=
  h.transform_bound (.const _) state_resid_cd

lemma lin_bound : JetAt (Budget.level YY) (health + 100) 1 (linT tk) x :=
  h.transform_bound (.const _) state_lin_cd

lemma dlin_symbol (m : Hy Fld) :
    Ev ((dlinT tk m x).a = fderiv ℝ Reduced.psym (uT tk x) (m x)) :=
  h.good.ev_good.mono fun g => Reduced.fderiv_lin_a g _

lemma dlin_principal (m : Hy Fld) :
    Ev ((dlinT tk m x).a.IsSymm ∧ (dlinT tk m x).a 0 0 = 0) := by
  filter_upwards [h.good.ev_good, h.dlin_symbol m] with i g e
  rw [e]
  refine ⟨Reduced.fderiv_psym_sym .., ?_⟩
  have p := Varies.line (uT tk x) (m x)
  have b := ((p.map (Reduced.psym_diff g)).apply 0).apply 0
  exact b.unique ((Varies.const (-1)).congr
    ((p.tendsto.eventually (Reduced.isOpen_good.mem_nhds g)).mono fun _ hg => hg.goodA.2.symm))

variable [Scale]

lemma field_jet : Jet (health + 200) 0 0 (uT tk) x := jet_of_lim h.field

lemma state_jet : Jet (health + 100) 0 0 (stateT tk) x := jet_of_lim h.state_bound

lemma accel_jet : Jet (health + 100) 0 0 (accelT tk) x := jet_of_lim h.accel_bound

lemma lin_jet : Jet (health + 100) 0 0 (linT tk) x := jet_of_lim h.lin_bound

end CleanAt

variable [Scale] {k : Hy ℕ} {a : Hy ℝ} {m : Hy Fld}

namespace CleanAt
variable [Fact Scale.Ok] (h : CleanAt tk x)
include h

lemma dstate_jet (v : Voice k a m x) : Jet k 0 a (dstateT tk m) x :=
  ((h.ticket.denv_typed v.heard).jet v.std).prodMk v.jet.j2_zero

lemma dtransform_jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : Voice k a m x) {F : Hy (State → E)} (s : Std YY F)
    (e : Ev (∀ z, State.Good z → ContDiffAt ℝ ∞ F z)) :
    Jet k 0 a (fun y => fderiv ℝ F (stateT tk y) (dstateT tk m y)) x := by
  have j := (jet_of_lim (h.transform_bound (s.map (fderiv ℝ))
    (e.mono fun c z g => (c z g).fderiv_right (by decide)))).of_le v.le
  simpa only [zero_add] using! j.clm_apply (h.dstate_jet v) v.std

lemma dlin_jet (v : Voice k a m x) : Jet k 0 a (dlinT tk m) x :=
  h.dtransform_jet v (.const _) state_lin_cd

lemma daccel_jet (v : Voice k a m x) : Jet k 0 a (daccelT tk m) x :=
  h.dtransform_jet v (.const _) state_resid_cd

end CleanAt

namespace CleanTicket
open scoped Ultra.Grow
variable (h : CleanTicket tk) (v : Voice k a m x)
include h v

lemma touche : Ev (∀ᶠ y in 𝓝 x, Touche tk m y) := by
  let d : Hy ℝ := (sceneT tk).setup.span
  have hear : Ev (∀ z, (rad (sp z) ≤ 0.121 ∧ |z 0 - x 0| ≤ d + 1) →
      ContDiffAt ℝ 1 m z) := by
    rw [ev_forall]
    intro z
    rw [ev_imp]
    intro e
    have hd : d ≲[Budget.level YY] 1 := h.span_lim
    have t : z 0 - x 0 ≲[Budget.level YY] 1 := by ugrow [e.mono And.right, hd]
    exact (v.heard z ⟨t, e.mono And.left⟩).cd
  have j : Jet 2 0 a m x := v.jet.of_le (.of_forall (Nat.le_add_left ..))
  filter_upwards [hear, j.cd] with i hi c
  filter_upwards [c.eventually (by decide), Metric.ball_mem_nhds x one_pos] with y c s
  refine ⟨c, fun z hz e => hi _ ⟨hz, (abs_sub_le _ (y 0) _).trans (add_le_add e ?_)⟩⟩
  rw [Metric.mem_ball, dist_eq_norm] at s
  exact (norm_le_pi_norm (y - x) 0).trans s.le

lemma dstate_ext : Ev (dstateExtT tk m =ᶠ[𝓝 x] dstateT tk m) := by
  filter_upwards [h.extends_touch, h.touche v] with i e g
  exact g.mono fun _ t => e _ _ t

lemma dlin_ext : Ev (dlinExtT tk m =ᶠ[𝓝 x] dlinT tk m) :=
  (h.dstate_ext v).mono fun e => e.mono fun _ g => congrArg _ g

lemma daccel_ext : Ev (daccelExtT tk m =ᶠ[𝓝 x] daccelT tk m) :=
  (h.dstate_ext v).mono fun e => e.mono fun _ g => congrArg _ g

end CleanTicket

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
