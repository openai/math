module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Trial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CodeCalendarWork
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Req.Feasible
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar

/-!
# Annual tickets: execution interface

Execution of the two-pass calendar recipe; cf Vn.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false

open Param Code Ultra Stab Feas

variable [Cal.Device] [Cal.Program] [Built]

/-- Availability of a trial ticket (not necessarily on the calendar). -/
structure Trial.Feasible [Session] (p : Precision) (W : Work) (t : Var Trial) : Prop where
  live : ∀ [Point], Active W → Trial.Live t
  req : Req.Feasible p W t.req
  wave (b : Hy Bool) : Comp (plan p) W (t.wave b)
  N (b : Hy Bool) : Comp (plan p) W (t.N b)
  Q (b : Hy Bool) : Comp (plan p) W (t.Q b)
  shift {e : Hy Link} : Ev (e ∈ layout.links) → Comp (plan p) W (t.focus e).shift
  dil {e : Hy Link} : Ev (e ∈ layout.links) → Comp (plan p) W (t.focus e).dil
  tilt {e : Hy Link} : Ev (e ∈ layout.links) → Comp (plan p) W (t.tilt e)

lemma Trial.Feasible.enabled [Session] {p : Precision} {W : Work} {t : Var Trial}
    (h : Trial.Feasible p W t) : p.Enabled :=
  h.req.enabled

class TunerExec [Dock] [Tuner] : Prop where
  tilt [Session] {p : Precision} {W : Work} {t : Var Trial} : Trial.Feasible p W t →
    ∀ {y : Var ℕ}, YearHere W y →
      (∀ [Point], Active W → Trial.Idle t ∧ Trial.On t y) →
      Here W (listed t y) →
      ∀ {e : Hy Link}, Ev (e ∈ layout.links) → Here W (e.src.bank = Calendar.bank y) →
      Comp (plan p) W (recipe t y e)

class AnnualExec [Annual] : Prop where
  feasible [Session] {W : Work} {z : Var Plate} : PlateHere W z →
    ∀ {p : Precision}, p.Enabled → Trial.Feasible p W (actual z)
  feasible_aux [Session] {W : Work} {z : Var Plate} : PlateHere W z →
    ∀ {p : Precision}, p.Enabled → Trial.Feasible p W (aux z)

namespace PlateHere
export AnnualExec (feasible feasible_aux)
end PlateHere

variable [Session]

namespace Trial.Live
open scoped Ultra.Grow Ultra.UPar

variable [Point] {t : Hy Trial}

lemma big (ht : Trial.Live t) : Ev ((model.base : ℝ) ^ 512 * t.req.h ≥ 1) := by
  have s := (model.huge_base.of_level YY_le_TicketLvl).one_strict
  have e := Budget.level_le_subpow YY model.base
  ugrow [s, e, ht.h, hh_session, model.huge_base.pos, ht.h_pos]

omit [Cal.Device] [Cal.Program] [Built] [Session] [Point] in
private lemma wide_of_ok (q : Req) (n : Node) {p i : ℕ} {d : ℝ}
    (ok : q.ok d (p * Real.log 2))
    (hp : 0 < p) (hd : 1 ≤ d)
    (h : 0 < q.h) (b : 1 ≤ ((2 ^ i : ℕ) : ℝ) ^ 512 * q.h) :
    1 ≤ 10 ^ 6 * (i : ℝ) * q.slip n := by
  obtain ⟨small, sl⟩ := ok.resolve_left (h.ne' <| ·.1)
  have e : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have l := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have f := (le_div_iff₀ (by positivity)).mp (sl n).1
  have f' : Real.log 2 / 10 ≤ q.slip n * Real.log q.h⁻¹ := by
    refine le_trans ?_ f
    calc
      _ = 1 / 10 * (1 * Real.log 2) := by ring
      _ ≤ _ := by gcongr
  have g : 0 < q.slip n :=
    pos_of_mul_pos_left ((by positivity : 0 < Real.log 2 / 10).trans_le f')
      (Real.log_nonneg ((one_le_inv₀ h).mpr small.2.le))
  have B := Real.log_le_log (inv_pos.mpr h) ((inv_le_iff_one_le_mul₀ h).mpr b)
  rw [Real.log_pow, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_ofNat] at B
  have B' : 1 ≤ 5120 * (i : ℝ) * q.slip n := by
    refine le_of_mul_le_mul_right ?_ l
    linarith [f'.trans (mul_le_mul_of_nonneg_left B g.le)]
  refine B'.trans ?_
  gcongr; norm_num

lemma wide [Cal.DeviceOK] (ht : Trial.Live t) :
    Ev (∀ n, 1 ≤ 10 ^ 6 * (model.index : ℝ) * t.req.slip n) := by
  filter_upwards [ht.tiny.ok, Cal.DeviceOK.valid, show Ev (1 ≤ Λ) by upar, ht.h_pos, ht.big]
    with _ ok v hd h b n using wide_of_ok _ _ ok v.P_pos hd h b

/-! Every field needed for computations is moderate at both
precisions (only need `Live`, not `Feasible`). -/

structure Costs (t : Hy Trial) (p : Precision) : Prop where
  h : t.req.h ≐[(plan p).poly] 1
  alpha1 : t.req.alpha1 ≲[(plan p).poly] 1
  pin : t.req.pin ≲[(plan p).poly] 1
  slip (n : Hy Node) : t.req.slip n ≐[(plan p).poly] 1
  reqTilt (i : Hy Hb.TiltKey) : t.req.tilt i ≲[(plan p).poly] 1
  wave (b : Hy Bool) : t.wave b ≐[(plan p).poly] 1
  N (b : Hy Bool) : t.N b ≐[(plan p).poly] 1
  Q (b : Hy Bool) : t.Q b ≲[(plan p).poly] 1
  shift {e : Hy Link} : Ev (e ∈ layout.links) → (t.focus e).shift ≲[(plan p).poly] 1
  dil {e : Hy Link} : Ev (e ∈ layout.links) → (t.focus e).dil ≲[(plan p).poly] 1
  tilt {e : Hy Link} : Ev (e ∈ layout.links) → ‖t.tilt e‖ ≲[(plan p).poly] 1

lemma costs [Cal.DeviceOK] [Cal.ProgramOK] (ht : Trial.Live t) (p : Precision) :
    Costs t p := by
  have le := level_le_sub.trans p.sub_le
  have N (b : Hy Bool) : t.N b ≐[(plan p).poly] 1 := by
    ugrow [le, ht.N b, session_ok.L_sub, p.sub_le]
  constructor
  · ugrow [ht.h, le, p.hh_same]
  · ugrow [ht.tiny.alpha1, le,
      (Cal.ProgramOK.std_script.map Script.lim).level_bound]
  · exact ht.tiny.pin.bound.mono le
  · intro n
    ugrow [N n.bank, ht.slip.mono (fun h => h n)]
  · exact fun i => (ht.tiny.tilt i).bound.mono le
  · intro b
    ugrow [ht.wave b, le, p.hh_same]
  · exact N
  · exact fun b => (ht.defocus b).bound.mono le
  · intro e he
    have hs : Std ReaderLvl σR := by upar
    ugrow [le, ht.shift he, p.hh_rpow (hs.mono p.min)]
  · intro e he
    ugrow [le, ht.dil he, p.hh_rpow (.const 0.8)]
  · exact fun he => (ht.tilt he).mono le

end Trial.Live

namespace Trial.Feasible

variable {p : Precision} {W : Work} {t : Var Trial}

lemma mono (h : Feasible p W t) {V : Work} (e : V ⊒[model] W) :
    Feasible p V t where
  live a := h.live (a.up e)
  req := h.req.mono e
  wave b := (h.wave b).mono e
  N b := (h.N b).mono e
  Q b := (h.Q b).mono e
  shift he := (h.shift he).mono e
  dil he := (h.dil he).mono e
  tilt he := (h.tilt he).mono e

lemma congr {s : Var Trial} (h : Feasible p W t) (e : Here W (t = s)) :
    Feasible p W s := by
  have g : ∀ [Point], Active W → Live s := fun a => (h.live a).congr (e.ev a)
  refine ⟨g, ⟨h.enabled, fun a => (g a).tiny, fun a => (g a).h_pos,
    fun a => (g a).big, fun a => ?_, h.req.h.congr ?_, h.req.alpha1.congr ?_,
    h.req.pin.congr ?_, fun n => (h.req.slip n).congr ?_, fun i => (h.req.tilt i).congr ?_⟩,
    fun b => (h.wave b).congr ?_, fun b => (h.N b).congr ?_, fun b => (h.Q b).congr ?_,
    fun b => (h.shift b).congr ?_, fun b => (h.dil b).congr ?_, fun b => (h.tilt b).congr ?_⟩
  · filter_upwards [e.ev a, h.req.wide a] with _ eq w
    simpa only [eq] using w
  all_goals exact e.map fun eq => by rw [eq]

variable [Cal.DeviceOK] [Cal.ProgramOK]

lemma demote (h : Feasible .high W t) (p : Precision) :
    Feasible p W t where
  live := h.live
  req := { h.req with
    enabled := fun _ => h.enabled rfl
    tilt i := (h.req.tilt i).demote_real p (fun a => ((h.live a).costs p).reqTilt i) }
  wave b := (h.wave b).demote_real p fun a => (((h.live a).costs p).wave b).1
  N b := (h.N b).demote_real p fun a => (((h.live a).costs p).N b).1
  Q b := (h.Q b).demote_real p fun a => ((h.live a).costs p).Q b
  shift he := (h.shift he).demote_real p fun a => ((h.live a).costs p).shift he
  dil he := (h.dil he).demote_real p fun a => ((h.live a).costs p).dil he
  tilt he := (h.tilt he).demote p fun a => ((h.live a).costs p).tilt he

lemma wavelength (h : Feasible p W t) : Comp (plan p) W t.req.h :=
  h.req.h.demote_real p fun a => ((h.live a).costs p).h.1

lemma alpha1 (h : Feasible p W t) : Comp (plan p) W t.req.alpha1 :=
  h.req.alpha1.demote_real p fun a => ((h.live a).costs p).alpha1

lemma pin (h : Feasible p W t) : Comp (plan p) W t.req.pin :=
  h.req.pin.demote_real p fun a => ((h.live a).costs p).pin

lemma slip (h : Feasible p W t) (n : Hy Node) : Comp (plan p) W (t.req.slip n) :=
  (h.req.slip n).demote_real p fun a => (((h.live a).costs p).slip n).1

end Trial.Feasible

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
