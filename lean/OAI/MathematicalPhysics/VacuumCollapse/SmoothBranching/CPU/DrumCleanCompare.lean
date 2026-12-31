module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumCleanAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar

/-!
# Comparing clean tickets

On `TicketMatch`: field values have small difference; the same holds
through higher derivatives with a loss proportional to derivative
count. This yields `MatchAt` (the local criterion), and hence closeness
not just of the clean but also the direction coefficients.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Stab Ultra Param EAlg WJ
open scoped ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

private lemma complete_clm (Dom Cod : Type) [NormedAddCommGroup Dom] [NormedSpace ℝ Dom]
    [NormedAddCommGroup Cod] [NormedSpace ℝ Cod] [CompleteSpace Cod] :
    CompleteSpace (Dom →L[ℝ] Cod) := inferInstance

@[upar_def]
def fade (w : Hy ℝ) (k : Hy ℕ) : Hy ℝ :=
  w * (1 - (k + 2) / (health + 200))

variable [Cal.Device] [Cal.Program] [Bench] [Stock] [Scope] [Scale]

structure MatchAt (k : Hy ℕ) (a : Hy ℝ) (tk tk' : Hy Station) (x : Hy (V 4)) : Prop where
  left : CleanAt tk x
  right : CleanAt tk' x
  std : Std YY a
  pos : Ev (0 < a)
  diff : Voice k a (uT tk - uT tk') x

structure TicketMatch (w : Hy ℝ) (tk tk' : Hy Station) : Prop where
  left : CleanTicket tk
  right : CleanTicket tk'
  std : Std YY w
  pos : Ev (0 < w)
  val (x : Hy (V 4)) : Ev (rad (sp x) ≤ 0.13295) →
    ‖uT tk x - uT tk' x‖ ≲[sub] hh ^ w

variable {k : Hy ℕ} {a b w : Hy ℝ} {tk tk' : Hy Station} {x : Hy (V 4)} {m : Hy Fld}
  [Fact Scale.Ok] [DrumClean]

namespace MatchAt
variable (h : MatchAt k a tk tk' x)
include h

lemma env : Typed 0 a (envT tk - envT tk') x :=
  h.left.ticket.env_sub h.right.ticket h.diff.heard

lemma state : Jet k 0 a (stateT tk - stateT tk') x :=
  (h.env.jet h.diff.std).prodMk <| h.diff.jet.j2_zero.congr
    ((h.left.firm.cd.and h.right.firm.cd).mono fun g => (j2_sub_germ g.1 g.2).symm)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : Hy (State → E)} (s : Std YY F)
    (e : Ev (∀ z, State.Good z → ContDiffAt ℝ ∞ F z))

include s e in
lemma transform :
    Jet k 0 a (fun y => F (stateT tk y) - F (stateT tk' y)) x :=
  Taylor.diff (h.right.state_jet.of_le h.diff.le) h.right.warm h.diff.std h.std h.pos h.state s e

lemma accel : Jet k 0 a (accelT tk - accelT tk') x :=
  h.transform (.const _) state_resid_cd

lemma lin : Jet k 0 a (linT tk - linT tk') x :=
  h.transform (.const _) state_lin_cd

lemma denv (e : Heard b m x) : Typed 0 (a + b) (denvT tk m - denvT tk' m) x :=
  h.left.ticket.denv_sub h.right.ticket h.diff.heard e

lemma dstate (e : Heard b m x) : Jet k 0 (a + b) (dstateT tk m - dstateT tk' m) x := by
  unfold dstateT
  change Jet _ _ _ (fun y => (_, j2 m y - j2 m y)) _
  simp only [sub_self]
  exact ((h.denv e).jet h.diff.std).prodMk Jet.zero

include s e in
lemma dtransform (v : Voice k b m x) :
    Jet k 0 (a + b)
      (fun y => fderiv ℝ F (stateT tk y) (dstateT tk m y)
        - fderiv ℝ F (stateT tk' y) (dstateT tk' m y)) x := by
  let := complete_clm State E
  have sd := s.map (fderiv ℝ)
  have d : Ev (∀ z, State.Good z → ContDiffAt ℝ ∞ (fderiv ℝ F) z) :=
    e.mono fun c z g => (c z g).fderiv_right (by decide)
  have l := (h.transform sd d).clm_apply (h.left.dstate_jet v) v.std
  have r := ((jet_of_lim (h.right.transform_bound sd d)).of_le v.le).clm_apply
    (h.dstate v.heard) v.std
  simp only [zero_add] at r
  simpa only [← Pi.add_def, Pi.sub_apply, Pi.add_apply, sub_apply,
    map_sub, sub_add_sub_cancel] using l.add r

lemma daccel (v : Voice k b m x) :
    Jet k 0 (a + b) (daccelT tk m - daccelT tk' m) x :=
  h.dtransform (.const _) state_resid_cd v

lemma dlin (v : Voice k b m x) :
    Jet k 0 (a + b) (dlinT tk m - dlinT tk' m) x :=
  h.dtransform (.const _) state_lin_cd v

omit [DrumClean] in
lemma mono (s : Std YY b) (p : Ev (0 < b)) (e : Ev (b ≤ a)) :
    MatchAt k b tk tk' x :=
  { h with std := s, pos := p, diff := ⟨h.diff.le, h.diff.jet.mono_cost e,
    fun y hy => (h.diff.heard y hy).mono_cost e⟩ }

end MatchAt

namespace TicketMatch
open scoped Ultra.UPar
variable (h : TicketMatch w tk tk') (l : Ev (k ≤ health + 100))
include h l

lemma jet (hx : Ev (rad (sp x) ≤ 0.13294)) :
    Jet (k + 2) 0 (fade w k) (uT tk - uT tk') x := by
  let p : Hy ℝ := w / (health + 200)
  have hp : Ev (0 ≤ p) := h.pos.mono fun e => div_nonneg e.le (by positivity)
  have radius {y : Hy (V 4)} (m : Mic p x y) : Ev (rad (sp y) ≤ 0.13295) :=
    m.rad_le_of_lt (by norm_num) hx
  have j := jet_interp (by upar) hp
    (fun _ m => (h.left.atPoint (radius m)).field_jet.sub
      (h.right.atPoint (radius m)).field_jet)
    (fun _ m => h.val _ (radius m)) (.of_forall (by
      intro
      unfold p
      push_cast
      rw [mul_div_cancel₀ _ (by positivity), sub_self, mul_zero, sub_zero]))
  refine (j.of_le (l.mono fun l => by omega)).mono_each ?_
  unfold fade
  filter_upwards [hp] with _ hp i hi
  rw [mul_sub, mul_one, mul_div_assoc' _, mul_comm w, mul_div_assoc, mul_zero, sub_zero]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hp) _

lemma atPoint (hx : Ev (rad (sp x) ≤ 0.13294)) :
    MatchAt k (fade w k) tk tk' x := by
  have e : Ev (rad (sp x) ≤ 0.13295) := hx.mono fun r => r.trans (by norm_num)
  refine ⟨h.left.atPoint e, h.right.atPoint e, ?_, ?_, l, h.jet l hx, fun y hy =>
    (h.jet l (hy.radius.mono fun r => r.trans (by norm_num))).of_le
      (.of_forall (by omega))⟩
  · unfold fade
    have sk : Std YY k := (std_health.map (· + 100)).of_le l
    exact h.std.map₂ (sk.map₂ std_health fun k n => 1 - ((k : ℝ) + 2) / (n + 200)) (· * ·)
  · unfold fade
    filter_upwards [l, h.pos] with i l p
    generalize k = k', health = n at *
    exact mul_pos p (sub_pos.mpr ((div_lt_one (by positivity)).mpr
      (by exact_mod_cast show k' + 2 < n + 200 from by omega)))

end TicketMatch

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
