module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Counter.Tower.Rotor

/-!
# Turning and sharpness for actual flights

Pass from a matched roll to the rescaled two-by-two system.
Apply stability, twice:

* compare with the ideal system, getting all strict diagnostics
  (including ordinary-real strictness for the normalized torque);
* compare two through-stationary rolls, getting Lipschitz estimates
  on the outputs without any regularity assumption on how the
  fringe or modulation varies from one to the next.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Counter.Tower

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Internal throughout; use standing assumptions also for ancillary lemmas.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

open ZoomCalc Ultra Geod DSL T.Glide
open ZoomCalc.Cart hiding uIcc
open scoped Matrix

-- Faster synthesizer paths

attribute [local instance 1001] AddCommGroup.toAddCommMonoid DivisionSemiring.toSemiring

open Filter Set Meter

variable [Request] [Design] [Forecast] [Block] [T.Ridge] [Loop] [Cap] [Zoom]
variable [GenericTheory] [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory] [ElemTheory]
variable [SolveTheory] [Geod.Theory] [J.PlaneTheory]

open Feed

variable (c : Tower) (e : Bool) (r : Roll)

abbrev power := r.strength c.h

abbrev shaft := r.shaft c.h c.tab e

def pose (u : K) : Coord K :=
  (r.a.1, c.power r * (r.t * u))

def actual : Ticket where
  t := c.power r * r.t
  f u := c.live e r.g (c.pose r u)
  p u := (c.shaft e r).coeff (r.t * u)

theorem pose_time (u) :
    (c.pose r u).2 = (c.power r * r.t) * u := (mul_assoc ..).symm

def Twin : Prop :=
  Roll.Matched c.h c.dw c.m c.tab e r

variable {c e r}

namespace Twin
open scoped KSolve PairLift

variable (h : c.Twin e r)
include h

local notation "o" => c.shaft e r
local notation "k" => c.power r
local notation "a" => c.actual e r

theorem shot : c.Crew r.w r.g r.F r.a := c.board h.board

theorem power : c.R.Box 0 (k) := h.shot.fast
theorem strength : c.M.Box 0 (k) := h.shot.box

theorem twist : (o).twist = -(k * c.area) := h.shot.twist e r.f

theorem window : |(a).t| ≤ c.reach := h.lap

theorem time : c.R.OK 0 (a).t :=
  c.R.const _ (h.window.trans (c.reach_bound.trans (by norm_num)))

theorem timeM : c.M.OK 0 (a).t :=
  h.time.weaker (c.change _)

theorem periodM : c.M.OK 0 r.t :=
  c.M.const _ (h.board.time.trans (by norm_num))

theorem jac_all (t) (ht : t ∈ uIcc 0 r.t) : ((o).jac t).det ≠ 0 :=
  ((h.shot.subtime (show |t| ≤ |r.t| by pairlift [ht.1,ht.2])).det_box e).ne

section
variable {u : K} (hu : u ∈ Icc 0 1)
include hu

theorem sub : r.t * u ∈ uIcc 0 r.t := by
  rcases le_total 0 r.t with p|p
  · rw [uIcc_of_le p]; constructor <;> pairlift [p,hu.1,hu.2]
  · rw [uIcc_of_ge p]; constructor <;> pairlift [p,hu.1,hu.2]

theorem sub_crew : c.Crew r.w r.g r.F (r.a.1,r.t*u) :=
  h.shot.path hu

theorem port : c.Port (c.pose r u) := (h.sub_crew hu).port

theorem prep : (o).Ready r.w c.S (r.t*u) :=
  ⟨(h.sub_crew hu).ready e, h.ready.fringe,h.ready.axes⟩

theorem law : (o).Law (r.t*u) :=
  (h.prep hu).law (h.jac_all _ (h.sub hu))

theorem C : (o).C (r.t*u) = c.area • ((a).f u).1 :=
  (h.sub_crew hu).C e r.f

theorem C_der : difZ (o).C (r.t*u) 1 = (c.area*k) • ((a).f u).2.1 :=
  (h.sub_crew hu).C_der e r.f

theorem nonsing : ((a).f u).1.det ≠ 0 := by
  have d := (h.prep hu).frame.det_iff.mp (h.jac_all _ (h.sub hu))
  rw [h.C hu,Matrix.det_smul] at d
  exact right_ne_zero_of_mul d

theorem advance :
    ![difZ (o).a (r.t*u) 1,difZ (o).b (r.t*u) 1] =
      k • ((a).f u).rhs ((a).p u) := by
  have d := (h.law hu).shaft
  have p : (o).kappa = 0 := h.kappa
  rw [p,h.twist,h.C hu,Matrix.smul_mulVec,neg_neg,sub_zero,neg_mul] at d
  have q :
      ((a).f u).1 *ᵥ ![difZ (o).a (r.t*u) 1,difZ (o).b (r.t*u) 1] =
      k • ![(a).p u 1,-(a).p u 0] := by
    apply smul_right_injective _ c.area_box.pos.ne'
    dsimp only
    rw [d,smul_smul,mul_comm c.area]
    ext i; fin_cases i
    · rfl
    · exact (mul_neg ..).symm
  rw [rhs,← Matrix.mulVec_smul,← q, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (h.nonsing hu).isUnit,Matrix.one_mulVec]

theorem coeff_rate : HasDifZ (a).p u 1 ((a).der u) := by
  have s := h.law hu
  have d : HasDifZ (fun v : K => r.t * v) u 1 r.t :=
    ((HasDifZ.const r.t).mul .id).congr_value (by ring)
  have j (f : K → K) (hf : HolAt f (r.t*u)) :
      HasDifZ (fun v => f (r.t*v)) u 1 (r.t • difZ f (r.t*u) 1) := by
    rw [← hf.difZ_dir_smul,smul_eq_mul,mul_one]
    exact d.comp hf
  change HasDifZ _ _ _ ((k*r.t) • _)
  rw [mul_comm, ← smul_smul, ← h.advance hu]
  refine hasDifZ_pi_iff.mpr fun i => ?_
  fin_cases i
  · exact j (o).a s.hol_a
  · exact j (o).b s.hol_b

theorem gram :
    (o).G (r.t*u) = c.area • ((a).f u).gram ((a).p u) := by
  rw [(h.law hu).gram,h.C hu,mul_smul_comm,smul_mul_assoc]
  rfl

theorem slip :
    !![0,difZ (o).a (r.t*u) 1;0,difZ (o).b (r.t*u) 1] =
      k • ((a).f u).slide ((a).p u) := by
  ext i j
  fin_cases j
  · fin_cases i <;> exact (mul_zero _).symm
  · fin_cases i
    · exact congrFun (h.advance hu) 0
    · exact congrFun (h.advance hu) 1

theorem gram_rate :
    difZ (o).G (r.t*u) 1 = (c.area*k) • ((a).f u).rate ((a).p u) := by
  rw [(h.law hu).gram_rate, h.C hu, h.C_der hu, h.slip hu,Feed.rate]
  simp only [Matrix.transpose_smul,mul_smul_comm,smul_mul_assoc,smul_smul,smul_add,
    mul_comm (k) c.area]
  rfl

end

theorem run : c.Runs a := by
  refine ⟨h.time,?_,?_,fun {_} => h.coeff_rate⟩
  · have i : (o).Initial := h.ready.initial
    change (o).coeff (r.t * 0) = _
    rw [mul_zero,Shaft.coeff,i.a_zero,i.b_zero]
  · exact (h.ready.solves h.jac_all).lifts.comp
      ((LiftsOn.const r.t).mul .id) (fun _ hu => h.sub hu)

theorem win : c.Wins 1000 a := by
  have p : c.Paired c.mist a (c.frozen (a).t) := by
    refine ⟨by ksolve (dial := c.dial) [],(h.timeM.refl (c.tag_pos 610).le).up,?_⟩
    intro u hu
    change c.M.Both c.mist 700 _ (c.ideal (c.angle ((k * r.t)*u)))
    rw [← c.pose_time]
    exact ((h.port hu).freeze h.shot.air e).up
  exact p.preserve h.run (c.frozen_run h.window) (c.frozen_win h.window)

/-! ## Endpoint formulas -/

local notation "i" => Ticket.f (c.actual e r) 1
local notation "v" => Ticket.p (c.actual e r) 1

theorem result : Seal c.R 1000 (i) v := h.win (right_mem_Icc.mpr zero_le_one)

theorem finish :
    (o).G r.t = c.area • (i).gram v ∧
    difZ (o).G r.t 1 = (c.area*k) • (i).rate v ∧
    (o).b r.t = v 1 := by
  have hu := right_mem_Icc.mpr (zero_le_one (α := K))
  exact ⟨by simpa only [mul_one] using h.gram hu,
         by simpa only [mul_one] using h.gram_rate hu,
         congrArg (o).b (mul_one r.t).symm⟩

theorem report :
    r.report c.h c.tab e =
      (v 1,c.area • (i).gram v,(c.area*k) • (i).rate v) :=
  Prod.ext h.finish.2.2 (Prod.ext h.finish.1 h.finish.2.1)

theorem shift_eq :
    r.mix c.h c.m c.tab e = (i).2.2 :=
  h.shot.zone.mix e r.g r.F r.f h.bias

theorem chirped :
    r.gram c.h c.m c.tab e = c.area • (i).form v := by
  change mix (r.mix c.h c.m c.tab e) ((o).G r.t) = _
  rw [h.shift_eq,h.finish.1,mix,mul_smul_comm,smul_mul_assoc]
  rfl

theorem spin :
    r.rate c.h c.m c.tab e = c.area ^ 2 * k * (i).score v := by
  have g : mix (r.mix c.h c.m c.tab e) (difZ (o).G r.t 1) =
      (c.area * k) • (i).change v := by
    rw [h.shift_eq,h.finish.2.1,mix,mul_smul_comm,smul_mul_assoc]
    rfl
  change Chirp.numerator (r.gram c.h c.m c.tab e)
      (mix (r.mix c.h c.m c.tab e) (difZ (o).G r.t 1)) = _
  rw [h.chirped,g,score]
  simp only [Chirp.numerator, Matrix.smul_apply, smul_eq_mul]
  ring

/-! ## The turning guarantees -/

theorem report_ok : c.M.OK 10 (r.report c.h c.tab e) := by
  rw [h.report]
  have g := h.result
  have d := g.toLight.same g.point
  exact ((g.ratio.ok.weaker (c.change _)).pair
    ((c.area_box.ok.smul (d.gram.lft.weaker (c.change _))).pair
      ((c.area_box.mul h.strength).ok.smul (d.rate.lft.weaker (c.change _))))).up

theorem turns : r.Turns c.h c.m c.tab e := by
  refine ⟨h.twist,h.report_ok.sz.trans (c.toll_cap _), ?_, ?_, ?_, ?_⟩
  · change Between _ ((o).b r.t)
    rw [h.finish.2.2]
    exact c.pay _ (h.result.ratio.weaker (c.change _))
  · rw [h.chirped,Matrix.det_smul,Fintype.card_fin]
    exact c.pay _ (c.area_box.sq.mul (h.result.det.weaker (c.change _)))
  · rw [h.chirped]
    exact c.pay _ (c.area_box.mul (h.result.first.weaker (c.change _)))
  · rw [h.spin]
    exact c.pay _ ((c.area_box.sq.mul h.strength).mul (h.result.spin.weaker (c.change _)))

theorem torque :
    ExactPrice 0 (r.rate c.h c.m c.tab e / r.gram c.h c.m c.tab e 0 0 ^ 2) := by
  rw [h.spin,h.chirped,Matrix.smul_apply,smul_eq_mul,mul_pow,mul_assoc,
      mul_div_mul_left _ _ (pow_ne_zero _ c.area_box.pos.ne')]
  have g := (h.power.mul h.result.spin).div h.result.first.sq
  have p {x} (hx : c.R.OK 1002 x) : Price 0 x :=
    (Price.real _).of_abs_le ((hx.ab.trans (c.room _)).trans (le_abs_self _))
  exact ⟨p g.ok, by simpa using (p g.inv.ok).inv (inv_ne_zero g.pos.ne')⟩

theorem quiet (q : Still c.h r.g r.a.1) {u} (hu : u ∈ Icc 0 1) :
    (a).f u = c.live e c.g0 (c.pose r u) :=
  (h.port hu).still_live h.shot.air q e

theorem sharp {r' ε} (h' : c.Twin e r')
    (q : Still c.h r.g r.a.1) (q' : Still c.h r'.g r'.a.1)
    (ha : size (r.a-r'.a) ≤ ε)
    (hk : |k - c.power r'| ≤ ε) :
    size (r.report c.h c.tab e - r'.report c.h c.tab e) ≤ toll c.h * ε := by
  rcases le_total (c.tag 602) ε with far|near
  · exact if_far (h.report_ok.sub h'.report_ok) far
  have goal := c.M.unit ha
  have nn := goal.nn
  have speed : c.M.Both ε 0 (k) (c.power r') :=
    ⟨h.strength.ok,h'.strength.ok,c.M.unit_abs hk⟩
  have time : c.M.Both ε 0 r.t r'.t :=
    ⟨h.periodM,h'.periodM,goal.snd⟩
  have pair : c.Paired ε a (c.actual e r') := by
    refine ⟨near.trans (by ksolve (dial := c.dial) []),(speed.mul time).up,?_⟩
    intro u hu
    rw [h.quiet q hu,h'.quiet q' hu]
    have s : c.Split ε (c.pose r u) (c.pose r' u) := by
      have norm := c.M.const u (by pairlift [hu.1,hu.2])
      exact ⟨h.port hu,h'.port hu,near,(goal.fst.pair
        (speed.mul (time.mul (norm.refl nn))).gap).up⟩
    exact ((c.pilot_loyal nn).live c.pilot s e).up
  have bind := pair.compare h.run h'.run (fun _ hu => (h.win hu).toLight) h'.win
    (right_mem_Icc.mpr zero_le_one)
  rw [h.report,h'.report]
  have m := c.area_box.ok.refl nn
  exact ((bind.point.eval 1).pair ((m.smul bind.gram).pair
    ((m.mul speed).smul bind.rate))).gap.bd.trans
      (mul_le_mul_of_nonneg_right (c.toll_cap _) nn)

end Twin

/-! ## Operating guarantees -/

variable (c : Tower)

theorem cloud {w g} (h : Air c.h w g) (f : fare c.dw ≤ w) : c.Cloud w g :=
  ⟨f,.inl h⟩

theorem operates : Operates c.h c.dw c.m c.tab where
  clipped := c.clipped
  cruise e _ _ h f _ p t := (c.port p t).cruise e (c.cloud h f)
  compare e _ _ _ _ h h' f n s _ p t :=
    comparison e (c.cloud h f) (c.cloud h' f) n s (c.port p t)
  shoot e _ _ _ _ h := shoots e (c.board h)
  turn _ _ h := Twin.turns h
  sharp h h' q q' _ := Twin.sharp h h' q q'

theorem polish : Table.Polish c.h c.dw c.m c.tab where
  torque := Twin.torque
  shiftT x := (c.shift 0 x).ab.trans (c.toll_cap _)
  shiftZ x := (c.shift 1 x).ab.trans (c.toll_cap _)
  periodic := c.periodic
  frame e _ _ h := by
    have z := c.zone h
    change size ((c.chief e).frame _) ≤ _
    rw [z.frame_eq]
    exact (z.port.jac e c.pilot).sz.trans (c.toll_cap _)
  frame_diff e _ _ _ _ p q := frame_diff e (c.zone p) (c.zone q)
  jac e _ _ h f _ p t := ((c.port p t).jac e (c.cloud h f)).sz.trans (c.toll_cap _)
  jac_diff e _ _ _ _ h h' f f' a b p q t u s s' := by
    change size ((c.unit e _).jac a - (c.unit e _).jac b) ≤ _
    rw [(c.port p t).still_jac e (c.cloud h f) s,
        (c.port q u).still_jac e (c.cloud h' f') s']
    exact jac_diff e (c.port p t) (c.port q u) le_rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Counter.Tower
