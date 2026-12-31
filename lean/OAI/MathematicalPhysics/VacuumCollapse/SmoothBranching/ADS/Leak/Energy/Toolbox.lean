module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.PathEnergy

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Energy.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIKitCross
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIKitSizeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PastActionAPISign
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Harness.APIHarness
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APICone
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PastActionAPIConeAlgebra

/-!
# High wave energy and recovery

The energy calculation will involve:

* commuting the time weight through the principal propagation,
* commuting it through the lower-order correction (we provide
  the order gain to use, after localizing);
* the gate commutator estimate.

We also handle sign interactions (smoothing under the principal
propagation). This lets us use the gate commutator estimate,
formulated in terms of a symmetrically signed operator.

* We prove `Gate.mass_win` for the principal propagation;
  handled separately is the phase correction.
* And `Contest.recover_wave` gives the path recovery step
  based on equation tests.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Energy

set_option autoImplicit false

-- We carry common standing hypotheses for the internal analysis.

set_option linter.unusedSectionVars false

public section
noncomputable section

open scoped Extensions.Matrix
open Ultra RM Micro Years Action Front
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable [Request] [Design] [Scene]
variable [Sparse] [Pace] [Timing] [Span] [GoodSpan] [RatioAPI]
variable [Kit] [KitBasic] [KitCost] [KitCross] [GraphAPI] [Press]
variable [GalaxyAPI] [BrightSky] [BandAPI] [JointAPI] [BaseAPI] [SymbolAPI] [RoughAPI]
variable {i : HPane} {s : SeasonSlot} {q p : Slide}
variable {x y : Hy Wave} {u v w : Snow} {T T' : Op} {A : Hy Mat}

theorem Rep.smul {r : Hy ℝ} {a : Ash} (h : Rep A T) (g : Carry r a) :
    Rep (r • A) (a • T) where
  reg := by
    intro k
    obtain ⟨_, l⟩ := h.reg k
    exact ⟨_, by simpa only [one_mul] using l.rsmul g.poly⟩
  ap f := ((h.ap f).smul g).congr (.of_forall (MatOp.smul_ap ..).symm)

theorem c_half : Carry 0.5 (2⁻¹) := by
  have h := carry_ash (.const 0.5)
  have k : ash 0.5 + ash 0.5 = 1 := (h.add h).eq .one (.of_forall (by norm_num))
  rwa [show ash 0.5 = 2⁻¹ by linarith] at h

theorem Rep.times_i (h : Rep A T) : Rep (Complex.I • A) (J*T) :=
  (repJ.mul h).congr (.of_forall (by intro; rw [MatOp.smul_mul, MatOp.one_mul]))

theorem ip_unique (h : ∀ z, ip v z = ip w z) : v = w :=
  sub_eq_zero.mp (of_null (by rw [sub_ip, h, sub_self]))

/-- Smoothing maps to very narrow. -/
theorem smoothing (h : Rep A T)
    {c : Hy ℝ} (hc : c ≲[coarse] 1) (g : ∀ k : ℝ, Shift faint c k .F .F A)
    (v : Snow) :
    Thin 1 1 (T v) := by
  refine .one_of_sob (h.ap v.p) (hc.mul_left v.silk.ball.norm) ?_
  intro k
  have b := (g (-k)).bound k
  simp only [Lane.wt_F, add_neg_cancel, SobWt.zero] at b
  exact b.ap (RBall.iff.mpr ⟨v.silk.ball.fits, .rfl⟩)

/-! ## Time orientation -/

def S : Op := hoist senseOp

theorem smoothS : Smooth faint 1 0 senseOp := (principal_senseOp _).smooth

theorem repS : Rep senseOp S := (reg_of_smooth smoothS).rep

theorem deepS : Deep senseOp :=
  (deep_matrixOp (.of_forall (MeasureTheory.memLp_const _))).congr
    (.of_forall senseOp_matrixOp.symm)

theorem gentleS : Gentle s S := repS.gentle smoothS.rough .rfl deepS

theorem freeS : Free S := repS.free (steady_senseOp _)

theorem symS : SymmOp S := repS.symm (.of_forall dag_senseOp)

theorem SS (v : Snow) : S (S v) = v := by
  rw [← Module.End.mul_apply, (repS.mul repS).eq .one (.of_forall senseOp_sq)]
  rfl

@[expose] def K : Op := J*S

theorem gentleK : Gentle s K := gentleJ.mul gentleS

theorem freeK : Free K := freeJ.mul freeS

theorem skew (v w : Snow) : ip (K v) w = - ip v (K w) := by
  rw [K, Module.End.mul_apply, ip_rot, symS, repS.rot, Module.End.mul_apply]

theorem KK (v : Snow) : K (K v) = -v := by
  change J (S (J (S v))) = _
  rw [repS.rot, SS, JJ]

theorem isom (v w : Snow) : ip (K v) (K w) = ip v w := by rw [skew, KK, ip_neg, neg_neg]

theorem Rep.commS (h : Rep A T) (g : Ev (senseOp ⊚ A = A ⊚ senseOp)) (v : Snow) :
    T (S v) = S (T v) := by
  rw [← Module.End.mul_apply, ← (repS.mul h).eq (h.mul repS) g]
  rfl

theorem Rep.commK (h : Rep A T) (g : Ev (senseOp ⊚ A = A ⊚ senseOp)) (v : Snow) :
    T (K v) = K (T v) := by
  change T (J (S v)) = _
  rw [h.rot, h.commS g]; rfl

/-! ## Equation operators -/

def Pi : Op := hoist opPi
def path : Op := hoist opPath
def lower : Op := hoist opB

theorem pi_rough : Rough faint 1 1 .F .F opPi := KitCost.pi.mono_budget faint.base_le

theorem pi_rep : Rep opPi Pi := (reg_of_shift (pi_rough.shift.mono_budget finer)).rep

theorem pi_sym : SymmOp Pi := pi_rep.symm KitBasic.pi_dag

theorem pi_gentle : Gentle s Pi := pi_rep.gentle pi_rough .rfl KitCost.pi_deep

theorem path_shift : Shift faint 1 1 .F .F opPath := shift_path.mono_budget faint.base_le

theorem path_rep : Rep opPath path := (reg_of_shift (path_shift.mono_budget finer)).rep

theorem lower_rough : Rough faint 1 0 .F .F opB :=
  (KitCost.b.adjust (Budget.base.of_bound kitSize_small.bound) le_rfl).mono_budget faint.base_le

theorem lower_rep : Rep opB lower :=
  (reg_of_shift (lower_rough.shift.mono_budget finer)).rep

theorem lower_gentle : Gentle s lower := lower_rep.gentle lower_rough .rfl KitCost.b_deep

theorem pi_error (h : Rep A T) (g : Steady faint 1 A) :
    Error (bracket Pi T) := .of_L (L_free (pi_rep.br h) (lbd_shift g.comm))

/-! ## Gate flow -/

theorem pi_cross (v : Snow) : Thin 1 1 (S (Pi v) - Pi (S v)) :=
  smoothing (repS.br pi_rep) ((faint.of_bound kitSize_small.bound).mono finer)
    (fun k => (KitCross.pi k).mono_budget faint.base_le) v

namespace Gate

variable (Q : Gate s q)

theorem ss (v : Snow) : Q.op (S v) = S (Q.op v) := Q.rep.commS Q.good.comm_S v

theorem kk (v : Snow) : Q.op (K v) = K (Q.op v) := Q.rep.commK Q.good.comm_S v

@[expose] def flow (T : Op) := -(K * bracket T Q.op)

theorem current (T : Op) (v : Snow) :
    Q.flow T v = - K (T (Q.op v) - Q.op (T v)) := rfl

structure Flows (Q : Gate s q) (T : Op) : Prop where
  sym : SymmOp T
  gentle : Gentle s T
  sign (v : Snow) : Q.op (K (T v)) = Q.op (T (K v))

namespace Flows
variable {Q : Gate s q}

theorem pair (h : Q.Flows T) (v w : Snow) :
    ip v (Q.flow T w) = - ip (T v) (K (Q.op w)) - ip (T w) (K (Q.op v)) := by
  rw [current, ip_neg, ← skew, ip_sub, ← h.sym, ← Q.sym, ← h.sign, Q.sym, skew,
    ← Q.sym (K v), Q.kk v, swap (T w)]

theorem flow_sym (h : Q.Flows T) : SymmOp (Q.flow T) := by
  intro v w
  rw [swap, h.pair, h.pair]
  ring

theorem twice (h : Q.Flows T) (v : Snow) :
    ip v (Q.flow T v) = -(2 * ip (T v) (K (Q.op v))) := by
  rw [h.pair]
  ring

theorem low (h : Q.Flows T) {r} (hr : r < q) (g : Low s r v) :
    Q.flow T v = 0 := by
  rw [current, Q.kills_low hr g, Q.kills_low hr (h.gentle.low g), map_zero,
    sub_zero, map_zero, neg_zero]

theorem above (h : Q.Flows T) (g : Above s p v) : Q.flow T v = 0 := by
  rw [current, Q.above_fixed g, Q.above_fixed (h.gentle.above_adj h.sym g),
    sub_self, map_zero, neg_zero]

end Flows

theorem no_cross (v : Snow) : Q.op (S (Pi v)) = Q.op (Pi (S v)) := by
  obtain ⟨_, lt⟩ := exists_lt q
  rw [← sub_eq_zero, ← map_sub]
  exact Q.kills_low lt ((pi_cross v).ultra _ _)

theorem pi_flow : Q.Flows Pi where
  sym := pi_sym
  gentle := pi_gentle
  sign v := by
    change Q.op (J (S (Pi v))) = Q.op (Pi (J (S v)))
    rw [pi_rep.rot, Q.rep.rot, Q.rep.rot, Q.no_cross v]

theorem no_cross' (v : Snow) : Pi (S (Q.op v)) = S (Pi (Q.op v)) := by
  refine ip_unique (fun w => ?_)
  rw [pi_sym, symS, Q.sym, symS, pi_sym, Q.sym (v) (Pi _), Q.no_cross]

def D : Op := (2⁻¹ : Ash) • (S*Pi + Pi*S)

theorem d_comm (v : Snow) :
    bracket D Q.op v = S (Pi (Q.op v) - Q.op (Pi v)) := by
  have h (w : Snow) : (2⁻¹ : Ash) • (w + w) = w := by
    rw [← two_smul Ash, inv_smul_smul₀ (by norm_num : (2 : Ash) ≠ 0)]

  simp only [br, D, LinearMap.smul_apply, LinearMap.add_apply, Module.End.mul_apply]
  rw [Q.no_cross', h, map_smul, map_add, ← Q.no_cross, h, Q.ss, map_sub]

theorem thrust_rep : Rep (thrust Q.mat) (Q.flow Pi) := by
  have he : Rep opHeart D :=
    ((repS.mul pi_rep).add (pi_rep.mul repS)).smul c_half
  have e : Q.flow Pi = -(J * bracket D Q.op) := by
    refine LinearMap.ext fun v => ?_
    rw [current, LinearMap.neg_apply, Module.End.mul_apply, d_comm]
    rfl
  simp only [e, thrust, neg_smul]
  exact (he.br Q.rep).times_i.neg

theorem raw_X_nonneg (x : Hy Wave) : Ev (0 ≤ X opPath x) := .of_forall (Xr_nonneg ..)
theorem raw_mass_nonneg (x : Hy Wave) : Ev (0 ≤ wnorm 1 x) := .of_forall (wnorm_nonneg ..)

open scoped Years.TimePrice ScaleRules

theorem thrust_error : Error (Q.flow Pi) := by
  intro v w a l z
  refine .trans ((v.p.pairing (Q.thrust_rep.ap w.p)).cost
    ((v.p.mass.mul w.p.mass).add (c_eps.mul (v.p.path.mul w.p.path))) ?_) (l.add z)
  exact .trans (.of_abs_le (.of_forall ((Complex.abs_re_le_norm _).trans (le_abs_self _))))
    ((Q.comm.bound v.silk.all w.silk.all).trans (by
      price [toll_eps, raw_X_nonneg v.rep, raw_X_nonneg w.rep,
        raw_mass_nonneg v.rep, raw_mass_nonneg w.rep]))

theorem pi_error_gate : Error (bracket Pi Q.op) := by
  intro v w a l z
  have e := Q.thrust_error (((freeK.mass v).mul .rfl).trans l)
    ((Cost.rfl.mul ((freeK.path v).mul .rfl)).trans z)
  simpa only [current, ip_neg, isom, neg_neg, br] using e.neg

end Gate

/-! ## Weight and ratios -/

open scoped Years.TimePrice ScaleRules

/-- Cheap smooth clock multiplier. -/
structure Bell where
  fn : Hy (ℝ → ℝ)
  coeff : OnTime 1 fn

namespace Bell

variable (b : Bell)

def op := hoist (clockMul b.fn)

theorem smooth : Smooth faint 1 0 (clockMul (I := WaveIx) b.fn) :=
  b.coeff.ofReal.smooth_scalarOp

theorem rep : Rep (clockMul b.fn) b.op := (reg_of_smooth b.smooth).rep

theorem sym : SymmOp b.op :=
  b.rep.symm (.of_forall (by intro; rw [clockMul, dag_scalarOp]; simp only [Complex.conj_ofReal]))

theorem gentle : Gentle s b.op :=
  b.rep.gentle b.smooth.rough .rfl (deep_scalarOp b.coeff.ofReal.memLp)

theorem loc : Local b.op := (b.gentle (s := none)).loc

theorem free : Free b.op := b.rep.free (steady_scalar b.coeff.ofReal)

end Bell

def weight := hoist (clockMul W)

theorem weight_poly : m ^ (-3 : ℝ) ≲[coarse] 1 := by price []

theorem weight_coeff : OnTime (m ^ (-3 : ℝ)) W := RatioAPI.W_flow.coeff

theorem weight_smooth : Smooth faint (m ^ (-3 : ℝ)) 0 (clockMul (I := WaveIx) W) :=
  weight_coeff.ofReal.smooth_scalarOp

theorem weight_restrain : Shift coarse 1 0 .F .F (clockMul (I := WaveIx) W) :=
  (weight_smooth.shift.mono_budget finer).adjust weight_poly le_rfl

theorem weight_rep : Rep (clockMul W) weight := (reg_of_shift weight_restrain).rep

theorem weight_sym : SymmOp weight :=
  weight_rep.symm (.of_forall (by intro; rw [clockMul, dag_scalarOp]; simp only [Complex.conj_ofReal]))

theorem weight_gentle : Gentle s weight :=
  weight_rep.gentle weight_smooth.rough weight_poly (deep_scalarOp weight_coeff.ofReal.memLp)

theorem weight_loc : Local weight := (weight_gentle (s := none)).loc

theorem weight_block : Ev (senseOp ⊚ clockMul W = clockMul W ⊚ senseOp) :=
  .of_forall (senseOp_comm_scalarOp _)

theorem weight_comm (v : Snow) : weight (K v) = K (weight v) :=
  weight_rep.commK weight_block v

def rimIn (i : HPane) : Bell := ⟨_, RatioAPI.W_flow.rim_pos i⟩
def rimOut (i : HPane) : Bell := ⟨_, RatioAPI.W_flow.rim_neg i⟩

theorem Region.weight (h : Region i v) :
    weight v = coin i • (rimIn i).op v := by
  have e := RatioAPI.rim_on RatioAPI.W_flow v.silk.ball (v.p.region.mp h)
  simp only [Complex.coe_smul] at e
  exact ((weight_rep.ap v.p).eq_iff (((rimIn i).rep.ap v.p).smul (c_coin i))).mpr e

theorem Region.weight_off (h : Region i v) :
    (rimOut i).op (Energy.weight v) = coin i • v := by
  have e := RatioAPI.rim_off RatioAPI.W_flow v.silk.ball (v.p.region.mp h)
  simp only [Complex.coe_smul] at e
  exact (((rimOut i).rep.ap (weight_rep.ap v.p)).eq_iff (v.p.smul (c_coin i))).mpr e

theorem weight_halo (i : HPane) (v : Snow) :
    HaloEq i (coin i • v) ((rimOut i).op (weight v)) := by
  intro j hij
  have g := wide_germ j v
  apply (g.smul (coin i)).trans
  rw [← ((wide_region j v).recenter hij.symm).weight_off]
  exact (rimOut i).loc (weight_loc g.symm)

theorem weight_germ (i : HPane) (v : Snow) :
    Germ i (weight v) ((rimIn i).op (coin i • v)) := by
  have g := wide_germ i v
  apply (weight_loc g).trans
  rw [(wide_region i v).weight, ← map_smul]
  exact (rimIn i).loc (g.symm.smul _)

theorem weight_wide (i : HPane) (v : Snow) :
    Germ i (weight v) ((rimIn i).op (coin i • wide i v)) :=
  (weight_germ i v).trans ((rimIn i).loc ((wide_germ i v).smul _))

theorem weight_off (i : HPane) (v : Snow) :
    Germ i (coin i • v) ((rimOut i).op (weight v)) :=
  weight_halo i v i .rfl

/-! ### Lower-order commutator gain

Put the weight into the input (by the halo rule), discard low
frequencies, and exploit the gain on the commutator with the ratio.
-/

theorem lower_germ (i : HPane) (v : Snow) :
    Germ i (bracket weight lower v)
      (bracket (rimIn i).op lower ((rimOut i).op (weight v))) := by
  rw [br, br]
  have l := (lower_gentle (s := none)).loc
  have g := weight_off i v
  apply Germ.sub
  · apply (weight_germ i _).trans
    rw [← map_smul lower]
    exact (rimIn i).loc (l g)
  · exact l ((weight_germ i v).trans ((rimIn i).loc g))

theorem Bell.lower_gain (b : Bell) (Q : Gate s q) (v : Snow) :
    L (Q.op (bracket b.op lower v)) ≾ gain^2 * L v := by
  refine Q.after_gain (b.rep.br lower_rep) ?_ _
  have h := (lower_rough.comm_scalarOp b.coeff.ofReal).shift.bound 1
  simpa only [Lane.wt_F, one_mul, zero_sub, add_neg_cancel, SobWt.zero] using h

theorem Gentle.br (h : Gentle s T) (g : Gentle s T') : Gentle s (bracket T T') :=
  (h.mul g).sub (g.mul h)

theorem Gate.lower_gain (Q : Gate s q) (lt : p < q) (h : Low s p (weight v - w)) :
    L (Q.op (bracket weight lower v)) ≾ gain^2 * L w := by
  refine L_germ fun i => ⟨_, Q.loc (lower_germ i v), ?_⟩
  have e := Q.kills_low lt (((rimIn i).gentle.br lower_gentle).low ((rimOut i).gentle.low h))
  simp only [map_sub, sub_eq_zero] at e
  rw [e]
  exact ((rimIn i).lower_gain Q _).trans (Cost.rfl.mul ((rimOut i).free.mass w))

/-! ## The signed contribution from the time weight -/

@[expose] def Heat (v : Snow) := ∃ x : Hy Wave, Load x v ∧ Warm x
def Living (v : Snow) := ∃ x : Hy Wave, Load x v ∧ Alive x

theorem Heat.weight (h : Heat v) : Living (weight v) :=
  let ⟨_, f, g⟩ := h
  ⟨_, weight_rep.ap f, RatioAPI.warm_weight f.silk.ball g⟩

theorem Heat.cut [CombAPI] (h : Heat v) (s : SeasonSlot) (p : Slide) :
    Heat (cut s p v) := by
  cases s with
  | none =>
    obtain ⟨_, f, g⟩ := h
    exact ⟨_, (cut_rep _ _).ap f, RatioAPI.warm_op f.silk.ball g (CombAPI.deep _)
      ((lbd_shift (CombAPI.steady _).shift).mono finer)⟩
  | some _ =>
    rw [cut_one]; exact h

theorem Living.gate (h : Living v) (Q : Gate s q) : Living (Q.op v) :=
  let ⟨_, f, g⟩ := h
  ⟨_, Q.rep.ap f, RatioAPI.alive_op f.silk.ball g Q.good.deep (Q.mass.mono finer)⟩

theorem Gate.positive (Q : Gate s q) (h : Living v) :
    max 0 (ip v (Q.flow Pi v)) ≾ gain^2 * Z v ^ 2 := by
  obtain ⟨x, f, l⟩ := h
  have m := RatioAPI.shield_kills f.silk.ball l
  have c : Carry ((wnorm 1 (clockMul shield x)) ^ 2) (0^2) :=
    (Carry.zero.change (by simpa only [sub_zero] using tiny_wnorm m)).sq
  simp only [zero_pow (by decide : 2 ≠ 0)] at c
  rw [← add_zero (gain^2 * _)]
  apply ((Carry.zero.max (f.pairing (Q.thrust_rep.ap f))).cost
    ((c_eps.mul f.path.sq).add c))
  apply (Q.comm.positive f.silk.all).trans
  price [toll_eps]

def chime : Bell := ⟨_, RatioAPI.hinge_coeff⟩

theorem Gate.twist (Q : Gate s q) (v : Snow) :
    L (bracket chime.op Q.op v) ≾ gain^2 * L v := by
  apply ((chime.rep.br Q.rep).ap v.p).mass.cost (c_eps.mul v.p.mass)
  exact ((Q.comm.comm_hinge.ap (RBall.iff.mpr ⟨v.silk.ball.fits, .rfl⟩)).norm.trans
    (toll_eps.mul .rfl))

section
open RM.Period
variable [Period]

theorem pend_sense : Path.pend = Complex.I • senseOp := by
  rw [Path.pend, senseOp_diag]
  ext i j
  rw [MatOp.smul_get, MatOp.diag_get, MatOp.diag_get, mul_assoc, smul_eq_mul]

theorem pend_pend (a : Wave) : Path.pend (Path.pend a) = -a := by
  ext i
  simp only [pend_sense, MatOp.smul_ap, Pi.smul_apply, senseOp_ap, smul_eq_mul, Pi.neg_apply]
  rw [← mul_assoc (↑_ : ℂ), ← mul_assoc, ← mul_assoc,
    mul_assoc _ Complex.I, mul_mul_mul_comm]
  cases i.2.1 <;> simp [Sense.val]

theorem crep_clock {a : Wave} {g} (ha : CRep a g)
    {f : ℝ → ℝ} (hp : Function.Periodic f len) (hf : Continuous f) :
    CRep (clockMul f a) (fun z => (f z.1 : ℂ) • g z) :=
  ha.scalar (fun _ => congrArg _ (hp _))
    (memLp_cylVol ((Complex.continuous_ofReal.comp hf).comp continuous_fst))

theorem clock_step {f h : ℝ → ℝ} {a : Wave}
    (fp : Function.Periodic f len) (ff : ContDiff ℝ 1 f)
    (hp : Function.Periodic h len) (hf : Continuous h)
    {D} (hd : Path.Clock D) (fa : Fits (full 1) a) (c : ℝ) :
    Path.pend (clockMul f (D a) - D (clockMul f a)) +
      (c • clockMul f a + clockMul h (clockMul h (clockMul f a))) =
    clockMul (fun t => deriv f t + (c + h t ^ 2) * f t) a := by
  have p : Function.Periodic (fun t => (f t : ℂ)) len := fun t => congrArg _ (fp _)
  have r : ContDiff ℝ 1 (fun t => (f t : ℂ)) := Complex.ofRealCLM.contDiff.comp ff
  have e := hd.run_toll p r fa
  have e₁ : deriv (fun t => (f t : ℂ)) = fun t => Complex.ofReal (deriv f t) :=
    funext fun t => ((ff.differentiable one_ne_zero t).hasDerivAt.ofReal_comp).deriv
  simp only [Path.toll_def, e₁] at e
  change D (clockMul f a) - clockMul f (D a) = Path.pend (clockMul (deriv f) a) at e
  rw [← neg_sub (D _), e, map_neg, pend_pend, neg_neg]
  have pd : Function.Periodic (deriv f) len := by
    intro t
    rw [← deriv_comp_add_const, show (fun z => f (z+len)) = f from funext fp]
  have k := CRep.to_fn (Path.floor1 fa)
  have m := crep_clock k fp ff.continuous
  have d := ff.continuous_deriv le_rfl
  have rhs := crep_clock (f := fun t => deriv f t + (c + h t ^ 2) * f t)
    k (fun t => by dsimp; rw [pd, hp, fp])
      (d.add ((continuous_const.add (hf.pow _)).mul ff.continuous))
  have g := (crep_clock k pd d).add ((m.smul c).add (crep_clock (crep_clock m hp hf) hp hf))
  rw [← Complex.coe_smul c, ← g.coeff_eq, ← rhs.coeff_eq]
  congr 1
  ext
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

end

theorem repK : Rep Path.pend K :=
  repS.times_i.congr (.of_forall pend_sense.symm)

variable [Stage] [Harness.Path] [TimeAPI]

theorem drift (h : Heat v) :
    bracket weight path v =
      K (rate • weight v + chime.op (chime.op (weight v))) := by
  have e : K (weight (path v) - path (weight v)) +
      (rate • weight v + chime.op (chime.op (weight v))) = 0 := by
    obtain ⟨x, f, hx⟩ := h
    have w := weight_rep.ap f
    refine ((repK.ap ((weight_rep.ap (path_rep.ap f)).sub (path_rep.ap w))).add
      ((w.smul c_rate).add (chime.rep.ap (chime.rep.ap w)))).eq_zero.mpr
      ((RatioAPI.warm_deriv f.silk.ball hx).congr ?_)
    filter_upwards [Path.path_clock, (f.silk 1).fits, Timing.smooth, weight_coeff.per]
      with i d a e p
    rcases e with ⟨_,_,_,u,t,z⟩
    exact (clock_step (fun y => p (y, 1)) (u.of_le (by simp)) z t.continuous d a _).symm
  apply_fun K at e
  rw [map_add, KK, map_zero, neg_add_eq_zero] at e
  exact e

/-! ## Smoothing across cones

We need to commute through some wide cone cutoffs to all orders, but
only for time multipliers. Between disjoint cones such a multiplier
is infinitely smoothing: it is smooth of order zero, diagonal in the
sign, and the cutoff commutator improves the order.
-/

variable [ConeAPI]

structure Slit where
  a : ℝ
  b : ℝ
  pa : 0 < a
  lt : a < b
  small : b < 1

namespace Slit
variable (k : Slit)

@[expose] def fn [Period] := coneBump k.a k.b

theorem sign [Period] : senseOp ⊚ k.fn = k.fn ⊚ senseOp := by
  rw [senseOp, fn, coneBump, csp_eq, csp_eq]
  exact cjoint_comm ..

theorem principal : Principal faint 1 0 k.fn (fun _ => coneDiag k.a k.b) :=
  (principal_cone k.pa k.lt k.small).mono_budget faint.base_le

theorem smooth : Smooth faint 1 0 k.fn := k.principal.smooth

theorem row [Period] : k.fn.RowFin := rowFin_coneBump _ _
theorem col [Period] : k.fn.ColFin := colFin_coneBump _ _

theorem absorb [Period] (l : Slit) (h : k.b ≤ l.a) : k.fn ⊚ l.fn = k.fn := by
  have c : k.fn ⊚ l.fn = l.fn ⊚ k.fn := by
    simp only [fn, coneBump, csp_eq]; exact cjoint_comm ..
  have f : coneCut k.b ⊚ k.fn = k.fn := coneBump_outer k.lt
  have e : coneCut l.a ⊚ k.fn = k.fn := by
    rw [← f, ← (rowFin_coneCut l.a).mul_assoc, coneCut_mul_coneCut h]
  have g : l.fn ⊚ coneCut l.a = coneCut l.a := coneBump_inner l.lt
  rw [c, ← e, ← l.row.mul_assoc, g]

def op := hoist k.fn

theorem rep : Rep k.fn k.op := (reg_of_smooth k.smooth).rep

variable {r : Hy ℝ} {t : ℝ}

theorem improve (h : Smooth faint r t A)
    (g : Ev (senseOp ⊚ A = A ⊚ senseOp))
    (e : Ev (A ⊚ k.fn - k.fn ⊚ A = A)) :
    Smooth faint r (t-1) A := by
  obtain ⟨a, f, b⟩ := h.exists_principal_sign g
  have p := f.mul k.principal
  have q := k.principal.mul f
  simp only [one_mul, zero_add, add_zero, mul_one] at p q
  have r : Principal faint r t A 0 := by
    refine (p.sub q).congr e (b.mono ?_)
    intro _ c x ζ _
    rw [Pi.sub_apply, Pi.sub_apply, Pi.zero_apply, Pi.zero_apply, sub_eq_zero]
    ext i j
    rw [coneDiag, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hs : i.1 = j.1
    · rw [hs, mul_comm]
    · rw [c x ζ i j hs, zero_mul, mul_zero]
  exact r.lower (SymbolAPI.zero.symbol)

theorem prod_sign {A B : Mat}
    (h : senseOp ⊚ A = A ⊚ senseOp) (f : senseOp ⊚ B = B ⊚ senseOp) :
    senseOp ⊚ (A ⊚ B) = (A ⊚ B) ⊚ senseOp := by
  rw [← rowFin_senseOp.mul_assoc, h, colFin_senseOp.mul_assoc, ← f,
    senseOp_diag, MatOp.mul_diag_assoc]

theorem suppress (j l : Slit) (h : j.b ≤ k.a) (g : k.b ≤ l.a)
    (n : ℕ) :
    Smooth faint (m ^ (-3 : ℝ)) (-n) (((1 - l.fn) ⊚ clockMul W) ⊚ j.fn) := by
  induction n with
  | zero =>
    simpa only [Nat.cast_zero, neg_zero, one_mul, zero_add, mul_one] using
      ((Smooth.one.sub l.smooth).mul weight_smooth).mul j.smooth
  | succ n ih =>
    rw [Nat.cast_succ, show -(↑n+1 : ℝ) = -↑n - 1 by ring]
    refine k.improve ih (weight_block.mono ?_) (.of_forall ?_)
    · intro _ f
      refine prod_sign (prod_sign ?_ f) j.sign
      rw [MatOp.mul_sub, MatOp.sub_mul, MatOp.one_mul, MatOp.mul_one, l.sign]
    · intro
      rw [k.col.mul_assoc, j.absorb k h,
        ← k.row.mul_assoc, ← k.row.mul_assoc, MatOp.mul_sub, MatOp.mul_one,
        k.absorb l g, sub_self, MatOp.zero_mul, MatOp.zero_mul, sub_zero]

theorem suppress_thin (j l : Slit) (h : j.b ≤ k.a) (g : k.b ≤ l.a)
    (v : Snow) :
    Thin 1 1 (weight (j.op v) - l.op (weight (j.op v))) := by
  change Thin 1 1 (((1 - l.op)*weight*j.op) v)
  refine smoothing (((Rep.one.sub l.rep).mul weight_rep).mul j.rep) weight_poly ?_ _
  intro s
  exact (k.suppress j l h g ⌈-s⌉₊).shift.adjust .rfl
    (neg_le.mp (Nat.le_ceil _))

@[expose] def inner : Slit := ⟨0.11, 0.15, by norm_num, by norm_num, by norm_num⟩
@[expose] def medium : Slit := ⟨0.16, 0.18, by norm_num, by norm_num, by norm_num⟩
@[expose] def outer : Slit := ⟨0.2, 0.25, by norm_num, by norm_num, by norm_num⟩

end Slit

/-! ## Conic inputs -/

@[expose] def Conic (a : ℝ) (v : Snow) := ∃ x : Hy Wave, Load x v ∧ Ev (InCone a x)

namespace Conic
variable {a b : ℝ}

theorem mono (h : Conic a v) (g : a ≤ b) : Conic b v :=
  let ⟨_, p, c⟩ := h; ⟨_, p, c.mono fun e => e.mono g⟩

theorem cut [CombAPI] (h : Conic a v) (s : SeasonSlot) (p : Slide) :
    Conic (a + 0.0001) (cut s p v) := by
  cases s with
  | none =>
    obtain ⟨_, f, c⟩ := h
    refine ⟨_, (cut_rep _ _).ap f, ?_⟩
    filter_upwards [CombAPI.cone p, f.silk.ball.fits, c] with _ e b a using e _ _ b a
  | some _ => rw [cut_one]; exact h.mono (by linarith)

theorem slit (k : Slit) (v : Snow) : Conic k.b (k.op v) :=
  ⟨_, k.rep.ap v.p, .of_forall (inCone_coneBump k.lt _)⟩

theorem fixed (k : Slit) (h : Conic k.a v) : k.op v = v :=
  let ⟨_, p, c⟩ := h; (k.rep.ap p).eq p (c.mono (coneBump_fixed k.lt))

theorem off (h : Conic 0.11 v) :
    Thin 1 1 (weight v - Slit.outer.op (weight v)) := by
  rw [← h.fixed Slit.inner]
  exact Slit.medium.suppress_thin Slit.inner Slit.outer
    (by norm_num [Slit.inner, Slit.medium]) (by norm_num [Slit.medium, Slit.outer]) v

theorem pi (h : Conic 0.8 v) : Pi v = path v + lower v := by
  obtain ⟨x, f, c⟩ := h
  have b : Rep (coneCut 0.8) (hoist (coneCut 0.8)) :=
    Reg.rep (fun k => ⟨k, .of_mbd (.of_forall (mbd_coneCut_full _ k))⟩)
  have e := (b.ap f).eq f c
  rw [← e, ← Module.End.mul_apply, (pi_rep.mul b).eq
    ((path_rep.add lower_rep).mul b) KitBasic.pi_cone]
  rfl

end Conic

theorem Thin.push (h : Thin 1 1 v) (f : Rep A T) (g : Shift faint 1 1 .F .F A) :
    Thin 1 1 (T v) := by
  obtain ⟨x, p, c⟩ := h
  have b : OBall faint 1 x (max 1 (wnorm 1 x)) :=
    RBall.iff.mpr ⟨p.silk.ball.fits, .of_le (.of_forall (wnorm_nonneg ..))
      (.of_forall (le_max_right ..))⟩
  refine .one_of_sob (f.ap p) (.max .rfl p.silk.ball.norm) ?_
  intro k
  have a := c.full_ball b (by price []) (k+1)
  simp only [Nat.cast_add, Nat.cast_one, one_pow, one_mul] at a
  simpa only [one_mul, Lane.wt_F] using (g.bound k).ap a

theorem Gate.pi_at_weight (Q : Gate s q) (h : Conic 0.11 v) :
    Q.op (Pi (weight v)) = Q.op (path (weight v) + lower (weight v)) := by
  obtain ⟨_, lt⟩ := exists_lt q
  have e := Q.kills_low lt ((h.off.push (pi_rep.sub (path_rep.add lower_rep))
    (pi_rough.shift.sub (path_shift.add (lower_rough.shift.adjust .rfl zero_le_one)))).ultra _ _)
  rw [map_sub (Pi - _), LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.add_apply, ((Conic.slit Slit.outer _).mono (by norm_num [Slit.outer])).pi,
    sub_self, sub_zero, map_sub, sub_eq_zero] at e
  exact e

theorem Gate.pi_birth (Q : Gate s q) (h : Conic 0.11 v) (d : Heat v) :
    Q.op (weight (Pi v)) = Q.op
      (Pi (weight v) + K (rate • weight v + chime.op (chime.op (weight v))) +
        bracket weight lower v) := by
  rw [← drift d, map_add Q.op, map_add Q.op, Q.pi_at_weight h, (h.mono (by norm_num)).pi,
    br, br]
  simp only [map_add, map_sub]
  abel

/-! ## Positivity

The energy estimate will be driven by an upper bound for a variation,
paired with a high gate between weights. Here we work with the principal
propagation part of that variation. The phase correction will be treated
separately.

There are two frequencies of interest. `q` is the threshold of the
high gate, and `d` is the seam (i.e. the upper working frequency). At
any `p<q`, we split the weighted field into:

* the wave tail (`tail`);
* on the rest (`work`), a high piece `P.op work` for a gate `P`
  at `p`, plus a narrow piece.

Initially we know L² control on the tail and X control on the high
piece (`Envelope`). In the commutator errors, we may discard both
the narrow piece and the tail (for the latter, use adjointness and
seam localization). Then positivity improves L² control on
`Q.op (weight v)`, hence on the high piece and tail.
-/

variable [CombAPI] [CommAPI] {r : Ash} {d : Slide}

@[expose] def work (s : SeasonSlot) (d : Slide) (v : Snow) := weight (cut s d v)
@[expose] def tail (s : SeasonSlot) (d : Slide) (v : Snow) := weight (v - cut s d v)

/-- Bounds before the improvement. -/
structure Envelope (s : SeasonSlot) (d : Slide) (v : Snow) (r : Ash) : Prop where
  path ⦃q : Slide⦄ (Q : Gate s q) : Z (Q.op (work s d v)) ≾ r
  tail : L (Energy.tail s d v) ≾ r

theorem Envelope.of_raw
    (bill : ∀ q i, ∃ w : Snow, Narrow s q i w ∧
      coin i * Z (wide i (cut s d v) - w) ≾ r)
    (tail : ∀ i, coin i * L (wide i (v - cut s d v)) ≾ r) :
    Envelope s d v r where
  path := by
    intro q Q
    apply Z_germ
    intro i
    refine ⟨_, Q.loc (weight_wide i (cut s d v)), ?_⟩
    obtain ⟨_, lt⟩ := exists_lt q
    obtain ⟨w, n, z⟩ := bill _ i
    have b := Q.kills lt ((rimIn i).gentle.narrow (n.smul (coin i)))
    rw [← sub_zero (Q.op _), ← b, ← map_sub, ← map_sub, ← smul_sub]
    apply (Q.free.path _).trans
    apply ((rimIn i).free.path _).trans
    rwa [Z_smul, abs_of_nonneg (coin_nonneg _)]
  tail := by
    apply L_germ
    intro i
    refine ⟨_, weight_wide i _, ((rimIn i).free.mass _).trans ?_⟩
    rw [L_smul, abs_of_nonneg (coin_nonneg _)]
    apply tail

theorem split (s : SeasonSlot) (d : Slide) (v : Snow) :
    weight v = tail s d v + work s d v := by
  rw [tail, work, map_sub, sub_add_cancel]

theorem tail_above {d' : Slide} (lt : d' < d) (s : SeasonSlot) (v : Snow) :
    Above s d' (tail s d v) :=
  weight_gentle.above_adj weight_sym (above_cut lt _)

theorem tail_fixed (Q : Gate s q) (d : Slide) (v : Snow) :
    Q.op (tail s d v) = tail s d v :=
  let ⟨_, lt⟩ := exists_lt d; Q.above_fixed (tail_above lt s v)

theorem Envelope.mass (h : Envelope s d v r) (Q : Gate s q) :
    L (Q.op (weight v)) ≾ r := by
  rw [split s d v, map_add, tail_fixed]
  exact h.tail.Ladd (h.path Q).Lof

namespace Gate

variable (Q : Gate s q)

theorem work_living (d : Slide) (g : Heat v) :
    Living (Q.op (work s d v)) :=
  (g.cut s d).weight.gate Q

theorem transfer (v w : Snow) :
    ip v (K (Q.op w)) = ip (Q.op v) (K w) := by rw [Q.sym, Q.kk]

/-- Test used in the variation. -/
@[expose] def test (v : Snow) : Snow := weight (K (Q.op (weight v)))

theorem ip_test (c : Conic 0.11 v) (g : Heat v) :
    ip (Pi v) (Q.test v) =
      ip (Pi (weight v)) (K (Q.op (weight v))) +
      (rate * ip (weight v) (Q.op (weight v)) +
       ip (chime.op (chime.op (weight v))) (Q.op (weight v))) +
      ip (bracket weight lower v) (K (Q.op (weight v))) := by
  rw [test, ← weight_sym, transfer, Q.pi_birth c g, ← transfer, add_ip, add_ip, isom,
    add_ip, smul_ip]

/-- For subsequent stripping of low and high tails. -/
theorem flow_replace (f : Q.Flows T) (h : Q.flow T u = Q.flow T w) :
    ip u (Q.flow T u) = ip w (Q.flow T w) := by
  rw [h, ← f.flow_sym, h, f.flow_sym]

theorem flow_high (f : Q.Flows T) (lt : p < q) (P : Gate s p) (w : Snow) :
    ip w (Q.flow T w) = ip (P.op w) (Q.flow T (P.op w)) :=
  Q.flow_replace f (sub_eq_zero.mp (by rw [← map_sub]; exact f.low lt (P.smooths_low w)))

theorem bad_flow (h : Envelope s d v r) (g : Heat v) :
    max 0 (-(2 * ip (Pi (weight v)) (K (Q.op (weight v))))) ≾ gain^2 * r^2 := by
  have e : Q.flow Pi (weight v) = Q.flow Pi (work s d v) := by
    obtain ⟨_, lt⟩ := exists_lt d
    rw [split s d v, map_add, Q.pi_flow.above (tail_above lt s v), zero_add]
  obtain ⟨_, lt⟩ := exists_lt q
  rw [← Q.pi_flow.twice, Q.flow_replace Q.pi_flow e, Q.flow_high Q.pi_flow lt (get ..)]
  exact (Q.positive (work_living _ _ g)).trans (Cost.rfl.mul (h.path _).sq)

theorem trouble (h : Envelope s d v r) :
    ip (bracket weight lower v) (K (Q.op (weight v))) ≾ gain^2 * r^2 := by
  obtain ⟨p, lt⟩ := exists_lt q
  let P := get s p
  have l := P.smooths_low (weight v)
  have e := Q.kills_low lt l
  rw [map_sub, sub_eq_zero] at e
  rw [e, transfer]
  calc
    _ ≾ _ := ip_bound ..
    _ ≾ gain^2 * r * r :=
      ((Q.lower_gain lt l).trans (Cost.rfl.mul (h.mass P))).mul
        ((freeK.mass _).trans (h.mass P))
    _ = _ := by ring

theorem chime_high (lt : p < q) (l : Low s p (v-w)) :
    ip (chime.op (chime.op v)) (Q.op v) = ip (chime.op (chime.op w)) (Q.op w) := by
  have e := Q.kills_low lt l
  have f := Q.kills_low lt (chime.gentle.low (chime.gentle.low l))
  simp only [map_sub, sub_eq_zero] at e f
  rw [e, ← Q.sym, f, Q.sym]

theorem chime_error (h : Envelope s d v r) :
    max 0 (-ip (chime.op (chime.op (weight v))) (Q.op (weight v))) ≾ gain^2 * r^2 := by
  obtain ⟨p, lt⟩ := exists_lt q
  let P := get s p
  rw [Q.chime_high lt (P.smooths_low (weight v)), chime.sym]
  let w := P.op (weight v)
  let z := chime.op w
  have e : ip z (bracket chime.op Q.op w) ≾ gain^2 * r^2 := calc
    _ ≾ _ := ip_bound ..
    _ ≾ r * (gain^2 * r) :=
      ((chime.free.mass _).trans (h.mass P)).mul
        ((Q.twist w).trans (Cost.rfl.mul (h.mass P)))
    _ = _ := by ring
  rw [br, ip_sub] at e
  refine Cost.of_nonneg (le_max_left ..) (max_le_max le_rfl
    (neg_le_neg (sub_le_self _ ?_))) e.neg.max_zero
  exact (sq_nonneg _).trans (Q.pos z)

private theorem collect {a b c t m : Ash}
    (p : max 0 (a + (rate*m+b) + c) ≾ t)
    (f : max 0 (-(2*a)) ≾ t)
    (e : max 0 (-b) ≾ t)
    (g : c ≾ t)
    (pos : 0 ≤ m) : m ≾ t := by
  have s : 2*(rate*m) ≾ t := by
    refine Cost.of_nonneg (mul_nonneg (by norm_num) (mul_nonneg rate_pos.le pos)) ?_
      (f.add (Cost.two.mul_left ((p.add e).sub g)))
    linarith only [
      le_max_right 0 (a + (rate*m+b) + c),
      le_max_right 0 (-(2*a)), le_max_right 0 (-b)]
  simpa only [one_mul] using (rate_lb.mul Cost.rfl).trans s.of_twice

/-- Improvement in the global energy. -/
theorem mass_win (h : Envelope s d v r) (c : Conic 0.11 v) (g : Heat v)
    (f : max 0 (ip (Pi v) (Q.test v)) ≾ gain^2 * r^2) :
    L (Q.op (weight v)) ≾ gain * r := by
  rw [Q.ip_test c g] at f
  apply Cost.of_sq
  rw [mul_pow]
  refine .of_nonneg (sq_nonneg _) (Q.pos _) (collect f (Q.bad_flow h g)
    (Q.chime_error h) (Q.trouble h) ((sq_nonneg _).trans (Q.pos _)))

end Gate

/-! ## The mass improvement feeds local path recovery

The global gain applies in particular on the seam. Thus we will
improve the path norm for the original, localized, phase-corrected
wave equation by testing there. We formulate this against abstract
tests of controlled path norm in a single galaxy, orthogonal to
narrow vectors there.

The recovery principle entails localization by operators of the form

    D · Q · Wide_i · cut ,

ending with a final filter `D` (e.g. conic) to place the
vector in a space that allows equation-based path norm recovery.
Besides equation residuals, this incurs commutator costs:
here both bounds are used — the improved mass bound, and
the initial path bound.
-/

@[expose] def Gain (s : SeasonSlot) (v : Snow) (r : Ash) :=
  ∀ ⦃q⦄ (Q : Gate s q), L (Q.op (weight v)) ≾ gain * r

namespace Gain

theorem tail_wide (g : Gain s v r) (i : HPane) (d : Slide) :
    coin i * L (wide i (v - cut s d v)) ≾ gain * r := by
  rw [← abs_of_nonneg (coin_nonneg i), ← L_smul, ← map_smul, smul_sub, ← map_smul]
  have e := weight_halo i v
  have f := ((wide_gentle s i).loc.halo (e.sub ((cut_loc s d).halo e))).eq
    (wide_region _ _) (wide_region _ _)
  rw [f]
  apply ((wide_free i).mass _).trans
  let Q := Gate.get s d
  have l := ((rimOut i).gentle.low (Q.smooths_low (weight v))).cut_fixes d
  rw [map_sub, map_sub] at l
  have id (a b : Snow) (h : cut s d a - cut s d b = a-b) :
      a - cut s d a = b - cut s d b := by linear_combination (norm := abel) -h
  rw [id _ _ l]
  have m := ((rimOut i).free.mass _).trans (g Q)
  exact m.Lsub (((cut_free s d).mass _).trans m)

theorem tail_mass (g : Gain s v r) (d : Slide) : L (tail s d v) ≾ gain * r := by
  apply L_germ
  intro i
  refine ⟨_, weight_wide i _, ((rimIn i).free.mass _).trans ?_⟩
  rw [L_smul, abs_of_nonneg (coin_nonneg _)]
  exact g.tail_wide i d

theorem work_mass (g : Gain s v r) (d : Slide) (Q : Gate s q) :
    L (Q.op (work s d v)) ≾ gain * r := by
  rw [← sub_eq_of_eq_add' (split s d v), map_sub, tail_fixed]
  exact (g Q).Lsub (g.tail_mass d)

end Gain

structure Test (s : SeasonSlot) (e : Slide) (i : HPane) (p : Slide) (v : Snow) : Prop where
  here : Here i v
  through : Through s e i v
  rejects : ∀ ⦃w : Snow⦄, Narrow s p i w → ip v w = 0

theorem Test.smul {e} (h : Test s e i p v) (a : Ash) : Test s e i p (a • v) where
  here j g := by simpa only [smul_zero] using (h.here j g).smul a
  through := h.through.smul _
  rejects _ g := by rw [smul_ip, h.rejects g, mul_zero]

theorem Test.ap {e} (h : Test s e i p v) (f : Gentle s T) (g : SymmOp T) :
    Test s e i p (T v) where
  here := f.loc.here h.here
  through := f.through h.through
  rejects _ n := by rw [g, h.rejects (f.narrow n)]

/-- Equation residuals through a lower seam. -/
@[expose] def Pass (s : SeasonSlot) (e : Slide) (f : Snow) (r : Ash) : Prop :=
  ∀ ⦃i : HPane⦄ ⦃p w⦄, Test s e i p w → Z w ≾ 1 →
    coin i * ip f w ≾ gain^2 * r

structure Contest (s : SeasonSlot) (F D : Op) : Prop where
  sym : SymmOp F
  gentle : Gentle s F
  last : Weave s F D D
  gate {q : Slide} (Q : Gate s q) : Error (bracket F Q.op)
  plate (i : HPane) : Error (bracket F (wide i))
  cut (e) : Error (bracket F (Energy.cut s e))
  recover (u : Snow) ⦃r : Ash⦄ : 0 < r →
    L (D u) ≾ gain*r →
    (∀ n, Z n ≾ 1 → ip (F (D u)) n ≾ gain*r) →
    Z (D u) ≾ stepGain*r

namespace Contest
variable {F D : Op}

private structure Frame (s : SeasonSlot) (F : Op) (i : HPane) (e p : Slide)
    (T T' : Op) : Prop extends Weave s F T T' where
  region v : Region i (T v)
  area v : Region i (T' v)
  through {j : HPane} {v : Snow} : Region j v → Through s e j (T' v)
  low {v : Snow} : Low s p v → T v = 0
  above {v : Snow} : Above s e v → T v = 0
  narrow {j : HPane} {v : Snow} : Narrow s p j v → T v = 0

private theorem frame (c : Contest s F D) (i : HPane) (e : Slide) (lt : p < q) (Q : Gate s q) :
    Frame s F i e p
      (D * (Q.op * (wide i * Energy.cut s e)))
      (((Energy.cut s e * wide i) * Q.op) * D) where
  toWeave :=
    c.last.mul ((Weave.sym Q.sym Q.free Q.gentle (c.gate _)).mul
      ((Weave.sym (wide_sym _) (wide_free _) (wide_gentle ..) (c.plate _)).mul
        (Weave.sym (cut_sym _ _) (cut_free ..) (cut_gentle ..) (c.cut _))))
  region _ := c.last.forward.loc.region (Q.loc.region (wide_region _ _))
  area _ := (cut_loc s e).region (wide_region _ _)
  through h := cut_through s e ((wide_gentle s i).loc.region
    (Q.loc.region (c.last.forward.loc.region h)))
  low h := by simp only [Module.End.mul_apply, h.cut_fixes, Q.kills_low lt
    ((wide_gentle s i).low h), map_zero]
  narrow h := by simp only [Module.End.mul_apply, h.cut_fixes, Q.kills lt
    ((wide_gentle s i).narrow h), map_zero]
  above h := by simp only [Module.End.mul_apply, h.cut_zero, map_zero]

namespace Frame
variable {e : Slide}

private theorem test (f : Frame s F i e p T T') {j} (h : Here j v) :
    Test s e j p (T' v) where
  here := f.reverse.loc.here h
  through := f.through h.region
  rejects _ g := by rw [f.adj.symm, f.narrow g, ip_zero]

private theorem residual (f : Frame s F i e p T T')
    (b : Pass s e (F v) r) (n : Z u ≾ 1) :
    ip (T (F (coin i • v))) u ≾ gain^2*r := by
  apply ip_stamps
  intro j
  have t := f.test (stamp_here j u)
  rw [map_smul, map_smul, smul_ip, f.adj]
  by_cases h : Halo i j
  · exact ((coin_halo h).mul .rfl).trans (b t ((f.back.path _).trans
      (((stamp_free j).path _).trans n)))
  · rw [(f.area _).near_zero t.here h, ip_zero, mul_zero]
    exact .zero

private theorem substitute (f : Frame s F i e p T T')
    (U : Op) (a : Gentle s U) (aa : SymmOp U)
    (lt : e < d) (v : Snow) (P : Gate s p) :
    T (U (coin i • v)) = T (U ((rimOut i).op (P.op (work s d v)))) := by
  rw [(f.forward.loc.halo (a.loc.halo (weight_halo i v))).eq (f.region _) (f.region _)]
  rw [split s d, map_add, map_add, map_add,
    f.above (a.above_adj aa <| (rimOut i).gentle.above_adj (rimOut i).sym
      (tail_above lt s v)), zero_add]
  rw [← sub_eq_zero, ← map_sub, ← map_sub, ← map_sub]
  exact f.low (a.low ((rimOut i).gentle.low (P.smooths_low _)))

private theorem control (f : Frame s F i e p T T') (c : Contest s F D)
    (lt : e < d) (b : Pass s e (F v) r) (h : Envelope s d v r) (g : Gain s v r) :
    L (T (coin i • v)) ≾ gain*r ∧
    ∀ n, Z n ≾ 1 → ip (F (T (coin i • v))) n ≾ gain*r := by
  let P := Gate.get s p
  let w := (rimOut i).op (P.op (work s d v))
  have ml : L w ≾ gain*r := ((rimOut i).free.mass _).trans (g.work_mass d P)
  have mz : Z w ≾ r := ((rimOut i).free.path _).trans (h.path P)
  have a : T (coin i • v) = T w := f.substitute 1 .one (fun _ _ => rfl) lt v P
  have af : T (F (coin i • v)) = T (F w) := f.substitute F c.gentle c.sym lt v P
  rw [a]
  refine ⟨(f.free.mass _).trans ml, fun n hn => ?_⟩
  have k : ip (bracket F T w) n ≾ gain*r := by
    rw [swap]
    exact f.error (hn.Lof.mul_left ml) (eps_bound.mul (hn.mul_left mz))
  rw [br, sub_ip, ← af] at k
  simpa only [sub_add_cancel] using k.add ((f.residual b hn).trans (eps_bound.mul .rfl))

end Frame

theorem recover_wave (c : Contest s F D)
    (hr : 0 < r) (h : Envelope s d v r) (g : Gain s v r)
    {e} (lt : e < d) (b : Pass s e (F v) r) (Q : Gate s q) (i : HPane) :
    coin i * Z (D (Q.op (wide i (Energy.cut s e v)))) ≾ stepGain*r := by
  rw [← abs_of_nonneg (coin_nonneg i), ← Z_smul, ← map_smul, ← map_smul,
    ← map_smul, ← map_smul]
  obtain ⟨_, t⟩ := exists_lt q
  have ⟨a, m⟩ := (c.frame i e t Q).control c lt b h g
  exact c.recover _ hr a m

end Contest

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Energy
