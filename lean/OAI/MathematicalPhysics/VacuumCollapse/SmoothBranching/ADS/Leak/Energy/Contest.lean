module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIConeDeep

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Energy.Toolbox
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PastLeakCellsCombPrincipal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIVCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIVComm

/-!
# Wave energy argument with the high-wave phase

For the phase in the propagation, we can:

* work with the compressed phase in the path recovery;
* commute it with our gates, at both high and medium frequencies;
* and, even in the energy estimate, move freely between it and
  the uncompressed phase on waves on the cone.

We deduce the energy estimate including this phase, in both
variants: with a working cutoff (leakage), and just with a
wave equation residual (for attenuation in yearly).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Energy

set_option autoImplicit false

-- We carry common standing hypotheses for the internal analysis.

set_option linter.unusedSectionVars false

public section
noncomputable section

open scoped Extensions.Matrix Ultra.Auction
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

variable [Stage] [Harness.Path] [TimeAPI] [ConeAPI]
variable [CombAPI] [CommAPI]
variable [WGeo.Yard] [PressAPI] [PressComm]
variable [EnergyAPI] [RecoveryAPI] [MirrorOK] [SpectralAPI]

open scoped Years.TimePrice ScaleRules

variable [ConeDeep] {r : Ash} {d e : Slide}

/-! ## Phase operators -/

/-- Phase data. -/
structure Spice where
  f : Hy Veil
  veil : YearVeil f

theorem germ_stamps : Germ i v w ↔ ∀ j : HPane, Galaxy i j → stamp j v = stamp j w := by
  rw [v.p.germ w.p]
  constructor
  · intro g j e
    rw [← sub_eq_zero, ← map_sub]
    exact ((stamp_rep j).ap (v.p.sub w.p)).eq_zero.mpr (g j e)
  · intro g j e
    apply ((stamp_rep j).ap (v.p.sub w.p)).eq_zero.mp
    rw [map_sub, g j e, sub_self]

theorem slit_sym (k : Slit) : SymmOp k.op :=
  k.rep.symm (.of_forall (dag_coneBump ..))

theorem slit_loc (k : Slit) : Local k.op :=
  k.rep.on_germs (deep_cone k.pa k.lt k.small)

namespace Spice

@[expose] def slit : Slit := ⟨0.45, 0.6, by norm_num, by norm_num, by norm_num⟩

variable (z : Spice)

def raw : Op := hoist z.f.op

def V : Op := slit.op * (z.raw * slit.op)

theorem raw_shift : Shift coarse 1 0 .F .F z.f.op :=
  PressAPI.shift z.veil.basic

theorem raw_rep : Rep z.f.op z.raw := (reg_of_shift z.raw_shift).rep

theorem raw_sym : SymmOp z.raw := z.raw_rep.symm (PressAPI.selfAdjoint z.veil.scalar)

theorem raw_sign : Ev (senseOp ⊚ z.f.op = z.f.op ⊚ senseOp) :=
  PressAPI.rules.mono fun r => senseOp_comm_iff.mpr
    (fun _ _ h => let ⟨_, _, g⟩ := r.veil_op _ h; g.sense)

theorem raw_stamp (i : HPane) (v : Snow) :
    stamp i (z.raw v) = z.raw (stamp i v) := by
  have h : z.raw * stamp i = stamp i * z.raw :=
    (z.raw_rep.mul (stamp_rep i)).eq ((stamp_rep i).mul z.raw_rep)
      (PressAPI.rules.mono fun r => (r.localTime _).comm_scalar
        (a := fun t => paneFn i t) (fun t => congrArg _ ((pane_narrow i).periodic t))
        (Complex.continuous_ofReal.comp (pane_narrow i).smooth.continuous))
  rw [← Module.End.mul_apply, ← h]; rfl

theorem raw_loc : Local z.raw :=
  fun _ _ _ h => germ_stamps.mpr fun j e => by
    rw [raw_stamp, raw_stamp, germ_stamps.mp h j e]

theorem raw_weight (v : Snow) :
    weight (z.raw v) = z.raw (weight v) := by
  have h : z.raw * weight = weight * z.raw := by
    refine (z.raw_rep.mul weight_rep).eq (weight_rep.mul z.raw_rep) ?_
    filter_upwards [PressAPI.rules, Timing.smooth, weight_coeff.per] with _ r e p
    rcases e with ⟨_,_,_,u,_⟩
    exact (r.localTime _).comm_scalar (a := fun t => W t)
      (fun t => congrArg _ (p (t, 1)))
      (Complex.continuous_ofReal.comp u.continuous)
  rw [← Module.End.mul_apply, ← h]; rfl

theorem rep : Rep (compress z.f.op) z.V :=
  slit.rep.mul (z.raw_rep.mul slit.rep)

theorem sym : SymmOp z.V := by
  have h := (slit_sym slit).mul (z.raw_sym.mul (slit_sym slit))
  rw [mul_assoc] at h
  exact h

theorem loc : Local z.V :=
  (slit_loc _).mul (z.raw_loc.mul (slit_loc _))

theorem kk (v : Snow) : z.V (K v) = K (z.V v) :=
  z.rep.commK (z.raw_sign.mono fun h => Slit.prod_sign slit.sign (Slit.prod_sign h slit.sign)) v

theorem same (h : Conic 0.4 v) : z.V v = z.raw v := by
  obtain ⟨_, p, c⟩ := h
  exact (z.rep.ap p).eq (z.raw_rep.ap p)
    ((PressComm.compress_eq.and c).mono (fun a => a.1 _ a.2))

/-! ## Exact frequency separation

This handles the medium-frequency commutator even though we
don't invoke a phase-through-gate estimate there. And in all
cases we can ignore off-cone smoothing tails in compression.
-/

open Radius

theorem raw_high : z.raw * phase.high = z.raw := by
  refine (z.raw_rep.mul phase.rep).eq z.raw_rep ?_
  filter_upwards [PressAPI.rules, phase_pos_band, phase.pos] with _ r b p
  ext i j
  rw [hicut, MatOp.mul_diag_get]
  by_cases h : z.f.op.get i j = 0
  · rw [h, zero_mul]
  obtain ⟨u, _, g⟩ := r.veil_op _ h
  have a := b.trans ((div_le_div_of_nonneg_right g.high (by norm_num : (0:ℝ) ≤ 32)).trans
    (g.band_in.1.trans (slam_le_lam _)))
  rw [Real.smoothTransition.one_of_one_le (by linarith only [(le_div_iff₀ p).mpr a]),
    Complex.ofReal_one, mul_one]

theorem raw_kills {l p : Hy ℝ} (hp : p ≺[faint] phase.val) (h : Thin l p v) :
    z.raw v = 0 := by
  rw [← z.raw_high, Module.End.mul_apply, phase.kills hp h, map_zero]

theorem kills {l p : Hy ℝ} (hp : p ≺[faint] phase.val) (h : Thin l p v) : z.V v = 0 := by
  obtain ⟨x, f, g⟩ := h
  simp only [V, Module.End.mul_apply, z.raw_kills hp
    ⟨_, slit.rep.ap f, g.rough₁ slit.smooth.rough⟩, map_zero]

theorem same_weight (h : Conic 0.11 v) :
    z.V (weight v) = weight (z.raw v) := by
  have a := z.raw_kills phase.big h.off
  have b := z.kills phase.big h.off
  rw [map_sub, sub_eq_zero] at a b
  rw [z.raw_weight, b, a]
  exact z.same ((Conic.slit Slit.outer _).mono (by norm_num [Slit.outer]))

theorem medium (h : Narrow (some .medium) q i v) : z.V v = 0 :=
  z.kills (phase_wheel _ _) h.thin

theorem medium_low (h : Low (some .medium) q v) : z.V v = 0 := by
  refine Germ.eq fun i => ?_
  obtain ⟨w, g, t⟩ := h i
  simpa only [z.medium t] using z.loc g

theorem thin {l p : Hy ℝ} (hl : N ≲[faint] l) (h : Thin l p v) :
    Thin l p (z.V v) :=
  let ⟨_, a, b⟩ := h
  ⟨_, z.rep.ap a, PressComm.fullBw z.veil.basic z.veil.placed hl b⟩

theorem gentle : Gentle s z.V where
  loc := z.loc
  narrow := by
    intro q i v h
    by_cases e : s = some .medium
    · cases e
      rw [z.medium h]; exact .zero
    · exact ⟨z.loc.region h.region, z.thin (N_axle e _ _) h.thin⟩
  through h := ⟨z.loc.region h.region, fun e => z.thin (N_seam ..) (h.thin e)⟩

theorem through_medium (Q : Gate (some .medium) q) (v : Snow) :
    z.V (Q.op v) = z.V v := by
  have e := z.medium_low (Q.smooths_low v)
  rw [map_sub, sub_eq_zero] at e
  exact e.symm

/-! ## Commutation -/

theorem cost_of_raw (h : Rep A T)
    (a : ‖pair v.rep (A w.rep)‖ ≲[faint] N ^ (-kap/2) * (X opPath v.rep * X opPath w.rep)) :
    ip v (T w) ≾ gain^2 * (Z v * Z w) :=
  (v.p.pairing (h.ap w.p)).cost (c_eps.mul (v.p.path.mul w.p.path))
    (.trans (.of_abs_le (.of_forall ((Complex.abs_re_le_norm _).trans (le_abs_self _)))) a)

theorem through_gate (Q : Gate s q) (v w : Snow) :
    ip v (bracket z.V Q.op w) ≾ gain^2 * (Z v * Z w) := by
  by_cases hs : s = some .medium
  · cases hs
    rw [br, through_medium, ip_sub, ← Q.sym, ← z.sym, ← z.sym (Q.op v), through_medium, sub_self]
    exact .zero
  apply cost_of_raw (z.rep.br Q.rep)
  exact (Q.comm.phase hs z.veil.basic z.veil.placed z.veil.scalar v.silk.all w.silk.all).trans
    (by simp only [mul_assoc]; exact toll_eps.mul .rfl)

theorem through_sign (h : Rep A T) (g : Smooth faint 1 0 A)
    (k : Ev (senseOp ⊚ A = A ⊚ senseOp))
    (v w : Snow) : ip v (bracket z.V T w) ≾ gain^2 * (Z v * Z w) := by
  obtain ⟨a, f, b⟩ := g.exists_principal_sign k
  apply cost_of_raw (z.rep.br h)
  apply (PressComm.comm_G z.veil.basic f
    (b.mono fun t x ζ _ j i n => by_contra fun e => n (t x ζ j i e))
    (w.silk 1).fits (v.silk 1).fits).trans
  price []

/-! ## Phase contribution to energy

The two inputs to the phase work are cut through our working
seam. After commuting in the weight and compressing
we can discard the narrow part and use the gate commutator bound.
-/

theorem flows (Q : Gate s q) : Q.Flows z.V :=
  ⟨z.sym, z.gentle, fun v => by rw [z.kk]⟩

theorem flow_cost (Q : Gate s q) (h : Z v ≾ r) :
    ip v (Q.flow z.V v) ≾ gain^2 * r^2 := by
  change ip v (- K (bracket z.V Q.op v)) ≾ _
  rw [ip_neg, ← skew, pow_two r]
  exact (z.through_gate Q _ _).trans (Cost.rfl.mul (((freeK.path v).trans h).mul h))

theorem phase (Q : Gate s q) (c : Conic 0.1 v) (h : Envelope s d v r) :
    ip (z.raw (cut s d v)) (Q.test (cut s d v)) ≾ gain^2 * r^2 := by
  rw [Gate.test, ← weight_sym, ← z.same_weight ((c.cut s d).mono (by norm_num))]
  apply Cost.of_twice
  obtain ⟨p, lt⟩ := exists_lt q
  rw [← neg_neg (2 * _), ← (z.flows Q).twice, Q.flow_high (z.flows Q) lt (Gate.get ..)]
  exact (z.flow_cost Q (h.path _)).neg

end Spice

/-- Signed upper bound hypothesis for recovery. -/
@[expose] def Upper (s : SeasonSlot) (d : Slide) (z : Spice) (v : Snow) (r : Ash) :=
  ∀ ⦃q⦄ (Q : Gate s q), max 0
    (ip (Pi v) (Q.test v) + ip (z.raw (cut s d v)) (Q.test (cut s d v))) ≾ gain^2 * r^2

variable {z : Spice}

theorem Upper.win (b : Upper s d z v r) (c : Conic 0.1 v)
    (g : Heat v) (h : Envelope s d v r) : Gain s v r := by
  intro q Q
  refine Q.mass_win h (c.mono (by norm_num)) g ?_
  exact Cost.of_nonneg (le_max_left ..)
    (max_le_max le_rfl (le_sub_iff_add_le.mpr (le_max_right ..)))
    ((b Q).sub (z.phase Q c h)).max_zero

/-! ## When only equation tests are needed

In the case without a working cutoff, we can test the positive
term simply using the wave equation residual, by a partition
of the test in time and factoring off the physical weight.
-/

theorem Pass.cost (h : Pass s e v r) (hr : 0 < r)
    (t : Test s e i p w) (m : Z w ≾ r) :
    coin i * ip v w ≾ gain^2 * r^2 := by
  have b : Z (r⁻¹ • w) ≾ 1 := by
    rw [Z_smul, abs_of_pos (inv_pos.mpr hr)]
    simpa only [inv_mul_cancel₀ hr.ne'] using (Cost.refl r⁻¹).mul m
  have k := h (t.smul _) b
  rw [ip_smul, mul_left_comm] at k
  rw [← mul_inv_cancel_left₀ hr.ne' (coin i * _), pow_two r, mul_left_comm (gain^2)]
  exact Cost.rfl.mul k

theorem gate_test (Q : Gate s q) (hs : s ≠ none) (lt : p < q) (v : Snow) :
    Test s e i p (stamp i (K (Q.op v))) where
  here := stamp_here i _
  through := ⟨(stamp_here i _).region, fun e => (hs e).elim⟩
  rejects _ g := by rw [stamp_symm, skew, Q.sym, Q.kills lt
    (gentleK.narrow ((stamp_gentle s i).narrow g)), ip_zero, neg_zero]

theorem Pass.upper (hs : s ≠ none) (h : Pass s e (Pi v + z.raw v) r)
    (hr : 0 < r) (f : Envelope s d v r) :
    Upper s d z v r := by
  intro q Q
  have id : cut s d v = v := by cases s with
    | none => contradiction
    | some _ => rw [cut_one]; rfl
  have cap := f.path Q
  rw [work, id] at cap
  rw [id, ← add_ip, Gate.test, ← weight_sym]
  apply Cost.max_zero
  apply ip_stamps
  intro i
  obtain ⟨p, lt⟩ := exists_lt q
  rw [weight_sym, (stamp_here i _).region.weight, ip_smul]
  apply h.cost hr ((gate_test Q hs lt _).ap (rimIn i).gentle (rimIn i).sym)
  exact ((rimIn i).free.path _).trans
    (((stamp_free i).path _).trans ((freeK.path _).trans cap))

/-! ## Path recovery -/

theorem power_floor {a b : Hy ℝ} (h : a ≲[coarse] b) :
    ∃ k : ℝ, m ^ k * a ≲[faint] b := by
  obtain ⟨d, hd, e⟩ := huge.bound_poly_iff.mp h
  obtain ⟨k, f⟩ := std_zero_iff.mp hd
  refine ⟨k, .of_abs_le ?_⟩
  filter_upwards [f, e] with _ r t
  rw [r, Real.inv_rpow m_pos.le] at t
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos m_pos k)]
  exact (le_inv_mul_iff₀ (Real.rpow_pos_of_pos m_pos _)).mp t

theorem pair_bound_of_coords {a : Hy ℂ} {b : Hy ℝ} {c : Budget}
    (h : a.re ≲[c] b) (g : a.im ≲[c] b) : ‖a‖ ≲[c] b :=
  .trans (.of_le (.of_forall (norm_nonneg _))
    (.of_forall (Complex.norm_le_abs_re_add_abs_im _))) (h.abs.add g.abs)

theorem dual_control {b : Hy ℝ} (hb : Carry b r) (f : Load x v) (hr : r ≠ 0)
    (h : ∀ w, Z w ≾ 1 → ip v w ≾ r) :
    Xdual opPath x ≲[faint] b := by
  apply EnergyAPI.dual_test (f.silk 1) (hb.ne_zero.mp hr)
  intro t g p
  let y := load_snow g
  have m := y.path.cost Carry.one (.of_le (Gate.raw_X_nonneg _) p)
  have k {w : Snow} (z : Z w ≾ 1) : ip w v ≾ r := swap w v ▸ h w z
  exact pair_bound_of_coords ((k m).rescue (y.pairing f) hb hr)
    ((k ((freeJ.path _).trans m)).rescue (y.pairing_im f) hb hr)

namespace Spice
variable (z : Spice)

@[expose] def F : Op := Pi + z.V

theorem F_raw (c : Conic 0.4 v) : z.F v = Pi v + z.raw v := by
  rw [F, LinearMap.add_apply, z.same c]

theorem recover (hr : 0 < r) (c : Conic 0.4 v)
    (l : L v ≾ gain*r)
    (h : ∀ n, Z n ≾ 1 → ip (z.F v) n ≾ gain*r) :
    Z v ≾ stepGain*r := by
  have a := c_gain.mul r.c
  have n := (mul_pos gain_pos hr).ne'
  have mass := l.rescue v.p.mass a n
  have b := dual_control a ((path_rep.ap v.p).add (z.raw_rep.ap v.p)) n (by
    intro t g
    have low := L_free lower_rep (lbd_shift lower_rough.shift) v
    have test := (h t g).sub ((ip_bound ..).trans ((low.trans l).mul_right g.Lof))
    rw [z.F_raw c, (c.mono (by norm_num)).pi, add_ip, add_ip,
      add_right_comm (ip _ _) (ip _ _), add_sub_cancel_right, ← add_ip] at test
    exact test)
  obtain ⟨k, e⟩ := power_floor (a.ne_zero.mp n)
  simp only [mul_one] at e
  have g := RecoveryAPI.recovery z.veil.basic z.veil.scalar (by price []) z.veil.light (v.silk 1) k
  refine v.p.path.cost (c_step.mul r.c) (g.trans ?_)
  exact (.trans (.mul .rfl ((mass.add b).add e)) (by price []))

theorem comm_gate (Q : Gate s q) : Error (bracket z.F Q.op) :=
  Q.pi_error_gate.add_br (fun _ _ _ _ t => (z.through_gate Q ..).trans t)

theorem comm_smooth (h : Rep A T) (a : Steady faint 1 A) (g : Smooth faint 1 0 A)
    (k : Ev (senseOp ⊚ A = A ⊚ senseOp)) :
    Error (bracket z.F T) :=
  (pi_error h a).add_br (fun _ _ _ _ t => (z.through_sign h g k ..).trans t)

theorem comm_wide (i : HPane) : Error (bracket z.F (wide i)) :=
  z.comm_smooth (wide_rep i) (steady_faint (steady_Wide i))
    (smooth_Wide faint i) (.of_forall (senseOp_comm_scalarOp _))

theorem comm_cut (s : SeasonSlot) (p : Slide) : Error (bracket z.F (cut s p)) := by
  cases s with
  | none => exact z.comm_smooth (cut_rep _ _) (CombAPI.steady p) (smooth_comb p) (CombAPI.sense p)
  | some _ =>
    intro _ _ _ _ _
    rw [cut_one, bracket, one_mul, mul_one, sub_self, LinearMap.zero_apply, ip_zero]
    exact .zero

end Spice

/-! ## Completion with an output filter -/

/-- A filter for concluding the path recovery. -/
structure FilterOK (A : Hy Mat) : Prop where
  steady : Steady faint 1 A
  smooth : Smooth faint 1 0 A
  sign : Ev (senseOp ⊚ A = A ⊚ senseOp)
  deep : Deep A
  adj : Ev (A† = A)
  focus : Ev (∀ x, InCone 0.4 (A x))

namespace FilterOK

theorem rep (h : FilterOK A) : Rep A (hoist A) :=
  (reg_of_smooth h.smooth).rep

theorem sym (h : FilterOK A) : SymmOp (hoist A) :=
  h.rep.symm h.adj

theorem free (h : FilterOK A) : Free (hoist A) :=
  h.rep.free h.steady

theorem gentle (h : FilterOK A) : Gentle s (hoist A) :=
  h.rep.gentle h.smooth.rough .rfl h.deep

theorem cone (h : FilterOK A) (v : Snow) : Conic 0.4 (hoist A v) :=
  ⟨_, h.rep.ap v.p, h.focus.mono (fun g => g _)⟩

theorem contest (h : FilterOK A) (z : Spice) (s : SeasonSlot) :
    Contest s z.F (hoist A) where
  sym := pi_sym.add z.sym
  gentle := pi_gentle.add z.gentle
  last := Weave.sym h.sym h.free h.gentle (z.comm_smooth h.rep h.steady h.smooth h.sign)
  gate := z.comm_gate
  plate := z.comm_wide
  cut := z.comm_cut s
  recover _ _ hr := z.recover hr (h.cone _)

end FilterOK

/-- One-step input, in the energy spaces. -/
structure Step (s : SeasonSlot) (d e : Slide) (z : Spice) (v : Snow) (r : Ash) : Prop where
  pos : 0 < r
  lt : e < d
  envelope : Envelope s d v r
  cone : Conic 0.1 v
  heat : Heat v
  pass : Pass s e (Pi v + z.raw v) r
  upper : s = none → Upper s d z v r

namespace Step

theorem win (h : Step s d e z v r) : Gain s v r := by
  refine Upper.win (z := z) ?_ h.cone h.heat h.envelope
  by_cases f : s = none
  · exact h.upper f
  · exact h.pass.upper f h.pos h.envelope

theorem path (h : Step s d e z v r) (f : FilterOK A) (Q : Gate s q) (i : HPane) :
    coin i * Z (hoist A (Q.op (wide i (cut s e v)))) ≾ stepGain*r := by
  refine (f.contest z s).recover_wave h.pos h.envelope h.win h.lt ?_ Q i
  rw [z.F_raw (h.cone.mono (by norm_num))]
  exact h.pass

theorem tail (h : Step s d e z v r) (i : HPane) :
    coin i * L (wide i (v - cut s e v)) ≾ stepGain*r :=
  (h.win.tail_wide i e).trans (gain_step.mul .rfl)

end Step

/-! ## Return to representatives -/

structure Central (a : Hy ℝ) : Prop where
  pos : Ev (0 < a)
  same : 1 ≐[coarse] a

structure Book (s : SeasonSlot) (d : Slide) (x : Hy Wave) (a : Hy ℝ) : Prop where
  bill (q : Slide) (i : HPane) :
    ∃ b : Hy Wave, Around b i ∧ Fine s q i b ∧
      W (mark i) * X opPath (Wide i (pen s d x) - b) ≲[faint] a
  tail (i : HPane) :
    W (mark i) * wnorm 1 (Wide i (x - pen s d x)) ≲[faint] a

@[expose] def Residual (s : SeasonSlot) (e : Slide) (z : Spice) (x : Hy Wave) (a : Hy ℝ) :=
  ∀ ⦃i : HPane⦄ ⦃p w⦄, Test s e i p w → Z w ≾ 1 →
    ∃ t : Hy Wave, Load t w ∧
      W (mark i) * (pair t ((opPi + z.f.op) x)).re ≲[faint] N ^ (-kap/2) * a

/-- Polarized variation. -/
@[expose] def action (s : SeasonSlot) (d : Slide) (z : Spice)
    [UIdx] (Q : Mat) (x y : Wave) : ℝ :=
  (pair (opPi x) (tremor Q y)).re +
  (pair (z.f.op (pen s d x)) (tremor Q (pen s d y))).re

structure Input (s : SeasonSlot) (d e : Slide) (z : Spice) (x : Hy Wave) (a : Hy ℝ) : Prop where
  central : Central a
  lt : e < d
  cone : Ev (InCone 0.1 x)
  warm : Warm x
  book : Book s d x a
  residual : Residual s e z x a
  upper : s = none → ∀ ⦃q⦄ (Q : Gate s q),
    max 0 (action s d z Q.mat x x) ≲[faint] N ^ (-kap/2) * a^2

structure Win (s : SeasonSlot) (e : Slide) (x : Hy Wave) (a : Hy ℝ) : Prop where
  path {A : Hy Mat} : FilterOK A → ∀ ⦃q⦄ (Q : Gate s q) (i : HPane),
    W (mark i) * X opPath (A (Q.mat (Wide i (pen s e x)))) ≲[faint] N ^ (-kap/10) * a
  tail (i : HPane) :
    W (mark i) * wnorm 1 (Wide i (x - pen s e x)) ≲[faint] N ^ (-kap/10) * a

variable {a : Hy ℝ}

theorem Book.envelope (h : Book s d x a) (g : Load x v) (f : Carry a r) :
    Envelope s d v r := by
  apply Envelope.of_raw
  · intro q i
    obtain ⟨b, ha, hb, ht⟩ := h.bill q i
    let t := load_snow (of_band hb)
    refine ⟨_, ⟨t.region.mpr ha, _, t, hb⟩, ?_⟩
    exact ((c_coin i).mul (((wide_rep i).ap ((cut_rep _ _).ap g)).sub t).path).cost f ht
  · intro i
    exact ((c_coin i).mul ((wide_rep i).ap (g.sub ((cut_rep _ _).ap g))).mass).cost f (h.tail i)

theorem Residual.pass (h : Residual s e z x a) (g : Load x v) (f : Carry a r) :
    Pass s e (Pi v + z.raw v) r := by
  intro i p w t m
  obtain ⟨t, l, b⟩ := h t m
  rw [swap]
  exact ((c_coin i).mul (l.pairing ((pi_rep.add z.raw_rep).ap g))).cost (c_eps.mul f) b

theorem Load.tremor (g : Load x v) (Q : Gate s q) :
    Load (tremor Q.mat x) (Q.test v) := by
  rw [Gate.test, weight_comm]
  exact (repS.mul (weight_rep.mul (Q.rep.mul weight_rep))).times_i.ap g

theorem Input.step (h : Input s d e z x a) (g : Load x v) (f : Carry a r) :
    Step s d e z v r where
  pos := f.pos h.central.pos h.central.same.1
  lt := h.lt
  envelope := h.book.envelope g f
  cone := ⟨_, g, h.cone⟩
  heat := ⟨_, g, h.warm⟩
  pass := h.residual.pass g f
  upper hs _ Q :=
    let k := (cut_rep s d).ap g
    (Carry.zero.max (((pi_rep.ap g).pairing (g.tremor Q)).add
      ((z.raw_rep.ap k).pairing (k.tremor Q)))).cost
        (c_eps.mul f.sq) (h.upper hs Q)

theorem Input.silk_win (h : Input s d e z x a) (g : Silk x) :
    Win s e x a := by
  let l := load_snow g
  let f := carry_ash h.central.same.2
  have k := h.step l f
  have m := (mul_pos step_pos k.pos).ne'
  exact {
    path := fun hf _ Q i => (k.path hf Q i).rescue ((c_coin i).mul
      (hf.rep.ap (Q.rep.ap ((wide_rep _).ap ((cut_rep ..).ap l)))).path)
      (c_step.mul f) m
    tail := fun i => (k.tail i).rescue ((c_coin i).mul
      ((wide_rep _).ap (l.sub ((cut_rep ..).ap l))).mass)
      (c_step.mul f) m }

/-! ## Justification of the regularity reduction

The step is stable with respect to high-precision changes, and
we can achieve the requisite precision by cutting at a sufficiently
high polynomial scale. This allows us to apply it to waves with just
two derivatives of bounded cost.
-/

@[expose] def First (x : Hy Wave) := Ev (Fits (full 1) x)

private abbrev FirstB (x : Hy Wave) (c : Hy ℝ) := OBall faint (full 1) x c

/-- A sufficiently large polynomial bound. -/
private structure Large (x : Hy Wave) (z : Spice) (a : Hy ℝ) (R : Radius) : Prop where
  wave : OBall faint (full 2) x R.val
  phase : OMB faint 1 1 z.f.op R.val
  weight : m ^ (-3 : ℝ) ≲[faint] R.val
  goal : R.val⁻¹ ≲[faint] a
  eps : R.val⁻¹ ≲[faint] N ^ (-kap/2)

/-- Precision in regularization. -/
private abbrev δ (R : Radius) : Hy ℝ := (R.val ^ (8 : ℕ))⁻¹

variable {R : Radius} {b c : Hy ℝ}

private theorem exists_large (x : Hy Wave) (hx : OBall coarse (full 2) x 1)
    (z : Spice) (ha : Central a) :
    ∃ R, Large x z a R := by
  obtain ⟨A, hA, tA⟩ := hx
  obtain ⟨B, hB, tB⟩ := lbd_shift z.raw_shift
  let p : Hy ℝ := max (max (max |A| |B|) (m ^ (-3 : ℝ)))
    (max a⁻¹ (N ^ (-kap/2))⁻¹)
  have ta := ha.same.1
  have t : p ≲[coarse] 1 := by unfold p; price [tA, tB, ta]
  have tp : Ev (0 < p) := by unfold p; price []
  have l : m ^ (-3 : ℝ) ≲[faint] p := by unfold p; price []
  have b : 1 ≺[faint] p := by price [l]
  have i : a⁻¹ ≲[faint] p := by unfold p; price [ha.pos]
  have j : (N ^ (-kap/2))⁻¹ ≲[faint] p := by unfold p; price []
  have cA : A ≲[faint] p := by unfold p; price []
  have cB : B ≲[faint] p := by unfold p; price []
  have g : p⁻¹ ≲[faint] a := by aprice [tp, i, ha.pos]
  have e : p⁻¹ ≲[faint] N ^ (-kap/2) := by price [tp, j]
  exact ⟨⟨p, tp, b, t⟩, ⟨_, hA, cA⟩, ⟨_, hB, cB⟩, l, g, e⟩

private theorem sob_down {b : Budget} {s t : ℝ}
    (h : OBall b (full s) x c) (e : t ≤ s) :
    OBall b (full t) x c :=
  h.wmono fun i => .of_le (.of_forall ((full t).pos i).le) (.of_forall (full.mono e i))

private theorem first_mass (h : FirstB x c) : OBall faint 1 x c := by
  simpa only [SobWt.zero] using sob_down h zero_le_one

private theorem Large.first (l : Large x z a R) : FirstB x R.val :=
  sob_down l.wave (by norm_num)

abbrev CheapOne (A : Hy Mat) := OMB faint (full 1) (full 1) A 1

theorem one_cheap (h : Shift faint 1 0 .F .F A) : CheapOne A := by
  simpa only [Lane.wt_F, add_zero] using h.bound 1

theorem pen_cheap (s : SeasonSlot) (d : Slide) : CheapOne (pen s d) := by
  cases s with
  | none => exact one_cheap (CombAPI.steady d).shift
  | some _ => exact (RMB.one : CheapOne (1 : Hy Mat))

theorem wide_cheap (i : HPane) : CheapOne (Wide i) :=
  one_cheap (smooth_Wide faint i).shift

theorem Gate.cheap (Q : Gate s q) : CheapOne Q.mat := by
  simpa only [Nat.cast_one] using Q.good.ob 1

theorem First.ap (f : First x) (h : CheapOne A) : First (A x) :=
  (h.maps.and f).mono (fun p => p.1.ap p.2)

theorem cheap_ap (h : CheapOne A) (g : OBall faint (full 1) x c) :
    OBall faint (full 1) (A x) c := by
  simpa only [one_mul] using h.ap g

private theorem tail_cheap (h : FirstB x c) (s : SeasonSlot) (e : Slide) (i : HPane) :
    FirstB (Wide i (x - pen s e x)) c :=
  cheap_ap (wide_cheap i) (h.sub (cheap_ap (pen_cheap s e) h))

theorem First.add (h : First x) (g : First y) : First (x+y) :=
  (Ev.and h g).mono (fun p => p.1.add p.2)

theorem First.sub (h : First x) (g : First y) : First (x-y) :=
  (Ev.and h g).mono (fun p => p.1.sub p.2)

theorem Silk.first (h : Silk x) : First x := (h 1).fits

theorem shift_X (f : First x) (g : OBall faint (full 1) (y-x) c)
    (h : b * c ≲[faint] a)
    (u : b * X opPath x ≲[faint] a) :
    b * X opPath y ≲[faint] a := by
  have t : X opPath y ≲[faint] X opPath (y-x) + X opPath x :=
    .of_le (.of_forall (Xr_nonneg ..)) ((g.fits.and f).mono fun p => by
      simpa only [sub_add_cancel] using Xr_add_le opPath 1 p.1 p.2)
  refine (.trans (.mul .rfl t) ?_)
  simp only [mul_add]
  exact .add (.trans (.mul .rfl (X_le_full g)) h) u

theorem First.mass (h : First x) : Ev (Fits 1 x) := by
  have g : FirstB x (wnorm (full 1) x) := RBall.iff.mpr ⟨h, .rfl⟩
  exact (first_mass g).fits

private theorem shift_mass (f : First x) (g : FirstB (y-x) c)
    (h : b * c ≲[faint] a) (u : b * wnorm 1 x ≲[faint] a) :
    b * wnorm 1 y ≲[faint] a := by
  let p := first_mass g
  have t : wnorm 1 y ≲[faint] wnorm 1 (y-x) + wnorm 1 x :=
    .of_le (.of_forall (wnorm_nonneg ..)) ((p.fits.and f.mass).mono fun s => by
      simpa only [sub_add_cancel] using (s.1.self.add s.2.self).wnorm_le)
  refine (.trans (.mul .rfl t) ?_)
  simp only [mul_add]
  exact .add (.trans (.mul .rfl p.norm) h) u

private theorem shift_tail (s : SeasonSlot) (e : Slide) (f : First x) (g : FirstB (y-x) c)
    (h : W (mark i) * c ≲[faint] a)
    (u : W (mark i) * wnorm 1 (Wide i (x - pen s e x)) ≲[faint] a) :
    W (mark i) * wnorm 1 (Wide i (y - pen s e y)) ≲[faint] a := by
  refine shift_mass ((f.sub (f.ap (pen_cheap s e))).ap (wide_cheap i)) ?_ h u
  refine (tail_cheap g s e i).congr (.of_forall ?_)
  intro; rw [map_sub (MatOp.run (pen s e)), sub_sub_sub_comm, map_sub]

private theorem Book.shift (k : Book s d x a) (f : First x) (g : FirstB (y-x) c)
    (h : ∀ i : HPane, W (mark i) * c ≲[faint] a) :
    Book s d y a where
  bill q i := by
    obtain ⟨b, ha, hb, hs⟩ := k.bill q i
    refine ⟨b, ha, hb, shift_X
      (((f.ap (pen_cheap ..)).ap (wide_cheap _)).sub (of_band hb).first) ?_ (h i) hs⟩
    simpa only [map_sub, sub_sub_sub_cancel_right] using
      cheap_ap (wide_cheap i) (cheap_ap (pen_cheap s d) g)
  tail i := shift_tail s d f g (h i) (k.tail i)

private theorem Win.shift (k : Win s e x a) (f : First x) (g : FirstB (y-x) c)
    (h : ∀ i : HPane, W (mark i) * c ≲[faint] N ^ (-kap/10) * a) :
    Win s e y a where
  path F _ Q i := by
    let t := one_cheap F.steady.shift
    refine shift_X ((((f.ap (pen_cheap ..)).ap (wide_cheap i)).ap Q.cheap).ap t)
      ?_ (h i) (k.path F Q i)
    simpa only [map_sub] using cheap_ap t (cheap_ap Q.cheap
      (cheap_ap (wide_cheap i) (cheap_ap (pen_cheap s e) g)))
  tail i := shift_tail s e f g (h i) (k.tail i)

private theorem pair_est (f : OBall faint 1 x b) (g : OBall faint 1 y c) :
    (pair x y).re ≲[faint] b*c :=
  .trans (.of_abs_le ((pairL f.fits g.fits).mono fun p => p.trans (le_abs_self _)))
    (f.norm.mul g.norm)

private theorem tremor_cost (l : Large x z a R) (Q : Gate s q) :
    OMB faint 1 1 (tremor Q.mat) (R.val * R.val) := by
  have w := (lbd_shift weight_smooth.shift).trans l.weight
  have k := ((lbd_shift smoothS.shift).mul (w.mul (Q.mass.mul w))).smul (.const ‖Complex.I‖)
  simpa only [one_mul, tremor] using k

private theorem Large.pi (_l : Large x z a R) :
    OMB faint (full 1) 1 opPi R.val := by
  simpa only [Lane.wt_F, zero_add, SobWt.zero] using
    (pi_rough.shift.bound 0).trans (show 1 ≲[faint] R.val from R.big.bound)

private theorem Large.action_cost (l : Large x z a R) (Q : Gate s q) (d : Slide)
    {u v : Hy Wave} (f : FirstB u b) (g : FirstB v c) :
    action s d z Q.mat u v ≲[faint] (R.val * b) * ((R.val * R.val) * c) :=
  (pair_est (l.pi.ap f) ((tremor_cost l Q).ap (first_mass g))).add
    (pair_est (l.phase.ap (first_mass (cheap_ap (pen_cheap ..) f)))
      ((tremor_cost l Q).ap (first_mass (cheap_ap (pen_cheap ..) g))))

private theorem Large.action_change (l : Large x z a R) (Q : Gate s q) (d : Slide)
    (f : FirstB (y-x) (δ R)) :
    action s d z Q.mat y y - action s d z Q.mat x x ≲[faint] N ^ (-kap/2) * a^2 := by
  have g : FirstB y R.val := by
    simpa only [sub_add_cancel] using (f.trans (show δ R ≲[faint] R.val by
      unfold δ; aprice [R.pos, R.big])).add l.first
  have e : Ev (action s d z Q.mat y y - action s d z Q.mat x x =
      action s d z Q.mat (y-x) y + action s d z Q.mat x (y-x)) := .of_forall (by
    intro; simp only [action, map_sub, pair_sub_left, pair_sub_right, Complex.sub_re]; ring)
  apply (Budget.Bound.of_ev_eq e).trans
  apply Budget.Bound.add
  · exact (l.action_cost Q d f g).trans (by unfold δ; aprice [l.goal, l.eps, R.pos, R.big])
  · exact (l.action_cost Q d l.first f).trans (by unfold δ; aprice [l.goal, l.eps, R.pos, R.big])

private theorem Residual.shift (h : Residual s e z x a) (l : Large x z a R)
    (f : FirstB (y-x) (δ R)) : Residual s e z y a := by
  intro i p w t m
  obtain ⟨b, k, g⟩ := h t m
  refine ⟨b, k, ?_⟩
  have m' : OBall faint 1 b 1 := RBall.iff.mpr
    ⟨k.silk.ball.fits, m.Lof.rescue k.mass .one one_ne_zero⟩
  have c := pair_est m' (((l.pi.ap f).add (l.phase.ap (first_mass f))).congr
    (.of_forall (MatOp.add_ap ..).symm))
  have d := (((W_bound i).trans l.weight).mul c).trans
    (show _ ≲[faint] N ^ (-kap/2) * a by unfold δ; aprice [l.goal, l.eps, R.pos, R.big])
  simpa only [map_sub, pair_sub_right, Complex.sub_re, mul_sub, sub_add_cancel] using d.add g

private theorem Input.shift (h : Input s d e z x a) (l : Large x z a R)
    (f : FirstB (y-x) (δ R)) (c : Ev (InCone 0.1 y)) (w : Warm y) :
    Input s d e z y a where
  central := h.central
  lt := h.lt
  cone := c
  warm := w
  residual := h.residual.shift l f
  book := h.book.shift l.first.fits f (fun i => by
    unfold δ; aprice [W_bound i, l.weight, l.goal, R.pos, R.big])
  upper hs _ Q := by
    let j := h.upper hs Q
    let g := l.action_change Q d f
    refine (.trans (.of_le (.of_forall (le_max_left ..)) ?_) (.max .zero (g.add j)))
    have le_sub_add_of_le {a b c : ℝ} (h : b ≤ c) : a ≤ a-b+c := by linarith only [h]
    exact .of_forall (max_le_max le_rfl
      (le_sub_add_of_le (le_max_right ..)))

private def higher (R : Radius) : Radius where
  val := R.val ^ (9 : ℕ)
  pos := by aprice [R.pos]
  big := by aprice [R.pos, R.big]
  poly := by aprice [R.poly]

variable [FlashGate]

private theorem improve_high (l : Large x z a R) :
    FirstB (hicut (higher R).val x) (δ R) := by
  have g (r : Hy ℝ) (p : Ev (0 < r)) :
      OMB faint (full 2) (full 1) (hicut (I := WaveIx) r) r⁻¹ := .of_mbd (p.mono fun e => by
    simpa only [show (1:ℝ) - 2 = -1 by norm_num, Real.rpow_neg e.le, Real.rpow_one]
      using mbd_hicut_gain (I := WaveIx) e (by norm_num : (1:ℝ) ≤ 2))
  apply ((g _ (higher R).pos).ap l.wave).trans
  simp only [higher, δ]
  aprice [R.pos]

private theorem warm_low (hx : OBall coarse 1 x 1) (h : Warm x) (r : Radius) :
    Warm (x - hicut r.val x) :=
  let k := RatioAPI.warm_op hx h r.deep
    (.of_mbd (.of_forall (mbd_hicut ..)))
  fun i p g => ((h i p g).sub (k i p g)).congr (.of_forall (map_sub ..).symm)

/-- The wave step. We need only finite polynomial regularity. -/
theorem Input.win (h : Input s d e z x a) (hx : OBall coarse (full 2) x 1) :
    Win s e x a := by
  obtain ⟨R, l⟩ := exists_large x hx z h.central
  have t : OBall coarse 1 x 1 := by
    simpa only [SobWt.zero] using sob_down hx (by norm_num : (0:ℝ) ≤ 2)
  let r := higher R
  let k := of_band (bw_sub_hicut r.pos r.axes t)
  have f : FirstB (x - (x - hicut r.val x)) (δ R) := by
    simpa only [sub_sub_cancel] using improve_high l
  have w := h.shift l (f.neg.congr (.of_forall (neg_sub ..)))
    (h.cone.mono fun c => c.sub (c.map_hicut _))
    (warm_low t h.warm r)
  refine (w.silk_win k).shift k.first f (fun i => ?_)
  unfold δ
  price [W_bound i, l.weight, l.goal, l.eps, R.pos, R.big]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Energy
