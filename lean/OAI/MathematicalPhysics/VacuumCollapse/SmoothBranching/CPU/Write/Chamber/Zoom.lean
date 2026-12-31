module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write.Chamber.Coordinates
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Low.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Bridge.LaunchAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Bridge.PayloadAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecPoly
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecFD
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CbJet

/-!
# Zooming to the stack

Build and estimate the polynomial zoom (for Cr–Cs),
completing `ArenaOK` of `ArenaAPI`.

All costs are for the short launch; in particular time increments
of cost ρ suffice for the final application.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write.Chamber

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow Ultra.UPar

open Ultra Code Stab Param Cal Feas EAlg WJ Low Bridge
open Ultra.Budget (level)
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

open Quad

local notation "YB" => level YY

attribute [local instance] arenaData angularData

-- Common contexts as in Coordinates.

set_option linter.unusedSectionVars false

section Zoom

section Vectors

variable {b : Budget} {a t : Hy ℝ} {n : ℕ} {x : Hy (V n)} {w : Hy (V (n+1))}

lemma tx_bound (ht : t ≲[b] a) (hx : ‖x‖ ≲[b] a) : ‖tx t x‖ ≲[b] a := by
  simp only [norm_tx, Real.norm_eq_abs]
  exact ht.abs.max hx

lemma sp_bound (hw : ‖w‖ ≲[b] a) : ‖sp w‖ ≲[b] a :=
  PB.le hw (.of_forall (norm_sp_le _))

variable [Scale]

lemma tx_cost (ht : Cost a t) (hx : Cost a x) : Cost a (tx t x) :=
  tx_bound ht.real hx.bound

lemma tx_price (ht : Cost a (w 0)) (hx : Cost a (sp w)) : Cost a w :=
  (tx_cost ht hx).congr (.of_forall (tx_sp _))

lemma pair_price {w : Hy (V 2)} (h : ∀ i, Cost a (w i)) : Cost a w := by
  refine tx_price (h 0) (tx_price (h 1) (.of_zero ?_))
  exact .of_forall (funext fun i => Fin.elim0 i)

lemma sp_cost (hw : Cost a w) : Cost a (sp w) :=
  sp_bound hw.bound

lemma app_cost (hx : Cost a x) (i : Fin n) : Cost a (x i) :=
  .of_real (project hx.bound i)

end Vectors
/-! ## Pitch costs

The angular exponents follow from the window by bounding
between dilations with powers `α ± α³`.
-/

lemma ang_bounds [UIdx] {r : Frame.Rates} {t : ℝ}
    (h : 1 ≤ r.dil t 0) (hv : r.Valid invHalf) (i : Fin 2) :
    r.dil t 0 ^ (α - α^3) ≤ r.dil t i.succ ∧
    r.dil t i.succ ≤ r.dil t 0 ^ (α + α^3) := by
  have n : |r.α i - α| < α ^ 3 := hv.near i
  have e : r.dil t i.succ = r.dil t 0 ^ r.α i := by
    simp only [Frame.Rates.dil, Frame.Rates.α, Frame.Rates.speed_succ,
      Frame.Rates.speed_zero, ← Real.exp_mul]
    congr 1
    rw [mul_assoc, mul_div_cancel₀ _ hv.κ_pos.ne']
  rw [e]
  constructor <;> exact Real.rpow_le_rpow_of_exponent_le h (by linarith [abs_lt.mp n])

section

variable [Scale] [Fact Scale.Ok] {r : Hy Frame.Rates} {t q : Hy ℝ}

lemma pitch_bounds (hs : Std YY q)
    (hq : Ev (q ∈ Set.Icc (1 - 1.03 * δ) (1 - 0.97 * δ)))
    (h : ExactCost (-q) (r.dil t 0)) (hv : Ev (r.Valid invHalf)) :
    PitchSize (r.dil t) := by
  have lo := hq.left
  have hi := hq.right
  have one : Ev (1 < r.dil t 0) :=
    (Cost.const 1).lt h (by upar [lo]) (.const _) (hs.map Neg.neg)
  have up : Cost (-α + 0.192 * α^2) (r.dil t 0 ^ (α + α^3)) :=
    (h.rpow (by upar)).cost.mono (by upar [hi])
  have dn : Cost (α - 0.208 * α^2) (r.dil t 0 ^ (α - α^3))⁻¹ :=
    (h.rpow (by upar)).inv.cost.mono (by upar [lo])
  refine ⟨h.cost.mono (by upar [hi]), h.inv.cost.mono (by upar [lo]), ?_, ?_⟩
  · refine pair_price fun i => up.of_le ?_
    filter_upwards [one, hv] with _ l v
    simpa only [Real.norm_eq_abs, sp, abs_of_pos (r.dil_pos ..)] using (ang_bounds l.le v i).2
  · refine pair_price fun i => dn.of_le ?_
    filter_upwards [one, hv] with _ l v
    simp only [Real.norm_eq_abs, Pi.inv_apply, sp, abs_inv, abs_of_pos (r.dil_pos ..)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (r.dil_pos ..) _) (ang_bounds l.le v i).1

end

/-! ## Recenter the slot chart and its inverse -/

section
variable [Scale] {F : Hy (V 4 → V 4)} {a b : Hy (V 4)}

lemma recentered (h : RedMap F) (ha : Lim ‖sp a‖) (hb : Ev (F a = b))
    {x : Hy (V 4)} (hx : Lim ‖x‖) :
    JetAt sub (giant 1252) 1 (fun y => F (a + y) - b) x := by
  have s := h.pos ha
  have u : Lim ‖sp (a + x)‖ := PB.add ha (sp_bound hx)
  have v := CPU.Jet.zero_iff.mp (h.jet u)
  simp only [Real.rpow_zero] at v
  have w := (v.comp_add_left a).sub (.const (s.mono level_le_sub))
  refine ((((JetAt.id (hx.mono level_le_sub)).apply 0).prodMk w).map
    (txCLE 3).toContinuousLinearMap).congr ?_
  filter_upwards [h.time, hb] with _ tm hb
  refine Filter.Eventually.of_forall fun y => ?_
  change F (a + y) - b = tx (y 0) (sp (F (a + y)) - sp (F a))
  rw [← hb, ← tx_sp (F (a + y) - F a), Pi.sub_apply, tm, tm, Pi.add_apply, add_sub_cancel_left]
  rfl

end

lemma zero_lip [Scale] {F : Hy (V 4 → V 4)} (h0 : Ev (F 0 = 0))
    (h : ∀ {x : Hy (V 4)}, Lim ‖x‖ → JetAt sub (giant 1252) 1 F x)
    {x : Hy (V 4)} (hx : Lim ‖x‖) : ‖F x‖ ≲[sub] ‖x‖ := by
  have u := PB.lip fun _ hz =>
    (h (PB.seg hx (PB.zero _) hz)).of_le (by upar)
  simp only [sub_zero, one_mul] at u
  exact PB.congr u (h0.mono fun e => by rw [e, sub_zero])

lemma zoom_std : Std YY (giant 1252) := by upar

lemma dil_jet_of_lim {r : Hy Frame.Rates} (hr : Lim ‖r‖) {t : Hy ℝ} (ht : Lim t) :
    JetAt YB (giant 1252) 1 r.dil t := by
  let D : Frame.Rates × ℝ → V 3 := fun p => p.1.dil p.2
  have cd (n : ℕ) : ContDiff ℝ n D := by
    have s : ContDiff ℝ n (fun p : Frame.Rates × ℝ => p.1.speed) :=
      (txCLE 2).contDiff.comp (contDiff_fst.fst.prodMk contDiff_fst.snd.fst)
    exact contDiff_pi.mpr fun i => (contDiff_snd.mul (contDiff_pi.mp s i)).exp
  have u := (JetAt.const hr).prodMk (JetAt.id (x := t) (k := giant 1252) ht.abs)
  have w := Warm.of_lim u.val
  exact u.comp_left (w.jetAt (.const D) zoom_std (.of_forall fun _ _ => (cd _).contDiffAt))
    (Budget.level_powers YY zoom_std)

variable [Built] [Device] [WriterMap] [Cal.Program] [Ribbons] [Bench] [Stock] [Colors] [Annual]
variable [Playback] [RedRead]
variable [WriterOK] [AnnualOK] [ColorsOK] [MarkReady] [CanvasOK]
variable [RatesOk] [FlightOk] [RedOK] [ArenaSlot]

section

variable [Scale] [Fact Scale.Ok] {k : Hy ℤ} {l : Hy Lane} (j : Job k l)
include j

local notation "ss" => cal.labelStack k
local notation "rr" => rates (cal.labelStack k)
local notation "gate" => gateTime k l
local notation "mark" => gateMark k l
local notation "dd" => stackDil k l

lemma plate : AlivePlate ss := AliveStack.plate j.year

lemma pitch : PitchSize dd := by
  have start_mem : Ev (start k ∈ shortBand k) := by
    refine .of_forall ?_
    intro
    have lt : start k < stop k := cal.time_strictMono (cal.write_lt_check k)
    have h : 0 ≤ 10 * √L := by positivity
    exact ⟨sub_le_self _ h, lt.le.trans (le_add_of_nonneg_right h)⟩
  have f := FlightOk.at_plate (plate j)
  obtain ⟨q, hs, hq, same⟩ := f.stack j.year _ start_mem
  apply pitch_bounds hs hq _ (RatesOk.valid (plate j))
  have lim : Lim (start k - gate) := by
    simpa only [neg_sub] using (MarkReady.known j).time_lim.neg
  refine .mk' (.of_forall (Real.exp_pos _)) ?_
  have a := f.limited lim
  have both := And.intro (same.1.mul a.1) (same.2.mul a.2)
  simp only [← Real.exp_add, ← add_mul, sub_add_sub_cancel, mul_one] at both
  exact both

lemma on_red : OnRed ss := RedOK.geom (plate j)

omit j in
lemma axis_add [UIdx] (t : ℝ) (x : V 4) :
    tx t 0 + x = tx (t + x 0) (sp x) := by
  conv => lhs; rhs; rw [← tx_sp x]
  rw [← tx_add, zero_add]

def unslot : Hy (ℤ → Lane → V 4 → V 4) :=
  fun i m x =>
    RedRead.unchart (cal.labelStack i) (gateMark i m + x) - tx (gateTime i m) 0

variable {x : Hy (V 4)}

omit j in
lemma axis_lim (t : Hy ℝ) : Lim ‖sp (tx t (0 : V 3))‖ := by
  simp only [Lim, sp_tx, norm_zero]
  exact .zero

lemma center : Ev (RedRead.chart ss (tx gate 0) = mark) :=
  (ArenaSlot.aligned j).center.mono Eq.symm

lemma uncenter : Ev (RedRead.unchart ss mark = tx gate 0) := by
  filter_upwards [center j, (on_red j).left] with _ e h
  rw [← e, h]

lemma mark_space : Lim ‖sp mark‖ :=
  PB.congr ((on_red j).chart.pos (axis_lim gate)) ((center j).mono (congrArg _))

lemma slot_jet (hx : Lim ‖x‖) :
    JetAt sub (giant 1252) 1 (slot k l) x := by
  have v := recentered (on_red j).chart (axis_lim gate) (center j) hx
  simp only [axis_add] at v
  exact v

lemma slot_zero : Ev (slot k l 0 = 0) := by
  simp only [slot, Pi.zero_apply, add_zero, show sp (0 : V 4) = 0 from rfl]
  exact (center j).mono sub_eq_zero.mpr

lemma slot_lip (hx : Lim ‖x‖) :
    ‖slot k l x‖ ≲[sub] ‖x‖ :=
  zero_lip (slot_zero j) (slot_jet j) hx

lemma unslot_lip (hx : Lim ‖x‖) :
    ‖unslot k l x‖ ≲[sub] ‖x‖ := by
  refine zero_lip ?_ (recentered (on_red j).unchart (mark_space j) (uncenter j)) hx
  simp only [add_zero]
  exact (uncenter j).mono sub_eq_zero.mpr

lemma slot_time (x : Hy (V 4)) :
    Ev (slot k l x 0 = x 0) := by
  filter_upwards [(on_red j).chart.time] with _ e
  rw [slot, Pi.sub_apply, e, tx_zero]
  exact add_sub_cancel_left _ _

lemma slot_unslot (x : Hy (V 4)) :
    Ev (slot k l (unslot k l x) = x) := by
  filter_upwards [(on_red j).right] with _ h
  rw [slot, ← axis_add, unslot, add_sub_cancel, h, add_sub_cancel_left]

/-! ## Zoom polynomial -/

lemma dil_jet {t : Hy ℝ} (ht : Lim t) :
    JetAt YB (giant 1252) 1 (rates ss).dil t :=
  dil_jet_of_lim (RatesOk.bound (plate j)) ht

lemma flight_jet (hx : Lim ‖x‖) :
    JetAt YB (giant 1252) 1 (flight k) x := by
  have w := JetAt.id (k := giant 1252) hx
  have t := w.apply 0
  have s := w.map (spCLM 3)
  have p := Budget.level_powers YY zoom_std
  have d := (t.comp_left (dil_jet j (project hx 0)) p).mul s p
  simp only [one_mul] at d
  exact (t.prodMk d).map (txCLE 3).toContinuousLinearMap

lemma scope_jet (hx : Lim ‖x‖) :
    JetAt sub (giant 1252) 1 (scope k l) x := by
  have f := flight_jet j hx
  have p := sub_powers zoom_std
  have g := (f.mono_budget level_le_sub).comp_left (slot_jet j f.val) p
  exact g.comp_left ((poly_sub (tvy_poly j)).jet g.val _) p

lemma inv_cost : Cost 0 (stackDil k l)⁻¹ :=
  tx_price ((pitch j).unlong.mono (by upar)) ((pitch j).unangle.mono (by upar))

lemma shrink_poly : PolyBound 1241 sub (shrink k l) 1 := by
  have i := PolyBound.id (ι := Fin 4) sub_power
  have s := (PolyBound.const sub_power (inv_cost j).bound_one).mul (i.map (spCLM 3))
  simp only [one_mul] at s
  exact ((i.apply 0).prodMk s).map (txCLE 3).toContinuousLinearMap

lemma zoom_poly : PolyBound 1241 sub (zoom k l) 1 :=
  (PolyBound.cut_of_jet sub_power qstd
    ((scope_jet j (PB.zero _)).of_le (by upar))).comp (shrink_poly j)

lemma zoom_error (hx : Patch (shrink k l x)) :
    Cost (200 * A) (zoom k l x - scope k l (shrink k l x)) := by
  have h := PB.sub_cut (d := quadOrder) fun _ ht =>
    (scope_jet j (patch_small (patch_seg hx ht)).bound).of_le (by upar)
  simp only [one_mul] at h
  exact Cost.symm (h.trans (plenty hx).real)

end

/-! ## Executing the zoom -/

section

variable [PitchExec] [AnnualExec] [Session] {W : Work}
variable {k : Var ℤ} {b : Hy Bool} {s : Hy ℕ} (j : WriteHere W k b s)
variable {l : Hy Lane} (hl : Ev (l ∈ active))
include j hl
local notation "ss" => cal.labelStack k
local notation "rr" => rates (cal.labelStack k)
local notation "gate" => gateTime k l
local notation "mark" => gateMark k l
local notation "dd" => stackDil k l
local notation "run" => Comp (plan Precision.low) W

lemma stack_pitch :
    RunPitch W ss (origin k - gate) :=
  PitchExec.stack j.toPrintHere
    (fun a => (MarkReady.known (j.job hl a)).time_lim) (MarkReady.comp j hl).time

lemma dil_comp : run dd :=
  (stack_pitch j hl).dil

lemma dil_inv_comp : run (stackDil k l)⁻¹ := by
  simpa only [Frame.Rates.dil_neg, stackDil] using (stack_pitch j hl).undil

omit j hl in
lemma mul_comp {x y : Var (V 3)} (hx : run x) (hy : run y) : run (x*y) :=
  Comp.pi_fixed fun i => (hx.app i).mul (hy.app i)

lemma short_comp {t : Var ℝ} (ht : run t)
    (small : ∀ [Point], Active W → Lim t) :
    run ((rates ss).dil t) := by
  have pitch : RunPitch W ss (origin k - (gate + t)) := by
    apply PitchExec.stack j.toPrintHere <;> simp only [add_sub_right_comm]
    · exact fun a => (MarkReady.known (j.job hl a)).time_lim.add (small a)
    · exact (MarkReady.comp j hl).time.add ht
  refine (mul_comp pitch.undil (stack_pitch j hl).dil).congr ?_
  exact here_all by dsimp only; rw [← Frame.Rates.dil_add]; congr 1; ring

variable {x : Var (V 4)}

lemma shrink_comp (hx : run x) : run (shrink k l x) :=
  tx_comp (hx.app 0) (mul_comp (dil_inv_comp j hl) (sp_comp hx))

lemma scope_comp (hx : run x) (small : ∀ [Point], Active W → ‖x‖ ≺[YB] 1) :
    run (scope k l x) := by
  have d := short_comp j hl (hx.app 0) (fun a => project (small a).bound 0)
  refine (tvy_comp j hl).eval ((ArenaSlot.comp j hl).pos
    (tx_comp (hx.app 0) (mul_comp d (sp_comp hx))) ?_)
  intro _ a
  have : Fact Scale.Ok := ⟨session_ok⟩
  have x0 := small a
  have t := project x0.bound 0
  have f := (dil_jet (j.job hl a) t).val
  have b : ‖flight k x‖ ≲[YB] ‖x‖ :=
    tx_bound (project .rfl 0) (PB.le (f.mul_left (sp_bound .rfl)) (.of_forall (norm_mul_le ..)))
  exact fun big => x0 (big.trans b)

lemma zoom_comp (hx : run x) : run (zoom k l x) := by
  have hn : Std ReaderLvl quadOrder := qstd.mono (by decide)
  have qs := hn.map (Taylor.through (Fin 4))
  refine Comp.poly_low qs (fun m h => ?_) (shrink_comp j hl hx)
  have hm : Std ReaderLvl m :=
    (qs.map (↑· : Finset _ → Set _)).of_mem_finite (.of_forall (Finset.finite_toSet _)) h
  have le := Budget.level_mono (show YY ≤ TicketLvl by decide)
  refine Comp.pds_std (scope k l) (hm.map Multiset.toList) ?_ ?_ <;> simp only [zero_add]
  · intro _ a y hy
    have : Fact Scale.Ok := ⟨session_ok⟩
    have v : ‖y‖ ≺[YB] 1 := fun g => hy (g.mono le)
    refine ((scope_jet (j.job hl a) v.bound).of_le ?_).mono_budget Precision.low.sub_le
    simp only [Multiset.length_toList]
    have b := h.mono Taylor.mem_through.mp
    upar [b]
  · exact fun y c hy => scope_comp j hl c (fun a g => hy a (g.mono le))

lemma arena_comp : ArenaComp W k l where
  dil := dil_comp j hl
  dil_inv := dil_inv_comp j hl
  U i := fun hx => (canvas_comp j hl hx).U i
  B hx := (canvas_comp j hl hx).B
  T hx := (canvas_comp j hl hx).T
  Y hx := (canvas_comp j hl hx).Y
  V hx := (canvas_comp j hl hx).V
  tvy := (tvy_comp j hl).eval
  back := back_comp j hl
  zoom := zoom_comp j hl
  send i := send_comp j hl i

end

end Zoom

/-!
## Expansion in the aligned chart

As part of `ArenaAPI`, compare the coordinates obtained by the
polynomial zoom to the aligned coordinates. First we need Taylor
expansions *at the current time*, with the pure-angular leak
into V bounded at degree `invHalf + 1`. This is how the alignment
at the station is used.

Here `q` denotes the spatial variable in the slot chart, unscaled
(in the main application both longitudinal and angular components
are very small, in a pocket as defined below).
-/

section Expansion

abbrev Sml [Scale] {E : Type} [Norm E] (x : Hy E) :=
  Cost (0.1 * ρ) x

local notation "order" => (invHalf + 1)

structure Pocket [Scale] (q : Hy (V 3)) : Prop where
  v : Cost (1 - 1.107 * α) (q 0)
  y : Cost (α - 0.218 * α^2) (sp q)

/-! ## Pure angular vanishing and increments -/

lemma head_split (q : V 3) :
    q - tx 0 (sp q) = tx (q 0) 0 := by
  rw [sub_eq_iff_eq_add, ← tx_add, add_zero, zero_add, tx_sp]

lemma trunk_bound {b : Budget} (q : Hy (V 3)) :
    ‖tx 0 (sp q)‖ ≲[b] ‖q‖ :=
  tx_bound .zero (sp_bound .rfl)

lemma split_bound {b : Budget} (q : Hy (V 3)) :
    ‖q - tx 0 (sp q)‖ ≲[b] |q 0| := by
  simp only [head_split, norm_tx, Real.norm_eq_abs, norm_zero]
  exact Budget.Bound.rfl.max .zero

section

variable [Scale] [Fact Scale.Ok] {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {x y : Hy E}

lemma sml_bound (hx : Sml x) : ‖x‖ ≲[sub] 1 :=
  (hx.mono (by upar)).bound_one

lemma sml_tiny (hx : Sml x) : ‖x‖ ≺[sub] 1 :=
  hx.strict (.const zero_lt_one) (by upar) (by upar) (.const _)

lemma sml_lim (hx : Sml x) : Lim ‖x‖ :=
  (show ‖x‖ ≺[YB] 1 from fun b => sml_tiny hx (b.mono level_le_sub)).bound

variable [NormedSpace ℝ E] [NormedSpace ℝ F] {f : Hy (E → F)}

def Tight (f : Hy (E → F)) : Prop :=
  ∀ {z : Hy E}, Sml z → JetAt sub order 1 f z

namespace Tight

lemma inc (h : Tight f) (hx : Sml x) (hy : ‖y‖ ≲[sub] ‖x‖) :
    ‖f x - f y - fderiv ℝ f 0 (x - y)‖ ≲[sub] ‖x‖ * ‖x-y‖ := by
  simpa only [one_mul] using PB.increment
    (PB.sub (x := x) .rfl (PB.zero _)) (PB.sub hy (PB.zero _))
    (fun _ hz => (h (by simpa only [sub_zero] using! hz.trans hx.bound)).of_le (by upar))

lemma lip (h : Tight f) (hx : Sml x) (hy : Sml y) :
    ‖f x - f y‖ ≲[sub] ‖x - y‖ := by
  simpa only [one_mul] using PB.lip fun _ hz => (h (PB.seg hx.bound hy.bound hz)).of_le (by upar)

lemma angular {f : Hy (V 3 → F)} (h : Tight f) :
    Tight (fun z => f (tx 0 z)) := by
  intro z hz
  have t : JetAt sub order 1 (fun y => tx 0 y) z :=
    (JetAt.zero.prodMk (JetAt.id (sml_bound hz))).map (txCLE 2).toContinuousLinearMap
  exact t.comp_left (h (tx_cost .zero hz)) (sub_powers (by upar))

lemma vanishing {f : Hy (V 2 → F)} (h : Tight f)
    (zero : Ev (jnorm invHalf f 0 = 0)) {y : Hy (V 2)} (hy : Sml y) :
    ‖f y‖ ≲[sub] ‖y‖ ^ order := by
  have h0 : JetAt sub invHalf 0 f 0 :=
    ⟨((h Cost.zero).of_le (.of_forall (Nat.le_succ _))).cd, .of_ev_eq zero⟩
  have c := PolyBound.cut_of_jet sub_power (by upar) h0
  have m (t : Hy ℝ) (ht : Ev (t ∈ Set.Icc (0 : ℝ) 1)) : Sml (t • y) := by
    refine hy.of_norm_le (ht.mono ?_)
    intro _ ht
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  have b := PB.sub_cut fun t ht => h (m t ht)
  simp only [one_mul] at b
  exact PB.congr (PB.add b ((c.val (sml_bound hy)).trans .zero)) (.of_forall (sub_add_cancel ..))

end Tight
end

lemma head_linear {f : V 3 → ℝ} (h : DifferentiableAt ℝ f 0) (q : V 3) :
    fderiv ℝ f 0 (q - tx 0 (sp q)) = deriv (fun t => f (tx t 0)) 0 * q 0 := by
  let L : ℝ →L[ℝ] V 3 := (txCLE 2).toContinuousLinearMap.comp (.inl ℝ ℝ (V 2))
  have a : HasFDerivAt f (fderiv ℝ f 0) (L 0) := by rw [map_zero]; exact h.hasFDerivAt
  have b := (a.comp 0 L.hasFDerivAt).hasDerivAt.deriv
  rw [head_split]
  let M := (fderiv ℝ f 0).comp L
  change M (q 0) = deriv (f ∘ L) 0 * _
  rw [b, mul_comm]
  simpa only [smul_eq_mul, mul_one] using M.map_smul (q 0) 1

section

variable [Scale] [Fact Scale.Ok]
  {v : Hy (V 3 → ℝ)} {y : Hy (V 3 → V 2)} {q r : Hy (V 3)}
  (ha : Ev (AlignedLabel invHalf v y r))

include ha

lemma exp_v (hv : Tight v) (hq : Sml q) :
    ‖v q - r 0 * q 0‖ ≲[sub] ‖q‖ * |q 0| + ‖sp q‖ ^ order := by
  have a := (hv.inc hq (trunk_bound q)).trans (.mul .rfl (split_bound q))
  have b := Tight.vanishing hv.angular (ha.mono AlignedLabel.pure) (sp_cost hq)
  refine PB.congr (PB.add (a.trans ?_) (b.trans ?_)) ?_
  · exact .of_le (.of_forall (by intros; positivity))
      (.of_forall (le_add_of_nonneg_right (pow_nonneg (norm_nonneg _) _)))
  · exact .of_le (.of_forall (pow_nonneg (norm_nonneg _) _))
      (.of_forall (by intros; exact le_add_of_nonneg_left (by positivity)))
  · filter_upwards [ha, (hv Cost.zero).cd] with _ h d
    rw [head_linear (d.differentiableAt (by simp)), h.longitudinal]
    ring

lemma exp_y (hy : Tight y) (hq : Sml q) :
    ‖y q - sp r * sp q‖ ≲[sub] |q 0| + ‖sp q‖ ^ 2 := by
  have a := (hy.lip hq (tx_cost .zero (sp_cost hq))).trans (split_bound q)
  have b := Tight.inc hy.angular (sp_cost hq) (PB.zero _)
  simp only [tx_zero_zero, sub_zero, ← sq] at b
  refine PB.congr (PB.add (a.trans ?_) (b.trans ?_)) ?_
  · ugrow []
  · ugrow []
  · filter_upwards [ha] with _ h
    rw [h.zero, sub_zero, h.angular, sub_add_sub_cancel]

end

/-! ## Expansion at a writing job -/

local notation "err" => |hh ^ (200 * (A : ℝ))|

/-- `w` is the spatial slot variable after applying the short dilation
back to mark time; `p` is approximately the spatial label. -/
structure Tracks [Scale] (q w p : Hy (V 3)) : Prop where
  size : Sml q
  back_v : q 0 ≲[sub] w 0
  back_y : ‖sp q‖ ≲[sub] ‖sp w‖
  v : |p 0 - w 0| ≲[sub] ‖q‖ * |q 0| + ‖sp q‖ ^ order + err
  y : ‖sp p - sp w‖ ≲[sub] |q 0| + ‖sp q‖ ^ 2 + err

lemma add_err [Scale] {F : Type} [NormedAddCommGroup F] {x y z : Hy F} {t : Hy ℝ}
    (ht : Ev (0 ≤ t)) (h : ‖y-z‖ ≲[sub] t) (hx : Cost (200 * A) (x-y)) :
    ‖x-z‖ ≲[sub] t + err := by
  refine PB.congr (PB.add (hx.bound.trans (.of_abs_le ?_))
    (h.trans (.of_le ht (.of_forall (le_add_of_nonneg_right (abs_nonneg _)))))) ?_
  · filter_upwards [ht] with _ ht
    exact (le_add_of_nonneg_left ht).trans (le_abs_self _)
  · exact .of_forall (sub_add_sub_cancel ..)

section Job

variable [Built] [Device] [WriterMap] [Cal.Program] [Ribbons] [Bench] [Stock] [Colors] [Annual]
variable [Playback] [RedRead]
variable [WriterOK] [AnnualOK] [ColorsOK] [MarkReady] [CanvasOK]
variable [RatesOk] [FlightOk] [RedOK] [ArenaSlot]

/-- Scaling to mark-time units. -/
def reel : Hy (ℤ → ℝ → V 3 → V 3) :=
  fun i t q => (rates (cal.labelStack i)).dil (-t) * q

variable [Scale] [Fact Scale.Ok] {k : Hy ℤ} {l : Hy Lane} (j : Job k l)
include j

variable {t : Hy ℝ} {q : Hy (V 3)}

local notation "ss" => cal.labelStack k
local notation "rr" => rates (cal.labelStack k)
local notation "gate" => gateTime k l
local notation "mark" => gateMark k l
local notation "dd" => stackDil k l
local notation "ca" => jobCanvas k l
local notation "rd" => jobRed k l
local notation "hg" => hinge k l

def panel : Hy (ℤ → Lane → ℝ → V 3 → V 4) :=
  fun i m s z =>
    RedRead.chart (cal.labelStack i) (tx (gateTime i m + s) z)

lemma slot_sml {u : Hy (V 4)} (hu : Sml u) : Sml (slot k l u) :=
  (slot_lip j (sml_lim hu)).trans hu.bound

omit j in
lemma panel_eq [UIdx] (i : ℤ) (m : Lane) (s : ℝ) (z : V 3) :
    panel i m s z = gateMark i m + slot i m (tx s z) := by
  rw [panel, slot, tx_zero, sp_tx, add_sub_cancel]

lemma panel_tight {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ht : Sml t) {f : Hy (V 4 → E)}
    (hf : OnPatch YY (hinge k l).mark (JetAt YB J 1 f)) :
    Tight (f ∘ panel k l t) := by
  intro z hz
  have b := tx_cost ht hz
  have u : JetAt sub order 1 (fun z => tx t z) z :=
    ((JetAt.const (sml_bound ht)).prodMk (JetAt.id (sml_bound hz))).map
      (txCLE 3).toContinuousLinearMap
  have p : sub.PowClosed order := sub_powers (by upar)
  have v := u.comp_left ((slot_jet j (sml_lim b)).of_le (by upar)) p
  have d : Ev (mark = (hinge k l).mark) := (mark_eq j).mono Eq.symm
  have a : JetAt sub order 1 (fun x => f (mark + x)) (slot k l (tx t z)) := by
    have g := hf.halo (halo j (slot_sml j b))
    have e := d.mono fun h => congrArg (· + slot k l (tx t z)) h.symm
    exact (((g.congr_point e).comp_add_left _).of_le (by upar)).mono_budget level_le_sub
  simp only [Function.comp_def, panel_eq]
  exact v.comp_left a p

lemma panel_aligned :
    Ev (AlignedLabel invHalf ((rd).V ∘ panel k l t) ((rd).Y ∘ panel k l t)
      ((rates ss).dil (-t))) := by
  filter_upwards [(ArenaSlot.aligned j).label] with _ h
  have e := h (gate + t)
  dsimp only at e
  rw [show gate - (gate + t) = -t by ring] at e
  exact e

omit j in
lemma unreel [UIdx] (i : ℤ) (s : ℝ) (z : V 3) :
    (rates (cal.labelStack i)).dil s * reel i s z = z := by
  rw [reel, ← mul_assoc, ← Frame.Rates.dil_add, add_neg_cancel, Frame.Rates.dil_zero, one_mul]

lemma dil_small (ht : Sml t) :
    ‖(rates ss).dil t‖ ≲[sub] 1 :=
  have lt : Lim t := Budget.Bound.trans
    (.of_abs_le (.of_forall (le_abs_self _))) (sml_lim ht)
  (dil_jet j lt).val.mono level_le_sub

lemma back_v (ht : Sml t) :
    q 0 ≲[sub] reel k t q 0 :=
  (Budget.Bound.of_ev_eq (.of_forall (congrFun (unreel ..).symm 0))).trans
    ((project (dil_small j ht) 0).mul_left .rfl)

lemma back_y (ht : Sml t) :
    ‖sp q‖ ≲[sub] ‖sp (reel k t q)‖ :=
  PB.congr (PB.le ((sp_bound (dil_small j ht)).mul_left .rfl)
    (.of_forall (norm_mul_le ..))) (.of_forall (congrArg sp (unreel ..)))

lemma slot_tracks (ht : Sml t) (hq : Sml q)
    {p : Hy (V 4)} (hp : Cost (200 * A) (p - tvy k l (slot k l (tx t q)))) :
    Tracks q (reel k t q) (sp p) := by
  have a := panel_aligned (t := t) j
  have g : Cost (200 * A) (p - (rd).chart (panel k l t q)) := by
    simp only [panel_eq]
    exact hp.tri (tvy_red j (slot_sml j (tx_cost ht hq)))
  have v := exp_v a (panel_tight j ht (writes j).V) hq
  have y := exp_y a (panel_tight j ht (writes j).Y) hq
  have c : Cost (200 * A) (sp p - tx ((rd).V (panel k l t q)) ((rd).Y (panel k l t q))) := by
    simpa only [sp_sub, RedFuse.chart, sp_tx] using sp_cost g
  refine ⟨hq, back_v j ht, back_y j ht, ?_, ?_⟩
  · exact add_err (x := sp p 0) (.of_forall (by intro; positivity)) v (app_cost c 0)
  · refine add_err (x := sp (sp p)) (.of_forall (by intro; positivity)) y ?_
    simpa only [sp_sub, sp_tx] using! sp_cost c

end Job

/-! ## Capturing the pocket -/

variable [Scale] [Fact Scale.Ok] {q w p : Hy (V 3)}

lemma pocket_size (h : Pocket q) : Cost (α - 0.218 * α^2) q :=
  tx_price (h.v.mono (by upar)) h.y

lemma pocket_sml (h : Pocket q) : Sml q :=
  (pocket_size h).mono (by upar)

lemma angular_pow (hy : Cost (α - 0.218 * α^2) (sp q)) :
    Cost (1 - 0.12 * α) (‖sp q‖ ^ order) :=
  (hy.norm.pow (by upar)).mono (by upar)

lemma err_cost : Cost (200 * A) (err) :=
  (ExactCost.base _).cost.abs

namespace Tracks

variable (h : Tracks q w p)
include h

lemma of_middle (hw : Pocket w) : Pocket q where
  v := .of_real (h.back_v.trans hw.v.real)
  y := h.back_y.trans hw.y.bound

lemma un_v : |q 0| ≲[sub] |p 0| + ‖sp q‖ ^ order + err := by
  have nn : Ev (0 ≤ ‖sp q‖ ^ order) := .of_forall (by intro; positivity)
  have r : Ev (|w 0| ≤ |p 0| + |p 0 - w 0|) :=
    .of_forall (by intro; simpa only [sub_sub_cancel] using abs_sub (p 0) (p 0 - w 0))
  ugrow [sml_tiny h.size, h.back_v, h.v, nn, r]

lemma un_y : ‖sp q‖ ≲[sub] ‖sp p‖ + |p 0| + err := by
  have nn : Ev (0 ≤ ‖sp q‖ ^ order) := .of_forall (by intro; positivity)
  have tiny := sml_tiny (sp_cost h.size)
  have b : Ev (‖sp q‖ ^ order ≤ ‖sp q‖ ^ 2) := by
    filter_upwards [tiny.strict.lt, show Ev (2 ≤ order) by upar] with _ i n
    exact pow_le_pow_of_le_one (norm_nonneg _) (by simpa using i.le) n
  have r : Ev (‖sp w‖ ≤ ‖sp p‖ + ‖sp p - sp w‖) :=
    .of_forall (by intro; simpa only [sub_sub_cancel] using norm_sub_le (sp p) (sp p - sp w))
  ugrow [tiny, h.back_y, h.y, h.un_v, nn, b, r]

lemma of_label (hp : Pocket p) : Pocket q := by
  have y : Cost (α - 0.218 * α^2) (sp q) :=
    h.un_y.trans ((hp.y.norm.add (hp.v.abs.mono (by upar))).add (err_cost.mono (by upar))).real
  exact
    ⟨h.un_v.trans ((hp.v.abs.add ((angular_pow y).mono (by upar))).add
      (err_cost.mono (by upar))).real, y⟩

lemma error_v (hq : Pocket q) :
    Cost (1 - 0.12 * α) (p 0 - w 0) :=
  h.v.trans (((((pocket_size hq).norm.mul hq.v.abs).mono (by upar)).add
    (angular_pow hq.y)).add (err_cost.mono (by upar))).real

lemma error_y (hq : Pocket q) :
    Cost (1.9 * α) (sp p - sp w) :=
  h.y.trans (((hq.v.abs.mono (by upar)).add
    ((hq.y.norm.pow (.const _)).mono (by upar))).add (err_cost.mono (by upar))).real

end Tracks

end Expansion

/-!
## Comparison in destination stack units

We see almost exact geometry in the box. Despite costs allowing
the slot coordinates q to be very anisotropic, they are in the
pocket of the expansion. Conversely we can recognize the box
from seeing scaled labels in it (the capture statements).
-/

section Capture

section

variable [Scale] [Fact Scale.Ok] {z z' : Hy (V 3)}

lemma also_box (hz : Box z) (h : Cost (0.04 * α) (z' - z)) : Box z' where
  longitudinal := hz.longitudinal.of_diff ((app_cost h 0).mono (by upar))
  angular := hz.angular.of_diff ((sp_cost h).mono (by upar))

lemma box_of_eq (hz : Box z) (e : Ev (z' = z)) : Box z' :=
  also_box hz (.diff_of_eq e)

variable {q w p d : Hy (V 3)}

lemma scaled_error (hd : PitchSize d) (h : Tracks q w p) (hq : Pocket q) :
    Cost (0.04 * α) (d * p - d * w) := by
  simp only [← mul_sub]
  exact tx_price
    ((hd.long.mul (h.error_v hq)).mono (by upar))
    ((hd.angle.mul (h.error_y hq)).mono (by upar))

end

variable [Built] [Device] [WriterMap] [Cal.Program] [Ribbons] [Bench] [Stock] [Colors] [Annual]
variable [Playback] [RedRead]
variable [WriterOK] [AnnualOK] [ColorsOK] [MarkReady] [CanvasOK]
variable [RatesOk] [FlightOk] [RedOK] [ArenaSlot]

lemma stack_ne [UIdx] (i : ℤ) (m : Lane) (n : Fin 3) : stackDil i m n ≠ 0 :=
  (Frame.Rates.dil_pos ..).ne'

lemma stack_scale [UIdx] (i : ℤ) (m : Lane) (r : V 3) :
    stackDil i m * ((stackDil i m)⁻¹ * r) = r :=
  funext fun _ => mul_inv_cancel_left₀ (stack_ne _ _ _) _

section

variable [Scale] [Fact Scale.Ok] {k : Hy ℤ} {l : Hy Lane} (j : Job k l)
include j
local notation "ss" => cal.labelStack k
local notation "rr" => rates (cal.labelStack k)
local notation "gate" => gateTime k l
local notation "mark" => gateMark k l
local notation "dd" => stackDil k l

variable {q p w z : Hy (V 3)}

lemma unpack_v {v : Hy ℝ} (h : Cost (-0.90 * α) (stackDil k l 0 * v)) :
    Cost (1 - 1.107 * α) v :=
  (((pitch j).unlong.mul h).mono (by upar)).congr
    (.of_forall (inv_mul_cancel_left₀ (stack_ne _ _ _) _))

lemma unpack_y {y : Hy (V 2)} (h : Cost (-0.01 * α^2) (sp dd * y)) :
    Cost (α - 0.218 * α^2) y :=
  (((pitch j).unangle.mul h).mono (by upar)).congr
    (.of_forall (funext fun _ => inv_mul_cancel_left₀ (stack_ne _ _ _) _))

lemma unpack (h : Box (dd * p)) : Pocket p :=
  ⟨unpack_v j h.longitudinal, unpack_y j h.angular⟩

lemma decode (h : Tracks q w p) (hz : Box z) (e : Ev (dd * w = z)) :
    Cost (0.04 * α) (dd * p - z) :=
  (scaled_error (pitch j) h (h.of_middle (unpack j (box_of_eq hz e)))).tri
    (.diff_of_eq e)

lemma recognize (h : Tracks q w p) (hp : Box (dd * p)) (e : Ev (dd * w = z)) :
    Box z :=
  box_of_eq (also_box hp
    (scaled_error (pitch j) h (h.of_label (unpack j hp))).symm) (e.mono Eq.symm)

/-! ## Including the angular lookup -/

variable {t : Hy ℝ}

lemma tune (ht : Cost (0.18 * α) t) (hp : Cost (1 - 1.107 * α) (p 0)) :
    Cost (1.1 * α) (screen k l (tx t p) - rayOffset k l (tx t p)) := by
  have a : Cost 0 (jobCanvas k l).a :=
    .of_real_one ((MarkReady.known j).a.1.mono level_le_sub)
  have hh' : ExactCost 1 (Write.h k) :=
    ExactCost.scale.of_same (.of_forall (h_pos _))
      ⟨(h_same j.year).1.mono level_le_sub, (h_same j.year).2.mono level_le_sub⟩
  have s : Cost (0.02 - 3*α) (slope k) := (slope_bound j.year).mono level_le_sub
  simp only [screen, add_sub_cancel_left, tx_zero]
  exact ((((a.mul_left ht).mul hp).div hh').smul s).mono (by upar)

lemma ray_angle (ht : Sml t) (hp : Sml p) :
    ‖rayOffset k l (tx t p) - sp p‖ ≲[sub]
      |p 0| + ‖sp p‖^2 + |t| * ‖sp p‖ := by
  have r := ray j (tx_cost ht hp)
  simp only [sp_tx] at r
  exact r

lemma scaled_angle (ht : Cost (0.18 * α) t) (hp : Pocket p) :
    Cost (0.04 * α) (sp dd * screen k l (tx t p) - sp dd * sp p) := by
  have r := ray_angle j (ht.mono (by upar)) (pocket_sml hp)
  have y := hp.y.norm
  have a : Cost (1.1 * α) (rayOffset k l (tx t p) - sp p) :=
    r.trans (((hp.v.abs.mono (by upar)).add ((y.pow (.const _)).mono (by upar))).add
      ((ht.abs.mul y).mono (by upar))).real
  have d := (tune j ht hp.v).tri a
  simp only [← mul_sub]
  exact ((pitch j).angle.mul d).mono (by upar)

lemma y_from_ray (ht : Sml t) (hp : Sml p) :
    ‖sp p‖ ≲[sub] ‖rayOffset k l (tx t p)‖ + |p 0| := by
  have g : Ev (‖sp p‖ ≤ ‖rayOffset k l (tx t p)‖ + ‖rayOffset k l (tx t p) - sp p‖) :=
    .of_forall (by
      intro
      conv => lhs; rw [← sub_sub_cancel (rayOffset k l (tx t p)) (sp p)]
      exact norm_sub_le ..)
  have t0 : |t| ≺[sub] 1 := sml_tiny ht
  ugrow [g, t0, ray_angle j ht hp, sml_tiny (sp_cost hp)]

lemma decode_angle (ht : Cost (0.18 * α) t) (hp : Sml p)
    (hv : Cost (-0.90 * α) (stackDil k l 0 * p 0))
    (hs : Cost (-0.01 * α^2) (sp dd * screen k l (tx t p))) :
    Box (dd * p) := by
  have v := unpack_v j hv
  have r := (unpack_y j hs).of_diff ((tune j ht v).symm.mono (by upar))
  have u : Pocket p :=
    ⟨v, (y_from_ray j (ht.mono (by upar)) hp).trans (r.norm.add (v.abs.mono (by upar))).real⟩
  exact ⟨hv, hs.of_diff ((scaled_angle j ht u).symm.mono (by upar))⟩

/-! ## Forward box -/

def target : Hy (ℤ → Lane → ℝ → V 3 → V 3) :=
  fun i m Δ z => (rates (cal.labelStack i)).dil Δ * ((stackDil i m)⁻¹ * z)

def spot : Hy (ℤ → Lane → ℝ → V 3 → V 4) :=
  fun i m Δ z => slot i m (tx Δ (target i m Δ z))

omit j in
lemma z_target :
    Ev (dd * reel k t (target k l t z) = z) :=
  .of_forall (by
    intro
    rw [reel, target]
    conv =>
      lhs; rhs
      rw [← mul_assoc, ← Frame.Rates.dil_add, neg_add_cancel,
        Frame.Rates.dil_zero, one_mul]
    rw [stack_scale])

lemma unscaled (hz : Box z) : Cost ρ ((stackDil k l)⁻¹ * z) :=
  (pocket_size (unpack j (box_of_eq hz (.of_forall (stack_scale ..))))).mono (by upar)

section
variable (ht : Cost ρ t) (hz : Box z)
include ht hz

lemma target_cost : Cost ρ (target k l t z) :=
  (Cost.of_one (dil_small j (ht.mono (by upar)))).mul_left (unscaled j hz)

lemma spot_cost : Cost ρ (spot k l t z) :=
  let u := tx_cost ht (target_cost j ht hz)
  (slot_lip j (sml_lim (u.mono (by upar)))).trans u.bound

omit ht hz in
lemma tvy_size {x : Hy (V 4)} (hx : Sml x) : ‖tvy k l x‖ ≲[sub] ‖x‖ :=
  (poly_sub (tvy_poly j)).lip_zero (tvy_zero j) (sml_bound hx)

lemma spot_sees {p : Hy (V 4)}
    (hp : Cost (200 * A) (p - tvy k l (spot k l t z))) :
    Sees k l z p := by
  have s := spot_cost j ht hz
  have size : Cost ρ (tvy k l (spot k l t z)) :=
    (tvy_size j (s.mono (by upar))).trans s.bound
  have coord := decode j
    (slot_tracks j (ht.mono (by upar)) ((target_cost j ht hz).mono (by upar)) hp)
    hz z_target
  refine ⟨size.of_diff (hp.mono (by upar)), coord, fun h => ?_⟩
  have v := sp_cost coord
  simp only [sp_sub] at v
  exact (scaled_angle j h (unpack j (also_box hz coord))).tri v

lemma zoom_vs_spot :
    Cost (200 * A) (zoom k l (tx t z) - tvy k l (spot k l t z)) := by
  have u : Sml (shrink k l (tx t z)) := by
    simp only [shrink, sp_tx, tx_zero]
    exact (tx_cost ht (unscaled j hz)).mono (by upar)
  have h := zoom_error j u
  simp only [scope, shrink, flight, sp_tx, tx_zero] at h
  exact h

lemma zoom_sees : Sees k l z (zoom k l (tx t z)) :=
  spot_sees j ht hz (zoom_vs_spot j ht hz)

end

/-! ## Actual point in Euler coordinates -/

variable {x : Hy (V 4)}

local notation "obs" => observe k (gateMark k l + x)
local notation "hereQ" => target k l (x 0) (observe k (gateMark k l + x))

omit j in
lemma observed_target : Ev (hereQ = sp (unslot k l x)) := by
  refine .of_forall ?_
  intro
  have e : origin k - (gateMark k l + x) 0 = origin k - gate + -(x 0) := by
    change origin k - (gate + x 0) = _
    ring
  rw [target, observe, unslot, sp_sub, sp_tx, sub_zero, e, stackDil,
    ← Frame.Rates.dil_neg, ← mul_assoc, ← Frame.Rates.dil_add, ← mul_assoc, ← Frame.Rates.dil_add]
  simp only [show x 0 + -(origin k - gate) + (origin k - gate + -(x 0)) = 0 by ring,
    Frame.Rates.dil_zero, one_mul]

lemma observed : Ev (spot k l (x 0) obs = x) := by
  filter_upwards [observed_target (k := k) (l := l) (x := x), slot_unslot j x,
    slot_time j (unslot k l x)] with _ e h t
  rw [h] at t
  rw [spot, e, t, tx_sp, h]

omit j in
lemma spend {E : Type} [SeminormedAddGroup E] {u : Hy E}
    (h : Cost (200 * A) u) : Cost (100 * A) u :=
  h.mono (by upar)

lemma in_focus (ht : Cost ρ (x 0)) (hz : Box obs) : InFocus k l x obs := by
  have e : Ev (tvy k l (spot k l (x 0) obs) = tvy k l x) := (observed j).mono (congrArg _)
  exact
    { size := (spot_cost j ht hz).congr (observed j)
      zoom_err := spend ((zoom_vs_spot j ht hz).tri (.diff_of_eq e))
      tvy := spot_sees j ht hz (Cost.diff_of_eq e).symm }

lemma capture (hx : Sml x) (hp : Box (dd * sp (tvy k l x))) : Box obs := by
  have b : Sml (unslot k l x) := (unslot_lip j (sml_lim hx)).trans hx.bound
  have q : Sml hereQ := (sp_cost b).of_eq observed_target
  have e : Ev (tvy k l x = tvy k l (spot k l (x 0) obs)) :=
    (observed j).mono fun h => congrArg _ h.symm
  exact recognize j (slot_tracks j (app_cost hx 0) q (.diff_of_eq e)) hp z_target

end

/-! ## Assembly -/

variable [Scope] [BootPlan] [ColorsGloss]

lemma laws [Scale] [Fact Scale.Ok] {k : Hy ℤ} {l : Hy Lane} (j : Job k l) :
    ArenaLaws k l where
  U_poly i := poly_sub (U_poly j i)
  B_poly := poly_sub (B_poly j)
  T_poly := poly_sub (T_poly j)
  V_poly := poly_sub (V_poly j)
  Y_poly := poly_sub (Y_poly j)
  tvy_poly := poly_sub (tvy_poly j)
  back_poly := poly_sub (back_poly j)
  send_poly i := poly_sub (send_poly j i)
  zoom_poly := zoom_poly j
  U_zero := U_zero j
  tvy_zero := tvy_zero j
  back_zero := back_zero j
  offset_eq := .of_forall (fun _ => glance_eq ..)
  red hx := spend (tvy_red j hx)
  signed hx := spend (signed j hx)
  left hx := spend (left j hx)
  right hp := spend (right j hp)
  size hx := (regular j).size (sml_tiny hx)
  time := time j
  ray := ray j
  by_sockets := by_sockets j
  pitch := pitch j
  zoom_sees := zoom_sees j
  focus := in_focus j
  capture hx _ hv hy := capture j hx ⟨hv.mono (by upar), hy.mono (by upar)⟩
  capture_screen hx _ ht hv hs := capture j hx
    (decode_angle j ht (sp_cost ((tvy_size j hx).trans hx.bound))
      (hv.mono (by upar)) (hs.mono (by upar)))

theorem arena_ok [PitchExec] [AnnualExec] : ArenaOK where
  laws j :=
    letI : Fact Scale.Ok := ⟨j.year.ok⟩
    laws j
  comp j := fun hl => arena_comp j hl

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Write.Chamber.arena_ok

end Capture

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write.Chamber
