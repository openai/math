module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Quad.DriverAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write.ArenaAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.RibbonActual
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.RibbonGloss
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.RibbonExec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.TrialExec
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UltraHalo
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix

/-!
# Geometry at writing marks

Cr–Cs. Preparations with the mark, clean hinge and its canvas.

Fix an active writing job. Its canvas is built on the clean mark
of the actual ticket. On a patch we have:

* `signed`: the signed sum of the canvas phases is the desired TV
  phase (times `a`), to high accuracy. This follows from matching
  the clean phases, and Taylor's theorem.
* `regular`: TVY is a regular polynomial map. We also show that
  such maps give the required Picard inverses.
* `time`: When V,Y are small enough, T is essentially a positive
  multiple of Euler time from the mark. We use the metric to test
  the derivative of the coordinate map along a preferred direction.
* `launch`: The linearized dependence of the second and third
  socket phases on Y can be normalized to the identity with the
  label replacement trick (regularity of `uv`).

Implementation part of `ArenaAPI`: provides `MarkReady`; the other
results are internal to this construction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write.Chamber

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow Ultra.UPar

open Ultra Code Stab Param Cal Feas EAlg WJ Low Bridge
open Ultra.Budget (level)
open scoped _root_.Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

-- Keep helper lemmas for each step in a common context throughout.

set_option linter.unusedSectionVars false

/-! ## Mark -/

section Mark
variable [Built] [Device] [WriterMap]

lemma gate_valid [WriterOK] [Scale] {k : Hy ℤ} {l : Hy Lane} (j : Job k l) :
    Ev (jobGate k l ∈ circuit.writes) :=
  (ev_and.mpr ⟨j.gate_mem, j.kind⟩).mono circuit.mem_writes.mpr

lemma work_gate [WriterOK] [Session] {W : Work} {k : Var ℤ} {b : Hy Bool} {s : Hy ℕ}
    (j : WriteHere W k b s) {l : Hy Lane} (hl : Ev (l ∈ active)) :
    Ev (writeGate b (s,l) ∈ circuit.writes) := by
  filter_upwards [j.mem_pen hl, WriterOK.valid] with _ hp h
    using circuit.mem_writes.mpr ⟨h.mem b hp, h.kind ..⟩

variable [Cal.Program] [Ribbons] [Bench] [Stock] [Colors] [Annual]

abbrev st : Hy (ℤ → Station) := fun k => ticket (cal.labelStack k)

abbrev hinge : Hy (ℤ → Lane → Hinge) :=
  fun k l => Colors.hinge (st k) (jobGate k l) (cal.write k)

lemma clean [RibbonsOK] :
    Ev (∀ k l, Colors.mark (st k) (jobGate k l) (cal.write k) = gateMark k l) := by
  filter_upwards [RibbonsOK.clean_mark] with _ h k l
  have h' : cal.label (cal.write k) = cal.labelStack k := by
    rw [Calendar.label, Calendar.macroOfCycle, Calendar.stackOfCycle_write]; rfl
  rw [gateMark, h, h']

section
variable [Scale] {k : Hy ℤ} {l : Hy Lane} (j : Job k l)
include j

variable [WriterOK]

lemma canvas_a :
    Ev ((jobCanvas k l).a = (jobRed k l).a) :=
  j.kind.mono fun h => ite_eq_left h

variable [AnnualOK] [ColorsOK]

lemma live : Trial.Live (actual (cal.labelStack k)) :=
  (AliveStack.plate j.year).live

lemma good : Colors.Good (st k) := ColorsOK.good (live j).tiny

lemma writes : Hinge.Writes (hinge k l) (jobRed k l) :=
  ((good j).at_cycle _).writes (gate_valid j)

lemma known [RibbonsOK] [DeviceOK] : MarkKnown k l where
  canvas_mark := clean.mono fun e => e k l
  write := j.kind.mono decide_eq_true
  a_red := canvas_a j
  a_pos := by
    filter_upwards [canvas_a j, (writes j).a_pos] with _ e h; rwa [e]
  a := by ugrow [canvas_a j, (writes j).a_unit]
  time_lim := by
    have h : Ev (|gateTime k l - start k| ≤ |cal.P|) := by
      filter_upwards [RibbonsOK.timing.time_mark, j.gate_mem] with _ e g
      obtain ⟨h₁,h₂⟩ := e _ g (cal.write k)
      rw [Calendar.time_add_one] at h₂
      rw [gateTime, gateMark, start, abs_of_pos (sub_pos.mpr h₁), abs_of_pos cal.P_pos]
      exact (sub_lt_iff_lt_add'.mpr h₂).le
    unfold Lim
    ugrow [h, std_cal_P.level_bound]

end

section
variable [AnnualExec] [WriterOK] [Session]
variable {W : Work} {k : Var ℤ} {b : Hy Bool} {s : Hy ℕ} (j : WriteHere W k b s)
include j

lemma feasible : Trial.Feasible .low W (actual (cal.labelStack k)) :=
  j.plate.feasible Precision.low_enabled

lemma mark_comp [ColorsExec] [RibbonsOK] {l : Hy Lane}
    (hl : Ev (l ∈ active)) : MarkComp W k l := by
  have g := work_gate j hl
  have hq := (feasible j).req
  have hm : Comp (plan .low) W (gateMark k l - tx (start k) 0) := by
    refine (ColorsExec.mark hq (g.mono fun g => (circuit.mem_writes.mp g).1)
      (cal.write k)).congr (.of fun aw => ?_)
    filter_upwards [clean, j.gate (l := l) |>.ev aw] with _ e g'
    rw [← g', ← e]
    rfl
  refine ⟨hm, hm.app 0, (ColorsExec.red hq g (cal.write k)).a.congr (.of fun aw => ?_)⟩
  filter_upwards [canvas_a (j.job hl aw), j.gate (l := l) |>.ev aw] with _ e g'
  rw [← g', e]
  rfl

end

lemma mark_ready [WriterOK] [DeviceOK] [AnnualOK] [RibbonsOK] [ColorsOK]
    [AnnualExec] [ColorsExec] : MarkReady where
  known j := known j
  comp j := mark_comp j

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Write.Chamber.mark_ready

end Mark

open Quad
open scoped _root_.ContDiff

lemma lo : 1241 ≤ YY := by decide

lemma power : (level YY).StdPowers 1241 :=
  fun _ hn => Budget.level_powers _ (hn.mono lo)

lemma sub_power [Scale] : sub.StdPowers 1241 :=
  fun _ hn => sub_powers (hn.mono lo)

lemma qstd : Std 1241 quadOrder := by upar

lemma qpos : Ev (0 < quadOrder) := by upar

local notation "poly" => PolyBound 1241 (level YY)

lemma of_mild {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (V 4 → E)} {n : Hy ℕ} (hm : Mild f) (hn : Std 1241 n)
    (hp : Ev (Taylor.IsPoly n f)) : poly f 1 :=
  PolyBound.of_coeff power hn hp fun s _ => hm s

section
variable [Scale] {a : Hy (V 4)} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : Hy (V 4 → E)}

lemma val (h : Match a f g) : Ev (f 0 = g a) := by
  filter_upwards [h.exactAt] with _ e
  have v := (norm_le_jnorm ..).trans e.le
  simpa only [add_zero, norm_le_zero_iff, sub_eq_zero] using v

lemma tan (h : Match a f g) (hf : poly f 1) : Ev (fderiv ℝ f 0 = fderiv ℝ g a) := by
  filter_upwards [h.exactAt, (h.gap 0 (PB.zero _)).cd, hf.contDiff 1, qpos] with _ e d df q
  have df := df.differentiable (by simp) 0
  have dg : DifferentiableAt ℝ (fun x => g (a + x)) 0 := by
    simpa only [sub_sub_cancel] using df.fun_sub (d.differentiableAt (by simp))
  have v := (iteratedFDeriv_le_jnorm (show 1 ≤ _ from q)).trans e.le
  rwa [norm_iteratedFDeriv_one, fderiv_fun_sub df dg, fderiv_comp_add_left,
    add_zero, norm_le_zero_iff, sub_eq_zero] at v

variable [Fact Scale.Ok] {x : Hy (V 4)}

lemma patch_lim (hx : Patch x) : ‖x‖ ≲[sub] 1 :=
  (hx.mono (by upar)).bound_one

lemma patch_small (hx : Patch x) : ‖x‖ ≺[level YY] 1 :=
  fun h => hx.strict (.const zero_lt_one) (by upar) (by upar) (.const _) (h.mono level_le_sub)

lemma patch_q (hx : Patch x) : ‖x‖ ≲[sub] hh ^ q0 :=
  (hx.mono (by upar)).bound

lemma patch_seg (hx : Patch x) {t : Hy ℝ} (ht : Ev (t ∈ Set.Icc (0 : ℝ) 1)) :
    Patch (t • x) := by
  apply hx.of_norm_le
  filter_upwards [ht] with _ ht
  rw [norm_smul, Real.norm_of_nonneg ht.1]
  exact mul_le_of_le_one_left (norm_nonneg _) ht.2

lemma gap (h : Match a f g) (hx : Patch x) : Cost (200 * A) (f x - g (a + x)) :=
  (h.gap _ (patch_q hx)).val

lemma plenty (hx : Patch x) :
    Cost (200 * A) (‖x‖ ^ (quadOrder + 1)) :=
  (hx.norm.pow ((qstd.mono lo).map (· + 1))).mono (by upar)

omit [Scale] [Fact Scale.Ok] in
lemma order_le : Ev (quadOrder + 1 ≤ J) := by upar

lemma flat (hj : ∀ z : Hy (V 4), Patch z → JetAt sub J 1 f (a + z))
    (hm : Ev (jnorm J f a = 0)) (hx : Patch x) : Cost (200 * A) (f (a + x)) := by
  have h (z : Hy (V 4)) (hz : Patch z) :=
    (hj z hz).comp_add_left a
  have h0 : JetAt sub J 0 (fun z => f (a + z)) 0 := by
    refine ⟨(h _ Cost.zero).cd, ?_⟩
    simp only [jnorm_comp_add_left, add_zero]
    ugrow [hm]
  have hcut := PolyBound.cut_of_jet sub_power qstd
    (h0.of_le (order_le.mono fun e => (Nat.le_succ _).trans e))
  refine Cost.of_diff (Cost.of_bound ((hcut.val (patch_lim hx)).trans .zero)) ?_
  have b := PB.sub_cut fun _ ht => (h _ (patch_seg hx ht)).of_le order_le
  simp only [one_mul] at b
  exact b.trans (plenty hx).real

end

section
variable [Built] [Device] [WriterMap] [Cal.Program] [Ribbons] [Bench] [Stock] [Colors] [Annual]
variable [WriterOK] [AnnualOK] [ColorsOK] [MarkReady] [CanvasOK]

lemma label [UIdx] (k : ℤ) : cal.label (cal.write k) = cal.labelStack k := by
  rw [Calendar.label, Calendar.macroOfCycle, Calendar.stackOfCycle_write]; rfl

variable [Scale] [Fact Scale.Ok] {k : Hy ℤ} {l : Hy Lane}
variable (j : Job k l)
include j

local notation "ca" => jobCanvas k l
local notation "rd" => jobRed k l
local notation "hg" => hinge k l

/-! ## Preparing the canvas -/

lemma shape : Ev (ca).Shape :=
  .of_forall (canvas_shape ..)

lemma scene_ok : SceneOK (jobGate k l) (cal.write k) :=
  CanvasOK.scene_ok j.write j.gate_mem

lemma limited : Canvas.Limited ca := by
  simpa only [scene, label] using! (scene_ok j).limited

lemma red : Canvas.MatchesRed ca rd := by
  simpa only [scene, label] using! (scene_ok j).red j.kind

lemma arm (i : Fin 4) : Match (ca).mark ((ca).U i) (fun x => (hg).U x i) := by
  simpa only [scene, label] using! (scene_ok j).clean i

lemma U_poly (i : Fin 4) : poly ((ca).U i) 1 :=
  of_mild ((limited j).U i) qstd ((shape j).mono fun e => e.U i)

lemma B_poly : poly (ca).B 1 :=
  of_mild (limited j).B qstd ((shape j).mono fun e => e.B)

lemma V_poly : poly (ca).V 1 :=
  of_mild (limited j).V qstd ((shape j).mono fun e => e.V)

lemma Y_poly : poly (ca).Y 1 :=
  of_mild (limited j).Y qstd ((shape j).mono fun e => e.Y)

lemma T_poly : poly (ca).T 1 :=
  of_mild (limited j).T (qstd.map (2 * ·)) ((shape j).mono fun e => e.T)

lemma tvy_poly : poly (tvy k l) 1 :=
  ((T_poly j).prodMk
    (((V_poly j).prodMk (Y_poly j)).map (txCLE 2).toContinuousLinearMap)).map
      (txCLE 3).toContinuousLinearMap

lemma mark_eq : Ev ((ca).mark = gateMark k l) := (MarkReady.known j).canvas_mark

lemma U_zero : Ev (∀ i, (ca).U i 0 = 0) := by
  have e (i : Fin 4) : Ev ((ca).U i 0 = 0) := by
    filter_upwards [val (arm j i), (writes j).U_zero] with _ e e'
    exact e.trans (congrFun e' i)
  exact Filter.eventually_all.mpr e

lemma tvy_zero : Ev (tvy k l 0 = 0) := by
  have w := writes j
  have r := red j
  filter_upwards [val r.T, val r.V, val r.Y, w.T_zero, w.V_zero, w.Y_zero] with _ a b c d e f
  dsimp only [tvy]
  rw [a.trans d, b.trans e, c.trans f, tx_zero_zero, tx_zero_zero]

variable {x : Hy (V 4)}

lemma tvy_red (hx : Patch x) :
    Cost (200 * A) (tvy k l x - (rd).chart (gateMark k l + x)) := by
  have r := red j
  unfold Cost tvy RedFuse.chart
  simp only [← tx_sub, norm_tx]
  refine .trans (.of_abs_le ?_) ((gap r.T hx).bound.max
    ((gap r.V hx).bound.max (gap r.Y hx).bound))
  filter_upwards [mark_eq j] with _ e; rw [e]

lemma halo (hx : Patch x) :
    ‖((hg).mark + x) - (hg).mark‖ ≺[level YY] 1 := by
  simpa only [add_sub_cancel_left] using patch_small hx

lemma signed_hinge (hx : Patch x) :
    Cost (200 * A)
      (let y := (hg).mark + x
       (hg).signed y - (rd).a * (rd).V y * (rd).T y) := by
  have w := writes j
  refine flat ?_ w.signed hx
  intro z hz
  apply JetAt.mono_budget _ level_le_sub
  have h := halo j hz
  have hz : (level YY).PowClosed J := Budget.level_powers _ (by upar)
  refine .sub (JetAt.sum (f := fun i y => Hb.sign i * (hg).U y i) fun i _ => ?_) ?_
  · simpa only [one_mul] using
      (JetAt.const (PB.of_std (Budget.level_powers YY) (.const ‖Hb.sign i‖))).mul
        ((w.toIngress.U.halo h).apply i) hz
  · simpa only [one_mul] using
      ((JetAt.const w.a_unit.1.abs).mul (w.V.halo h) hz).mul (w.T.halo h) hz

lemma signed (hx : Patch x) :
    Cost (200 * A)
      ((∑ i, Hb.sign i * (ca).U i x) - (ca).a * (ca).V x * (ca).T x) := by
  have w := writes j
  refine Cost.tri ?_ ((signed_hinge j hx).tri (.symm ?_))
  · have h (s : Finset (Fin 4)) : Cost (200 * A)
        (∑ i ∈ s, Hb.sign i * (ca).U i x - ∑ i ∈ s, Hb.sign i * (hg).U ((hg).mark + x) i) := by
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty, sub_self]; exact .zero
      | @insert i s e ih =>
        simp only [Finset.sum_insert e, add_sub_add_comm, ← mul_sub]
        exact .add ((Cost.const _).mul_left (gap (arm j i) hx)) ih
    exact h _

  · have h := halo j hx
    have a : Cost 0 (ca).a := .of_real_one ((MarkReady.known j).a.1.mono level_le_sub)
    have v : Cost 0 ((ca).V x) :=
      .of_one (((V_poly j).mono_budget level_le_sub sub_power).val (patch_lim hx))
    exact Cost.mul_diff (a.mul_left v) (.of_one ((w.T.halo h).val.mono level_le_sub))
      (Cost.mul_diff a (.of_one ((w.V.halo h).val.mono level_le_sub))
        (.diff_of_eq (canvas_a j)) (gap (red j).V hx))
      (gap (red j).T hx)

end

/-! ## Linearization tools -/

local notation "YB" => level YY

lemma project {N : ℕ} {b : Budget} {x : Hy (V N)} {r : Hy ℝ}
    (h : ‖x‖ ≲[b] r) (i : Fin N) : x i ≲[b] r :=
  .trans (.of_abs_le (.of_forall ((norm_le_pi_norm x i).trans (le_abs_self _)))) h

lemma limited_comp {O P Q : Type} [NormedAddCommGroup O] [NormedAddCommGroup P]
    [NormedAddCommGroup Q] [NormedSpace ℝ O] [NormedSpace ℝ P] [NormedSpace ℝ Q]
    {L : Hy (P →L[ℝ] Q)} {M : Hy (O →L[ℝ] P)}
    (h : ‖L‖ ≲[YB] 1) (g : ‖M‖ ≲[YB] 1) :
    ‖L.comp M‖ ≲[YB] 1 :=
  PB.le (h.mul_left g) (.of_forall (L.opNorm_comp_le M))

lemma limited_map {E F : Type} [NormedAddCommGroup E] [ProperSpace E]
    [NormedAddCommGroup F] {x : Hy E} (hx : ‖x‖ ≲[YB] 1) {f : E → F} (hf : Continuous f) :
    ‖f x‖ ≲[YB] 1 :=
  let ⟨_, h⟩ := NearStd.of_bounded hx
  (h.map_const hf).bound_norm

variable {m n : ℕ}

def cl : Mat m n ≃L[ℝ] (V n →L[ℝ] V m) :=
  (Matrix.toLin'.trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv

lemma cl_apply (M : Mat m n) (x : V n) : cl M x = M *ᵥ x := rfl

lemma limited_inv {M : Hy (Mat n n)} (h : ‖M‖ ≲[YB] 1) (hd : M.det ≐[YB] 1) :
    ‖M⁻¹‖ ≲[YB] 1 := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, norm_smul]
  have g := limited_map h continuous_id.matrix_adjugate
  change ‖M.adjugate‖ ≲[YB] 1 at g
  simp only [Real.norm_eq_abs]
  ugrow [hd, g]

def dx (f : V m → V m) : V m →L[ℝ] V m :=
  cl (jacmat f 0)⁻¹

structure RegularMap (f : Hy (V m → V m)) : Prop where
  polynomial : poly f 1
  zero : Ev (f 0 = 0)
  det : (jacmat f 0).det ≐[YB] 1

namespace RegularMap
open scoped Ultra.LocalTactic

variable {f : Hy (V m → V m)} (h : RegularMap f)
include h

lemma df : ‖fderiv ℝ f 0‖ ≲[YB] 1 :=
  (JetAt.fderiv (k := 0) (h.polynomial.jet (PB.zero _) _)).val

lemma matrix : ‖jacmat f 0‖ ≲[YB] 1 := by
  refine PB.congr (limited_map h.df cl.symm.continuous) (.of_forall ?_)
  intro
  apply cl.injective
  rw [cl.apply_symm_apply]
  exact ContinuousLinearMap.ext fun x => (jacmat_mulVec ..).symm

lemma dx_lim : ‖dx f‖ ≲[YB] 1 :=
  limited_map (limited_inv h.matrix h.det) cl.continuous

lemma unit : Ev (IsUnit (jacmat f 0).det) := by
  simp only [isUnit_iff_ne_zero]
  ugrow [h.det]

lemma left : Ev (∀ v, dx f (fderiv ℝ f 0 v) = v) := by
  filter_upwards [h.unit] with _ he v
  rw [dx, cl_apply, ← jacmat_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ he,
    Matrix.one_mulVec]

lemma right : Ev (∀ v, fderiv ℝ f 0 (dx f v) = v) := by
  filter_upwards [h.unit] with _ he v
  rw [dx, cl_apply, ← jacmat_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ he,
    Matrix.one_mulVec]

lemma invY : PB.Invertible 1241 YB f (dx f) :=
  ⟨by show_local; exact lo, h.polynomial, h.zero, h.dx_lim, h.left, h.right⟩

variable [Scale]

lemma inv : PB.Invertible 1241 sub f (dx f) :=
  ⟨by show_local <;> exact lo, h.polynomial.mono_budget level_le_sub sub_power, h.zero,
    h.dx_lim.mono level_le_sub, h.left, h.right⟩

lemma linear {x : Hy (V m)} (hx : ‖x‖ ≲[sub] 1) :
    ‖dx f (f x) - x‖ ≲[sub] ‖x‖ ^ 2 := by
  have e := h.inv.poly.quadratic hx
  simp only [one_mul] at e
  refine PB.congr (PB.map_one h.inv.limited e) ?_
  filter_upwards [h.zero, h.left] with _ z d
  rw [z, sub_zero, map_sub, d]

lemma size {x : Hy (V m)} (hx : ‖x‖ ≺[sub] 1) :
    ‖x‖ ≲[sub] ‖f x‖ := by
  have e : ‖x‖ ≲[sub] ‖dx f (f x)‖ + ‖dx f (f x) - x‖ := by
    refine PB.le .rfl (.of_forall ?_)
    intro
    simpa only [sub_sub_cancel] using norm_sub_le (dx f (f x)) (dx f (f x) - x)
  have g : ‖dx f (f x)‖ ≲[sub] ‖f x‖ := PB.map_one h.inv.limited .rfl
  ugrow [hx, e, g, h.linear hx.bound]

end RegularMap

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

lemma dtx {f : E → ℝ} {g : E → V n} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (v : E) :
    fderiv ℝ (fun y => tx (f y) (g y)) x v = tx (fderiv ℝ f x v) (fderiv ℝ g x v) :=
  DFunLike.congr_fun
    ((txCLE n).hasFDerivAt.comp _ (hf.hasFDerivAt.prodMk hg.hasFDerivAt)).fderiv _

lemma dcoord {f : E → V n} (hf : DifferentiableAt ℝ f x) (i : Fin n) (v : E) :
    fderiv ℝ (fun y => f y i) x v = fderiv ℝ f x v i :=
  DFunLike.congr_fun (fderiv_apply hf i) v

lemma poly_diff {f : Hy (V n → E)} (h : poly f 1) :
    Ev (DifferentiableAt ℝ f 0) :=
  (h.contDiff 1).mono fun e => e.differentiable (by simp) 0

lemma red_diff {x : Hy (V n)} {f : Hy (V n → E)}
    (h : OnPatch YY x (JetAt YB J 1 f)) : Ev (DifferentiableAt ℝ f x) :=
  ((h.center.of_le (show Ev (1 ≤ J) by upar)).cd).mono fun e =>
    e.differentiableAt (by simp)

end

variable [Built] [Device] [WriterMap] [Cal.Program] [Ribbons] [Bench] [Stock] [Colors] [Annual]
variable [WriterOK] [AnnualOK] [ColorsOK] [MarkReady] [CanvasOK]

variable [Scale] [Fact Scale.Ok] {k : Hy ℤ} {l : Hy Lane}
variable (j : Job k l)
include j

local notation "ca" => jobCanvas k l
local notation "rd" => jobRed k l
local notation "hg" => hinge k l

lemma dt : Ev (∀ v, fderiv ℝ (tvy k l) 0 v =
    tx (fderiv ℝ (ca).T 0 v) (tx (fderiv ℝ (ca).V 0 v) (fderiv ℝ (ca).Y 0 v))) := by
  filter_upwards [poly_diff (T_poly j), poly_diff (V_poly j), poly_diff (Y_poly j)]
    with _ a b c v
  exact (dtx a (b.tx c) v).trans (congrArg _ (dtx b c v))

lemma dt_red : Ev (fderiv ℝ (tvy k l) 0 = fderiv ℝ (rd).chart (ca).mark) := by
  have h := writes j
  have r := red j
  filter_upwards [red_diff h.T, red_diff h.V, red_diff h.Y, dt j, tan r.T (T_poly j),
    tan r.V (V_poly j), tan r.Y (Y_poly j)] with _ a b c d e f g
  ext v : 1
  rw [d, e, f, g]
  exact ((dtx a (b.tx c) v).trans (congrArg _ (dtx b c v))).symm

lemma regular : RegularMap (tvy k l) := by
  refine ⟨tvy_poly j, tvy_zero j, ?_⟩
  have e : Ev ((jacmat (tvy k l) 0).det = (jacmat (rd).chart (hg).mark).det) := by
    filter_upwards [dt_red j] with _ e
    refine congrArg _ (Matrix.ext_of_mulVec_single fun i => ?_)
    rw [jacmat_mulVec, jacmat_mulVec, e]
    rfl
  ugrow [e, (writes j).det]

/-! ## Time sign

With the principal symbol at the mark as contravariant metric, we pick
out `meter` (metric vector dual to dV). It kills V and Y, and dT and dt
on that vector are both negative YY-units. Thus the relevant entry of
the inverse Jacobian is positive, giving a relation expressing dt via
dT modulo the other differentials dV and dY. We use this on the patch,
expressing T itself in terms of time up to a spatial error and
quadratic time remainder.
-/

section Time

variable [Scope] [BootPlan] [ColorsGloss]

def lusterMat : Hy (ℤ → Lane → Mat 4 4) :=
  fun b l => Reduced.psym (Gloss.field (st b) ((jobCanvas b l).mark))

def meter : Hy (ℤ → Lane → V 4) :=
  fun b l => lusterMat b l *ᵥ grad (jobRed b l).V (jobCanvas b l).mark

def speed : Hy (ℤ → Lane → ℝ) :=
  fun b l => fderiv ℝ (jobRed b l).T (jobCanvas b l).mark (meter b l)

lemma luster : Gloss.LusterRed (Gloss.field (st k) (ca).mark) (rd) (ca).mark :=
  ((ColorsGloss.gloss (live j).tiny).writes (gate_valid j) _).center

lemma meter_props : Ev (meter k l 0 < 0) ∧ meter k l 0 ≐[YB] 1 := by
  constructor
  · simpa only [bil, single_dotProduct, one_mul] using! (luster j).time
  · simpa only [bil, single_dotProduct, one_mul] using! (luster j).speed

lemma speed_props : Ev (speed k l < 0) ∧ speed k l ≐[YB] 1 := by
  constructor
  · simpa only [bil, grad_dot] using! (luster j).T
  · simpa only [bil, grad_dot] using! (luster j).rate

lemma flow : Ev (dx (tvy k l) (tx (speed k l) 0) = meter k l) := by
  have h := luster j
  have w := writes j
  filter_upwards [(regular j).left, dt_red j, red_diff w.T, red_diff w.V, red_diff w.Y, h.char,
    h.Y] with _ e d dt dv dy v y
  change DifferentiableAt ℝ _ (ca).mark at dt dv dy
  have y' : fderiv ℝ (rd).Y (ca).mark (meter k l) = 0 := by
    funext i
    rw [← dcoord dy]
    simpa only [bil, grad_dot] using! y i
  have v' : fderiv ℝ (rd).V (ca).mark (meter k l) = 0 := by
    simpa only [bil, grad_dot] using! v
  specialize e (meter k l)
  rw [d] at e
  unfold RedFuse.chart at e
  rw [dtx dt (dv.tx dy), dtx dv dy, v', y', tx_zero_zero] at e
  exact e

def factor : Hy (ℤ → Lane → ℝ) := fun k l => speed k l / meter k l 0

lemma factor_unit : factor k l ≐[YB] 1 := by
  unfold factor
  ugrow [(speed_props j).2, (meter_props j).2]

lemma flow_line :
    Ev (∀ z : ℝ, factor k l * dx (tvy k l) (tx z 0) 0 = z) := by
  filter_upwards [flow j, (speed_props j).1, (meter_props j).1] with _ e s m z
  have h : tx (n := 3) z 0 = (z / speed k l) • tx (speed k l) 0 := by
    rw [← tx_smul, smul_zero, div_mul_cancel₀ _ s.ne]
  rw [h, map_smul, e, Pi.smul_apply, smul_eq_mul, factor]
  field_simp [s.ne, m.ne]

lemma flow_gap (p : Hy (V 4)) :
    p 0 - factor k l * dx (tvy k l) p 0 ≲[sub] ‖sp p‖ := by
  have h : ‖tx 0 (sp p)‖ ≲[sub] ‖sp p‖ := by
    simp only [norm_tx, norm_zero, max_eq_right (norm_nonneg _)]
    exact .rfl
  have g := project (PB.map_one (regular j).inv.limited h) 0
  have e : Ev (p 0 - factor k l * dx (tvy k l) p 0 =
      -(factor k l * dx (tvy k l) (tx 0 (sp p)) 0)) := by
    filter_upwards [flow_line j] with _ hf
    have w : p - tx 0 (sp p) = tx (p 0) 0 := by
      rw [sub_eq_iff_eq_add, ← tx_add, add_zero, zero_add, tx_sp]
    rw [sub_eq_iff_eq_add, neg_add_eq_sub, ← mul_sub, ← Pi.sub_apply, ← map_sub, w, hf]
  ugrow [e, g, (factor_unit j).1.mono level_le_sub]

lemma time : ∃ u : Hy ℝ, Ev (0 < u) ∧ u ≐[YB] 1 ∧
    ∀ {x : Hy (V 4)}, Patch x →
    tvy k l x 0 - u * x 0 ≲[sub] (x 0)^2 + ‖sp (tvy k l x)‖ := by
  refine ⟨factor k l, ?_, factor_unit j, fun {x} hx => ?_⟩
  · filter_upwards [(speed_props j).1, (meter_props j).1] with _ s m
      using div_pos_of_neg_of_neg s m
  let p : Hy (V 4) := tvy k l x
  change p 0 - factor k l * x 0 ≲[sub] (x 0)^2 + ‖sp p‖
  have small := hx.strict (.const zero_lt_one) (by upar) (by upar) (.const _)
  have hx' : ‖x‖ ≲[sub] ‖p‖ := (regular j).size small
  have ep : Ev (‖p‖ ≤ |p 0| + ‖sp p‖) := by
    apply Filter.Eventually.of_forall
    intro
    exact le_trans ((congrArg norm (tx_sp p)).symm.trans (norm_tx ..)).le
      (max_le (le_add_of_nonneg_right (norm_nonneg _))
        (le_add_of_nonneg_left (abs_nonneg _)))
  have gap : p 0 - factor k l * x 0 ≲[sub] ‖x‖ ^ 2 + ‖sp p‖ := by
    have g : dx (tvy k l) p 0 - x 0 ≲[sub] ‖x‖ ^ 2 :=
      project ((regular j).linear (patch_lim hx)) 0
    have e : Ev (p 0 - factor k l * x 0 =
        p 0 - factor k l * dx (tvy k l) p 0 + factor k l * (dx (tvy k l) p 0 - x 0)) :=
      .of_forall (by intro; rw [mul_sub, ← add_sub_assoc, sub_add_cancel])
    ugrow [flow_gap j p, g, e, factor_unit j, level_le_sub]
  ugrow [small, hx', ep, gap, factor_unit j, level_le_sub]

end Time

/-! ## The second set of coordinates

Take the first three sockets and V. Functions on the canvas hence
polynomials. Its inverse Jacobian will drive angular calibration.
-/

def uv : Hy (ℤ → Lane → V 4 → V 4) :=
  fun k l x =>
    Function.update (fun i => (jobCanvas k l).U i x) 3 ((jobCanvas k l).V x)

def orig : Hy (ℤ → Lane → V 4 → V 4) :=
  fun k l x => Function.update ((hinge k l).U x) 3 ((jobRed k l).V x)

lemma uv_poly : poly (uv k l) 1 := by
  refine .pi power fun i => ?_
  dsimp only [uv]
  by_cases e : i = 3
  · simp only [e, Function.update_self]
    exact V_poly j
  · simp only [Function.update_of_ne e]
    exact U_poly j i

lemma V_zero : Ev ((ca).V 0 = 0) := by
  filter_upwards [val (red j).V, (writes j).V_zero] with _ e h using e.trans h

lemma uv_zero : Ev (uv k l 0 = 0) := by
  filter_upwards [U_zero j, V_zero j] with _ hu hv
  funext i
  simp only [uv, hu, hv, Pi.zero_apply]
  by_cases e : i = 3
  · rw [e, Function.update_self]
  · rw [Function.update_of_ne e]

lemma duv (i : Fin 4) (hi : i ≠ 3) :
    Ev (∀ v, fderiv ℝ (uv k l) 0 v i = fderiv ℝ ((ca).U i) 0 v) := by
  filter_upwards [poly_diff (uv_poly j)] with _ d v
  rw [← dcoord d]
  simp only [uv, Function.update_of_ne hi]

lemma duv₃ :
    Ev (∀ v, fderiv ℝ (uv k l) 0 v 3 = fderiv ℝ (ca).V 0 v) := by
  filter_upwards [poly_diff (uv_poly j)] with _ d v
  rw [← dcoord d]
  simp only [uv, Function.update_self]

lemma duv_orig : Ev (fderiv ℝ (uv k l) 0 = fderiv ℝ (orig k l) (hg).mark) := by
  have d : Ev (DifferentiableAt ℝ (orig k l) (hg).mark) := by
    filter_upwards [red_diff (writes j).toIngress.U, red_diff (writes j).V] with _ a b
    refine differentiableAt_pi.mpr fun i => ?_
    dsimp only [orig]
    by_cases e : i = 3
    · simpa only [e, Function.update_self]
    · simpa only [Function.update_of_ne e] using differentiableAt_pi.mp a i
  have h : Ev (∀ i v, fderiv ℝ (uv k l) 0 v i =
      fderiv ℝ (fun x => orig k l x i) (hg).mark v) := by
    refine Filter.eventually_all.mpr fun i => ?_
    dsimp only [orig]
    by_cases e : i = 3
    · simp only [e, Function.update_self]
      filter_upwards [duv₃ j, tan (red j).V (V_poly j)] with _ d h v
      rw [d, h]
      rfl
    · simp only [Function.update_of_ne e]
      filter_upwards [duv j i e, tan (arm j i) (U_poly j i)] with _ d h v
      rw [d, h]
      rfl
  filter_upwards [d, h] with _ d h
  ext v i
  exact (h i v).trans (dcoord d i v)

lemma regular_uv : RegularMap (uv k l) := by
  refine ⟨uv_poly j, uv_zero j, ?_⟩
  have e : Ev ((jacmat (uv k l) 0).det = (jacmat (orig k l) (hg).mark).det) := by
    filter_upwards [duv_orig j] with _ e
    refine congrArg _ (Matrix.ext_of_mulVec_single fun i => ?_)
    rw [jacmat_mulVec, jacmat_mulVec, e]
  unfold orig at e
  ugrow [e, (writes j).replace 3]

lemma dT :
    Ev (∀ v, fderiv ℝ (ca).T 0 v = fderiv ℝ ((ca).U 0) 0 v +
      (ca).B 0 * fderiv ℝ (ca).V 0 v) := by
  filter_upwards [poly_diff (U_poly j 0), poly_diff (V_poly j), poly_diff (B_poly j),
    V_zero j, (MarkReady.known j).write] with _ a b c z w v
  unfold Canvas.T
  simp only [w, ite_true]
  rw [fderiv_fun_add a (b.fun_mul c), fderiv_fun_mul b c, z]
  simp

def socket : V 4 →L[ℝ] V 2 :=
  ContinuousLinearMap.pi fun i => .proj (i.castSucc.succ)

def send : V 2 →L[ℝ] V 4 :=
  ContinuousLinearMap.pi ![0, .proj 0, .proj 1, 0]

def angle : V 4 →L[ℝ] V 2 := (spCLM 2).comp (spCLM 3)

def aim : V 2 →L[ℝ] V 4 :=
  ((txCLE 3).toContinuousLinearMap.comp (.inr ..)).comp
    ((txCLE 2).toContinuousLinearMap.comp (.inr ..))

def readout : Hy (ℤ → Lane → (V 2 →L[ℝ] V 2)) :=
  fun k l => socket.comp ((fderiv ℝ (uv k l) 0).comp ((dx (tvy k l)).comp aim))

def inject : Hy (ℤ → Lane → (V 2 →L[ℝ] V 2)) :=
  fun k l => angle.comp ((fderiv ℝ (tvy k l) 0).comp ((dx (uv k l)).comp send))

lemma launch : Ev (∀ y, inject k l (readout k l y) = y) := by
  filter_upwards [(regular j).right, dt j, dT j, duv j 0 (by decide), duv₃ j,
    (regular_uv j).left] with _ r d t u w g y
  let v := dx (tvy k l) (aim y)
  have p : fderiv ℝ (tvy k l) 0 v = tx 0 (tx 0 y) := r _
  have s : fderiv ℝ (uv k l) 0 v 3 = 0 := by
    rw [w]
    rw [d] at p
    exact congrFun p 1
  have z : fderiv ℝ (uv k l) 0 v 0 = 0 := by
    rw [d, t, ← u, ← w, s, mul_zero, add_zero] at p
    exact congrFun p 0
  have e : send (readout k l y) = fderiv ℝ (uv k l) 0 v := by
    ext i; fin_cases i
    · exact z.symm
    · rfl
    · rfl
    · exact s.symm
  simp only [inject, ContinuousLinearMap.comp_apply, e, g, p]
  rfl

lemma inject_lim : ‖inject k l‖ ≲[YB] 1 :=
  limited_comp (.const _) (limited_comp (regular j).df
    (limited_comp (regular_uv j).dx_lim (.const _)))

lemma readout_lim : ‖readout k l‖ ≲[YB] 1 :=
  limited_comp (.const _) (limited_comp (regular_uv j).df
    (limited_comp (regular j).dx_lim (.const _)))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write.Chamber
