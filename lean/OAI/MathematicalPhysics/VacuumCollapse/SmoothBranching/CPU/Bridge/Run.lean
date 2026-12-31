module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Bridge.PayloadAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Bridge.PacketJets
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CodePeriodExec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Play.Plant
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.TrialExec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.TrialTwin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationReel
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPULowWComp
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecElementary
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecFD
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar

/-!
# Execution: from the recorded reel to scalar payloads

See Cg, Cl2; Vq. Use vertical Fourier transforms as the packet
interface -- in particular, words with primitives of high order
still act by finite differentiation and multiplication on a
vertically band limited profile in this representation.
Only reader-level standard orders are repeated here; even taking
the L-th derivative is relegated to a separate reel-pages API.
Feasibility and coherence of pitches and profiles at actual annual
tickets use low and high precision (including the twin test).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Bridge

set_option autoImplicit false

noncomputable section
open scoped Ultra.Grow Ultra.UPar
section

open Ultra Param Weyl Cal Low Feas SmoothBranching.Frame Ultra.Frame
open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise
section

variable [Device] [Playback]

section
variable [Session] {W : Work}

omit [Device] [Playback] in
private lemma comp_dil {r : Var Rates} {t : Var ℝ}
    (cr : Comp (plan .low) W r) (ct : Comp (plan .low) W t)
    (h : ∀ [Point], Active W → ‖r.dil t‖ ≲[(plan .low).poly] 1) :
    Comp (plan .low) W (r.dil t) := by
  refine Comp.pi fun i => (ct.mul (cr.speed.app i)).exp fun a => ?_
  exact (Ultra.Budget.Bound.of_abs_le (.of_forall ((norm_le_pi_norm (r.dil t) i).trans
    (le_abs_self _)))).trans (h a)

private lemma both [RatesOk] [FlightOk] [Point] {s : Hy Plate} (hs : AlivePlate s)
    {T t t₀ : Hy ℝ} (ht : Lim (t - t₀))
    (w : PitchWindow (1 - 1.03 * δ) (1 - 0.97 * δ) s (T - t₀)) :
    ‖(rates s).dil (T - t)‖ ≲[(plan .low).poly] 1 ∧
    ‖(rates s).dil (-(T - t))‖ ≲[(plan .low).poly] 1 := by
  obtain ⟨q, -, hq, h⟩ := w
  change Ev (1 - 1.03 * δ ≤ q ∧ q ≤ 1 - 0.97 * δ) at hq
  have h' : Real.exp ((T - t)*(rates s).κ) ≐[sub] hh ^ (-q) := by
    have e : Ev ((T - t)*(rates s).κ = (T - t₀)*(rates s).κ + -(t - t₀)*(rates s).κ) :=
      .of_forall (by intro; ring)
    have := e.mono (congrArg Real.exp)
    simp only [Real.exp_add] at this
    ugrow [this,h,(FlightOk.at_plate hs).limited ht.neg]
  obtain ⟨a,b⟩ := dilation_bound session_ok (RatesOk.valid hs) (by upar [hq]) h'
  constructor
  · exact Precision.low.moderate_iff.mpr
      ⟨-1, .const _, a.trans (session_ok.rpow_le (by upar [hq]))⟩
  · exact Precision.low.moderate_iff.mpr
      ⟨-1, .const _, b.trans (session_ok.rpow_le (by upar [hq]))⟩

private lemma spin [RatesOk] [FlightOk] [RatesExec] {i : Var ℤ} {T t : Var ℝ}
    (hi : PrintHere W i) (ht : ∀ [Point], Active W → Lim (t - start i))
    (w : ∀ [Point], Active W →
      PitchWindow (1 - 1.03 * δ) (1 - 0.97 * δ) (cal.labelStack i) (T - start i))
    (ct : Comp (plan .low) W (t - start i))
    (c : Comp (plan .low) W (T - start i)) :
    RunPitch W (cal.labelStack i) (T - t) := by
  have d : Comp (plan .low) W (T - t) := by
    simpa only [sub_sub_sub_cancel_right] using c.sub ct
  have r := RatesExec.run hi.plate
  have e := comp_dil r d fun a => (both (hi.plate.alive a) (ht a) (w a)).1
  have e' := comp_dil r d.neg fun a => (both (hi.plate.alive a) (ht a) (w a)).2
  refine ⟨d,e.app 0,?_,e,e'⟩
  simpa only [Rates.dil_neg, Pi.inv_apply] using! e'.app 0

end

public lemma pitch_exec [RatesOk] [FlightOk] [RatesExec] [PeriodExec] [DatesExec] :
    PitchExec where
  stack hi ht ct := spin hi ht (fun a => (FlightOk.at_plate (hi.plate.alive a)).stack
    (hi.alive a) _ (start_short _)) ct (DatesExec.ready hi).to_origin
  page hi hp cp ht ct := spin hi ht (fun a => (FlightOk.at_plate (hi.plate.alive a)).page
    (hi.alive a) _ (hp.ev a) _ (start_short _)) ct (by
      simp only [start, Calendar.time, ← sub_mul]
      exact cp.mul PeriodExec.period)

end

section
open scoped Ultra.LocalTactic
variable [Session] {W : Work} {n : Type} [Fintype n]

local notation "P" => plan Precision.low

private def VC (W : Work) (f : Var (Profile n)) : Prop :=
  ∀ x : Var (V 3), Comp P W x → Comp P W (vertHat f x)

private def SoftValue (W : Work) (f : Var (Profile n)) : Prop :=
  VC W f ∧ ∀ [Point], Active W → Fine 0 f

variable {f : Var (Profile n)}

private lemma vc_pow (T : Profile n →L[ℝ] Profile n)
    (step : ∀ {g : Var (Profile n)}, SoftValue W g → VC W (T g))
    {d : Hy ℕ} (hd : Std (P).k d) (h : SoftValue W f) :
    SoftValue W ((T ^ d) f) := by
  have fine (k : Hy ℕ) (hk : Std (P).k k) [Point] (a : Active W) :
      Fine 0 ((T ^ k) f) :=
    (h.2 a).map (T ^ k).toLinearMap (by ustd [hk.mono Precision.low.max])
  have loc : Local (P).k (fun k : Hy ℕ => VC W ((T ^ k) f)) := by show_local
  refine ⟨loc.induction (by simpa using h.1) ?_ d hd, fine d hd⟩
  intro k hk ih
  simp only [pow_succ']
  exact step (g := (T ^ k) f) ⟨ih,fine k hk⟩

private lemma cmul {c : Var ℂ} {v : Var (n → ℂ)} (hc : Comp P W c) (hv : Comp P W v) :
    Comp P W (c • v) :=
  Comp.pi_fixed fun i => hc.kmul (hv.app i)

private lemma diffHat (i : Fin 3) (h : SoftValue W f)
    {x : Var (V 3)} (cx : Comp P W x) : Comp P W (D1 i (vertHat f) x) := by
  simp only [D1_apply]
  refine Comp.fderiv_ball _ ?_ 1 (fun _ => .rfl) ?_
    (fun _ cy _ => h.1 _ (cx.add cy))
  · refine Comp.pi_fixed fun j => ?_
    simp only [Pi.single_apply]
    by_cases e : j = i
    · simp only [ite_eq_left e]; exact Comp.one
    · simp only [ite_eq_right e]; exact Comp.zero
  · intro _ a y _
    have j := ((h.2 a).map vertHat.toLinearMap (.const _)).typed (x + y) 2 (.const _)
    refine JetAt.of_iter j.1 fun k hk => ?_
    simpa only [mul_zero, sub_zero, Real.rpow_zero] using! (j.2 k hk).mono Precision.low.sub_le

private lemma vc_D (i : Fin 3) (h : SoftValue W f) : VC W (D1 i f) := by
  intro x cx
  by_cases e : i = 0
  · simp only [e, vertHat_D1_zero, smul_apply, X1_apply]
    exact cmul Comp.I ((cx.app 0).smul (h.1 x cx))
  · simp only [vertHat_D1 e]
    exact diffHat i h cx

private lemma vc_X (i : Fin 3) (h : SoftValue W f) : VC W (X1 i f) := by
  intro x cx
  by_cases e : i = 0
  · simp only [e, vertHat_X1_zero, smul_apply]
    exact cmul Comp.I (diffHat 0 h cx)
  · simp only [vertHat_X1 e, X1_apply]
    exact (cx.app i).smul (h.1 x cx)

private lemma vc_op (T : Fin 3 → Profile n →L[ℝ] Profile n)
    (step : ∀ i {g : Var (Profile n)}, SoftValue W g → VC W (T i g))
    {d : Hy Multi} (hd : Std (P).k d) (h : SoftValue W f) :
    SoftValue W (Multi.op T d f) := by
  simp only [Multi.op, mul_apply_eq_comp]
  have s (i) := hd.map fun v => v i
  exact vc_pow _ (step 0) (s _) (vc_pow _ (step 1) (s _) (vc_pow _ (step 2) (s _) h))

private lemma vc_primitive {d : Hy ℕ} (hd : Std (P).k d) (h : VC W f)
    (good : ∀ [Point], Active W → GoodPage 0 f) :
    SoftValue W (primitive d f) := by
  refine ⟨?_, fun a => (good a).fine.map _ (by ustd [hd.mono Precision.low.max])⟩
  intro x cx
  let z : Var ℝ := x 0 * model.base / max 1 (x 0 * (x 0 * model.base))
  have cz : Comp P W z :=
    ((cx.app 0).mul Comp.base).div (Comp.one.max ((cx.app 0).mul ((cx.app 0).mul Comp.base)))
      fun _ => .of_le (.of_forall zero_le_one) (.of_forall (le_max_left ..))
  refine (cmul ((cz.ofReal.kmul Comp.I.neg).pow_std hd) (h x cx)).congr (.of fun a => ?_)
  by_cases n : Ev (vertHat f x = 0)
  · filter_upwards [(good a).mom, n] with _ m n
    rw [(m _).vertHat_primitive_all, n, smul_zero, smul_zero]
  · have e : Ev (1 < x 0 * (x 0 * model.base)) := by
      ugrow [((good a).band x (ev_not.mpr n)).1, hh_session, level_le_sub, session_ok.strict,
        model.huge_base.pos]
    filter_upwards [(good a).mom, e] with _ m e
    have hy : x 0 * model.base ≠ 0 :=
      right_ne_zero_of_mul (lt_trans zero_lt_one e).ne'
    have : z = (x 0)⁻¹ := by
      dsimp only [z]
      rw [max_eq_right e.le, div_mul_eq_div_div_swap, div_self hy, one_div]
    rw [(m _).vertHat_primitive_all, this, Complex.ofReal_inv, ← inv_pow, mul_inv_rev,
      Complex.inv_I]

private lemma vc_mono {z : Hy Mono} (hz : Std (P).k z) (h : VC W f)
    (good : ∀ [Point], Active W → GoodPage 0 f) : VC W (z.act f) := by
  simp only [Mono.act_def, Mono.diff_def, Xp, Dp]
  exact (vc_op X1 (fun i => vc_X i) (by ustd [hz])
    (vc_op D1 (fun i => vc_D i) (by ustd [hz]) (vc_primitive (by ustd [hz]) h good))).1

private lemma vc_act {m : Type} [Fintype m] {A : Var (WOp m n)} (ca : CompW P W A)
    (h : VC W f) (good : ∀ [Point], Active W → GoodPage 0 f) : VC W (A.act f) := by
  intro x cx
  obtain ⟨d,hd,e⟩ := ca.box
  refine (Comp.sum_std (Mono.box d) (by ustd [hd.mono (P).early.le])
    (fun z => vertHat (mat (A.coeff z) (z.act f)) x) ?_).congr (here_all by
      dsimp only; rw [A.act_eq_sum_box _ ¿e, map_sum]; simp)
  intro z hz
  have sz := hd.of_mono_depth (hz.mono fun h => Mono.mem_box.mp h)
  simp only [vertHat_mat_apply]
  exact Comp.mulVec (Comp.matrix_fixed fun i j => ((ca.coeff z).entry i j).ofReal)
    (vc_mono sz h good x cx)

end

private lemma norm_dil (r : Rates) (t : ℝ) :
    Real.exp ‖t • r.speed‖ ≤ ‖r.dil t‖ + ‖r.dil (-t)‖ := by
  obtain ⟨i,-,hi⟩ := Finset.univ.exists_max_image
    (fun i => ‖(t • r.speed) i‖) Finset.univ_nonempty
  refine (Real.exp_monotone ((pi_norm_le_iff_of_nonneg
    (norm_nonneg ((t • r.speed) i))).mpr fun j => hi j (Finset.mem_univ j))).trans ?_
  simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
  rcases abs_cases (t * r.speed i) with h|h <;> rw [h.1]
  · exact le_add_of_le_of_nonneg ((le_abs_self _).trans (norm_le_pi_norm (r.dil t) i))
      (norm_nonneg _)
  · rw [← neg_mul]
    exact le_add_of_nonneg_of_le (norm_nonneg _)
      ((le_abs_self _).trans (norm_le_pi_norm (r.dil (-t)) i))

variable [Playback]

private lemma dilation_price [Session] {W : Work} {s : Var Plate} {Δ : Var ℝ}
    (h : RunPitch W s Δ) [Point] (a : Active W) :
    Real.exp ‖Δ • (rates s).speed‖ ≲[(plan .low).poly] 1 :=
  .trans (.of_le (.of_forall (Real.exp_pos _).le) (.of_forall (norm_dil ..)))
    ((h.dil.bound_norm a).add (h.undil.bound_norm a))

public lemma payload_exec [Device] [Low.Program]
    [FilmOk] [FilmExec] [PitchExec] [RatesExec] [ProgramExec] [FlightExec] : PayloadExec where
  hat {_ W i _ _ l p x} hi hl hp cp cx := by
    let z : Var Plate := cal.labelStack i
    have g : ∀ [Point], Active W → Lim (start i - start i) :=
      fun _ => by simp only [sub_self]; exact .zero
    have c : Comp (plan .low) W (start i - start i) :=
      by simp only [sub_self]; exact .zero
    have st := PitchExec.stack hi.toPrintHere g c
    have pg := PitchExec.page hi.toPrintHere hp cp g c
    have cr := ProgramExec.run hi l hl
    have ca := FlightExec.run hi.toPrintHere p hp pg.offset
    have ct : Comp (plan .low) W (cal.time p - origin i) := by
      simpa only [sub_sub_sub_cancel_right] using pg.offset.sub st.offset
    simp only [scalar]
    refine vc_act ((cr.moveIn (RatesExec.run hi.plate) ct ?_).mul ca)
      (fun _ => FilmExec.hat hi.plate) (fun a => FilmOk.good (hi.plate.alive a)) x cx
    intro _ a
    refine .trans (.of_le (.of_forall (Real.exp_pos _).le) ?_)
      ((dilation_price pg a).mul_left (dilation_price st a))
    refine .of_forall ?_
    intro
    rw [← Real.exp_add]
    apply Real.exp_monotone
    simpa only [← sub_smul, sub_sub_sub_cancel_right] using
      norm_sub_le ((cal.time p - start i) • (rates z).speed) ((origin i - start i) • (rates z).speed)

end

section

open Ultra Param Weyl Low Feas SmoothBranching.Frame Ultra.Frame Stab
open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

private lemma compact_chop (p : ℕ → Page) (N : ℕ)
    (h : ∀ i < N, (∃ R > 0, Page.In R (p i)) ∧ ∃ B > 0, Page.Band B (p i)) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ i < N, Page.In R (p i) ∧ Page.Band R (p i) := by
  induction N with
  | zero => exact ⟨1, le_rfl, by simp⟩
  | succ n ih =>
    obtain ⟨R,g,r⟩ := ih fun i hi => h i (Nat.lt_succ_of_lt hi)
    obtain ⟨⟨s,ps,a⟩,⟨t,pt,b⟩⟩ := h n (Nat.lt_succ_self _)
    refine ⟨max (max s t) R,g.trans (le_max_right ..), fun i hi => ?_⟩
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|rfl
    · exact ⟨(r i h).1.mono (by positivity) (le_max_right ..),
        (r i h).2.mono (by positivity) (le_max_right ..)⟩
    · exact ⟨a.mono ps (by simp), b.mono pt (by simp)⟩

private lemma footage : Std TicketLvl turf.L := by upar

variable [Cal.Device] [Cal.Program] [Reel] [Bench] [Scope] [Stock] [Page.Alphabet] [ReelOK]

private lemma profiles :
    ∃ R : Hy ℝ, Std TicketLvl R ∧ Ev (1 ≤ R ∧
      ∀ i < Reel.len, Page.In R (Reel.prof i) ∧ Page.Band R (Reel.prof i)) := by
  have e : Std TicketLvl (fun R => 1 ≤ R ∧
      ∀ i < Reel.len, Page.In R (Reel.prof i) ∧ Page.Band R (Reel.prof i)) := by
    ustd [ReelOK.std_len,ReelOK.std_prof]
  rw [← e.ev_exists]
  · have h : Ev (∀ i < Reel.len, (∃ R > 0, Page.In R (Reel.prof i)) ∧
        ∃ B > 0, Page.Band B (Reel.prof i)) :=
      ev_forall.mpr fun _ => ev_imp.mpr fun hi => (ReelOK.band hi).mono fun e => e.2
    exact h.mono fun h => compact_chop _ _ h

private lemma profile_std {i : Hy ℕ} (hi : Ev (i < Reel.len)) :
    Std TicketLvl (Reel.prof i) := by
  ustd [ReelOK.std_prof,ReelOK.std_len.of_le (hi.mono fun h => h.le)]

private lemma blend [Scale] (ok : Scale.Ok) (le : Budget.level TicketLvl ≤ sub)
    (a : Hy ℝ) (c : Hy (ℕ → ℝ)) (hc : ∀ i : Hy ℕ, Ev (i < Reel.len) → c i ≲[sub] hh ^ a) :
    Fine a (∑ i ∈ Finset.range Reel.len, c i • Dv turf.L (Reel.prof i)) := by
  refine Fine.sum _ _ ?_ fun i hi => ?_
  · simpa only [Finset.card_range] using (ReelOK.std_len.map Nat.cast).level_bound.mono le
  · have e := hi.mono fun h => Finset.mem_range.mp h
    have h : Std TicketLvl (Dv turf.L (Reel.prof i)) := by ustd [footage,profile_std e]
    simpa only [add_zero] using (Fine.of_late le h).smul ok (hc i e)

variable [Built] [Annual] [AnnualOK] [Playback] [Play.Plant]

private lemma footage_eq (s : Hy Plate) :
    Ev (film s = ∑ i ∈ Finset.range Reel.len,
        Reel.mix (actual s).req i • Dv turf.L (Reel.prof i)) := by
  filter_upwards [Play.Plant.film, ReelOK.tape (AnnualOK.late s)] with _ f e
  simp only [f, ticket, e, map_sum, map_smul]

private lemma footage_good [Scale] {s : Hy Plate} (h : AlivePlate s) :
    GoodPage 0 (film s) := by
  have le := h.live.ticket_le_sub
  obtain ⟨R,r,e⟩ := profiles
  refine ⟨?_,R,?_,?_⟩
  · exact (blend h.ok le 0 _ (fun i hi => by
      simp only [Real.rpow_zero]
      exact (ReelOK.bound (AnnualOK.late s) hi).mono le)).congr
        ((footage_eq s).mono fun h => h.symm)
  · exact ⟨r.level_bound.mono le,.of_le (.of_forall zero_le_one) (e.mono fun h => h.1)⟩
  · filter_upwards [footage_eq s,e] with _ f e
    have a : Page.In R (film s) := by
      rw [f]
      exact Page.in_sum fun i hi => ((e.2 i (Finset.mem_range.mp hi)).1.dv _).smul _
    have b : Page.Band R (film s) := by
      rw [f]
      exact Page.band_sum fun i hi => ((e.2 i (Finset.mem_range.mp hi)).2.dv _).smul _
    exact ⟨zero_lt_one.trans_le e.1,fun _ hx => ⟨b _ hx,a.tsupp_hat hx⟩⟩

public lemma film_exec [Page.Copy] [ReelExec] [AnnualExec] : FilmExec where
  hat {_ W s x} hs cx := by
    refine (Comp.sum_std (Finset.range Reel.len) (ReelOK.std_len.map fun n => (Finset.range n).card)
      (fun i => Reel.mix (actual s).req i • vertHat (Dv turf.L (Reel.prof i)) x) ?_).congr
      (.of fun a => ?_)
    · intro i hi
      have e := hi.mono fun h => Finset.mem_range.mp h
      exact (ReelExec.comp (hs.feasible Precision.low_enabled).req
          (fun _ => AnnualOK.late s) e).smul
        (Page.Copy.evalHatDV ((ReelOK.band e).mono fun h => h.1) (profile_std e) footage cx)
    · filter_upwards [footage_eq s] with _ f
      simp [f]

public lemma film_ok [Cal.DeviceOK] [Cal.ProgramOK] [ReelExec] : FilmOk where
  good := footage_good
  agree {_ s z} hs hz e a sa := by
    refine (blend hs.ok hs.live.ticket_le_sub a
      (fun i => Reel.mix (actual s).req i - Reel.mix (actual z).req i) ?_).congr ?_
    · intro i hi
      let := Session.twin hs.year.huge_ticket
      let p : Hy (Bool → Plate) := fun b => if b then z else s
      have t : Reel.mix (actual s).req i - Reel.mix (actual z).req i ≺[powb] 1 :=
        twin_get_real hs.year.huge_ticket (fun b => Reel.mix (actual (p b)).req i)
          (ReelExec.comp (AlivePlate.feasible (p := p) hs hz e).req
            (fun _ => AnnualOK.late (p side)) hi)
      ugrow [t,hs.ok.powb_rpow sa,sub_le_powb]
    · filter_upwards [footage_eq s,footage_eq z] with _ h h'
      simp only [h,h',sub_smul,Finset.sum_sub_distrib]

end
public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Bridge.pitch_exec SmoothBranching.CPU.Bridge.payload_exec
  SmoothBranching.CPU.Bridge.film_exec SmoothBranching.CPU.Bridge.film_ok

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Bridge
