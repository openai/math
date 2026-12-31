module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CF.Dynamics
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CF.Spec
import OAI.MathematicalPhysics.NewtonianGravity.Three.GermFlow
import OAI.MathematicalPhysics.NewtonianGravity.Three.Cal.Facts
import OAI.MathematicalPhysics.NewtonianGravity.Three.Exact
import OAI.MathematicalPhysics.NewtonianGravity.Three.Laws
import Mathlib.Analysis.Calculus.Deriv.Mul
import OAI.MathematicalPhysics.NewtonianGravity.Spinor.SpinorFrame

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CF.Rig
open Filter CE
open scoped FastCore

variable {D : Dim} {A : CB.Alphabet D.d} {E : CB.Engine A} {k : Knobs}
variable (I : Rig E k)

public abbrev cmdArr (x : Call D) :=
  Tick.command I.lab k x.1.1 (I.cmd x)

public abbrev nominal :=
  I.Mc.nom (fun x => k.eta x.1.1) I.cmd

open Two Final Symp Topology

variable (i : Tick.Row D)

private def yawRate (a : Alpha) :=
  fderiv ℝ (I.prim i).scale ((I.nb i).raw a) ej

private def clockRate (a : Alpha) :=
  ((I.nb i).raw a).1 * yawRate I i a - I.action i a

private def actionFlow (p : D.NB) (t : ℝ) :=
  (I.nb i).advance p (clockRate I i p.alpha * t) (yawRate I i p.alpha * t)

private structure ActionValid (p : D.NB) (t : ℝ) : Prop where
  param : (I.prim i).Good ((I.nb i).raw p.alpha)
  ok : (I.nb i).AdvanceOK p (clockRate I i p.alpha * t)

private def velocity :=
  Sharp.ham (I.nb i).tensor (fun p => (I.nb i).sc p * I.action i p.alpha)

variable {I i} {p : D.NB} {t : ℝ}

private theorem velocity_eq (hp : (I.nb i).Good p)
    (ha : (I.prim i).Good ((I.nb i).raw p.alpha)) :
    velocity I i p =
      yawRate I i p.alpha • p.yawField +
        ((I.nb i).lam p * clockRate I i p.alpha) • (I.nb i).propField p := by
  have s := I.nb_pos i
  have hr : HasFDerivAt (I.nb i).raw (Rig.width (I.nb i)) p.alpha :=
    ((Rig.width (I.nb i)).hasFDerivAt.const_add _ :)
  have hd := ha.2.differentiableAt.hasFDerivAt.comp p.alpha hr
  have y : fderiv ℝ (I.action i) p.alpha ((I.nb i).ell⁻¹, 0) = yawRate I i p.alpha := by
    refine (DFunLike.congr_fun hd.fderiv _).trans ?_
    rw [ContinuousLinearMap.comp_apply, width_apply, mul_inv_cancel₀ s.ell.ne', smul_zero]
    rfl
  have h : DifferentiableAt ℝ (I.action i) p.alpha := hd.differentiableAt
  have hα : DifferentiableAt ℝ Dim.NB.alpha p := differentiableAt_id.fst.snd.fst
  have hf : DifferentiableAt ℝ (fun b : D.NB => I.action i b.alpha) p := h.comp p hα
  rw [velocity, Sharp.ham, fderiv_fun_mul hp.analytic_sc.differentiableAt hf,
    map_add, map_smul, map_smul, hp.tensor_sc s, hp.tensor_alpha s h, y, clockRate]
  rw [smul_add, add_assoc, smul_neg, smul_smul, smul_smul, ← sub_eq_add_neg, ← sub_smul,
    mul_comm _ (_ * _ - _), sub_mul, ← mul_assoc, mul_comm (yawRate ..)]
  rfl

private theorem solves (h : ActionValid I i p t) :
    HasDerivAt (actionFlow I i p) (velocity I i (actionFlow I i p t)) t := by
  have d (a : ℝ) : HasDerivAt (fun r => a * r) a t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul a
  rw [actionFlow, velocity_eq (h.ok.good_advance _), h.ok.alpha_advance, NBScale.lam_advance]
  · exact h.ok.hasDerivAt (d _) (d _)
  · rw [h.ok.alpha_advance]
    exact h.param

/-- Validity and analytic estimate of advance: both rates are
small since the primitive scale is small even over the raw alpha range. -/
private theorem local_move {ι X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {T : Test I ι X} {p : ι → X → D.NB} {t : ι → X → ℝ}
    (hp : T.Based p) (ht : T.Est 1 t) :
    (∀ᶠ z in T.tube, ActionValid I (T.row z.1) (p z.1 z.2) (t z.1 z.2)) ∧
    T.Est (T.w (-1)) (fun j x => actionFlow I (T.row j) (p j x) (t j x) - p j x) := by
  have := I.strong
  have ha := T.raw_est hp.alpha
  have hl := T.raw_limit hp.alpha
  have hs : AEst T.l (fun j => (T.b j).raw (p j T.x).alpha) 1
      (fun j => (I.prim (T.row j)).scale) (T.w (-1)) :=
    (((I.prim_est tendsto_const_nhds).mono (v := I.M.w (-1))
      (by rates I.large [I.rad_wt])).reindex T.tends).move
        ((Asymptotics.isLittleO_one_iff ℝ).mpr <|
          sub_self I.lab.ref ▸ (hl.comp T.center).sub tendsto_const_nhds)
  have hy : T.Est (T.w (-1)) (fun j x => yawRate I (T.row j) (p j x).alpha) := by
    simpa only [Pi.one_apply, div_one, mul_one] using!
      (ha.post hs.fderiv).clm_apply (T.est_const ej)
  have hc : T.Est (T.w (-1)) (fun j x => clockRate I (T.row j) (p j x).alpha) :=
    ((ha.fst.mul hy).mono (by rates T.large)).sub (ha.post hs)
  obtain ⟨hv, he⟩ := hp.step (q := T.w (-1))
    ((hc.mul ht).mono (by rates T.large))
    ((hy.mul ht).mono (by rates T.large)) (by rates T.large)
  refine ⟨?_, he⟩
  obtain ⟨C, -, hb⟩ := I.scale_bounds
  filter_upwards [hv, (T.tends.comp T.fst).eventually hb,
    hl.eventually (Metric.closedBall_mem_nhds _ I.good.rad)] with z hv hb hz
  exact ⟨⟨mul_pos (pow_pos (grain_pos ..) _) (hb.pos _ hz),
    analyticAt_const.mul ((hb.scale _ hz).analyticAt I.good.rad)⟩, hv⟩

variable (I)

/-- Advance indeed realizes the action flow. -/
private theorem move_rep :
    I.Mc.complete_action.path.Rep (fun x y => actionFlow I x.1 y.2 y.1) := by
  have hv : (I.Mc.tensor.ham (I.Mc.s.val ^ 2)).Rep (fun x => velocity I x.1) := by
    rw [I.Mc.s_sq]
    exact I.Mc.valid.tensor_rep.ham (I.Mc.valid.sc_rep.mul (I.Mc.action_rep.lift D))
  let T (y : ℝ × D.NB) : Test I (Call D) (ℝ × D.NB) := ⟨_, y, _, I.calls_row⟩
  have hp y (hy : y.2 ∈ D.nbDom) : (T y).Based (fun _ => Prod.snd) :=
    ⟨(est_id _).snd, Lands.of_tendsto tendsto_const_nhds hy⟩
  have hm y hy := local_move (hp y hy) (est_id _).fst
  obtain ⟨f, hf, -⟩ := LMap.exists_near (S := Set.univ ×ˢ D.nbDom)
    (ψ := fun (x : Call D) y => actionFlow I x.1 y.2 y.1) LMap.snd_rep
    (fun y hy => (hm y hy.2).2)
    (I.Mc.tendsto_w_neg (p := -1) (by norm_num))
  have h := IsFlowPath.of_ode hv hf ?_ ?_
  · exact h.eq_path ▸ hf
  · filter_upwards [I.Mc.valid.good] with z hz
    rw [actionFlow, mul_zero, mul_zero]
    exact hz.advance_zero (I.nb_pos _)
  · refine ADom.eventually_local.mpr fun y hy => ?_
    have h := (hm y hy.2).1
    rw [Test.tube_eq] at h
    exact h.mono fun _ => solves

/-- Lift yaw and clock identify with yaw and clock of the action flow. -/
private theorem lift_shape (s : Shape D.d) (r : ℝ) (x : D.NPhase)
    (h : ActionValid I i x.1 (r * s.contact x.2)) :
    let m := (s.lift (r : ℂ)).arrSym (I.prim i).scale
    LiftOK I.setup.idx m (I.prim i) (I.prim i) (args (I.nb i) x) ∧
    push I.setup.idx m (I.prim i) (args (I.nb i) x) =
      args (I.nb i) (actionFlow I i x.1 (r * s.contact x.2), s.step r x.2) := by
  intro m
  let z : Loc D.d := ((I.nb i).raw x.1.alpha, pairsPC _ x.2)
  have g := Lift.Good.shape s r
  have e : (s.lift (r : ℂ)).realPart = s.lift r := Lift.realPart_eq (.shape ..)
  have y : m.yaw (I.prim i) z = yawRate I i x.1.alpha * (r * s.contact x.2) := by
    unfold m
    rw [g.yaw_arrSym (x := z) h.param.2.differentiableAt, e]
    simp only [z, (pairsPC _).symm_apply_apply, Shape.k_lift, yawRate]
  have t : m.clock (I.prim i) z = clockRate I i x.1.alpha * (r * s.contact x.2) := by
    rw [Arr.clock, y]
    simp only [z, m, Lift.arrSym_K, e, (pairsPC _).symm_apply_apply, Shape.k_lift,
      clockRate, Rig.action]
    ring
  have l := args_loc (x := x) h.ok.good
  constructor
  · constructor
    · rw [l]
      exact g.reg_arrSym h.param
    · rw [l, t]
      exact h.ok.valid
  · unfold push fullLift
    rw [l, t, y]
    simp only [m, Lift.arrSym_f, e, (pairsPC _).symm_apply_apply, Shape.f_lift,
      args, actionFlow, h.ok.inputs_advance, h.ok.base_advance]
    rfl

private theorem cmd_eq (x : Call D) :
    I.cmdArr x =
      ((I.cmd x).shape.lift (((I.cmd x).time (k.eta x.1.1) : ℝ) : ℂ)).arrSym (I.prim x.1).scale :=
  congrArg (fun r => ((I.cmd x).shape.lift r).arrSym _)
    ((I.cmd x).map_time Complex.ofRealHom _).symm

/-- In the normalized chart, lifting the command arrow realizes the model flow. -/
public theorem nominal_lift :
    ∀ᶠ z in (ADom.local I.calls D.phaseDom).filter,
      LiftOK I.setup.idx (I.cmdArr z.1) (I.prim z.1.1) (I.prim z.1.1) (args (I.nb z.1.1) z.2) ∧
      push I.setup.idx (I.cmdArr z.1) (I.prim z.1.1) (args (I.nb z.1.1) z.2) =
        args (I.nb z.1.1) (I.nominal.val.rep z.1 z.2) := by
  have hb : (fun x => k.eta x.1.1) =O[I.calls] (1 : Call D → ℝ) :=
    big_of_le (.of_forall fun _ => ⟨(grain_pos ..).le, grain_le_one ..⟩)
  have hv : ∀ᶠ z in (ADom.local I.calls D.phaseDom).filter, ∀ c : Cmd D.d,
      ActionValid I z.1.1 z.2.1 (c.time (k.eta z.1.1.1) * c.shape.contact z.2.2) := by
    refine eventually_all.mpr fun c => ADom.eventually_local.mpr fun y hy => ?_
    let T : Test I (Call D) D.NPhase := ⟨_, y, _, I.calls_row⟩
    have hf : T.Est 1 (fun _ p => c.shape.contact p.2) :=
      .fixed ((c.shape.analyticAt_contact_real _).comp analyticAt_snd) tendsto_const_nhds
    have ht : T.Est 1 (fun x p => c.time (k.eta x.1.1) * c.shape.contact p.2) := by
      simpa only [Pi.one_apply, one_mul] using!
        (AEst.const (.of_forall fun _ => zero_lt_one) (c.time_bound hb)).mul hf
    have h := (local_move (T.inputs_id hy).based ht).1
    rw [Test.tube_eq] at h
    exact h
  have hr := I.Mc.nom_rep _ hb I.move_rep I.cmd
  filter_upwards [I.nominal.val.rep_ok.eventually hr, hv] with z e h
  rw [e, cmd_eq]
  exact lift_shape I _ _ _ (h _)

end OAI.MathematicalPhysics.NewtonianGravity.Three.CF.Rig
end

/-!
## Running one call

§CF. Joining the slot trips. From the last slot to the new frame,
the remaining nominal discrepancy is traversed by an idle trip
(comparison drive, then command).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CF
open Filter Topology Two Final CE Mech Mask Asymptotics

variable {D : Dim} {A : CB.Alphabet D.d} {E : CB.Engine A} {k : Knobs}

open scoped FastCore

/-! ### Chaining lifts -/

section Chain

variable {i : D.Idx} {a b : Arr D.d} {s t u : Prim D.d} {x y z : D.Args}

/-- Valid pushforward, with actual endpoints. -/
private structure Sent (i : D.Idx) (a : Arr D.d) (s t : Prim D.d) (x y : D.Args) : Prop where
  lift : LiftOK i a s t x
  eq : push i a t x = y

private theorem Sent.mul (hb : Sent i b t u y z) (ha : Sent i a s t x y) :
    Sent i (b * a) s u x z := by
  rw [← ha.eq] at hb
  exact ⟨hb.lift.mul ha.lift, (push_mul hb.lift ha.lift).trans hb.eq⟩

private theorem whole_noop (N : ℤ) (hb : x.1.Good i x.2.1) (hg : s.Good (x.loc i).1) :
    Sent i (whole N) s s x x := by
  refine ⟨⟨whole_reg N hg, by rw [whole_clock]; exact .zero hb⟩, Prod.ext rfl ?_⟩
  have hy : @Spinor.yaw D.d (totalYaw N) = Spinor.yaw 0 := by
    rw [show totalYaw N = 0 + N * (4 * Real.pi) by unfold totalYaw; ring,
      (Spinor.yaw_period _).int_mul N]
  change fullLift _ _ _ _ = _
  rw [fullLift, whole_clock, whole_yaw]
  refine Prod.ext ?_ ((pairsPC _).symm_apply_apply _)
  rw [Dim.Inputs.advance, hy]
  exact Dim.Inputs.advance_zero ..

end Chain

namespace Rig

variable (I : Rig E k)

/-! ### Connecting to the next call -/

theorem tends_next : Tendsto (nextCall I.code) I.calls I.calls := by
  refine tendsto_calls.mpr ⟨I.calls_row, ?_⟩
  filter_upwards [calls_valid, I.calls_row.eventually I.output.ok] with x hx h
  exact (h.prog.toMealy Cmd.blank).step hx

abbrev stop (x : Call D) := (I.trail x).stop

private theorem stop_ok : ∀ᶠ x in I.calls, I.Controls x.1 (I.stop x) :=
  I.trail_good.mono fun _ h => h.on.control _ le_rfl

private theorem end_ok : ∀ᶠ x in I.calls, I.Controls x.1 (I.endArr x) := by
  have h := ((I.calls_row.eventually I.sound).and calls_valid).mono
    fun _ h => (h.1.arrival _ h.2).1
  exact (I.tends_next.eventually h :)

theorem glue :
    ∀ᶠ x in I.calls, I.cmd x ≠ .hatch → I.start x = I.arrival x :=
  ((I.calls_row.eventually I.sound).and calls_valid).mono fun _ h h' =>
    congrArg (I.frame _) (h.1.join _ h.2 h')

private structure Join (x : Call D) (y z : D.NPhase) : Prop where
  src : I.Ready x.1 (I.stop x) y
  tgt : I.Ready x.1 (I.endArr x) z
  eq : I.place x.1 (I.stop x) y = I.place x.1 (I.endArr x) z

private theorem idle {x : Call D} {y z y' z' : D.NPhase}
    (h : I.Join x y z) (h' : I.Join x y' z') :
    Trip (I.bench x.1) false 0 (I.frame x.1 (I.stop x)) (I.frame x.1 (I.endArr x))
      (y, y') (z, z') := by
  refine Keeps.idle ?_ (congrArg (I.phys.emb _) h.eq)
  intro hy hy'
  have ei : I.input x.1 z = I.input x.1 y := (congrArg Prod.fst h.eq.symm :)
  have ei' : I.input x.1 z' = I.input x.1 y' := (congrArg Prod.fst h'.eq.symm :)
  refine ⟨I.phys_of_input hy ei, I.phys_of_input hy' ei', ei, ei', fun g hg hy => ?_⟩
  have r := (h.src.rel h'.src hg).mpr hy
  rw [h.eq, h'.eq] at r
  exact (h.tgt.rel h'.tgt hg).mp r

private abbrev cmp (x : Call D) := (I.ticks x.1).cmp x.2

private abbrev laps (x : Call D) := (I.book x.1).cmp.laps

private abbrev Act (i : Tick.Row D) (a : Arr D.d) (y z : D.NPhase) :=
  Sent I.setup.idx a (I.prim i) (I.prim i) (args (I.nb i) y) (args (I.nb i) z)

private theorem join {x : Call D} (hx : I.TrailGood x) {y v z : D.NPhase}
    (hc : I.Act x.1 (I.cmp x) y v) (hn : I.Act x.1 (I.cmdArr x) v z)
    (hs : I.Ready x.1 (I.stop x) y) (ht : I.Ready x.1 (I.endArr x) z) :
    I.Join x y z := by
  have e : I.extend x.1 (I.stop x) =
      I.extend x.1 (I.endArr x) * I.cmdArr x * whole (I.laps x) * I.cmp x := hx.stop
  have hw := whole_noop (I.laps x) hn.lift.good hn.lift.reg.source
  have ho : Sent I.setup.idx (I.extend x.1 (I.endArr x))
      (I.prim x.1) (I.lab.g x.1.1) (args (I.nb x.1) z) (I.place x.1 (I.endArr x) z) :=
    ⟨ht.lift, rfl⟩
  refine ⟨hs, ht, ?_⟩
  rw [place, e]
  exact (((ho.mul hn).mul hw).mul hc).eq

private abbrev stopFrame (x : Call D) := I.frame x.1 (I.stop x)

private theorem transition {d : Drive D (Call D)} (hd : Mid.Gives I d) :
    Tracks (I.bench ∘ Prod.fst) (fun _ => false) 0
      I.stopFrame (I.arrival ∘ nextCall I.code) (I.nominal.val * d.flow I.Mc) := by
  have hr := I.nominal.val.rep_ok.mul (d.flow I.Mc).rep_ok
  have hj : ∀ᶠ z in (ADom.local I.calls D.phaseDom).filter,
      I.Join z.1 z.2 (I.nominal.val.rep z.1 ((d.flow I.Mc).rep z.1 z.2)) := by
    filter_upwards [ADom.tendsto_local_fst.eventually I.trail_good,
      eventually_ready I.calls_row I.stop_ok, hd,
      (d.flow I.Mc).rep_ok.tendsto.eventually I.nominal_lift,
      hr.tendsto.eventually (eventually_ready I.calls_row I.end_ok)]
      with z hx hs hc hn ht
    exact I.join hx (v := (d.flow I.Mc).rep z.1 z.2) ⟨hc.1, hc.2.symm⟩ ⟨hn.1, hn.2⟩ hs ht
  apply (Tracks.rep_iff hr).mpr
  filter_upwards [ADom.tendsto_left.eventually hj, ADom.tendsto_right.eventually hj]
    with z h h'
  exact I.idle h h'

/-! ### Total cost and accuracy -/

abbrev power (_I : Rig E k) (p : ℝ) (x : Call D) := scaleL x.1.1 ^ p
abbrev budget (_I : Rig E k) (i : Tick.Row D) := scaleL i.1 ^ (50 * k.A)

private theorem length_big : (fun x => (I.len x : ℝ)) =O[I.calls] I.power (k.lo 31400) := by
  refine big_of_le ?_
  filter_upwards [I.len_eq, I.calls_row.eventually I.sound] with x he h
  rw [he]
  exact ⟨Nat.cast_nonneg _, h.book.short⟩

private theorem length_pos (x) : 0 < I.len x := Nat.zero_lt_one.trans_le (le_max_left ..)

private theorem large_calls : Tendsto (fun x => scaleL x.1.1) I.calls atTop :=
  I.large.comp I.calls_row

theorem toll_le {ι : Type} {l : Filter ι} {n : ι → ℕ} (tag : ι → Lab.Tag E)
    (hn : Tendsto (fun i => scaleL (n i)) l atTop) :
    ∀ᶠ i in l, I.toll (n i) (tag i) ≤ scaleL (n i) ^ k.A := by
  have := I.strong
  have hu : ∀ᶠ i in l, ∀ t, I.toll (n i) t ≤ scaleL (n i) ^ k.A := by
    refine eventually_all.mpr (fun t => ?_)
    unfold toll
    rw [cost_eq]
    split <;> rates hn
  exact hu.mono fun _ h => h _

private theorem length_mul (f : Call D → ℝ) :
    (fun x => I.len x * f x) =O[I.calls] (fun x => I.power (k.lo 31400) x * f x) :=
  I.length_big.mul (isBigO_refl ..)

private theorem total_cost :
    ∀ᶠ x in I.calls, I.len x * I.power k.A x ≤ I.budget x.1 := by
  have := I.strong
  have h : (fun x => I.len x * I.power k.A x) =o[I.calls] (fun x => I.budget x.1) :=
    (I.length_mul _).trans_isLittleO (by rates I.large_calls)
  filter_upwards [h.bound one_pos] with x hx
  have hp : 0 < I.budget x.1 := Real.rpow_pos_of_pos (scaleL.pos _) _
  rw [one_mul, Real.norm_of_nonneg hp.le] at hx
  exact le_trans (le_abs_self _) hx

private theorem short_turn (hg : I.SlotGood) :
    LMap.Short I.len (τ I.Mc) I.turn := by
  have := I.strong
  exact ⟨(Drive.flow_near hg.field :), (I.length_mul _).trans_tendsto (by rates I.large_calls)⟩

/-! ### Product -/

private def stations (x : Call D) (j : Fin (I.len x + 1)) :=
  I.frame x.1 ((I.trail x).loc (I.len x - j.val))

private theorem stations_after (s : I.Step) :
    I.frame s.1.1 (I.after s) = I.stations s.1 s.2.castSucc := by
  have he : I.index s + 1 = I.len s.1 - s.2.castSucc.val := by
    have := s.2.isLt
    change I.len s.1 - (s.2.val + 1) + 1 = I.len s.1 - s.2.val
    omega
  rw [after, he, stations]

private theorem stations_ends :
    ∀ᶠ x in I.calls, I.stations x (Fin.last _) = I.start x ∧ I.stations x 0 = I.stopFrame x := by
  filter_upwards [I.trail_good, I.len_eq] with x h hl
  simp only [stations, Fin.val_last, Fin.val_zero, Nat.sub_self, Nat.sub_zero]
  rw [hl, ← h.length]
  exact ⟨congrArg _ h.start, rfl⟩

private theorem through_slots (hg : I.SlotGood) :
    Shadows (I.bench ∘ Prod.fst) (fun _ => true) (I.budget ∘ Prod.fst) I.start I.stopFrame
      (I.power (-k.tick)) (LMap.vprod I.len I.turn) := by
  have := I.strong
  have hs := (I.shadows_turn hg).relax (b := fun _ => true) (.of_forall fun _ => le_rfl)
    (I.toll_le I.tag (I.large.comp I.steps_row))
  have h := Shadows.product (B := I.bench ∘ Prod.fst) (a := fun _ => true) (c := I.power k.A)
    (I.short_turn hg) (ε' := I.power (-k.hi 27700)) (by rates I.large_calls) I.stations
    (hs.ports (.of_forall fun _ => rfl)
      (.of_forall fun z => congrFun (I.stations_after z.1) _))
  have he := ADom.tendsto_local_fst (S := D.phaseDom) |>.eventually I.stations_ends
  have h' := h.relax (b := fun _ => true) (.of_forall fun x => by simp [I.length_pos x])
    I.total_cost
  exact (h'.mono ((I.length_mul _).trans (by rates I.large_calls))).ports
    (he.mono fun _ h => congrFun h.1 _) (he.mono fun _ h => congrFun h.2 _)

/-- Between placement frames, realize one call by the factorization:

* slots (turning off interaction)
* nominal comparison
* prescribed command

The realization error is tiny in normalized analytic estimates.
For an exact realization, use also a defect patch at each slot. -/
theorem run {d : Drive D (Call D)} (hd : Mid.Gives I d) (hg : I.SlotGood) :
    Shadows (I.bench ∘ Prod.fst) (fun _ => true) (I.budget ∘ Prod.fst)
      I.start (I.arrival ∘ nextCall I.code) (I.power (-k.tick))
      (I.nominal.val * (d.flow I.Mc * LMap.vprod I.len I.turn)) := by
  simpa only [mul_assoc, add_zero] using!
    (I.through_slots hg).trans ((I.transition hd).shadows _)

end Rig
end OAI.MathematicalPhysics.NewtonianGravity.Three.CF

/-!
## Ports, including those at the journal cuts

§CF ending; here we identify the enter/exit frames with the station
for the terminal arms, verify the ports, and estimate the embeddings.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CF
open Filter Topology Two Final CE Mech Symp

variable {D : Dim} {A : CB.Alphabet D.d} {E : CB.Engine A} {k : Knobs}

open scoped FastCore

/-- Station at journal cuts for attaching the terminal arms. -/
abbrev Rig.station (I : Rig E k) (P : CC.Packet) (rom : ℕ) :=
  CK.Arms.station I.setup k I.phys P (fun i side => Plug.hatch I.ctrl side i) rom

namespace Rig

variable (I : Rig E k)

/-! ### Cut frames -/

def cut (side : Side) (i : Tick.Row D) :=
  bif side then (I.ticks i).arrival else (I.ticks i).start

def spot (side : Side) (i : Tick.Row D) (w : Mask.State) :=
  I.frame i (I.cut side i w)

private theorem cut_tag (side : Side) (w : Tick.Row D → Mask.State)
    (hw : ∀ᶠ i in I.l, (I.code i).Valid (w i)) :
    ∃ t : Tick.Row D → Lab.Tag E, ∀ᶠ i in I.l,
      I.Carries i (!side) (t i) (I.cut side i (w i)) := by
  have _ : Nonempty (Lab.Tag E) := ⟨Lab.special E⟩
  refine (skolem (P := fun i t => I.Carries i (!side) t (I.cut side i (w i)))).mp ?_
  filter_upwards [I.sound, hw] with i h hi
  have hf : Tick.Frame I.lab k i.1 (I.nb i).center (!side) (I.cut side i (w i)) := by
    cases side
    · exact h.start _ hi
    · exact h.arrival _ hi
  obtain ⟨hc, t, ht⟩ := hf
  exact ⟨t, hc, ht (I.origin i)
    (Metric.mem_ball_self (Real.rpow_pos_of_pos (scaleL.pos _) _))⟩

theorem actual {i : Tick.Row D} {x : D.NPhase} (hx : (I.bench i).phys x) :
    I.input i x = D.physical i.1 (I.input i x).w (I.input i x).e := by
  unfold Dim.physical
  rw [← I.lam_physical hx]
  rfl

/-- Identification with the station in terminal coordinates. -/
theorem dock {P : CC.Packet} {rom : ℕ}
    (h : Tick.Hatches I.lab k I.setup P rom I.code I.ticks) (side : Side) :
    ∀ᶠ i in I.l, ∀ x : D.NPhase, x.1.q = k.qPhys i.1 →
      I.spot side i (Plug.hatch I.ctrl side i) x =
        Plug.asDock k (I.station P rom) side i (I.nb i) x := by
  filter_upwards [h, Plug.hatch_ok I.output side] with i h hi x hx
  have ec : I.cut side i (Plug.hatch I.ctrl side i) =
      Tick.hatch I.lab k P ⟨i.1, rom, i.2⟩ side (Plug.hatch I.ctrl side i) := by
    have hc := h _ hi.1 hi.2
    cases side
    · exact hc.1
    · exact hc.2
  let θ := D.physical i.1 (I.input i x).w (I.input i x).e
  change _ = I.phys.emb i.1 (θ, fullLift I.setup.idx
    (I.extend i (Tick.hatch I.lab k P ⟨i.1, rom, i.2⟩ side (Plug.hatch I.ctrl side i)))
    (I.lab.g i.1) (θ, (I.nb i).base x.1, (k.h i.1)⁻¹ • k.h i.1 • x.2))
  have hp : k.h i.1 ≠ 0 := (grain_pos _ _).ne'
  have e : I.input i x = θ := I.actual hx
  rw [← ec, ← e, inv_smul_smul₀ hp]
  rfl

/-! ### Estimates at the physical face -/

/-- Set q to its physical value (thus λ = L⁻¹). -/
def force (_I : Rig E k) (i : Tick.Row D) (y : D.NPhase) : D.NPhase :=
  (((k.qPhys i.1, y.1.data), y.1.spin), y.2)

private theorem force_eq {i : Tick.Row D} {y : D.NPhase} (h : (I.bench i).phys y) :
    I.force i y = y := Prod.ext (Prod.ext (Prod.ext (Eq.symm h) rfl) rfl) rfl

private abbrev test (x : D.NPhase) : Test I (Tick.Row D) D.NPhase :=
  ⟨I.l, x, id, tendsto_id⟩

private theorem force_input {x : D.NPhase} (hx : x ∈ D.phaseDom) :
    (I.test x).Input I.force := by
  have := I.strong
  have ht : Tendsto (fun i => k.qPhys i.1) I.l (𝓝 0) := by rates I.large
  have hq : Tendsto (fun i => k.qPhys i.1) I.l (𝓝 x.1.q) := hx.1.q.symm ▸ ht
  have hu : (I.test x).Est 1 (fun i _ => k.qPhys i.1) :=
    (est_index _).mono (ht.isBigO_one ℝ)
  have he := est_id (l := I.l) x
  refine ⟨((hu.prodMk he.fst.fst.snd).prodMk he.fst.snd).prodMk he.snd, .of_tendsto ?_ hx⟩
  exact ((hq.prodMk_nhds tendsto_const_nhds).prodMk_nhds tendsto_const_nhds).prodMk_nhds
    tendsto_const_nhds

theorem smooth (side : Side) (w : Tick.Row D → Mask.State)
    (hw : ∀ᶠ i in I.l, (I.code i).Valid (w i)) (x : D.NPhase) (hx : x ∈ D.phaseDom) :
    AEst I.l (fun _ => x) 1 (fun i y => I.spot side i (w i) (I.force i y))
      (fun i => scaleL i.1 ^ (2 : ℝ)) := by
  obtain ⟨t, hc⟩ := I.cut_tag side w hw
  exact (((I.force_input hx).place_query hc).emb (.of_forall fun _ _ => I.actual rfl) :)

private abbrev stick (i : Tick.Row D) (y : D.NPhase) := ((I.nb i).base y.1).1

private abbrev placed (i : Tick.Row D) (m : Arr D.d) (y : D.NPhase) :=
  (I.place i m y).2.1.1

private abbrev slack (_I : Rig E k) (i : Tick.Row D) := scaleL i.1 ^ (-1 + k.A)

private theorem slip {m : Tick.Row D → Arr D.d} (hc : ∀ᶠ i in I.l, I.Controls i (m i)) :
    ∀ᶠ z in (ADom.local I.l D.phaseDom).filter, (I.bench z.1).phys z.2 →
      dist (I.placed z.1 (m z.1) z.2) (I.stick z.1 z.2) ≤ I.slack z.1 := by
  have := I.strong
  refine ADom.eventually_local.mpr fun x hx => ?_
  let T := I.test x
  have hy := I.force_input hx
  let v i y := I.atKey i (m i) (I.force i y)
  let p i y := (I.force i y).1
  let t i y := clock (I.nb i) (p i y) (v i y)
  let θ i y := I.input i (I.force i y)
  let q := T.W (-1 + 0.0001 * k.A)
  have hq : Tendsto q I.l (𝓝 0) := by rates I.large
  have hv : T.Est (T.w 0.0001) v :=
    (((hy.focus.slim hc).mono (by rates I.large)).est :)
  have ht : T.Est (T.w 0.0001) t :=
    hv.snd.fst.add ((hy.based.cf_est.fst.fst.mul hv.snd.snd).mono (by rates I.large))
  have hw : T.Est q (fun i y => (θ i y).lam * t i y) := by
    have he i y : (θ i y).lam = (scaleL i.1)⁻¹ := I.lam_physical rfl
    simp only [he]
    exact ((est_index _).mul ht).mono (by rates I.large)
  have ha := hy.based.actual
  have hs : T.Est q
      (fun i y => I.placed i (m i) (I.force i y) - I.stick i (I.force i y)) := by
    refine (ha.displacement (s := t) hw ((Asymptotics.isLittleO_one_iff ℝ).mpr hq)
      (fun i y => (v i y).2.2)).fst.congr ?_
    filter_upwards [hy.ready hc] with z h
    change I.Ready z.1 _ _ at h
    rw [placed, ← h.probe_eq]
    rfl
  have hl := T.lt hs (q' := I.slack) (by rates I.large)
    (.of_forall fun _ => Real.rpow_pos_of_pos (scaleL.pos _) _)
  rw [Test.tube_eq] at hl
  filter_upwards [hl] with z h hz
  rw [← I.force_eq hz, dist_eq_norm_sub]
  exact h.le

/-! ### Port conditions -/

abbrev error (_I : Rig E k) (i : Tick.Row D) := scaleL i.1 ^ (-1 + 50 * k.A)

private abbrev mass (i : Tick.Row D) (x : D.NPhase) := (I.input i x).w.mass I.setup.idx

private structure Valid (i : Tick.Row D) (m : Arr D.d) (x : D.NPhase) : Prop where
  phys : Slot.Phys (I.input i x)
  phase : I.PhaseOK i x
  ready : I.Ready i m x
  mem : I.place i m x ∈ (I.phys.W i.1).dom
  dist : dist (D.sticking I.setup.idx (I.mass i x) (I.input i x).lam (I.frame i m x))
             (I.stick i x) ≤ I.error i

private theorem valid {m : Tick.Row D → Arr D.d} {t : Tick.Row D → Lab.Tag E} {fwd : Bool}
    (hc : ∀ᶠ i in I.l, I.Carries i fwd (t i) (m i)) :
    ∀ᶠ z in (ADom.local I.l D.phaseDom).filter,
      (I.bench z.1).phys z.2 → I.Valid z.1 (m z.1) z.2 := by
  have := I.strong
  have hu : ∀ᶠ i in I.l, (scaleL i.1)⁻¹ * I.toll i.1 (t i) + I.slack i ≤ I.error i := by
    have he : ∀ᶠ i in I.l, (scaleL i.1)⁻¹ * scaleL i.1 ^ k.A + I.slack i ≤ I.error i := by
      rates I.large
    filter_upwards [he, I.toll_le t I.large] with i he ht
    exact (add_le_add (mul_le_mul_of_nonneg_left ht (by positivity)) le_rfl).trans he
  have hk := hc.mono fun _ h => h.1
  filter_upwards [I.eventually_at tendsto_id hc, I.M.phaseGood,
    eventually_ready tendsto_id hk, I.slip hk, ADom.tendsto_local_fst.eventually hu]
    with z ha hp hr hs hu hx
  have h := I.slot_phys hx
  refine ⟨h, hp, hr, ha.src_mem, (dist_triangle _ (I.placed z.1 (m z.1) z.2) _).trans ?_⟩
  rw [← I.lam_physical hx] at hu
  exact ((add_le_add (ha.src_stick h) (hs hx)).trans hu :)

variable {I} {i : Tick.Row D} {m : Arr D.d} {x y : D.NPhase}

private theorem Valid.canon (hx : I.Valid i m x) :
    Canon (D.boxForm (I.input i x).lam) (ofPairing (I.mass i x).pairing)
      (I.frame i m ∘ I.pack i x) (I.box i x) := by
  have hw := I.installed.valid i.1
  let a := I.place i m x
  let θ := I.input i x
  let f := (I.phys.W i.1).atInputs θ
  have hu : Canon (fullForm I.setup.idx (I.lab.g i.1) a)
      (ofPairing (I.mass i x).pairing) f a.2 :=
    ⟨((hw.analytic hx.phys hx.mem).comp (f := fun b => (θ, b)) (x := a.2)
      (analyticAt_const.prod analyticAt_id) :), (hw.preserves hx.phys hx.mem :)⟩
  have ey : a.2 = I.leaf i m θ (I.box i x) :=
    (congrArg Prod.snd (place_box hx.phase) :)
  rw [ey] at hu
  refine (hu.comp (hx.ready.canon hx.phase hx.phys.1.ne')).congr ?_
  filter_upwards [place_pack (m := m) hx.phase] with b he
  exact (congrArg (I.phys.emb _) he.symm :)

private theorem places_inj (hx : I.Ready i m x) (hy : I.Ready i m y)
    (he : I.place i m x = I.place i m y) : x = y := by
  unfold place at he
  refine args_inj (I.nb_pos _) hx.good hy.good ?_
  rw [← push_inv hx.lift, ← push_inv hy.lift, he]

private theorem crossing_inj {w : Crossing D} (hw : w.Valid I.setup.idx)
    {a b : D.Args} (ha : a ∈ w.dom) (hb : b ∈ w.dom) (hp : Slot.Phys a.1)
    (he : b.1 = a.1) (h : w.emb a = w.emb b) :
    a = b ∨ D.deck.vargs a = b := by
  rcases a with ⟨θ, a⟩
  rcases b with ⟨θ', b⟩
  change θ' = θ at he
  subst θ'
  rcases hw.inj hp ha hb h with rfl | rfl
  · exact .inl rfl
  · right
    change (D.deck.inputs θ, D.deck.vbox a) = _
    rw [D.deck_inputs, D.deck_vbox]
    rfl

private theorem Valid.inj (hx : I.Valid i m x) (hy : I.Valid i m y)
    (hp : (I.nb i).par y.1 = (I.nb i).par x.1)
    (he : I.frame i m x = I.frame i m y) : y = x ∨ y = D.deckPhase x := by
  have hi : I.input i y = I.input i x := congrArg (I.nb i).phys hp
  rcases crossing_inj (I := I) (I.installed.valid i.1) hx.mem hy.mem hx.phys hi he with h | h
  · exact .inl (places_inj hx.ready hy.ready h).symm
  · right
    rw [(hx.ready.rel hy.ready D.deck_diag).mp h]
    refine Prod.ext (Prod.ext rfl ?_) rfl
    change D.deck.spinor _ = _
    rw [D.deck_spinor]
    rfl

private theorem Valid.port (hx : I.Valid i m x) (hy : I.Valid i m y) :
    Port (I.nb i) (I.M.sFun i) (I.error i) (I.frame i m) x y := by
  have hc := hx.canon
  have hw := I.installed.valid i.1
  refine ⟨hc.analytic, hc.preserves, (hw.ordinary hx.phys hx.mem :),
    (hw.centered hx.phys hx.mem :), (hw.energy hx.phys hx.mem :), ?_,
    ?_, hx.inj hy, fun g hg he => ?_⟩
  · exact ((hw.angular hx.phys hx.mem).trans hx.ready.lift.J_fullLift :)
  · refine max_le hx.dist (le_trans (le_of_eq (dist_eq_zero.mpr ?_)) (dist_nonneg.trans hx.dist))
    exact ((hw.internal hx.phys hx.mem).trans (Spinor.J_yaw D.hd _ _) :)
  · have hr := (hx.ready.rel hy.ready hg).mpr he
    change (I.phys.W i.1).emb (I.place i m y) = _
    rw [← hr]
    exact (hw.equivariant g hg hx.phys hx.mem (by rw [hr]; exact hy.mem) :)

/-- Port conditions at any cut: canonical chart, sticking,
injectivity modulo deck, covariance, etc. -/
theorem port (I : Rig E k) (side : Side) (w : Tick.Row D → Mask.State)
    (hw : ∀ᶠ i in I.l, (I.code i).Valid (w i)) :
    PortOK I.nb I.M.sFun (k.qPhys ∘ Prod.fst) I.error (fun i => I.spot side i (w i)) I.l := by
  obtain ⟨_, h⟩ := I.cut_tag side w hw
  have hv := I.valid h
  filter_upwards [ADom.tendsto_left.eventually hv, ADom.tendsto_right.eventually hv]
    with z h h' hx hy
  exact ((h hx).port (h' hy) :)

end Rig
end OAI.MathematicalPhysics.NewtonianGravity.Three.CF
