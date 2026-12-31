module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Play.Receiver
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CodePeriodExec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.ExecVerifyKick
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.PanelAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cusp.Indicial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationReel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.SoftToast
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.He.DampAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.Comp
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Roll.RollScene
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Page.StabPageApprox
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabSeamMotion
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Wiring

/-!
# Playback laws

Final consequences of playback taken at a station (Cg).

* Coherence, bounds and execution inputs to the Low theory.
* Passing field laws through the scale calibration, including the
  variation of the coefficient lens on the cusp footprint
  (`Cast`, `BookLaw`).
* Ward identity for pure tape messages (`PureChannel`).

## Response on one cycle

Playback response to a single page variation is feasible given
`TicketKick`. The ticket theorem is about body sampling on a disk;
we still need scale adjustment and indicial word reading.
Center the song on the page first: then times queried will be feasible
(even though absolute times in the write workload need not be).
Here it is important that the *shifted* song is a ticket response
to shifted input, a consequence of playback at controlled cost.
Hence the low servo execution input `KickExec`.

The sampling results, extended to the response to external force on
a cycle in full mode, allow us to invoke twin feasibility to control
coherence across adjacent plates. Together with the playback bounds
this supplies `WakeOk` (assuming pure cancellation) and `FuelOk`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Play

set_option autoImplicit false

noncomputable section
open scoped FilterAll Ultra.UPar

section
open scoped RealArith

open Ultra Param Cal Stab Low SmoothBranching.Frame Ultra.Frame Weyl Feas
open Set
open scoped Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

section

section
variable [Session] {q : Precision} {W : Work} {s s' : Vars (Song turf)}

lemma packetEq (h : ResponseExec q W s) (e : Here W (s = s')) :
    ResponseExec q W s' where
  u ct cx g := (h.u ct cx g).congr (here_all by dsimp only; rw [¿e])
  slots ct := (h.slots ct).congr (here_all by dsimp only; rw [¿e])

lemma packetScale (h : ResponseExec q W s) {c : Var ℝ} (hc : Comp (plan q) W c) :
    ResponseExec q W (c • s) where
  u ct cx g := hc.smul (h.u ct cx g)
  slots ct := hc.smul (h.slots ct)

lemma packetSum {I : Type} {S : Hy (Finset I)} (h : Std TicketLvl S.card)
    (f : Vars (I → Song turf))
    (hf : ∀ i : Hy I, Ev (i ∈ S) → ResponseExec q W (f i)) :
    ResponseExec q W (∑ i ∈ S, f i) where
  u {t x} ct cx g := (Comp.sum_fixed_type _ h (fun i => (f i).u t x)
    (fun i e => (hf i e).u ct cx g)).congr
      (here_all by simp [Song.u])
  slots {t} ct := (Comp.sum_fixed_type _ h (fun i => (f i).slots t)
    (fun i e => (hf i e).slots ct)).congr
      (here_all by simp [Song.slots])

lemma packetWord {F : Vars (EndW →ₗ[ℝ] Song turf)}
    (hf : ∀ m : Hy Mono, Ev (m.depth ≤ turf.B) → ∀ i j : Hy (Fin 2),
      ResponseExec q W (F (WOp.single m (Matrix.single i j 1))))
    {Z : Var EndW} (cz : CompW (plan q) W Z) (d : Here W (Z.depth ≤ turf.B)) :
    ResponseExec q W (F Z) := by
  have n : Std TicketLvl turf.B := by upar
  refine packetEq (packetSum (n.map fun n => (Mono.box n).card)
    (fun m => F (WOp.single m (Z.coeff m))) ?_) ?_
  · intro m e
    refine packetEq (packetSum (S := Finset.univ) (.const _)
      (fun ij : Fin 2 × Fin 2 =>
        Z.coeff m ij.1 ij.2 • F (WOp.single m (Matrix.single ij.1 ij.2 1)))
      (fun ij _ => packetScale (hf m (e.mono Mono.mem_box.mp) _ _) ((cz.coeff m).entry _ _))) ?_
    exact here_all by
      simp only [← WOp.singleₗ_apply, ← map_smul, Matrix.smul_single, smul_eq_mul,
        mul_one, ← map_sum, Fintype.sum_prod_type, ← Matrix.matrix_eq_sum_single]
  · exact here_all by simp only [← map_sum, WOp.sum_box ¿d]

section

variable [Device] {p : Var ℤ}

lemma centeredSlot (h : ResponseExec q W (Song.shift cal.P p s))
    {t : Var ℝ} (ct : Comp (plan q) W (t - cal.time p)) :
    Comp (plan q) W (s.slots t) :=
  (h.slots ct).congr (here_all by simp [Song.slots,Calendar.time])

lemma centeredU (h : ResponseExec q W (Song.shift cal.P p s))
    {t : Var ℝ} (ct : Comp (plan q) W (t - cal.time p))
    {x : Var (V 3)} (cx : Comp (plan q) W x) (hx : Here W (x ∈ Ha.ki)) :
    Comp (plan q) W (s.u t x) :=
  (h.u ct cx hx).congr (here_all by simp [Song.u,Calendar.time])

end
end

section

variable [Device] [Scale] {p : Hy ℤ} (h : Huge TicketLvl hh⁻¹)

lemma twin_packet {t : Hy ℝ} (ok : Scale.Ok) (nt : NearTime (cal.time p) t)
    (s : Family (Bool → Song turf))
    (read : letI := Session.twin h; ResponseExec .high blank (Song.shift cal.P p (s side))) :
    HeardClose t (s false) (s true) := by
  let := Session.twin h
  have fee : (t - cal.time p) ≲[powb] 1 := by
    exact (nt.mono level_le_powb).trans (ok.L_sub.1.mono sub_le_powb)
  refine ⟨twin_get h (fun b => (s b).slots t) (centeredSlot read (twin_const_real h _ fee)),?_⟩
  intro x hx g
  apply twin_get h (fun b => (s b).u (x 0) (sp x))
  refine centeredU (t := x 0) (x := sp x) read (twin_const_real h _ ?_) (twin_const h _ ?_) (here_all
    (¡g).trans (by norm_num [Rcpu]))
  · simpa only [sub_add_sub_cancel] using (hx.mono level_le_powb).add fee
  · refine .of_le (.of_forall (norm_nonneg _)) (filter_all _ =>
      (norm_le_rad _).trans ((¡g).trans (by norm_num [Rcpu])))

end

variable [Device] [Bench] [Scope] [Venue] [Display] [Stock] [Annual] [Cusp.Engine] [Tracks]

def hit : Family (Plate → ℤ → EndW →ₗ[ℝ] Song turf) :=
  fun z p => byWord z ∘ₗ LinearMap.single ℝ (fun _ => EndW) p

namespace Receiver
variable [Scale] {z : Hy Plate} (r : Receiver z)

include r

lemma shift_response (p : Hy ℤ) {e l : Hy ℝ} {d : Hy Drive}
    (g : Ev ((take z).Load e l d)) :
    Ev ((take z).response (Drive.shift cal.P p d) =
      Song.shift cal.P p ((take z).response d)) := by
  obtain ⟨_,_,pw⟩ := r.power
  exact filter_all _ => by
    rw [← ¡(r.period)]
    exact ((¡pw).load ¡g).shift p

variable [DeviceOK]

lemma hit_bound {Z : Hy EndW} (d : Ev (Z.depth ≤ senseDepth))
    (c : ‖Z‖ ≲[sub] 1) (p : Hy ℤ) :
    (∀ t : Hy ℝ, Heard health t 0 (hit z p Z)) ∧
    Ev (hit z 0 Z = Song.shift cal.P p (hit z p Z)) := by
  let w : Hy (ℤ → EndW) := Pi.single p Z
  have dep : Short w := fun _ => filter_all _ => by
    simp only [w,Pi.single_apply]; split
    · exact (¡d)
    · simp
  have low (n : Hy ℤ) : ‖w n‖ ≲[sub] hh ^ (0 : ℝ) := by
    simp only [Real.rpow_zero]
    refine .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall ?_)) c
    intro
    simp only [w,Pi.single_apply]; split <;> simp
  obtain ⟨l,price,load⟩ := r.word_flat dep low
  have g : Ev ((take z).Load 0 l ((take z).wordDrive w)) :=
    load.mono fun h => .wordDrive .zero h
  constructor
  · exact fun t => r.on_load g (m := 0) (by upar) rating_flat (by intros; simpa using price)
  · filter_upwards [r.period,r.shift_response p g] with _ P e
    refine Eq.trans ?_ e
    rw [← show (take z).P = _ from P,drive_shift]
    have move : (fun n => w (n + p)) = Pi.single 0 Z := by
      funext n
      simp [w,Pi.single_apply]
    rw [move]
    rfl

end Receiver

omit [Device] [Cusp.Engine] in
lemma hit_cell [UIdx] (z : Plate) (m : Mono) (i j : Fin 2) :
    (take z).response (pageKick m i j turf (Scope.tape (ticket z))) =
      hit z 0 (WOp.single m (Matrix.single i j 1)) := by
  simp only [hit,byWord,pageKick,LinearMap.comp_apply,LinearMap.single_apply,Take.wordDrive_apply]
  congr 2
  funext n
  by_cases h : n = 0 <;> simp [h]

variable [DeviceOK] [Receptive] [Cal.Program] [Built] [TicketKick]

lemma hit_packet [Session] {q : Precision} {W : Work} {z : Var Plate}
    (a : ∀ [Point], Active W → AlivePlate z)
    (f : Trial.Feasible q W (actual z))
    {Z : Var EndW} (d : Here W (Z.depth ≤ senseDepth))
    (c : ∀ [Point], Active W → ‖Z‖ ≲[sub] 1)
    (cz : CompW (plan q) W Z) (p : Var ℤ) :
    ResponseExec q W (Song.shift cal.P p (hit z p Z)) := by
  refine packetEq (packetWord (F := hit z 0) ?_ cz ?_) ?_
  · exact fun m dep i j => packetEq (f.req.pulse m dep i j) (here_all hit_cell z m i j)
  · have g : Ev (senseDepth ≤ turf.B) := by upar
    exact here_all (¿d).trans ¡g
  · exact .of fun e => ((Receptive.now (a e)).hit_bound (d.ev e) (c e) p).2

variable [Playback] [Screen] [PlayKey] [ScreenOk] [AnnualOK] [ProgramOK]

lemma kick_close [Scale] {z z' : Hy Plate} (hz : AlivePlate z) (hz' : AlivePlate z')
    (e : Ev (cal.Adj z z')) (p : Hy ℤ) (t : Hy ℝ) (nt : NearTime (cal.time p) t)
    (Z : Hy EndW) (d : Ev (Z.depth ≤ senseDepth)) (c : ‖Z‖ ≲[sub] 1) :
    Ghost t (kick z p Z - kick z' p Z) := by
  have r := Receptive.now hz
  have r' := Receptive.now hz'
  have h := (r.hit_bound d c p).1 t
  have h' := (r'.hit_bound d c p).1 t
  refine ghost (k := health) hz hz' e r.toTone (filter_all _ => (¡r.roll).trans (¡r'.roll).symm)
    (fun m hm => ⟨_,_,h,h',?_,listened_wake (w := Pi.single p Z) r.toTone hm h.continuous,
      listened_wake (w := Pi.single p Z) r'.toTone hm h'.continuous⟩)
  let zs : Hy (Bool → Plate) := fun b => cond b z' z
  let huge := hz.year.huge_ticket
  refine twin_packet huge hz.ok nt (fun b => hit (zs b) p Z) ?_
  let := Session.twin huge
  refine hit_packet (Z := Z) (z := zs side) (fun _ => hz.atSide (p := zs) hz') (hz.feasible (p := zs) hz' e)
    (.of fun _ => d) (fun _ => c) ?_ p
  refine ⟨fun _ => (show Std YY senseDepth by upar).of_le d, fun m _ =>
    twin_const huge _ (.trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (Z.norm_coeff_le m)))
      (c.mono sub_le_powb))⟩

public theorem wakeOk [RatesOk] [Plant] [PureChannel] : WakeOk where
  past := by refine wake_at 0 ?_ ?_ ?_ ?_ rating_flat <;> upar
  flat := by refine wake_at 0 ?_ ?_ ?_ ?_ rating_flat <;> upar
  slope := by
    have g : Ev (healthLo ≤ Take.rating turf (900*A)) :=
      .of_forall (by
        intro; change S-1000-1000*A ≤ S-901-11*(900*A)/10
        omega)
    apply wake_at (900*A)
    · upar
    · upar
    · upar
    · upar
    · exact g
  steep := by apply wake_at B <;> upar
  pure hz := shadow_zero hz (Receptive.now hz).period
  close hz hz' e p t _ := kick_close hz hz' e p t

end
/-! ### Adjusting and reading (execution) -/
section

section

variable [Session] [Device] {q : Precision} {W : Work} {s : Vars (Song turf)}

lemma slide_jet [Point] (s : Family (Song turf)) (p : Hy ℤ)
    (h : ∀ t : Hy ℝ, Heard health t 0 s) (x : Hy (V 4)) :
    JetAt (plan q).poly 1 1 (Song.shift cal.P p s).u.uncurry x := by
  let v : Hy (V 4) := tx (cal.time p) 0
  have a := (h ((x+v) 0)).field (x+v) (by simp [Lim]; exact .zero)
  obtain ⟨c,j⟩ := Jet.zero_iff.mp (a.of_le (show Ev (1 ≤ health) by upar))
  have e : (fun [UIdx] => (Song.shift cal.P p s).u.uncurry) =
      (fun [UIdx] y => s.u.uncurry (y + v)) := by
    funext _ y
    change s.u (y 0 + cal.time p) (sp y) = s.u (y 0 + cal.time p) (sp y + 0)
    rw [add_zero]
  rw [e]
  exact ⟨c.mono fun h => h.comp x (contDiffAt_id.add contDiffAt_const),
    by simpa [jnorm_comp_add_right] using j.mono q.sub_le⟩

variable [Bench] [Scope] [Venue] [Display] [Stock] [Annual] [Cusp.Engine] [Tracks] [PeriodExec]

lemma centeredAdjust {z : Var Plate} (a : ∀ [Point], Active W → Receiver z) {p : Var ℤ}
    (h : ∀ {U : Work}, U ⊒[model] W → ResponseExec q U (Song.shift cal.P p s))
    (b : ∀ [Point], Active W → ∀ t : Hy ℝ, Heard health t 0 s)
    {t : Var ℝ} (ct : Comp (plan q) W (t - cal.time p))
    {x : Var (V 3)} (cx : Comp (plan q) W x) (hx : Here W (x ∈ Ha.ki)) :
    Comp (plan q) W ((rollT (ticket z)).adjust s.u t x) := by
  let g : Hy Ha.Roll := rollT generic
  by_cases ok : Std TicketLvl g ∧ Ev g.Valid ∧ Ev (g.T = cal.P)
  swap
  · refine Comp.zero.congr (.of fun e => (ok ?_).elim)
    let r := a e
    unfold g
    refine ⟨(r.roll_std.congr r.roll).mono (by decide),?_,?_⟩
    · exact filter_all _ => (¡r.roll) ▸ (¡r.roll_valid)
    · exact filter_all _ => (¡r.roll) ▸ (show (rollT (ticket z)).T = _ from ¡r.period)
  have c : Comp (plan q) W g.T := PeriodExec.period.congr (here_all (¡ok.2.2).symm)
  refine (ct.roll_adjust ok.1 ok.2.1 c (fun e y _ => slide_jet _ _ (b e) y) ?_
    ((h .rfl).u ct cx hx)).congr ?_
  · exact fun _ ref y cy hy => (h ref).u (cy.app 0)
      (show Comp _ _ (sp y) from .pi_fixed fun j => cy.app j.succ)
      (here_all (¿hy).trans (by norm_num))
  · refine .of fun e => ?_
    filter_upwards [(a e).roll,ok.2.1,ok.2.2] with _ r v P
    change g.adjust (fun u => s.u (u + p * cal.P)) _ _ = _
    rw [r,← P,v.adjust_shift,P]
    simp [Calendar.time,g]

end

section

variable [Session] [Device] {W : Work} {c t : Var ℝ} {p : Var ℤ} {x : Var (V 4)}

lemma recenter (o : ValidTime W c (cal.time p)) (h : Comp (plan .low) W (t - c)) :
    Comp (plan .low) W (t - cal.time p) := by
  simpa using h.sub o.comp

lemma offsetX (o : ValidTime W c (cal.time p)) (hx : ValidPoint W c x) :
    Comp (plan .low) W (x 0 - cal.time p) ∧ Comp (plan .low) W (sp x) ∧ Here W (sp x ∈ Ha.ki) :=
  ⟨recenter o (hx.comp.app 0),.pi_fixed (fun j => (hx.comp.app j.succ).congr (here_all sub_zero _)),
    here_all (¿hx.rad).trans (by norm_num)⟩

end

variable [Device] [Bench] [Scope] [Venue] [Display] [Stock] [Annual] [Cusp.Engine] [Tracks]
  [Playback] [Screen] [ScreenOk] [Plant]

section

variable [Scale] {z : Hy Plate} {s : Family (Song turf)} {v : Hy Low.Pair}

lemma listen_read (r : Receiver z) (l : Listened z Rcpu s v)
    {t : Hy ℝ} (h : Heard health t 0 s) :
    PairRead t 0 v ∧ Ev ((v.2 t).On (fun u => -1 ≤ u.gain (rates z).weight)) := by
  have := r.ok.fact
  obtain ⟨n,d,j⟩ := ScreenOk.read r.alive (.const 0) h.bright
  refine ⟨⟨?_,(j.of_le (by upar)).congr ?_,?_⟩,?_⟩
  · intro x hx e
    refine (l.jet r.toTone h (by upar) ?_ hx.inner.lt).of_le (by upar)
    exact .trans (.of_ev_eq (e.mono sub_eq_zero.mpr)) .zero
  · exact l.halo.mono fun e => Filter.Eventually.of_forall (congrFun e)
  · filter_upwards [l.halo,d] with _ e g
    rwa [e]
  · filter_upwards [l.halo,n,Plant.rates] with _ e n k
    rw [e,k]; exact n

end

variable [PeriodExec] [ScreenExec]

lemma listenExec [Session] {W : Work} {i p : Var ℤ} {bank : Hy Bool} {k : Hy ℕ}
    {s : Vars (Song turf)} {v : Var Low.Pair}
    (w : WriteHere W i bank k) (o : ValidTime W (start i) (cal.time p))
    (r : ∀ [Point], Active W → Receiver (cal.labelStack i))
    (b : ∀ [Point], Active W → ∀ t : Hy ℝ, Heard health t 0 s)
    (l : ∀ [Point], Active W → Listened (cal.labelStack i) Rcpu s v)
    (h : ∀ {U : Work}, U ⊒[model] W → ResponseExec .low U (Song.shift cal.P p s)) :
    PairExec W (start i) (cal.labelStack i) v := by
  refine ⟨⟨fun a t _ => (listen_read (r a) (l a) (b a t)).1.1,?_⟩,
    fun a t _ => (listen_read (r a) (l a) (b a t)).1,?_,
    fun a t _ => (listen_read (r a) (l a) (b a t)).2⟩
  · intro U e x hx
    obtain ⟨ct,cx,g⟩ := offsetX (o.mono e) hx
    refine (centeredAdjust (z := cal.labelStack i) (fun a => r (a.up e)) (fun f => h (f.trans e))
      (fun a => b (a.up e)) ct cx g).congr (.of fun a => ?_)
    exact filter_all _ =>
      ((¡(l (a.up e)).field) x ((¡(hx.rad.ev a)).trans (by norm_num [Rcpu]))).symm
  · intro U e t ht
    refine (ScreenExec.run (v := s.body) (w.mono e) ?_ t ht).congr
      (.of fun a => (l (a.up e)).halo.mono fun e => congrFun e.symm t)
    refine ⟨fun a t _ => (b (a.up e) t).bright,?_,fun f t ht =>
      centeredSlot (h (f.trans e)) (recenter (o.mono (f.trans e)) ht.comp)⟩
    intro _ f x hx
    obtain ⟨ct,cx,g⟩ := offsetX (o.mono (f.trans e)) hx
    exact centeredU (h (f.trans e)) ct cx g

public theorem kickExec [Receptive] [DeviceOK] [Cal.Program] [Built] [AnnualExec] [TicketKick] [PlayKey] :
    KickExec where
  run {_ W i _ _} w p Z q := by
    have r := w.plate
    have a [Point] (e : Active W) := Receptive.now (r.alive e)
    have b [Point] (e : Active W) := ((a e).hit_bound (q.depth.ev e) (q.cost e) p).1
    refine listenExec (s := hit (cal.labelStack i) p Z) w q.valid a b
      (fun e => Listened.of_eq (a e).toTone ?_ (b e 0).continuous) ?_
    · filter_upwards [PlayKey.eqn] with _ h
      change wake _ _ = _
      rw [h]; rfl
    · intro _ e
      exact hit_packet (r.mono e).alive (AnnualExec.feasible (r.mono e) Precision.low_enabled)
        (q.depth.mono e) (q.mono e).cost (q.mono e).comp p

end
/-! ### Forced response -/

def shove (c : ℝ) (f : Fld) : Ground (EAlg.Ten ℝ) := fun t => pipe f (t + c)

lemma local_shove {θ : Turf} {P c l : ℝ} (hp : 0 < P) {f : Fld} (hf : Packed f)
    (timed : ∀ x, f x ≠ 0 → x 0 - c ∈ Icc 0 (2*P))
    (high : Ground.Iso (θ.S + 2*θ.B) univ (pipe f) l) :
    LocalForce θ ((l+1)⁻¹ • shove c f) (2*P + 1) := by
  have per : (shove c f).Per univ := fun t _ => hf.per _ trivial
  have g : Ground.Iso (θ.S + 2*θ.B) univ (shove c f) l := by
    rw [← Ground.IsoOn_univ,Ground.IsoOn_iff] at high ⊢
    refine Gauge.cube_congr (Gauge.cube_translate high
      (show MapsTo (· + (c,(0:V 3))) _ _ from fun _ _ => ⟨trivial,trivial⟩)) ?_
    rintro ⟨t,x⟩ -
    exact congrArg (pipe f (t+c)) (add_zero _)
  refine ⟨fun t _ x n => congrArg ((l+1)⁻¹ • ·) (per _ trivial x n),
    Ground.Iso_valid.mono (Ground.Iso_valid.smul _ g) ?_,?_⟩
  · have := Ground.Iso_valid.nonneg g
    rw [abs_of_pos (by positivity)]
    refine le_trans (b := 1) ?_ (by rarith [hp])
    rw [← div_eq_inv_mul, div_le_one (by positivity)]
    exact le_add_of_nonneg_right zero_le_one
  · intro t ht
    have e : shove c f t = 0 := by
      funext x
      by_contra nz
      have h := timed (tx (t+c) x) nz
      simp only [tx_zero,add_sub_cancel_right] at h
      rw [abs_of_nonneg h.1] at ht
      rarith [ht,h.2]
    rw [Pi.smul_apply,e,smul_zero]

variable [Device] [Bench] [Scope] [Venue] [Display] [Stock] [Annual] [Cusp.Engine] [Tracks]

lemma Receiver.shove_song [Scale] {z : Hy Plate} (r : Receiver z)
    {f : Hy Fld} (hf : Ev (Packed f)) (p : Hy ℤ) :
    Ev ((take z).response (Drive.accel (shove (cal.time p) f)) =
      Song.shift cal.P p (onFuel (take z) f)) := by
  obtain ⟨_,_,pw⟩ := r.power
  filter_upwards [pw,r.period,hf] with _ h P g
  obtain ⟨_,b⟩ := (g.pulses h.golden.pos).exists
  obtain ⟨_,l⟩ := b.load
  have e := (h.load l).shift p
  rw [show (take z).P = _ from P] at e
  exact e

variable [DeviceOK] [Cal.Program] [Built] [TicketKick] [Receptive]

lemma fuel_packet [Session] {W : Work} (full : model.Full)
    {z : Var Plate} (a : ∀ [Point], Active W → AlivePlate z)
    (v : Trial.Feasible .high W (actual z))
    {p : Hy ℤ} {l : Hy ℝ} (cl : Comp (plan .high) W l)
    {f : Hy Fld} (hf : Ev (Packed f))
    (timed : Ev (∀ x, f x ≠ 0 → x 0 - cal.time p ∈ Icc 0 (2*cal.P)))
    (high : Ev (Ground.Iso (S+2*B) univ (pipe f) l)) :
    ResponseExec .high W (Song.shift cal.P p (onFuel (take z) f)) := by
  have loc : Ev (LocalForce turf ((l+1)⁻¹ • shove (cal.time p) f) (2*cal.P + 1)) :=
    filter_all _ => local_shove cal.P_pos ¡hf ¡timed ¡high
  refine packetEq (packetScale (v.req.force full _ (std_cal_P.map fun p => 2*p+1) loc)
    (cl.add .one)) (.of fun g => ?_)
  filter_upwards [(Receptive.now (a g)).shove_song hf p, high] with _ e h
  have := Ground.Iso_valid.nonneg h
  rw [map_smul,map_smul,smul_inv_smul₀ (by positivity)]
  exact e

variable [ProgramOK] [AnnualOK]

lemma shove_close [Scale] {z z' : Hy Plate} (hz : AlivePlate z) (hz' : AlivePlate z')
    (e : Ev (cal.Adj z z')) (p : Hy ℤ) (t : Hy ℝ) (nt : NearTime (cal.time p) t)
    {f : Hy Fld} (hf : Ev (Packed f))
    (timed : Ev (∀ x, f x ≠ 0 → x 0 - cal.time p ∈ Icc 0 (2*cal.P)))
    (j : ∀ x : Hy (V 4), Jet (S+2*B) 0 heavy f x) :
    HeardClose t (onFuel (take z) f) (onFuel (take z') f) := by
  obtain ⟨l,fee,g⟩ := whole hf hz.ok j
  let zs : Hy (Bool → Plate) := fun b => cond b z' z
  let huge := hz.year.huge_ticket
  refine twin_packet huge hz.ok nt (fun b => onFuel (take (zs b)) f) ?_
  let := Session.twin huge
  refine fuel_packet (z := zs side) (Session.twin_full huge)
    (fun _ => hz.atSide (p := zs) hz') (hz.feasible (p := zs) hz' e)
    (twin_const_real huge l ((fee.mono sub_le_powb).trans ?_)) hf timed g
  have s : Std YY (-heavy) := by upar
  have b : hh⁻¹ ^ (-heavy) ≲[powb] 1 := (hz.ok.huge.same_poly_rpow s).1
  refine .trans (.of_ev_eq (hz.ok.pos.mono fun h => ?_)) b
  rw [Real.inv_rpow h.le,Real.rpow_neg h.le,inv_inv]

variable [Playback] [Screen] [ScreenOk] [Connected] [Plant] [RatesOk] [ForceAPI]

public theorem fuelOk : FuelOk where
  bound hz hp _ _ sa c j t _ := (Receptive.now hz).fuel_bound hp sa c j t
  fade hz hp h t _ := (Receptive.now hz).fuel_remote hp h t
  close hz hz' e p t hp nt R h := by
    have r := Receptive.now hz
    have r' := Receptive.now hz'
    have := r.ok.fact
    refine ghost (k := health) hz hz' e r.toTone
      (filter_all _ => (¡r.roll).trans (¡r'.roll).symm) ?_
    intro m hm
    let f : Hy Fld := feed cal m {p} R
    have hf : Ev (Packed f) := filter_all _ => .feed ¡hm.good ¡h.1.1
    have j (x : Hy (V 4)) : Jet (S+1000) 0 0 f x :=
      ((Season.single hp).low hm h x).mono_cost (by upar)
    have c := r.heard_force (t := t) hf j
    have c' := r'.heard_force (t := t) hf j
    exact ⟨_,_,c,c',shove_close hz hz' e p t nt hf
      (.of_forall fun _ => feed_single _ _ _) ((Season.single hp).high hm h),
      Listened.fuel hz r.toTone r.isolated h.1.1 hm c.continuous,
      Listened.fuel hz' r'.toTone r'.isolated h.1.1 hm c'.continuous⟩

end

section
open SmoothBranching.Extensions

open Ultra Param Cal Stab Low Ha EAlg
open _root_.Set
open scoped Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

/-! ## Playing through the face

Here `tapeFace` is the scene actually used for playback (with the
scale circuits); at a station it is `sceneT`.
Use exact transport by adjustment. Also compare lens variation with
the one native to cusp playback; for this use spatial separation of
the footprint from senders.
-/
section

abbrev Fabric := Ground (Ten ℝ)

section

variable {D : Scene} {v w : Fabric} {d : ℝ} {t : ℝ} {x : V 3}
  (e : ∀ z, rad (sp z) < d → v.uncurry z = w.uncurry z)
include e

lemma spot {z : V 4} (h : rad (sp z) < d) :
    v.uncurry =ᶠ[𝓝 z] w.uncurry :=
  ((continuous_rad.comp continuous_sp).continuousAt.eventually (gt_mem_nhds h)).mono e

lemma through (u : Fabric) (h : rad x < d)
    (g : ∀ z ∈ D.sensors, rad (sp z) < d) :
    (D.denv u v t x,v.j2 t x) = (D.denv u w t x,w.j2 t x) := by
  refine Prod.ext ?_ ?_
  · refine congrFun (D.act_congr (orthodox.dsignalsξ_congr (fun _ _ => rfl) ?_ rfl)) _
    intro z hz
    rw [Ground.uncurry_j1,Ground.uncurry_j1]
    exact WJ.j1_congr (spot e (g z hz.2))
  · change v.j2.uncurry (tx t x) = w.j2.uncurry (tx t x)
    rw [Ground.uncurry_j2,Ground.uncurry_j2]
    exact WJ.j2_congr (spot e (by simpa))

end

variable [Cusp.Engine] {θ : Turf} {τ : Take θ} (g : τ.Golden)
include g

def tapeRoll (τ : Take θ) := τ.setup.roll τ.P
def tapeFace (τ : Take θ) := (tapeRoll τ).heart τ.setup τ.u

lemma spots : ∀ z ∈ (tapeFace τ).sensors, rad (sp z) < 0.120 := by
  rintro z (h | h)
  · exact g.studio.setup.supp (.inl h)
  · exact lt_of_le_of_lt ((tapeRoll τ).footprint_recv h) (by norm_num)

lemma heart_resid :
    (tapeFace τ).F τ.u = τ.scene.F τ.u :=
  (g.studio.setup.periodic.roll_valid.heart_F g.studio.setup.periodic.roll_span.symm τ.u).trans
    (congrArg (·.F τ.u) g.shrink.symm)

def varLin (D : Scene) (u m : Fabric) (y : V 4) :=
  fderiv ℝ Reduced.form.lin ((D.state u).uncurry y)
    ((D.denv u m).uncurry y,m.j2.uncurry y)

lemma heart_congr {m v : Fabric} {d : ℝ} (hd : 0.120 ≤ d)
    (c : ContDiff ℝ 2 m.uncurry)
    (e : ∀ z, rad (sp z) < d → v.uncurry z = ((tapeRoll τ).adjust m).uncurry z)
    {y : V 4} (hy : rad (sp y) < d) (hx : sp y ∈ ki) :
    ((tapeFace τ).dF τ.u v).uncurry y = (τ.scene.dF τ.u m).uncurry y ∧
    varLin (tapeFace τ) τ.u v y = varLin τ.scene τ.u m y := by
  have p := g.studio.setup.periodic
  obtain ⟨_,_,h⟩ := g.studio.setup.timed
  have good := g.studio.good (y 0) _ hx
  have k := through e τ.u (t := y 0) hy (fun z hz => (spots g z hz).trans_le hd)
  have a (n : ℤ) : (tapeRoll τ).Audible m n :=
    fun _ _ => c.continuous.continuousAt
  constructor
  · refine (congrArg (fderiv ℝ Reduced.form.resid (((tapeFace τ).state τ.u).uncurry y)) k).trans ?_
    rw [g.shrink]
    exact p.roll_valid.adjust_dF p.roll_span.symm h g.studio.setup.no_alloc (a _) c.contDiffAt good
  · refine (congrArg (fderiv ℝ Reduced.form.lin (((tapeFace τ).state τ.u).uncurry y)) k).trans ?_
    rw [g.shrink]
    exact p.roll_valid.adjust_dlin p.roll_span.symm h g.studio.setup.no_alloc (a _) c.contDiffAt good

omit g [Cusp.Engine] in
lemma base_eye (y : V 4) :
    τ.setup.shrink.envBase.uncurry y = τ.tip.env y := by
  unfold Scene.envBase Cusp.Input.env
  refine Prod.ext (congrFun (Ground.uncurry_j1 τ.tip.s) y) (Prod.ext ?_ rfl)
  change τ.setup.shrink.paint.dell.j1.uncurry y = _
  rw [Ground.uncurry_j1]
  change WJ.j1 (fun _ => (Pi.single 0 (2 * -1) : V 4)) y = _
  simp [WJ.j1]
  funext i; simp [grad,pd]

lemma lens_shift (s : Song θ) {y : V 4}
    (hy : sp y ∈ τ.tip.footprint τ.cut (y 0)) :
    varLin τ.scene τ.u s.u =ᶠ[𝓝 y] τ.tip.dlc s.tip := by
  obtain ⟨l,n,_⟩ := g.foot _ trivial _ hy
  have c : sp y ∈ cube := by
    simpa [cube] using ((norm_le_rad (sp y)).trans l.le).trans (by norm_num : (0.12 : ℝ) ≤ 1/2)
  have h : y ∉ τ.scene.senders := by
    rw [g.shrink, Setup.shrink_senders]
    simpa only [tx_sp] using (fun e => n (.inr e))
  have a : (τ.scene.env τ.u).uncurry =ᶠ[𝓝 y] τ.tip.env := by
    refine (orthodox.env_outside τ.u c h).trans ?_
    rw [g.shrink]
    exact Filter.Eventually.of_forall base_eye
  have b : (τ.scene.denv τ.u s.u).uncurry =ᶠ[𝓝 y] 0 :=
    eventually_zero_of_notMem_footprint c
      (fun e => h (orthodox.denvξ_subset _ _ _ _ e))
  filter_upwards [a,b] with z a b
  change fderiv ℝ Reduced.form.lin ((τ.scene.env τ.u).uncurry z, τ.u.j2.uncurry z)
    ((τ.scene.denv τ.u s.u).uncurry z, s.u.j2.uncurry z) = _
  rw [a,b,Ground.uncurry_j2,Ground.uncurry_j2,Cusp.Input.dlc,Song.tip_s]
  simp only [Ground.uncurry,WJ.j1,Pi.zero_apply]
  have he : grad (Ground.uncurry (0 : Ground PDE.Ein.Settings)) z = 0 :=
    by change grad (fun _ => (0 : PDE.Ein.Settings)) z = _; funext i; simp [grad,pd]
  rw [he]
  rfl

lemma face_lin {s : Song θ} {v : Fabric} {d : ℝ} (hd : 0.120 ≤ d)
    (c : ContDiff ℝ 2 s.u.uncurry)
    (e : ∀ z, rad (sp z) < d → v.uncurry z = ((tapeRoll τ).adjust s.u).uncurry z)
    {y : V 4} (hy : sp y ∈ τ.tip.footprint τ.cut (y 0)) :
    varLin (tapeFace τ) τ.u v =ᶠ[𝓝 y] τ.tip.dlc s.tip := by
  refine .trans ?_ (lens_shift g s hy)
  filter_upwards [(continuous_rad.comp continuous_sp).continuousAt.eventually
    (gt_mem_nhds (g.foot _ trivial _ hy).1)] with z l
  exact (heart_congr g hd c e (l.trans_le ((by norm_num : (0.12 : ℝ) ≤ 0.120).trans hd)) (l.le.trans (by norm_num))).2

def loss (τ : Take θ) (m : Fabric) : Fld := Ground.uncurry (τ.damp.op τ.k m)

lemma face_eqn {s : Song θ} {v : Fabric} {d : ℝ} (hd : 0.120 ≤ d)
    (c : ContDiff ℝ 2 s.u.uncurry)
    (e : ∀ z, rad (sp z) < d → v.uncurry z = ((tapeRoll τ).adjust s.u).uncurry z)
    (h : τ.TuneOn true univ s) {y : V 4} (hy : rad (sp y) < d) (hx : sp y ∈ ki) :
    ((tapeFace τ).F τ.u).uncurry y + ((tapeFace τ).dF τ.u v).uncurry y - s.force.uncurry y =
      -(loss τ τ.u y + loss τ s.u y) := by
  rw [heart_resid g,(heart_congr g hd c e hy hx).1]
  have a : (τ.scene.F τ.u).uncurry y + loss τ τ.u y = 0 := g.eqn _ hx
  have b : (τ.scene.dF τ.u s.u).uncurry y + loss τ s.u y = s.force.uncurry y :=
    h.eqn _ trivial hx
  rw [← b,eq_neg_iff_add_eq_zero.mpr a]
  abel

end
/-! ### Erasing damping

Only a value estimate needed, from deep but sub-crown orders of
available jets. Implicit constants in the operator estimates can
be taken standard at the budgeted level.
-/
section

section

variable [Bench] [Scope] (tk : Station) (v : Fld)

lemma dlinT_scene :
    dlinT tk v = varLin (sceneT tk) (Scope.u tk) (Ground.curry v) := by
  unfold dlinT dstateT
  rw [stateT_scene,show WJ.j2 v = (Ground.curry v).j2.uncurry by simp]
  rfl

end

open Ground
section

variable [Ground.RegAPI] [He.DampAPI]

def Dims (d : He.Damp) (n : ℕ) (C : ℝ) : Prop :=
  ∀ u : Fabric, u.Per univ → u.Class 1 univ → ∀ r : ℝ, Iso (n+6) univ u r →
    ∀ k y, ‖Ground.uncurry (d.op k u) y‖ ≤ C * |k⁻¹|^(n:ℝ) * r

lemma dims {P : ℝ} (pos : 0 < P) {d : He.Damp} (g : d.Good P) (n : ℕ) :
    ∃ C, Dims d n C := by
  obtain ⟨a,_,f⟩ := Iso_tri (E := Ten ℝ) (n+5)
  obtain ⟨b,_,h⟩ := (g.est pos (d.real (I := SymIx))).ws_gain le_rfl (Nat.cast_nonneg (α := ℝ) n) 0
  obtain ⟨c,_,j⟩ := WS_rg (E := Ten ℝ) 2
  refine ⟨c*b*a,fun u p l r e k y => ?_⟩
  have t := f e p
  have u' := h k (Tri_ws t (by push_cast; apply le_of_eq; ring) (by omega))
    (WS_dt (Tri_ws t (by push_cast; apply le_of_eq; ring) (by omega)) l .univ)
  norm_num at j
  rw [d.op_eq]; refine (RgOn_eval (j u') (mem_univ (y 0)) (mem_univ (sp y))).trans ?_
  apply le_of_eq; ring

end

variable [Scale] [Device] [Bench] [Scope] [Venue] [Display] [Stock] [Annual] [Cusp.Engine] [Tracks]

@[upar_def] def depth : Hy ℕ := S/2

namespace Receiver
open scoped Ultra.Grow
variable {z : Hy Plate} (r : Receiver z)

lemma erase [Ground.RegAPI] [He.DampAPI] (r : Receiver z)
    {m : Hy Fabric} (p : Ev (m.Per univ)) (j : ∀ y : Hy (V 4), Jet health 0 0 m.uncurry y)
    (y : Hy (V 4)) :
    ‖loss (take z) m y‖ ≲[sub] hh ^ (4*b*S) := by
  have fee : |(take z).k⁻¹| ^ (depth:ℝ) ≲[sub] hh ^ (4*b*S) := by
    have sp : Std YY (fun [UIdx] => (depth:ℝ)) := by upar
    have m : Ev (0 < (take z).k) := r.k_pos
    have h := r.ok.pos
    have i : |(take z).k⁻¹| ≲[sub] hh ^ bStar := by
      have e : Ev (hh ^ (-bStar) = (hh ^ bStar)⁻¹) := h.mono fun h => Real.rpow_neg h.le _
      have a := h.mono fun h => Real.rpow_pos_of_pos h bStar
      ugrow [a,e,m,r.gain,level_le_sub]
    refine (i.rpow sub_powers sp (by upar) (h.mono fun _ => by positivity)).trans ?_
    refine .trans (.of_ev_eq (h.mono fun h => (Real.rpow_mul h.le bStar _).symm)) ?_
    exact r.ok.rpow_le (by upar)

  obtain ⟨C,sc,dim⟩ := (r.damp.map₂ (show Std YY depth by upar) Dims).ev_exists.mp
    (r.golden.mono fun h => dims h.pos h.studio.damp _)
  have jets (y : Hy (V 4)) : JetAt sub (depth+6) 1 m.uncurry y := by
    simpa using Jet.zero_iff.mp ((j y).of_le (show Ev (depth+6 ≤ health) by upar))
  have cd : Ev (m.Class (depth+6) univ) := ev_forall.mpr fun t => ev_imp.mpr fun _ =>
    ev_forall.mpr fun x => (jets _).cd
  obtain ⟨l,cl,pos,k⟩ := slack (jnorm (depth+6) m.uncurry) (fun _ => 1)
    (fun y => ⟨.of_forall zero_le_one,(jets y).bound⟩)
  simp only [mul_one] at k
  refine .trans (.of_le (.of_forall (norm_nonneg _)) ?_)
    (((sc.level_bound.mono level_le_sub).mul_left fee).mul_right cl)
  filter_upwards [p,dim,cd,pos,k] with _ p dim cd pos k
  exact dim m p (cd.of_le (by omega)) l ((Iso_jnorm_iff .univ cd).mpr ⟨pos.le,fun x _ => k x⟩) _ _

lemma carpet (r : Receiver z) (y : Hy (V 4)) :
    Jet health 0 0 (take z).u.uncurry y := by
  obtain ⟨C,c,h⟩ := r.power
  refine Jet.zero_iff.mpr ⟨?_,?_⟩
  · exact filter_all _ => ((¡h).u_cd.of_le ¡rating_flat).at (show y 0 ∈ univ from trivial)
  · simp only [Real.rpow_zero]
    exact .trans (.of_le (.of_forall (jnorm_nonneg ..))
      (filter_all _ => (jnorm_mono ¡rating_flat).trans ((¡h).u_bound _)))
        (c.level_bound.mono level_le_sub)

end Receiver

namespace Record
variable [Playback] [Screen] {z : Hy Plate} {x : Hy (V 4)} {R : Hy Fld} {bk : Hy Book}
  {s : Family (Song turf)} (r : Record z bk R x s)
include r

lemma field (y : Hy (V 4)) : Jet health 0 0 s.u.uncurry y := by
  have := r.ok.fact
  exact ((r.heard (y 0)).field y (by simp [Lim]; exact .zero)).mono_cost (by upar)

lemma cd : Ev (ContDiff ℝ 2 s.u.uncurry) := by
  have c : Ev (∀ y, ContDiffAt ℝ 2 s.u.uncurry y) := ev_forall.mpr fun y =>
    filter_all _ => (¡(r.field y).cd).of_le (by exact_mod_cast ¡(show Ev (2 ≤ health) by upar))
  exact c.mono contDiff_iff_contDiffAt.mpr

lemma accel [RegAPI] [He.DampAPI] (hx : InCh x) :
    ‖accelT (ticket z) x + daccelT (ticket z) (play z R bk).1 x - R x‖ ≲[sub] hh ^ (4*b*S) := by
  obtain ⟨d,hd,h,l⟩ := r.listen
  have e : Ev (accelT (ticket z) x + daccelT (ticket z) (play z R bk).1 x - R x =
      -(loss (take z) (take z).u x + loss (take z) s.u x)) := by
    filter_upwards [r.golden,r.tune,r.signal,r.cd,l.field,h x (.refl _),hd,hx.inner.lt] with
      _ g t e c f h d b
    rw [accelT_scene,daccelT_scene,← e]
    exact face_eqn g ((by norm_num : (0.120:ℝ) ≤ 0.132).trans d.le) c
      (fun y h => by simpa using! f y h.le) t h (b.le.trans (by norm_num [Rcpu]))
  have a := r.erase (r.golden.mono (·.per)) r.carpet x
  have b := r.erase (r.tune.mono (·.per)) r.field x
  exact .trans (.of_le (.of_forall (norm_nonneg _)) (e.mono fun e => by
    rw [e,norm_neg]; exact norm_add_le ..)) (a.add b)

end Record

end
section

variable [Device] [Bench] [Scope] [Venue] [Display] [Stock] [Annual] [Cusp.Engine] [Tracks]
  [Playback] [Screen] [Ground.RegAPI]

public theorem bookLaw [DatesOk] [DeviceOK] [Receptive] [ScreenOk] [PlayKey] [Connected]
    [ForceAPI] [He.DampAPI] : BookLaw where
  accel hc h g _ _ x hx nt := by
    obtain ⟨s,r⟩ := (Receptive.now (DatesOk.focus_alive hc)).record hc h g hx nt
    exact r.accel hx

end
/-! ### The cusp split, with the listening correction absorbed in the soft part -/
section

open Ground

section

variable [RegAPI]

def SoftSlice (n : ℕ) (C : ℝ) : Prop :=
  ∀ (T : Set ℝ) (u : Fabric) (r : ℝ), Wave ((n+1 : ℕ)+2) T u r → ∀ y : V 4, y 0 ∈ T →
    ContinuousAt u.uncurry y ∧ ContDiffAt ℝ n (fun w => u.uncurry (tx (y 0) w)) (sp y) ∧
      jnorm n (fun w => u.uncurry (tx (y 0) w)) (sp y) ≤ C*r

lemma soft_slice (n : ℕ) : ∃ C, SoftSlice n C := by
  obtain ⟨C,_,h⟩ := WS_rg (E := Ten ℝ) (n+1)
  refine ⟨C,fun T u r g y t => ?_⟩
  obtain ⟨c,l,_⟩ := Wave_iff.mp g
  have k := RgOn_apply (h l) t
  simp only [Ground.uncurry_tx]
  exact ⟨(c.at t).continuousAt,(cube_contDiffOn k isOpen_univ).contDiffAt Filter.univ_mem,
    cube_jnorm k isOpen_univ trivial⟩

end

@[upar_def] def polish : Hy ℕ := S+B+B/2
@[upar_def] def tilt : Hy ℝ := -(3*b*B)

variable [Device] [Bench] [Scope] [Venue] [Display] [Stock] [Annual] [Cusp.Engine] [Tracks]
  [Playback] [Screen]

def back : Family (Plate → Song turf → Fabric) :=
  fun z s => (take z).rem + (take z).drem s

namespace Record

variable [Scale] {z : Hy Plate} {x : Hy (V 4)} {R : Hy Fld} {bk : Hy Book}
  {s : Family (Song turf)} (r : Record z bk R x s)
include r

lemma polish_wave :
    ∃ m : Hy ℝ, m ≲[sub] hh ^ tilt ∧
      Ev (∀ p, Wave ((polish+1 : ℕ)+2) ((take z).span p) (back z s) m) := by
  obtain ⟨C,c,h⟩ := r.power
  obtain ⟨l,p,u⟩ := r.crown
  have t : 1 ≲[sub] hh ^ tilt := by
    simpa using r.ok.rpow_le (a := 0) (b := tilt) (by upar)
  refine ⟨C+l,((c.level_bound.mono level_le_sub).trans t).add (p.trans (r.ok.rpow_le (by upar))),?_⟩
  have a : Ev (((polish+1 : ℕ) : ℝ)+2 ≤ turf.crown) := by unfold Turf.crown; upar
  have b : Ev (((polish+1 : ℕ) : ℝ)+2 ≤ turf.S + 1.8*turf.B) := by upar
  filter_upwards [h,u,a,b] with _ g w a b p
  exact Wave_valid.add (Wave_of_le (Wave_mono g.image.2.2 (subset_univ _)) a)
    (Wave_of_le (w p) b)

lemma polish_slice [RegAPI] (y : Hy (V 4)) :
    Ev (ContinuousAt (back z s).uncurry y) ∧
      Jet polish 0 tilt (fun w => (back z s).uncurry (tx (y 0) w)) (sp y) := by
  obtain ⟨D,d,f⟩ := ((show Std YY polish by upar).map SoftSlice).ev_exists.mp
    (.of_forall (soft_slice polish))
  obtain ⟨m,p,h⟩ := r.polish_wave
  have g := ev_and.mp ((f.and (h.and (r.span (y 0)))).mono
    fun ⟨f,h,t⟩ => f _ _ _ (h _) y t)
  obtain ⟨c,j⟩ := ev_and.mp g.2
  exact ⟨g.1,Jet.zero_iff.mpr ⟨c,(Budget.Bound.of_le (.of_forall (jnorm_nonneg ..)) j).trans
    ((d.level_bound.mono level_le_sub).mul_left p)⟩⟩

lemma polish_veil (y : Hy (V 4)) :
    let f : Hy Fld := veil (rollT (ticket z)) s.u
    Ev (ContinuousAt f y) ∧ Jet polish 0 tilt (fun w => f (tx (y 0) w)) (sp y) := by
  have := r.ok.fact
  have j := ((r.heard (y 0)).veil_jet r.toTone (.const 0) (x := y)
    (by simp [Lim]; exact .zero)).mono_cost (show Ev (tilt ≤ A - 90) by upar)
  exact ⟨j.cd.mono (·.continuousAt),(Jet.const j.val).congr (.of_forall (by
    intro
    apply Filter.Eventually.of_forall
    intro w
    simp [veil,Roll.adjust,Ground.uncurry]))⟩

lemma cast_at [RegAPI] :
    CastAt z bk (play z R bk) x s
      ((back z s).uncurry - veil (rollT (ticket z)) s.u) := by
  have := r.ok.fact
  obtain ⟨d,p,h,l⟩ := r.listen
  refine ⟨r.tune,r.rates,r.tape,?_,fun t => (r.heard t).bright,l.halo,?_,?_,?_,?_⟩
  · have e : Ev (turf.gain ≤ 0.001) := by unfold Turf.gain; upar
    exact (r.spool.and e).mono fun ⟨⟨_,p,_,h⟩,e⟩ => ⟨_,p,_,Cusp.tape_mono h p le_rfl e⟩
  · filter_upwards [p,l.field,r.golden,r.cd] with _ p f g c y hy
    rw [dlinT_scene]
    exact face_lin g ((by norm_num : (0.120:ℝ) ≤ 0.132).trans p.le) c
      (fun y h => by simpa using! f y h.le) hy
  · intro y hy
    filter_upwards [h y hy,l.field] with _ e f
    rw [f _ e.le]
    change (take z).u.uncurry y + _ = _
    simp only [back,Take.rem,Take.drem_apply,veil,Pi.sub_apply,
      Ground.uncurry_apply,Pi.add_apply]
    abel
  · intro y _
    exact ((r.polish_slice y).1.and (r.polish_veil y).1).mono fun ⟨a,b⟩ => a.sub b
  · exact fun y _ => (r.polish_slice y).2.sub (r.polish_veil y).2

end Record

public theorem makeCast [DatesOk] [DeviceOK] [Receptive] [ScreenOk] [PlayKey] [Connected]
    [ForceAPI] [RegAPI] : Cast where
  atPoint hc h g hx nt := by
    obtain ⟨s,r⟩ := (Receptive.now (DatesOk.focus_alive hc)).record hc h g hx nt
    exact ⟨s,_,r.cast_at⟩

end

/-! ## Pure-mode Ward identity

For a pure tone the indicial symmetry constructs a solution.
This plays in a very high gain class, not in general exactly zero;
the cusp result even certifies high spatial regularity of that
variation, allowing the mid test for echo uniqueness. Then our
explicit solution has to be the playback. Its field becomes
exactly zero in the chamber *after* scale adjustment.

We first look after the canonical field part of that solution.
-/

open Ground

/-- The pure scale field on all space; `coat` canonicalizes on the chamber. -/
def raw (c : ℝ) : Fabric := fun _ _ => c • Reduced.scale
def coat (c : ℝ) : Fabric := fun t => canonI (raw c t)

lemma raw_cd (c : ℝ) (n : ℕ) : (raw c).Class n univ :=
  fun _ _ _ => contDiffAt_const

lemma coat_dt (c : ℝ) : (coat c).dt = 0 := by
  funext t x
  exact deriv_const t (coat c t x)

structure Coats (c : ℝ) : Prop where
  Smooth : ∀ n, (coat c).Class n univ
  Per : (coat c).Per univ
  fits : shopI.FitsOn univ (coat c)
  agree (t) : EqOn (coat c t) (raw c t) ki

lemma coats [PanelAPI] (c : ℝ) : Coats c := by
  have b (n : ℕ) : (Iso n univ).mem (raw c) :=
    ⟨_,(Iso_jnorm_iff .univ (raw_cd c n)).mpr ⟨norm_nonneg (c • Reduced.scale),fun x _ => (jnorm_const ..).le⟩⟩
  have p (n : ℕ) := PanelAPI.projectsI.iso (k := n) (b _) (fun _ _ _ _ => rfl)
  obtain ⟨_,per,a,f⟩ := p 1
  refine ⟨fun n => ?_,per,fun t h => ?_,fun t => a _ trivial⟩
  · obtain ⟨_,k⟩ := (p (n+1)).1
    exact Iso_class k isOpen_univ
  · rw [coat_dt]
    exact ⟨⟨f _ h,fun _ e => e.elim⟩,⟨map_zero _,fun _ e => e.elim⟩⟩

lemma fabric_slice {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Ground E} (h : u.Class n univ) (t : ℝ) :
    ContDiff ℝ n (u t) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  simpa [Function.comp_def] using
    (h t trivial x).comp x (show ContDiffAt ℝ n (tx t) x from contDiffAt_const.tx contDiffAt_id)

lemma Coats.jet {c : ℝ} (h : Coats c) (t : ℝ) :
    EqOn ((coat c).j2 t) ((raw c).j2 t) ki := by
  change EqOn _ _ {x | rad x ≤ 0.133}
  rw [← closure_rad_lt (by norm_num)]
  refine Set.EqOn.closure ?_ (fabric_slice (h.Smooth (0+2)).j2 _).continuous
    (fabric_slice (raw_cd c (0+2)).j2 _).continuous
  intro x hx
  change (coat c).j2.uncurry (tx t x) = (raw c).j2.uncurry (tx t x)
  rw [uncurry_j2,uncurry_j2]
  apply WJ.j2_congr
  exact spot (v := coat c) (w := raw c) (fun _ (e : _ < 0.133) => h.agree _ e.le) (by simpa using hx)

variable [Cusp.Engine] {θ : Turf} {τ : Take θ} (g : τ.Golden)
include g

lemma mute_raw (c : ℝ) :
    (tapeRoll τ).adjust (raw c) = 0 :=
  g.studio.setup.periodic.roll_valid.adjust_const_scale c

lemma free_raw (c t : ℝ) {x} (hx : x ∈ ki) :
    τ.scene.dF τ.u (raw c) t x = 0 := by
  refine (heart_congr g (m := raw c) (v := 0) (d := 1) (y := tx t x)
    (by norm_num) contDiff_const (fun _ _ => by rw [mute_raw g])
    (by simpa using lt_of_le_of_lt (show rad x ≤ 0.133 from hx) (by norm_num : (0.133:ℝ)<1))
    (by simpa)).1.symm.trans ?_
  let D := tapeFace τ
  change fderiv ℝ Reduced.form.resid _ (D.denv τ.u 0 t x,(0 : Fabric).j2 t x) = _
  have d : D.denv τ.u 0 = 0 := orthodox.denv_zero ..
  have e := j2_add_at (u := (0 : Fabric)) (v := 0) (t := t) (x := x)
    contDiffAt_const contDiffAt_const
  simp only [add_zero,left_eq_add] at e
  rw [d,e]
  exact map_zero _

lemma Coats.free {c : ℝ} (h : Coats c) (t : ℝ) {x} (hx : x ∈ ki) :
    τ.scene.dF τ.u (coat c) t x = 0 := by
  have d : τ.scene.denv τ.u (coat c) t x = τ.scene.denv τ.u (raw c) t x := by
    refine congrFun (τ.scene.act_congr (orthodox.dsignalsξ_congr (fun _ _ => rfl) ?_ rfl)) _
    intro z hz
    have a := hz.2
    rw [g.shrink,Setup.shrink_sensors] at a
    have b : sp z ∈ ki := (g.studio.setup.supp (.inl a)).le.trans (by norm_num : (0.120:ℝ) ≤ 0.133)
    exact congrArg Prod.fst (h.jet _ b)
  rw [← free_raw g c t hx]
  exact congrArg (fderiv ℝ Reduced.form.resid _) (Prod.ext d (h.jet _ hx))

lemma Coats.mute {c : ℝ} (h : Coats c) (t : ℝ) {x} (hx : x ∈ ki) :
    (tapeRoll τ).adjust (coat c) t x = 0 := by
  have a : (tapeRoll τ).listen (coat c) = (tapeRoll τ).listen (raw c) := funext fun _ =>
    g.studio.setup.periodic.roll_valid.listen_congr
      (fun _ hz => h.agree _ (hz.2.trans (by norm_num)))
  trans (tapeRoll τ).adjust (raw c) t x
  · rw [Roll.adjust,Roll.adjust,h.agree t hx,a]
  rw [mute_raw g]; rfl

lemma Coats.eqn [He.DampAPI] {c : ℝ} (h : Coats c) (t : ℝ) {x} (hx : x ∈ ki) :
    τ.dF (coat c) t x = 0 := by
  have p := h.Per t trivial
  have a : τ.damp.step τ.k (coat c t, 0) = 0 := by
    refine (g.studio.damp.est g.pos τ.damp.real).kills _ p (fun _ _ => rfl)
      (by simpa using fabric_slice (h.Smooth 1) t) continuous_const
      (a := c • Reduced.scale) ?_ (b := 0) (fun _ _ => rfl)
    intro y hy
    obtain ⟨k,u⟩ := exists_grid_cube y
    have e := g.studio.pad ⟨subset_closure (fun n => hy ((g.studio.damp.pc y k).symm.trans n)),u⟩
    rw [← p y k]
    exact h.agree _ ((show _ < (0.120:ℝ) from e).le.trans (by norm_num))
  rw [Take.dF,Pi.add_apply,Pi.add_apply,h.free g t hx,zero_add,
    τ.damp.op_eq,coat_dt,He.Damp.paint,He.Damp.run_apply]
  simp [a]

open Micro

omit g [Cusp.Engine] in
lemma polished_tor [Ground.RegAPI] {n : ℕ} {s : ℝ}
    {f : V 3 → Ten ℝ} (p : TPer f) (h : ContDiff ℝ (n+1 : ℕ) f) (e : s ≤ n) :
    (torGauge (sob s)).mem f := by
  let u : Fabric := fun _ => f
  have a : u.Class (n+1) (Icc 0 1) := fun _ _ _ =>
    (h.contDiffAt.comp _ contDiffAt_id.sp)
  obtain ⟨_,j⟩ := a.iso_compact (fun _ _ => p) (.Icc zero_lt_one) isCompact_Icc
  obtain ⟨_,_,i⟩ := Iso_tri (E := Ten ℝ) n
  exact ⟨_,Tri_apply (Tri_of_le (i j (fun _ _ => p)) e le_rfl) (left_mem_Icc.mpr zero_le_one)⟩

def Tall (θ : Turf) (u : Fabric) : Prop :=
  ∀ t, ContDiff ℝ (θ.S + 10^6 * θ.B : ℕ) (u t) ∧
    ContDiff ℝ (θ.S + 10^6 * θ.B : ℕ) (u.dt t)

lemma polish_echo [Cusp.EmitAPI] [Ground.RegAPI] {s : Song θ} {c : ℝ}
    (h : Coats c) (e : s.u = coat c) (j : Tall θ (τ.dcusp s)) :
    (Phase.gauge θ.mid).mem ((τ.drem s).pair 0) := by
  have p : (τ.drem s).Per univ := by
    rw [τ.drem_apply,e]
    have d : (τ.dcusp s).Per univ := (Cusp.EmitAPI.foot g.valid g.pos g.reg.toWell
      s.tip (fun _ => τ.tape) s.tape).2.per
    exact fun _ t x i => congrArg₂ (· - · : Ten ℝ → Ten ℝ → Ten ℝ) (h.Per _ t x i) (d _ t x i)
  have q : TPer ((τ.drem s).dt 0) := fun x i =>
    congrArg (fun f : ℝ → Ten ℝ => deriv f 0) (funext fun _ => p _ trivial x i)
  have a : Tall θ (τ.drem s) := by
    rw [τ.drem_apply,e]
    have d : (coat c - τ.dcusp s).dt = -(τ.dcusp s).dt :=
      funext fun t => funext fun x => deriv_const_sub (coat c t x)
    intro t
    rw [d]
    exact ⟨(fabric_slice (h.Smooth _) _).sub (j t).1,(j t).2.neg⟩
  have m : θ.S+60+1 ≤ θ.S+10^6*θ.B := by upar at g.valid.tower
  obtain ⟨_,b⟩ := polished_tor (p 0 trivial) ((a 0).1.of_le (Nat.cast_le.mpr m))
    (s := θ.mid) (by unfold Turf.mid; upar at g.valid.tower)
  obtain ⟨_,d⟩ := polished_tor q ((a 0).2.of_le (Nat.cast_le.mpr m))
    (s := θ.mid-1) (by unfold Turf.mid; upar at g.valid.tower)
  exact ⟨_,TorBall.mono b (le_max_left ..),TorBall.mono d (le_max_right ..)⟩

open Weyl

lemma tape_motion : τ.tip.Motion univ := by
  have e : 2 ≤ θ.xt/20 := by unfold Turf.xt; upar at g.valid.tower
  exact ⟨g.reg.baseReg,g.law,fun t h => (g.slots t h).of_le (by exact_mod_cast e)⟩

lemma Coats.germ {c : ℝ} (h : Coats c) (t : ℝ) :
    ∀ᶠ y in 𝓝 (τ.tip.tip t), (coat c).uncurry y = c • Reduced.scale := by
  have e : sp (τ.tip.tip t) ∈ τ.tip.footprint τ.cut t :=
    ⟨0,Metric.mem_closedBall_self g.reg.pos.le,(sp_tx ..).symm⟩
  exact spot (v := coat c) (w := raw c)
    (fun _ l => h.agree _ (l.le.trans (by norm_num))) (g.foot _ trivial _ e).1

omit g [Cusp.Engine] in
lemma coat_shift {c z : ℝ} (e : c ≠ 0 → z = 1) (P t : ℝ) :
    coat c (t+P) = z • coat c t := by
  by_cases h : c = 0
  · have r : raw c = 0 := by funext _ _; simp [raw,h]
    simp [coat,r]
  rw [e h,one_smul]; rfl

variable {m : Mono} {d : Fin 4} (color : Hue.Clear θ.a m d)
include color

lemma tone_load :
    Take.Slope θ (toneGain τ.rates m) ∧
    τ.WordLoad (toneGain τ.rates m) 1 (τ.score (toneWord m d)) := by
  have r : τ.rates.Valid θ.a := g.reg.bright.valid
  obtain ⟨l,u⟩ := tone_gain color r
  refine ⟨⟨le_trans ?_ l,u.trans ?_⟩,⟨?_,?_⟩⟩
  · upar at g.valid.tower
  · upar at g.valid.tower
  · intro p; rw [Take.score_apply,move_tone color r]
    exact (WOp.depth_smul ..).trans ((tone_depth color (by upar at g.valid.tower)).trans
      (by upar at g.valid.tower))
  · intro p; rw [Take.score_apply,move_tone color r,norm_smul,norm_toneWord]
    simp [Take.amp]

variable [Cusp.LocatorAPI] [Cusp.PureAPI] [PanelAPI] [He.DampAPI]
  [Cusp.EmitAPI] [RegAPI] [Tracks]

lemma cancel_tone {C : ℝ} (p : τ.Power C) (mom : Mom θ.B τ.tape) :
    Cancellation τ (tapeRoll τ) (toneWord m d) := by
  have a := tape_motion g
  obtain ⟨c,e,k⟩ := Cusp.PureAPI.pure g.valid a
    ⟨a.lamp g.valid,g.pos,g.periodic,g.damped⟩ g.reg.toWell color
  have h := coats c
  obtain ⟨q,mo,sh,hi,j⟩ := k _ (h.Smooth _) (coat_shift e τ.P) (h.germ g)
  let s : Song θ := .mk (τ.wordDrive (τ.score (toneWord m d))) (.mk (coat c) q)
  have echo : hum τ (toneWord m d) = s := by
    obtain ⟨sl,load⟩ := tone_load g color
    refine p.echo sl load s rfl ?_ ?_ (polish_echo g h rfl ?_)
    · exact ⟨h.Smooth _,h.Per,h.fits,mo.qclass,mo.dlaw,
        fun t _ x hx => h.eqn g t hx⟩
    · refine Song.ext (shift_tone τ color g.reg.bright.valid) ?_
      change Body.mk (fun t => coat c (t + (1:ℤ) * τ.P)) (fun t => q (t + (1:ℤ) * τ.P)) = _
      simp only [Int.cast_one,one_mul]
      exact congrArg (fun x : Cusp.Input θ => (x.u,x.q)) sh
    · obtain ⟨R,r,t⟩ := g.tape
      exact j R r _ t mom
  constructor
  · rw [echo]
    funext x
    have r : (tapeRoll τ).Valid := g.studio.setup.periodic.roll_valid
    change confine ((tapeRoll τ).adjustLinear (coat c)) x = 0
    rw [confine_apply,r.adjustLinear_eq (fun _ z _ =>
      ((h.Smooth 1).at (mem_univ (z 0))).continuousAt)]
    split
    · exact h.mute g _ (le_trans ‹_ ≤ Rcpu› (by norm_num [Rcpu]))
    · rfl
  · rw [echo]; rfl
  · intro t; rw [echo]; exact hi _ (Cusp.deep g.valid) false t

omit color g in
public theorem clear [Bench] [Scope] [Venue] [Display] [Stock] [Annual] [Device]
    [Cal.Program] [Built] [Reel] [Page.Alphabet] [ReelOK] [AnnualOK]
    [Receptive] : PureChannel where
  clear {_} {z} hz := by
    have prof : Ev (∀ i < Reel.len, Mom turf.B (Reel.prof i)) := ev_forall.mpr fun _ =>
      ev_imp.mpr fun hi => (ReelOK.band hi).mono fun ⟨_,⟨_,_,h⟩,_,p,a⟩ => a.mom h p _
    have mom : Ev (Mom turf.B (take z).tape) := by
      filter_upwards [prof,ReelOK.tape (AnnualOK.late z)] with _ j e
      change Mom _ (Scope.tape (factory (actual z).req))
      rw [e]
      exact mom_sum fun i hi => (j _ (Finset.mem_range.mp hi)).smul _
    obtain ⟨_,_,h⟩ := (Receptive.now hz).power
    filter_upwards [mom,h,show Ev (1 ≤ turf.a) by upar] with _ mom p ha
    exact ClearTake.of_tone _ _ ha (fun t => p.golden.reg.ok t trivial)
      (fun _ _ h => cancel_tone p.golden h p mom)

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Play.wakeOk SmoothBranching.CPU.Play.kickExec SmoothBranching.CPU.Play.fuelOk
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Play.bookLaw SmoothBranching.CPU.Play.makeCast
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Play.clear

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Play
