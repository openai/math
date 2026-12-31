module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Play.Mask
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.CPUPlayPower
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationParams
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.ExecVerifyAccess
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.TrialTwin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabRegAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX

/-!
# Station playback bounds

Here we take inputs at alive plates and pass to power and
regularity estimates for ordinary Song responses.

* Fix the station (`Receiver`), get the stock invariants and rates.
* Use the exponential estimates from `Power`. Obtain
  cost estimates on playback under word and acceleration loads;
  in particular the `WakeAt` test (`wake_at`).
* Use `Mask` to read locally. Use retarded support to the past
  of an input force segment, and negative slope to its future,
  for its distant decay (`fuel_remote`). No particular truncation
  radius needed to use the estimate.
* Thus `Record`: at an alive point under a book load there is a
  suitable song representing playback. Apart from local field
  estimates, high spatial regularity of its remainder is available.
  This is where higher force cost is used.

So far, no comparison between stations is required in these
load estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Play

set_option autoImplicit false

public section
noncomputable section
open scoped RealArith Ultra.Grow Ultra.UPar

section

open Ultra Param Cal Stab Low SmoothBranching.Frame Ultra.Frame Weyl Feas
open Set
open scoped Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

lemma rating_flat : Ev (health ≤ Take.rating turf 0) := .of_forall (by
  intro
  change S - 1000 ≤ S - 901 - 0
  omega)

variable [Device] [Bench] [Scope] [Venue] [Display] [Stock] [Annual]
  [Cusp.Engine] [Tracks]

structure Receiver [Scale] (z : Hy Plate) : Prop extends Tone z where
  period : Ev ((take z).P = cal.P)
  power : ∃ C : Hy ℝ, Std YY C ∧ Ev ((take z).Power C)
  damp : Std YY (take z).damp
  gain : (take z).k ≐[Budget.level YY] hh ^ (-bStar)
  k_pos : Ev (0 < (take z).k)
  roll : Ev (rollT (ticket z) = rollT generic)
  valid : Ev ((take z).rates.Valid invHalf)
  alive : AlivePlate z

class Receptive : Prop where
  now [Scale] {z : Hy Plate} : AlivePlate z → Receiver z

section

variable [Cal.Program] [Built] [AnnualOK] [DeviceOK]
  [PowerChannel] [StockOK] [StockParams]

theorem receptive : Receptive where
  now {_ z} hz := by
    have p := StockParams.ticket _ hz.live.tiny
    obtain ⟨C,sc,h⟩ := PowerChannel.now
    have ac : Ev ((take z).Power C) := h _ hz.live.tiny
    have roll : Ev (rollT (ticket z) = rollT generic) := by
      filter_upwards [p.scene,p.period,StockParams.standard.period] with _ s e g
      unfold rollT
      change Scope.scene (ticket z) = _ at s
      change Scope.P (ticket z) = _ at e
      rw [s,e,g]
    refine ⟨⟨(StockOK.std_generic.map _).congr (roll.mono Eq.symm),?_⟩,
      ?_,⟨C,sc,ac⟩,(StockOK.std_generic.map _).congr (p.damp.mono Eq.symm),
      ?_,?_,roll,p.valid,hz⟩
    · exact ac.mono fun h => h.golden.studio.periodic.setup.roll_valid
    · exact (p.period.and cal_P).mono fun h => h.1.trans h.2.symm
    · have e : Ev ((take z).k = (actual z).req.h ^ (-bStar)) := p.k
      ugrow [e,hz.live.h_rpow (.const (-bStar))]
    · filter_upwards [p.k,hz.live.h_pos] with _ e hp
      exact e.symm ▸ Real.rpow_pos_of_pos hp _

end
end
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Play.receptive

section

open Ultra Param Cal Stab Low SmoothBranching.Frame Ultra.Frame Weyl Feas
open Set
open scoped Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

section

variable [Device] [Bench] [Scope] [Stock] [Annual] [Cal.Program] [Built] [AnnualOK]
  [Playback] [Plant] [StockOK] [StockParams]

private lemma tacts [Scale] {z : Hy Plate} (hz : AlivePlate z) :
    Ev ((rates z).Valid invHalf) ∧ Ev (|(rates z).κ⁻¹ - S| ≤ 10) ∧ Lim ‖rates z‖ := by
  have p := StockParams.ticket _ hz.live.tiny
  have v : Ev ((rates z).Valid invHalf) := by
    filter_upwards [Plant.rates,p.valid] with _ e v
    rw [e]
    exact v
  have ω : Std YY (rates z).ω :=
    (StockOK.std_generic.map (fun g => (Scope.rates g).ω)).congr (by
      filter_upwards [Plant.rates,p.spin] with _ e g
      rw [e]; exact g.symm)
  have speed : Ev (|(rates z).κ⁻¹ - S| ≤ 10) := by
    have h : Ev (|(rates z).κ⁻¹ + 1/2 - Splan| < (S : ℝ)⁻¹) := by
      filter_upwards [Plant.rates,p.s_plan] with _ e g
      rw [e]; exact g
    simp only [abs_lt,abs_le] at h ⊢
    upar [h]
  refine ⟨v,speed,?_⟩
  have large : Ev (1 ≤ (rates z).κ⁻¹) := by upar [speed.mono abs_le.mp]
  refine .trans (.of_le (.of_forall (norm_nonneg _)) ?_)
    ((ω.map fun w => max 1 ‖w‖).level_bound)
  filter_upwards [v,large] with _ v l
  have e := (one_le_inv₀ v.κ_pos).mp l
  have vb : ‖(rates z).b‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    rw [Real.norm_of_nonneg (v.b_pos i).le, ← v.κ_mul_α]
    exact (mul_le_of_le_one_left (v.α_pos i).le e).trans ((v.α_small i).le.trans (by norm_num))
  rw [Prod.norm_def, Prod.norm_def]
  have vk : ‖(rates z).κ‖ ≤ 1 := by rwa [Real.norm_of_nonneg v.κ_pos.le]
  exact max_le (vk.trans (le_max_left ..)) (max_le_max vb le_rfl)

variable [DeviceOK] [ProgramOK] [TicketAccess]

theorem ratesOk : RatesOk where
  valid hz := (tacts hz).1
  bound hz := (tacts hz).2.2
  speed hz := (tacts hz).2.1
  close {_ z z'} hz hz' e := by
    let p : Hy (Bool → Plate) := fun b => cond b z' z
    apply twin_get hz.year.huge_ticket (fun b => rates (p b))
    let := Session.twin hz.year.huge_ticket
    refine (hz.feasible (p := p) hz' e).req.rates.congr (here_iff.mpr fun _ =>
      Plant.rates.mono fun h => (congrFun h _).symm)

omit [StockOK] [StockParams] [AnnualOK] [DeviceOK] [ProgramOK] in
theorem ratesExec [AnnualExec] : RatesExec where
  run hz :=
    (AnnualExec.feasible hz (p := .low) (by intro h; cases h)).req.rates.congr
      (here_iff.mpr fun _ => Plant.rates.mono fun h => (congrFun h _).symm)

end

end
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Play.ratesOk SmoothBranching.CPU.Play.ratesExec

section

open Ultra Param Cal Stab Low SmoothBranching.Frame Ultra.Frame Weyl Feas
open Set
open scoped Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

variable [Device] [Bench] [Scope] [Venue] [Display] [Stock] [Annual] [Cusp.Engine] [Tracks] [Scale]

namespace Receiver

variable {z : Hy Plate} (r : Receiver z)
include r

lemma golden : Ev ((take z).Golden) :=
  let ⟨_,_,p⟩ := r.power; p.mono fun h => h.golden

lemma ok : Scale.Ok := r.alive.ok

lemma span (t : Hy ℝ) : Ev (t ∈ (take z).span (cal.cycle t)) := by
  refine r.period.mono fun e => ?_
  unfold Stab.Take.span
  rw [e]
  obtain ⟨l,u⟩ := cal.cycle_eq_iff.mp (Eq.refl (cal.cycle t))
  simp only [Calendar.time,Int.cast_add,Int.cast_one] at l u
  constructor <;> rarith [cal.P_pos,l,u]

variable [DeviceOK]

lemma offset {t : Hy ℝ} {p : Hy ℤ} (h : Ev (t ∈ (take z).span p)) :
    Lim (cal.time p - t) := by
  refine .trans (.of_abs_le ?_) ((std_cal_P.map (fun p => 2*p)).level_bound)
  refine (r.period.and h).mono fun ⟨e,l,g⟩ => ?_
  rw [e] at l g
  unfold Calendar.time
  rw [abs_of_pos (mul_pos (by norm_num) cal.P_pos)]
  exact abs_le.mpr ⟨by rarith [g],by rarith [l,cal.P_pos]⟩

variable {t u a e l : Hy ℝ} {s : Family (Song turf)} {d : Hy Drive} {k m : Hy ℕ}

lemma heard (play : Ev ((take z).PlaysBack e l d s))
    (range : Ev (m ≤ turf.B ∧ e ≤ m)) (km : Ev (k ≤ Take.rating turf m))
    (pay : ∀ p : Hy ℤ, Lim (cal.time p - t) → (take z).amp e l p ≲[sub] hh ^ a) :
    Heard k t a s := by
  have := r.ok.fact
  have b : Ev (brightOrder ≤ Take.rating turf m) := by upar [range]
  have c : Ev (brightOrder ≤ Take.lead turf) := by upar
  have field (x : Hy (V 4)) : Ev (ContDiffAt ℝ (Take.rating turf m) s.u.uncurry x) :=
    (play.and range).mono fun ⟨p,h,g⟩ => by
      simpa using p.u_cd h g (x 0) trivial (sp x)
  have now (v : Hy ℝ) (h : Lim (v - t)) : Lim (cal.time (cal.cycle v) - t) := by
    simpa only [sub_add_sub_cancel] using (r.offset (r.span v)).add h
  have jet (x : Hy (V 4)) (hx : Lim (x 0 - t)) :
      Jet (Take.rating turf m) 0 a s.u.uncurry x :=
    Jet.zero_iff.mpr ⟨field x,.trans (.of_le (.of_forall (jnorm_nonneg ..))
      ((play.and (range.and (r.span (x 0)))).mono fun ⟨p,⟨h,g⟩,f⟩ => p.u_bound h g _ f))
        (pay _ (now _ hx))⟩
  refine ⟨?_,⟨?_,?_,fun x hx => (jet x hx).of_le b⟩,fun x hx => (jet x hx).of_le km⟩
  · exact (ev_forall.mpr field).mono fun h =>
      continuous_iff_continuousAt.mpr fun x => (h x).continuousAt
  · exact (play.and c).mono fun ⟨p,h⟩ => p.slots_cd.of_le (by exact_mod_cast h)
  · exact fun u hu => .trans (.of_le (.of_forall (jnorm_nonneg ..))
      ((play.and (c.and (r.span u))).mono fun ⟨p,h,g⟩ =>
        (jnorm_mono h).trans (p.slots_bound _ g))) (pay _ (now u hu))

lemma on_load (load : Ev ((take z).Load e l d))
    (range : Ev (m ≤ turf.B ∧ e ≤ m)) (km : Ev (k ≤ Take.rating turf m))
    (pay : ∀ p : Hy ℤ, Lim (cal.time p - t) → (take z).amp e l p ≲[sub] hh ^ a) :
    Heard k t a ((take z).response d) := by
  obtain ⟨_,sc,c⟩ := r.power
  refine r.heard ((c.and load).mono fun ⟨c,h⟩ => c.load h) range km fun p hp => ?_
  simp only [Take.amp_mul]
  ugrow [sc.level_bound, level_le_sub,pay p hp]

end Receiver

end

section
open Ultra Param Cal Stab Low SmoothBranching.Frame Ultra.Frame Weyl Feas
open Set
open scoped Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

variable [Scale]

lemma slack {E : Hy Type} [∀ [UIdx], Nonempty E] (f g : Family (E → ℝ))
    (h : ∀ x : Family E, Ev (0 ≤ g x) ∧ f x ≲[sub] g x) :
    ∃ C : Hy ℝ, C ≲[sub] 1 ∧ Ev (0 < C) ∧ Ev (∀ x, f x ≤ C * g x) := by
  obtain ⟨C,hc,p,s⟩ := sub.uniform (fun _ => True) f g (fun x _ => (h x).2)
  exact ⟨C,by ugrow [hc],p,ev_forall'.mpr fun x =>
    (s.and (h x).1).mono fun ⟨s,n⟩ =>
      (le_abs_self _).trans (by simpa only [abs_of_nonneg n] using s x trivial)⟩

omit [Scale] in
lemma soft_exp {x : Hy ℝ} (h : Lim x) : Lim (Real.exp x) := by
  obtain ⟨C,⟨D,sd,d⟩,_,c⟩ := h
  exact .trans (.of_le (.of_forall (Real.exp_pos _).le)
    ((d.and c).mono fun ⟨d,c⟩ => Real.exp_le_exp.mpr <|
      (le_abs_self _).trans <| (by simpa using c : |x| ≤ C).trans ((le_abs_self _).trans d)))
        (sd.map Real.exp).level_bound

variable [Device] [Playback]

lemma slope_cost [RatesOk] {z : Hy Plate} (hz : AlivePlate z)
    {e t : Hy ℝ} (he : Lim e) (ht : Lim t) :
    Lim (Real.exp (e*(rates z).κ*t)) := by
  have k : Lim (rates z).κ := .trans (.of_abs_le (.of_forall (by
    intro; rw [abs_norm]; exact norm_fst_le (rates z)))) (RatesOk.bound hz)
  apply soft_exp
  unfold Lim at *
  ugrow [he,ht,k]

/-- Budget in coordinates centered at `t`, with level C, converted
to the global slope convention. -/
@[expose] def level : Hy (Plate → ℝ → ℝ → ℝ → ℝ) :=
  fun z e t C => C * Real.exp (e*(rates z).κ*(-t))

variable [Bench] [Scope] [Venue] [Display] [Stock] [Annual] [Cusp.Engine] [Tracks]

namespace Receiver

variable [Plant] {z : Hy Plate} (r : Receiver z)
include r

omit [Scale] [Device] [Cusp.Engine] [Tracks] r in
lemma rates_eq : Ev ((take z).rates = rates z) := Plant.rates.mono fun h => (congrFun h _).symm

lemma amp_eq (e t C : Hy ℝ) :
    Ev (∀ p, (take z).amp e (level z e t C) p =
      C * Real.exp (e * (rates z).κ * (cal.time p - t))) :=
  (r.period.and (rates_eq (z := z))).mono fun ⟨P,k⟩ p => by
    rw [Take.amp,level,P,k,mul_assoc,← Real.exp_add]
    unfold Calendar.time
    ring_nf

variable {e l a t : Hy ℝ}

lemma amp_flat [RatesOk] (he : Lim e) (h : l ≲[sub] hh ^ a)
    (p : Hy ℤ) (hp : Lim (cal.time p - t)) :
    (take z).amp e (level z e t l) p ≲[sub] hh ^ a := by
  have c := (slope_cost r.alive he hp).mono level_le_sub
  exact .trans (.of_ev_eq ((r.amp_eq _ _ _).mono fun h => h p))
    (by simpa using h.mul c)

end Receiver

namespace Receiver

variable {z : Hy Plate} (r : Receiver z)
  {w : Hy (ℤ → EndW)} (hw : Short w) {t a e : Hy ℝ}

include r hw

omit [Playback] [Device] [Cusp.Engine] [Tracks] r in
lemma word_load (l : Hy ℝ) (hp : Ev (0 ≤ l))
    (h : ∀ p : Hy ℤ, ‖w p‖ ≲[sub] (take z).amp e l p) :
    ∃ C : Hy ℝ, C ≲[sub] 1 ∧ Ev ((take z).WordLoad e (C*l) w) := by
  obtain ⟨C,c,_,s⟩ := slack (fun p => ‖w p‖) ((take z).amp e l)
    (fun p => ⟨hp.mono Take.amp_nonneg, h p⟩)
  have depth : Ev (∀ p, (w p).depth ≤ turf.B) :=
    ev_forall.mpr fun p => by upar [hw p]
  exact ⟨C,c,(depth.and s).mono fun ⟨d,s⟩ =>
    ⟨d,fun p => by rw [Take.amp_mul]; exact s _⟩⟩

omit [Playback] in
lemma word_flat (h : ∀ p : Hy ℤ, ‖w p‖ ≲[sub] hh ^ a) :
    ∃ C : Hy ℝ, C ≲[sub] hh ^ a ∧ Ev ((take z).WordLoad 0 C w) := by
  obtain ⟨C,c,v⟩ := word_load (z := z) hw (e := 0) (hh ^ a)
    (r.ok.pos.mono fun _ => by positivity) (fun p => by simpa using h p)
  exact ⟨_, c.mul_left (.refl _), v⟩

lemma hear_word [Plant] [RatesOk] [DeviceOK] {m k : Hy ℕ}
    (slope : Ev (Take.Slope turf e)) (se : Lim e)
    (range : Ev (m ≤ turf.B ∧ e ≤ m)) (km : Ev (k ≤ Take.rating turf m))
    (h : ∀ p : Hy ℤ, ‖w p‖ ≲[sub] hh ^ a * Real.exp (e*(rates z).κ*(cal.time p - t))) :
    Heard k t a (byWord z w) := by
  obtain ⟨C,c,u⟩ := word_load (z := z) hw (e := e) (level z e t (hh ^ a))
    (r.ok.pos.mono fun _ => by unfold level; positivity)
    (fun p => (h p).trans (.of_ev_eq ((r.amp_eq _ _ _).mono fun h => (h p).symm)))
  refine r.on_load ((slope.and u).mono fun ⟨g,u⟩ => .wordDrive g u) range km fun p hp => ?_
  simpa only [Take.amp_mul] using c.mul_left (r.amp_flat se (l := hh ^ a) (.refl _) p hp)

end Receiver

variable [Screen] [PlayKey]

omit [Scale] [Device] [Cusp.Engine] in
lemma listened_wake {z : Hy Plate} {m : Hy Mask} {w : Hy (ℤ → EndW)}
    (tone : Tone z) (hm : Fitting m)
    (c : Ev (Continuous (byWord z w).u.uncurry)) :
    Listened z m.core (byWord z w) (wake z w) := by
  have v : Ev (wake z w = listen z (byWord z w)) := PlayKey.eqn.mono fun h => by rw [h]; rfl
  obtain ⟨field,halo⟩ := Listened.of_eq tone v c
  exact ⟨(field.and hm.good).mono fun ⟨f,g⟩ x h => f x (h.trans g.cap),halo⟩

omit [Scale] in
theorem wake_at [ScreenOk] [RatesOk] [Plant] [DeviceOK] [Receptive]
    {k : Hy ℕ} {e : Hy ℝ}
    (m : Hy ℕ) (sk : Std YY k) (slope : Ev (e ≥ -(turf.α ^ 9) ∧ e ≤ turf.B)) (se : Std YY e)
    (range : Ev (m ≤ turf.B ∧ e ≤ m)) (km : Ev (k ≤ Take.rating turf m)) :
    WakeAt k e := by
  intro _ z t a w hz _ sa hw h
  have := hz.ok.fact
  have r := Receptive.now hz
  have B := r.hear_word hw slope se.level_bound range km h
  exact observed hz r.toTone sk sa fun _ hm =>
    ⟨_,B,listened_wake r.toTone hm B.continuous⟩

end

section
open Ultra Param Cal Stab Low SmoothBranching.Frame Ultra.Frame Weyl Feas
open Set
open scoped Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
open scoped ContDiff

section

variable {f : Fld} (hf : Packed f)
include hf

lemma Packed.iso_bound {l : ℝ} {k : ℕ} (hl : 0 ≤ l) (h : ∀ x, jnorm k f x ≤ l) :
    Ground.Iso k univ (pipe f) l :=
  (Ground.Iso_jnorm_iff .univ (fun _ _ _ => (hf.cd k).contDiffAt)).mpr
    ⟨hl,fun x _ => by rw [uncurry_pipe]; exact h x⟩

variable {θ : Turf} {τ : Take θ} {p : ℤ}
lemma Packed.pulse (zero : ∀ x : V 4, x 0 ≤ p * τ.P → f x = 0) :
    τ.Pulse p (pipe f) where
  per := hf.per
  iso := let ⟨l,n,h⟩ := hf.jnorm_bound (θ.S + 1000); ⟨l,hf.iso_bound n h⟩
  zero t h := funext fun x => zero (tx t x) (by simpa)

lemma Packed.pulses (pos : 0 < τ.P) :
    ∀ᶠ j : ℤ in Filter.atBot, τ.Pulse j (pipe f) := by
  obtain ⟨B,hB⟩ := hf.compact
  obtain ⟨q,l⟩ := exists_int_lt (-B / τ.P)
  filter_upwards [Filter.eventually_le_atBot q] with j hj
  refine hf.pulse fun x hx => hB x ?_
  rw [lt_abs]
  have u : (j:ℝ) < -B / τ.P := lt_of_le_of_lt (by exact_mod_cast hj) l
  right
  rarith [hx,(lt_div_iff₀ pos).mp u]

omit hf
variable [Tracks] [Cusp.Engine] {C : ℝ} (h : τ.Power C)
include h

lemma power_response (q : τ.Pulse p (pipe f)) :
    Continuous (onFuel τ f).u.uncurry := by
  obtain ⟨_,l⟩ := q.load
  have c := (h.load l).u_cd (Nat.zero_le _) (by simp)
  exact continuous_iff_continuousAt.mpr fun x =>
    (c.at (show x 0 ∈ univ from trivial)).continuousAt

lemma power_iso : Isolation τ where
  disk hf hg r e := by
    obtain ⟨_,a,b⟩ := ((hf.pulses h.golden.pos).and (hg.pulses h.golden.pos)).exists
    obtain ⟨u,s⟩ := h.disk a b _ r (fun t x hx => e (tx t x) (by simpa))
    exact ⟨s,fun x hx => u (x 0) (sp x) hx,(power_response h a).sub (power_response h b)⟩

end

variable [Scale]

lemma whole {f : Hy Fld} (hf : Ev (Packed f)) (ok : Scale.Ok)
    {k : Hy ℕ} {a : Hy ℝ} (j : ∀ x : Hy (V 4), Jet k 0 a f x) :
    ∃ l : Hy ℝ, l ≲[sub] hh ^ a ∧ Ev (Ground.Iso k univ (pipe f) l) := by
  obtain ⟨C,c,pos,b⟩ := slack (jnorm k f) (fun _ => hh ^ a)
    (fun x => ⟨ok.pos.mono fun _ => by positivity,(Jet.zero_iff.mp (j x)).bound⟩)
  exact ⟨_,c.mul_left (.refl _), by
    filter_upwards [hf,pos,b,ok.pos] with _ h p b _
    exact h.iso_bound (by positivity) b⟩

variable [Device] [Bench] [Scope] [Venue] [Display] [Stock] [Annual] [Cusp.Engine] [Tracks]

namespace Receiver

variable {z : Hy Plate} (r : Receiver z)
    {a t : Hy ℝ} {f : Hy Fld}

include r

lemma isolated : Ev (Isolation (take z)) :=
  let ⟨_,_,p⟩ := r.power; p.mono power_iso

variable [DeviceOK]
  (hf : Ev (Packed f)) (j : ∀ x : Hy (V 4), Jet (S + 1000) 0 a f x)

include hf j

lemma heard_force : Heard health t a (onFuel (take z) f) := by
  obtain ⟨l,c,p⟩ := whole hf r.ok j
  refine r.on_load ((hf.and p).mono fun ⟨f,p⟩ => .accel .zero f.per (.flat _ p))
    (m := 0) (by upar) rating_flat fun p _ => ?_
  simpa

end Receiver

end

section
open Ultra Param Cal Stab Low SmoothBranching.Frame Ultra.Frame Weyl Feas
open Set
open scoped Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
open scoped ContDiff

/-! ## Remote fuel fades -/

section
variable {θ : Turf} {τ : Take θ} {f : Fld} {d e l : ℝ}

lemma slope_fee (he : e * τ.rates.κ ≤ 0) (pos : 0 < τ.P)
    (hf : Packed f) (late : ∀ x, d - τ.P < x 0 → f x = 0)
    {k : ℕ} (flat : Ground.Iso k univ (pipe f) l) :
    τ.Fee k e (l * Real.exp (e * τ.rates.κ * (-d))) (pipe f) := by
  have n := Ground.Iso_valid.nonneg flat
  intro p
  rcases le_or_gt ((p : ℝ)*τ.P) d with h|h
  · refine Ground.Iso_valid.mono (Ground.Iso_mono flat (subset_univ _)) ?_
    rw [Take.amp,mul_assoc, ← Real.exp_add, ← mul_add]
    exact le_mul_of_one_le_right n (Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos he (by rarith [h])))
  · refine (Ground.Iso_jnorm_iff (.Icc (by rarith [pos])) (fun _ _ _ => (hf.cd k).contDiffAt)).mpr
      ⟨Take.amp_nonneg (by positivity),fun x hx => ?_⟩
    have g : d - τ.P < x 0 := lt_of_lt_of_le (by rarith [h]) hx.1
    have z : f =ᶠ[𝓝 x] 0 :=
      ((continuous_apply 0).continuousAt.eventually (lt_mem_nhds g)).mono late
    rw [uncurry_pipe,jnorm_congr z,jnorm_zero_fun]
    exact Take.amp_nonneg (by positivity)

end

variable [Scale]

omit [Scale] in
lemma above {s t : Hy ℝ} {U : Hy ℝ}
    (n : ¬ s ≲[Budget.level YY] U) (u : Ev (0 ≤ s)) (h : t ≲[Budget.level YY] U) :
    Ev (t < s) := by
  ugrow [show U ≺[Budget.level YY] s from n,u,h]

variable [Device]

lemma ghost_all (ok : Scale.Ok) {t : Hy ℝ} {v : Hy Low.Pair}
    (h : ∀ a : Hy ℝ, Std YY a → Observed health t a v) : Ghost t v :=
  ⟨fun x hx e => ok.negl_iff.mpr (fun a sa => ((h a sa).fld x hx e).val),
   ok.negl_iff.mpr (fun a sa => (h a sa).ind.val)⟩

variable [Bench] [Scope] [Venue] [Display] [Stock] [Annual] [Cusp.Engine] [Tracks]

namespace Receiver

variable {z : Hy Plate} (r : Receiver z)
    {t : Hy ℝ} {p : Hy ℤ} {f : Hy Fld}
    (hf : Ev (Packed f))
    (j : ∀ x : Hy (V 4), Jet (S + 1000) 0 A f x)
    (timed : Ev (∀ x, f x ≠ 0 → x 0 - cal.time p ∈ Icc 0 (2*cal.P)))

include r hf timed

omit j in
lemma pulse_force : Ev ((take z).Pulse (p-1) (pipe f)) :=
  (hf.and (r.period.and timed)).mono fun ⟨f,P,t⟩ =>
    f.pulse fun x hx => by
      rw [P,Int.cast_sub,Int.cast_one] at hx
      by_contra n
      have := (t x n).1
      unfold Calendar.time at this
      rarith [cal.P_pos,hx,this]

variable [DeviceOK]

include j

lemma before_all (early : Ev (t ≤ cal.time p)) (far : ¬ Lim (cal.time p - t))
    (a : Hy ℝ) : Heard health t a (onFuel (take z) f) := by
  have := r.ok.fact
  let s : Family (Song turf) := onFuel (take z) f
  have h := r.heard_force (t := t) hf j
  obtain ⟨_,_,pw⟩ := r.power
  have slice : Ev (∀ v ≤ cal.time p - cal.P, s.u v = 0 ∧ s.slots v = 0) :=
    (r.period.and (pw.and (r.pulse_force hf timed))).mono fun ⟨P,pw,h⟩ v l =>
      pw.early h v (by rw [P,Int.cast_sub,Int.cast_one,sub_mul,one_mul]; exact l)
  have past (u : Hy ℝ) (hu : Lim (u - t)) : Ev (u < cal.time p - cal.P) := by
    have lim : Lim (u - t + cal.P) := by
      exact hu.add std_cal_P.level_bound
    upar [above far (by upar [early]) lim]
  have fld (k : Hy ℕ) (x : Hy (V 4)) (hx : Lim (x 0 - t)) : Jet k 0 a s.u.uncurry x :=
    Jet.zero.congr ((slice.and (past _ hx)).mono fun ⟨z,l⟩ =>
      ((continuous_apply 0).continuousAt.eventually (gt_mem_nhds l)).mono
        fun y g => congrFun (z _ g.le).1 (sp y))
  refine ⟨h.continuous,⟨h.bright.cd,fun u hu => ?_,fld _⟩,fld _⟩
  exact .trans (.of_ev_eq ((slice.and (past u hu)).mono fun ⟨z,l⟩ => by
    have g : s.slots =ᶠ[𝓝 u] 0 := (gt_mem_nhds l).mono fun _ h => (z _ h.le).2
    change jnorm _ s.slots u = 0
    rw [jnorm_congr g,jnorm_zero_fun])) .zero

variable [Playback] [RatesOk]

omit hf j timed [DeviceOK] in
lemma falls {v : Hy ℝ} (hv : Lim v) (late : Ev (cal.time p ≤ t))
    (far : ¬ NearTime (cal.time p) t) {a : Hy ℝ} (sa : Std YY a) :
    Real.exp ((-(α^9)*(rates z).κ) * (t-cal.time p + v)) ≲[sub] hh ^ a := by
  have k : Lim (rates z).κ⁻¹ :=
    .trans (.of_le ((RatesOk.valid r.alive).mono fun g => (inv_pos.mpr g.κ_pos).le)
      ((RatesOk.speed r.alive).mono fun g => sub_le_iff_le_add.mp (abs_le.mp g).2))
      ((show Std YY (10 + (S:ℝ)) by upar).level_bound)
  have bound : a * L / (α^9 * (rates z).κ) - v ≲[Budget.level YY] L := by
    simp only [div_eq_mul_inv, mul_inv]
    unfold Lim at hv k
    ugrow [hv,k,r.ok.one_strict_L,sa.level_bound,(show Std YY (α^9)⁻¹ by upar).level_bound]
  have gap := above far (by upar [late]) bound
  refine .of_le (.of_forall (Real.exp_pos _).le) ?_
  filter_upwards [r.ok.pos,RatesOk.valid r.alive,gap,show Ev (0 < α) by upar] with _ h k g _
  rw [Real.rpow_def_of_pos h, Real.exp_le_exp]
  have := ((div_lt_iff₀ (mul_pos (by positivity) k.κ_pos)).mp (sub_lt_iff_lt_add.mp g))
  rw [L, Real.log_inv] at this
  rarith [this]

variable [Plant]

lemma after_all (late : Ev (cal.time p ≤ t)) (far : ¬ NearTime (cal.time p) t)
    {a : Hy ℝ} (sa : Std YY a) : Heard health t a (onFuel (take z) f) := by
  obtain ⟨l,c,g⟩ := whole hf r.ok j
  let d : Hy ℝ := cal.time p + 3 * cal.P
  have load : Ev ((take z).Load (-(α^9)) (level z (-(α^9)) d l) (Drive.accel (pipe f))) := by
    have slope : Ev (Take.Slope turf (-(α^9))) := show Ev (_ ∧ _) by upar
    refine (hf.and (g.and (timed.and (r.period.and
      (r.valid.and ((rates_eq (z := z)).and (slope.and (show Ev (0 < α) by upar)))))))).mono ?_
    rintro _ ⟨f,g,t,P,V,h,s,_⟩
    rw [level,← h]
    refine .accel s f.per (slope_fee
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) V.κ_pos.le)
      (P.symm ▸ cal.P_pos) f ?_ g)
    intro x late
    rw [P] at late
    by_contra nz
    dsimp only [d] at late
    rarith [late,(t x nz).2]
  refine r.on_load load (m := 0) (by upar)
    rating_flat fun p' h => ?_
  have paid := r.falls (v := cal.time p' - t - 3 * cal.P)
    (h.sub (std_cal_P.map (fun p => 3*p)).level_bound) late far sa
  have small : l ≲[sub] 1 := by
    simpa only [Real.rpow_zero] using c.trans (r.ok.rpow_le (b := (0 : Hy ℝ)) (by upar))
  refine .trans (.of_ev_eq ?_) (small.mul_left paid)
  exact (r.amp_eq _ _ _).mono fun h => by rw [h]; congr 3; dsimp only [d]; ring

lemma remote (far : (¬ NearTime (cal.time p) t) ∨ (¬ Lim (max (cal.time p - t) 0)))
    {a : Hy ℝ} (sa : Std YY a) : Heard health t a (onFuel (take z) f) := by
  by_cases e : Ev (t ≤ cal.time p)
  · refine r.before_all hf j timed e (fun g => far.elim
      (fun h => h (by unfold NearTime; simpa using g.neg.trans r.ok.one_strict_L.bound)) (fun h => h (.trans ?_ g))) a
    exact .of_ev_eq (e.mono fun h => max_eq_left (sub_nonneg.mpr h))
  · have late := (ev_not.mpr e).mono le_of_not_ge
    apply r.after_all hf j timed late _ sa
    exact far.resolve_right (not_not.mpr (.trans (.of_ev_eq
      (late.mono fun h => max_eq_right (sub_nonpos.mpr h))) .zero))

end Receiver

variable [DeviceOK] [Playback] [Screen] [ScreenOk] [Connected]

namespace Receiver

variable {z : Hy Plate} (r : Receiver z)
    {a : Hy ℝ} {p : Hy ℤ} {R : Hy Fld}

include r

lemma fuel_bound (hp : AliveCycle p) (sa : Std YY a) (hr : Ev (ContDiff ℝ ∞ R))
    (h : ∀ t : Hy ℝ, Lim (t - cal.time p) → FldJet (S+1000) t a R)
    (t : Hy ℝ) : Observed health t a (fuel z p R) := by
  have := r.ok.fact
  refine observed r.alive r.toTone (by upar) sa fun m hm => ?_
  have pw := r.heard_force (t := t) (j := feed_single_jet hm hp h)
    ((hm.good.and hr).mono fun ⟨m,r⟩ => .feed m r)
  exact ⟨_,pw,.fuel r.alive r.toTone r.isolated hr hm pw.continuous⟩

lemma fuel_remote [Plant] [RatesOk] (hp : AliveCycle p) (h : Force A R) (t : Hy ℝ)
    (far : (¬ NearTime (cal.time p) t) ∨ (¬ Lim (max (cal.time p - t) 0))) :
    Ghost t (fuel z p R) := by
  have := r.ok.fact
  refine ghost_all r.ok fun a sa => observed r.alive r.toTone (by upar) sa fun m hm => ?_
  have pw := r.remote (j := (Season.single hp).low hm h)
    ((hm.good.and h.1.1).mono fun ⟨m,r⟩ => .feed m r)
    (.of_forall fun _ => feed_single _ _ _) far sa
  exact ⟨_,pw,.fuel r.alive r.toTone r.isolated h.1.1 hm pw.continuous⟩

end Receiver
end

open Ultra Param Cal Stab Low SmoothBranching.Frame Ultra.Frame Weyl Feas
open Set
open scoped Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

variable [Scale] [Device] [Bench] [Scope] [Venue] [Display] [Stock] [Annual] [Cusp.Engine] [Tracks]

/-- A combined record at a point. There is one for each choice of mask. -/
structure Record [Playback] [Screen] (z : Hy Plate) (bk : Hy Book) (R : Hy Fld)
    (x : Hy (V 4)) (s : Family (Song turf)) : Prop extends Receiver z where
  tune : Ev ((take z).TuneOn true univ s)
  rates : Ev (s.rates = 0)
  tape : Ev (s.tape = ((take z).wordDrive bk.pages).tape)
  spool : Ev ((take z).Spool s.tape)
  signal : Ev (s.force.uncurry x = R x)
  crown : ∃ l : Hy ℝ, l ≲[sub] hh ^ heavy ∧ Ev (∀ p,
    Ground.Wave (turf.S + 1.8 * turf.B) ((take z).span p) ((take z).drem s) l)
  heard (t : Hy ℝ) : Heard health t (A-90) s
  listen : ∃ d : Hy ℝ, Ev (0.132 < d) ∧
    (∀ y : Hy (V 4), Mic 0 x y → Ev (rad (sp y) < d)) ∧
    Listened z d s (play z R bk)

namespace Receiver

variable {c : Hy ℝ} {z : Hy Plate} {bk : Hy Book} {m : Hy Mask} {R : Hy Fld}
  (r : Receiver z) (hc : Alive c) (hr : Force A R) (g : BookOk c bk)

include r hc hr g

theorem record [DeviceOK] [ForceAPI] [Playback] [Screen] [ScreenOk] [Connected] [PlayKey]
    {x : Hy (V 4)} (hx : InCh x) (nt : NearTime c (x 0)) :
    ∃ s : Family (Song turf), Record z bk R x s := by
  have := hx.ok.fact
  obtain ⟨m,hm,in_m⟩ := fit hx.inner
  let f : Hy Fld := feed cal m bk.forces R
  have pf : Ev (Packed f) := (hm.good.and hr.1.1).mono fun ⟨g,c⟩ => .feed g c
  have sig : Ev (f x = R x) :=
    feed_book hc g hm ((in_m x (.refl _)).mono le_of_lt) nt
  obtain ⟨l,p,b⟩ := whole pf hx.ok ((Season.book hc g).low hm hr)
  obtain ⟨n,p',w⟩ := r.word_flat g.depth g.small
  obtain ⟨q,cq,i⟩ := whole pf hx.ok ((Season.book hc g).high hm hr)

  let D := show Family (Drive) from (take z).wordDrive bk.pages + Drive.accel (pipe f)
  have load : Ev ((take z).Load 0 (l+n) D) :=
    (pf.and (b.and w)).mono fun ⟨f,b,w⟩ =>
      .word_accel .zero
        (w.mono (le_add_of_nonneg_left (Ground.Iso_valid.nonneg b)))
        f.per ((Take.Fee.flat _ b).mono (le_add_of_nonneg_right w.nonneg))
  have ch : l+n ≲[sub] hh ^ (A-90 : ℝ) :=
    (p.trans (hx.ok.rpow_le (by upar))).add p'
  let s : Family (Song turf) := (take z).response D
  have heard (t : Hy ℝ) : Heard health t (A-90) s :=
    r.on_load load (m := 0) (by upar)
      rating_flat
      (by intros; simpa)
  obtain ⟨C,c,h⟩ := r.power
  have P : Ev ((take z).PlaysBack 0 (C*(l+n)) D s) :=
    (h.and load).mono fun ⟨h,l⟩ => h.load l

  refine ⟨s,r,P.mono (·.tune),?_,?_,?_,?_,?_,heard,m.core,
    hm.good.mono (·.wide),in_m,?_⟩
  · exact (P.and load).mono fun ⟨p,l⟩ => by rw [Song.rates,p.drive,l.rates]
  · exact P.mono fun p => by rw [Song.tape,p.drive]; simp [D]
  · exact P.mono fun p => by rw [Song.tape,p.drive]; exact p.spool
  · exact (P.and sig).mono fun ⟨p,h⟩ => by
      rw [Song.force,p.drive]
      simpa [D,Take.wordDrive_apply] using h
  · refine ⟨C * (l+n+q),
      (c.level_bound.mono level_le_sub).mul_left
        ((ch.trans (hx.ok.rpow_le (by upar))).add cq),?_⟩
    refine (h.and (load.and i)).mono fun ⟨h,L,i⟩ p => ?_
    have high : (take z).Fee (turf.S + 2*turf.B) 0 (l+n+q) D.force := by
      simpa [D,Take.wordDrive_apply] using!
        (Take.Fee.flat (take z) i).mono (le_add_of_nonneg_left L.nonneg)
    simpa using h.high (L.mono (le_add_of_nonneg_right (Ground.Iso_valid.nonneg i))) high p
  · have c := (heard 0).continuous
    have e : @s = (fun [UIdx] => byBook z m bk R) :=
      funext (by intro; dsimp only [s,D]; rw [map_add]; rfl)
    rw [e] at c ⊢
    exact .play r.alive r.toTone r.isolated hr.1.1 hm c

end Receiver

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Play
