module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Low.Control.Cargo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPUWordJet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Cost
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow

/-!
# Flight estimates

Finish the calendar estimates for moving words and changing the
rates in flight. With those estimates, price words traveling as
coherent echoes or on the tape via the direct assignment.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Low.Control

set_option autoImplicit false

public section
noncomputable section

open scoped FilterAll RealArith Ultra.Grow Ultra.UPar

open Ultra Ultra.Budget Param Cal Weyl
open scoped Matrix.Norms.Elementwise

section

variable [Device] [Playback] [Scale] [RatesOk] {z z' : Hy Plate}
  {k p : Hy ℤ} {u : Hy Mono} {d : Hy ℝ}

/-! ## Single plate -/

lemma flight_small (hz : AlivePlate z) (h : Ev (|d| ≤ 3 * stackSpan))
    (hu : Ev (u.depth ≤ giant 1277)) :
    (rates z).moveFactor d u ≲[sub] hh ^ (-(q0 / 100)) := by
  refine Budget.Bound.trans (.of_ev_eq (moveFactor_stamp hz d u)) (hz.ok.rpow_le ?_)
  have e : Ev (|u.gain (rates z).weight| ≤ (giant 1277 : ℝ)) :=
    filter_all _ => (¡(RatesOk.valid hz)).abs_gain_le _ |>.trans (Nat.cast_le.mpr ¡hu)
  obtain ⟨a,b⟩ := ev_and.mp (e.mono abs_le.mp)
  obtain ⟨c,d⟩ := ev_and.mp (stamp_short hz h)
  upar [cross a c, cross b d]

variable [DeviceOK]

omit [Scale] [DeviceOK] [RatesOk] in
lemma share_cases (k p : Hy ℤ) :
    Ev (∀ z, share z k p = 0) ∨ Ev (∀ z, share z k p = 1) ∨
      Ev (lo k ≤ p ∧ p < hi k) := by
  rw [← ev_or, ← ev_or]
  refine .of_forall ?_
  intro
  rcases lt_or_ge p (lo k) with e|e
  · exact .inl fun z => share_early z e
  rcases lt_or_ge p (hi k) with g|g
  · exact .inr (.inr ⟨e,g⟩)
  · exact .inr (.inl fun z => share_late z g)

omit [Playback] [RatesOk] in
lemma overlap_tiny (hk : AliveStack k) (e : Ev (lo k ≤ p ∧ p < hi k)) :
    cal.time p - edge k ≺[level YY] stackSpan :=
  fun g => sqrt_tiny_span hk.ok (g.trans (of_overlap hk e))

lemma cost_share (hz : AlivePlate z) (hk : AliveStack k) (p : Hy ℤ) :
    Cost 0 (share z k p) := by
  rcases share_cases k p with e|e|e
  · exact .of_zero (e.mono fun e => e z)
  · exact (Cost.const _).of_eq (e.mono fun e => e z)
  · apply Cost.of_eq _ (e.mono fun e => share_on z e.1 e.2)
    apply Cost.of_eq _ (move_notch_stamp hz _ _)
    apply Cost.smul_left _ (Cost.of_one (.of_le (.of_forall (norm_nonneg _)) (.of_forall norm_notch)))
    apply Cost.of_real_one
    apply (rpow_unit hz.ok _).1
    have hs := stamp_tiny hz (overlap_tiny hk e)
    simp only [stamp_sub] at hs
    ugrow [hs, (show Std YY (shiftOrder : Hy ℝ) by upar).level_bound]

lemma cost_assign (hz : AlivePlate z) (hk : AliveStack k) (p : Hy ℤ) :
    Cost 0 (assign z k p) :=
  (cost_share hz hk p).sub (cost_share hz (succ_alive hk) p)

lemma flight (hz : AlivePlate z) : Flight z where
  short := pitch_short hz
  limited := flight_limited hz
  stack h _ := pitch_dwell hz h
  page h _ e _ := pitch_page hz h e
  to_near := (flight_near hz).mp
  of_near := (flight_near hz).mpr
  small h _ := flight_small hz h
  share h p := (cost_assign hz h p).bound_one

/-! ## Twin flights -/

section

variable (hz : AlivePlate z) (hz' : AlivePlate z') (a : Ev (cal.Adj z z'))
include hz hz' a
section
omit [DeviceOK]

private lemma speed_small (i : Hy (Fin 3)) :
    (rates z).speed i - (rates z').speed i ≺[powb] 1 := by
  change ((rates z).speed - (rates z').speed) i ≺[powb] 1
  vgrow [negl_speed (RatesOk.close hz hz' a)]

private lemma pace_inv :
    (rates z).κ⁻¹ - (rates z').κ⁻¹ ≺[powb] 1 := by
  have e := speed_small hz hz' a 0
  simp only [Frame.Rates.speed_zero] at e
  have H := ev_and.mpr ⟨pace_pos hz,pace_pos hz'⟩
  have i := H.mono fun h => inv_sub_inv h.1.ne' h.2.ne'
  have g : (rates z').κ - (rates z).κ ≺[powb] 1 := by
    suffices -((rates z).κ - (rates z').κ) ≺[powb] 1 by simpa only [neg_sub]
    ugrow [e]
  ugrow [g, i, (pace_same hz).2.mono level_le_powb, (pace_same hz').2.mono level_le_powb]

omit hz' a in
private lemma weight_formula (i : Hy (Fin 3)) :
    Ev ((rates z).weight i = (rates z).κ⁻¹ * (rates z).speed i) :=
  (RatesOk.valid hz).mono fun h => by rw [← h.κ_mul_weight, inv_mul_cancel_left₀ h.κ_pos.ne']

omit hz' a in
private lemma speed_bound (i : Hy (Fin 3)) : (rates z).speed i ≲[level YY] 1 := by
  vgrow [(bound_speed (rates z)).trans (RatesOk.bound hz)]

private lemma weight_small (i : Hy (Fin 3)) :
    (rates z).weight i - (rates z').weight i ≺[powb] 1 := by
  have e : Ev ((rates z).weight i - (rates z').weight i =
      (rates z).κ⁻¹ * ((rates z).speed i - (rates z').speed i) +
      ((rates z).κ⁻¹ - (rates z').κ⁻¹) * (rates z').speed i) := by
    filter_upwards [weight_formula hz i, weight_formula hz' i] with _ h g
    rw [h,g]
    rarith
  ugrow [e, (pace_same hz).2.mono level_le_powb, (speed_bound hz' i).mono level_le_powb,
    pace_inv hz hz' a, speed_small hz hz' a i]

private lemma m_small : (rates z).m - (rates z').m ≺[powb] 1 := by
  have e : Ev ((rates z).m - (rates z').m =
      ((rates z).κ⁻¹ - (rates z').κ⁻¹) -
      (((rates z).weight 1 - (rates z').weight 1) +
      ((rates z).weight 2 - (rates z').weight 2))/2) := by
    refine .of_forall ?_
    intro
    simp only [Frame.Rates.m, Frame.Rates.mean, Frame.Rates.s,
      show (1 : Fin 3) = Fin.succ 0 from rfl, show (2 : Fin 3) = Fin.succ 1 from rfl,
      Frame.Rates.weight_succ]
    rarith
  ugrow [e, pace_inv hz hz' a, weight_small hz hz' a 1, weight_small hz hz' a 2]

omit hz' a [Playback] [RatesOk] in
private lemma time_bound (hd : NearTime 0 d) :
    d ≲[level YY] L ∧ d ≲[powb] 1 := by
  simpa only [NearTime, sub_zero] using And.intro hd (hd.moderate hz.ok)

private lemma dil_small (hd : NearTime 0 d) (i : Hy (Fin 3)) :
    (rates z).dil d i - (rates z').dil d i ≺[powb] 1 := by
  apply negl_exp (moderate_exp hz.ok ((time_bound hz hd).1.mul_right (speed_bound hz i)))
  simp only [← mul_sub]
  ugrow [(time_bound hz hd).2, speed_small hz hz' a i]

omit hz hz' a [Device] [Playback] [RatesOk] in
private lemma v_small {x y : Hy (V 3)}
    (h : ∀ i : Hy (Fin 3), x i - y i ≺[powb] 1) :
    ‖x - y‖ ≺[powb] 1 := by
  have e : Ev (∃ i, ‖x - y‖ ≤ |x i - y i|) := by
    refine .of_forall ?_
    intro
    obtain ⟨i, -, g⟩ := Finset.univ.exists_max_image (fun i => |x i - y i|) Finset.univ_nonempty
    exact ⟨i, (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun j => g j (Finset.mem_univ _)⟩
  obtain ⟨i, e⟩ := ev_exists.mp e
  ugrow [e, h i]

end

private lemma share_small (hk : AliveStack k) (p : Hy ℤ) :
    ‖share z k p - share z' k p‖ ≺[powb] 1 := by
  rcases share_cases k p with e|e|e
  · vgrow [e.mono fun h => sub_eq_zero.mpr ((h z).trans (h z').symm)]
  · vgrow [e.mono fun h => sub_eq_zero.mpr ((h z).trans (h z').symm)]
  · have h : WordClose notch notch := .refl
      ((show Std YY shiftOrder by upar).of_le (.of_forall depth_notch))
      (.of_le (.of_forall (norm_nonneg _)) (.of_forall norm_notch))
    have t := (overlap_tiny hk e).bound.trans span_same.1
    have r := WordClose.move hz.ok h t (RatesOk.bound hz) (RatesOk.close hz hz' a)
    vgrow [r.near, e.mono fun h => congrArg₂ (· - ·) (share_on z h.1 h.2) (share_on z' h.1 h.2)]

lemma twin : TwinFlight z z' where
  m := m_small hz hz' a
  gain _ h := negl_gain h (v_small (weight_small hz hz' a))
  rot _ ht := by
    simpa only [← map_sub, WOp.norm_C] using
      (WordClose.rot ht (RatesOk.close hz hz' a)).near
  exp _ h := dil_small hz hz' a h 0
  dil _ h := v_small (dil_small hz hz' a h)
  ratio d h _ hu := by
    apply negl_scaling hz.ok _ hu
    · simp only [← smul_sub]
      vgrow [(time_bound hz h).2, negl_speed (RatesOk.close hz hz' a)]
    · vgrow [(time_bound hz h).1, (bound_speed (rates z)).trans (RatesOk.bound hz)]
  share {k} hk p := by
    have e : Ev (assign z k p - assign z' k p =
        (share z k p - share z' k p) - (share z (k+1) p - share z' (k+1) p)) :=
      .of_forall (sub_sub_sub_comm _ _ _ _)
    vgrow [e, share_small hz hz' a hk p, share_small hz hz' a (succ_alive hk) p]

end

omit [Scale] in
theorem makeFlightOk : FlightOk where
  at_plate := flight
  twin := twin

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Low.Control.makeFlightOk

end

/-! ## Single words -/

section

variable [Scale] {M N : Type} [Fintype M] [Fintype N]

/-- Word within depth and cost budget. -/
structure Pack (d : Hy ℕ) (a : Hy ℝ) (x : Hy (WOp M N)) : Prop where
  depth : Ev (x.depth ≤ d)
  cost : Cost a x

namespace Pack

variable {d e : Hy ℕ} {a b : Hy ℝ} {x y : Hy (WOp M N)}

lemma wider (h : Pack d a x) (he : Ev (d ≤ e) := by upar) : Pack e a x :=
  ⟨filter_all _ => (¡h.depth).trans ¡he, h.cost⟩

lemma mono [Fact Scale.Ok] (h : Pack d a x) (hb : Ev (b ≤ a) := by upar) : Pack d b x :=
  ⟨h.depth, h.cost.mono hb⟩

lemma relax [Fact Scale.Ok] (h : Pack d a x) (hb : Ev (b ≤ a) := by upar)
    (he : Ev (d ≤ e) := by upar) : Pack e b x :=
  (h.wider he).mono hb

lemma std (h : Pack d a x) (hd : Std YY d := by upar) : Std YY x.depth := hd.of_le h.depth

lemma of_eq (h : Pack d a y) (e : Ev (x = y)) : Pack d a x :=
  ⟨filter_all _ => by rw [¡e]; exact ¡h.depth, h.cost.of_eq e⟩

lemma zero : Pack (M := M) (N := N) d a 0 :=
  ⟨.of_forall (by simp), .zero⟩

lemma of_zero (e : Ev (x = 0)) : Pack d a x := zero.of_eq e

lemma add (hx : Pack d a x) (hy : Pack d a y) : Pack d a (x + y) :=
  ⟨filter_all _ => WOp.depth_add_le ¡hx.depth ¡hy.depth, hx.cost.add hy.cost⟩

lemma sub (hx : Pack d a x) (hy : Pack d a y) : Pack d a (x - y) :=
  ⟨filter_all _ => WOp.depth_sub_le ¡hx.depth ¡hy.depth, hx.cost.sub hy.cost⟩

lemma sum_card {I : Type} {s : Hy (Finset I)} {f : Hy (I → WOp M N)}
    (hs : Cost (E := ℝ) 0 ↑s.card)
    (h : ∀ i : Hy I, Ev (i ∈ s) → Pack d a (f i)) :
    Pack d a (∑ i ∈ s, f i) := by
  have e : Ev (∀ i ∈ s, (f i).depth ≤ d) :=
    ev_forall.mpr fun i => ev_imp.mpr fun g => (h i g).depth
  exact ⟨e.mono fun g => WOp.depth_sum_le g, Cost.sum_card hs fun i g => (h i g).cost⟩

lemma sum {I : Type} {s : Hy (Finset I)} {f : Hy (I → WOp M N)}
    (hs : Std YY s)
    (h : ∀ i : Hy I, Ev (i ∈ s) → Pack d a (f i)) :
    Pack d a (∑ i ∈ s, f i) :=
  sum_card (.std (hs.map fun s => (s.card : ℝ))) h

variable [Fact Scale.Ok]

lemma smul (hx : Pack d a x) {r : Hy ℝ} (h : Cost b r) : Pack d (b+a) (r • x) :=
  ⟨hx.depth.mono fun g => (WOp.depth_smul ..).trans g, h.smul hx.cost⟩

lemma mul {K : Type} [Fintype K] {z : Hy (WOp N K)}
    (hx : Pack d a x) (hz : Pack e b z)
    (hd : Std YY d := by upar) (he : Std YY e := by upar) :
    Pack (d+e) (a+b) (x * z) :=
  ⟨filter_all _ => (WOp.depth_mul_le ..).trans (Nat.add_le_add ¡hx.depth ¡hz.depth),
    cost_word_mul Fact.out hx.cost hz.cost (hx.std hd) (hz.std he)⟩

end Pack
end

/-! ## Pure echoes -/

@[expose] def travel [Playback] : Hy (Plate → ℝ → ℝ → EndW →ₗ[ℝ] EndW) :=
  fun z t u => (rates z).move (u-t)

@[expose] def echo [Playback] : Hy (Plate → ℝ → ℝ → EndW →ₗ[ℝ] EndW) :=
  fun z t u => (travel z t u).comp (WOp.glint invHalf)

section
variable [Playback] [UIdx] (z : Plate) (s t u : ℝ) (X : EndW)

@[simp] lemma travel_self : travel z s s X = X := by simp [travel]

@[simp] lemma travel_travel : travel z t u (travel z s t X) = travel z s u X := by
  simp only [travel, ← Frame.Rates.move_add, sub_add_sub_cancel]

@[simp] lemma depth_travel : (travel z s t X).depth = X.depth := by simp [travel]

lemma echo_apply : echo z s t X = travel z s t (WOp.glint invHalf X) := rfl

lemma travel_glint :
    travel z s t (WOp.glint invHalf X) = WOp.glint invHalf (travel z s t X) :=
  (rates z).move_glint ..

@[simp] lemma glint_echo :
    WOp.glint invHalf (echo z s t X) = echo z s t X := by
  rw [echo_apply, travel_glint, WOp.glint_glint]

@[simp] lemma echo_self : echo z t t X = WOp.glint invHalf X := by
  simp only [echo_apply, travel_self]

@[simp] lemma travel_echo : travel z t u (echo z s t X) = echo z s u X := by
  simp only [echo_apply, travel_travel]

@[simp] lemma echo_echo : echo z t u (echo z s t X) = echo z s u X := by
  rw [echo_apply, glint_echo, travel_echo]

end

section
variable {a b s t : Hy ℝ} {X : Hy EndW}

lemma pack_glint [Scale] (h : Cost a X) :
    Pack (invHalf+1) a (WOp.glint invHalf X) :=
  ⟨(show Ev (1 ≤ invHalf) by upar).mono fun e => WOp.depth_glint_le _ _ e,
    ((Cost.const (2:ℝ)).mul_left h.norm).of_le (.of_forall (WOp.norm_glint ..))⟩

lemma depth_glint (h : Glint X) :
    Ev (X.depth ≤ invHalf+1) :=
  filter_all _ => (congrArg WOp.depth ¡h).symm.le.trans
    (WOp.depth_glint_le _ _ ¡(show Ev (1 ≤ invHalf) by upar))

variable [Playback] {z : Hy Plate}

lemma depth_echo (z : Hy Plate) (s t : Hy ℝ) (X : Hy EndW) :
    Ev ((echo z s t X).depth ≤ invHalf+1) :=
  depth_glint (.of_forall (glint_echo ..))

variable [Device] [Scale] [RatesOk]

lemma pack_echo (hz : AlivePlate z) (h : Cost a X)
    (e : Ev (b ≤ a ∧ b ≤ a - (stamp z t - stamp z s))) :
    Pack (invHalf+1) b (echo z s t X) := by
  have hg := pack_glint h
  refine ⟨depth_echo .., ?_⟩
  simp only [echo_apply]
  suffices Cost (a+(b-a)) (travel z s t (WOp.glint invHalf X)) by
    simpa only [add_sub_cancel] using this
  apply cost_word_move hz.ok hg.cost hg.std
  refine SpotPrice.of_gain (q := stamp z (t-s)) hz.ok (RatesOk.valid hz)
    (by ugrow [stamp_exp hz.ok z (t-s)]) ?_
  filter_upwards [e, RatesOk.valid hz] with _ ⟨b₀,b₁⟩ v
  rw [stamp_sub]
  refine (WOp.on_glint _ _).mono ?_
  rintro u (rfl|d)
  · rw [Mono.gain_zero,mul_zero]
    exact sub_nonpos.mpr b₀
  obtain ⟨l,r⟩ := d.gain v
  rcases le_total (stamp z t - stamp z s) 0 with p|p
  · exact (sub_nonpos.mpr b₀).trans (mul_nonneg_of_nonpos_of_nonpos p r)
  · exact le_trans (by rarith [b₁]) (mul_le_mul_of_nonneg_left l p)

end

/-! ## Direct assignment -/

variable [Device] [Playback]

@[expose] def part : Hy (Plate → ℤ → ℤ → EndW →ₗ[ℝ] EndW) :=
  fun z p k => (LinearMap.mulRight ℝ (assign z k p)).comp (travel z (edge k) (cal.time p))

@[expose] def pass : Hy (Plate → Cue →ₗ[ℝ] (ℤ → EndW)) :=
  fun z => LinearMap.pi fun p => ∑ k ∈ trio p, (part z p k).comp (LinearMap.proj k)

section

variable [UIdx] (z : Plate) (p k : ℤ) (X : EndW) (x : Cue)

lemma part_apply :
    part z p k X = travel z (edge k) (cal.time p) X * assign z k p := rfl

lemma part_zero (h : p ∉ pages k) : part z p k X = 0 := by
  rw [part_apply, assign_zero z h]
  simp

lemma pass_page :
    pass z x p = ∑ k ∈ trio p, part z p k (x k) := by
  simp only [pass, LinearMap.pi_apply, LinearMap.sum_apply,
    LinearMap.comp_apply, LinearMap.proj_apply]

lemma pass_direct : pass z x = Direct z x :=
  funext fun p => pass_page z p x

lemma pass_carried (s : ℝ) :
    pass z (fun k => travel z s (edge k) X) p = travel z s (cal.time p) X := by
  simp only [pass_page, part_apply, travel_travel,
    ← Finset.mul_sum, sum_assign, mul_one]

end

variable [Scale] {a b : Hy ℝ} {k p : Hy ℤ} {z z' : Hy Plate} {x : Hy Cue}

omit [Playback] in
lemma cost_card_trio (p : Hy ℤ) : Cost (E := ℝ) 0 (trio p).card := by
  simp only [card_trio]
  exact .const _

/-- Uniform affordable cue on alive stacks. -/
structure Funded (a : Hy ℝ) (x : Hy Cue) : Prop where
  pack (k : Hy ℤ) : Pack rowDepth a (x k)
  alive {k : Hy ℤ} : Ev (x k ≠ 0) → AliveStack k

omit [Playback] in
lemma Funded.mono [Fact Scale.Ok] (h : Funded a x) (e : Ev (b ≤ a)) :
    Funded b x :=
  ⟨fun k => (h.pack k).mono e, h.alive⟩

omit [Scale] in
lemma short_pass (z : Hy Plate) (h : ∀ k : Hy ℤ, Ev ((x k).depth ≤ rowDepth)) :
    Short (pass z x) := by
  intro p
  filter_upwards [show Ev (∀ k, (x k).depth ≤ rowDepth) from ev_forall.mpr h] with _ h
  rw [pass_direct]
  exact depth_direct _ _ h _

lemma Funded.short (h : Funded a x) (z : Hy Plate) :
    Short (pass z x) :=
  short_pass z (fun k => (h.pack k).depth)

variable [RatesOk] [DeviceOK]

lemma pack_assign (hz : AlivePlate z) (hk : AliveStack k) (p : Hy ℤ) :
    Pack shiftOrder 0 (assign z k p) :=
  ⟨.of_forall (depth_assign ..), cost_assign hz hk p⟩

lemma pack_part (hz : AlivePlate z) (hk : AliveStack k) {X : Hy EndW}
    (h : Pack rowDepth a X) (p : Hy ℤ) :
    Pack senseDepth (a - q0/100) (part z p k X) := by
  by_cases e : Ev (p ∈ pages k)
  · have g : Pack rowDepth (a + -(q0/100)) (travel z (edge k) (cal.time p) X) := by
      refine ⟨by simpa using h.depth, ?_⟩
      apply cost_word_move hz.ok h.cost h.std
      refine spotPrice_iff.mpr fun u _ n => flight_small hz ?_ ?_
      · upar [pages_lag hk e, span_pos hk.ok]
      · have d : Ev (u.depth ≤ rowDepth) := filter_all _ => WOp.depth_le.mp ¡h.depth u ¡n
        upar [d]
    have := hz.ok.fact
    exact (g.mul (pack_assign hz hk p)).mono (by upar)
  · exact .of_zero ((ev_not.mpr e).mono fun n => part_zero _ _ _ _ n)

lemma Funded.part (h : Funded a x) (hz : AlivePlate z) (p k : Hy ℤ) :
    Pack senseDepth (a - q0/100) (Control.part z p k (x k)) := by
  by_cases e : Ev (x k = 0)
  · exact .of_zero (e.mono fun e => by rw [e,map_zero])
  · exact pack_part hz (h.alive (ev_not.mpr e)) (h.pack k) _

lemma Funded.tape (h : Funded a x) (hz : AlivePlate z) (p : Hy ℤ) :
    Pack senseDepth (a - q0/100) (pass z x p) := by
  simp only [pass_page]
  exact Pack.sum_card (cost_card_trio p) fun k _ => h.part hz p k

omit [Scale] [DeviceOK] [RatesOk] in
lemma pass_witness (h : Ev (pass z x p ≠ 0)) :
    ∃ k : Hy ℤ, Ev (p ∈ pages k) ∧ Ev (x k ≠ 0) := by
  rw [show (∃ k : Hy ℤ, Ev (p ∈ pages k) ∧ Ev (x k ≠ 0)) ↔
      Ev (∃ k, p ∈ pages k ∧ x k ≠ 0) by simp only [ev_exists,ev_and]]
  filter_upwards [h] with _ h
  by_contra! e
  rw [pass_page] at h
  refine h (Finset.sum_eq_zero fun k _ => ?_)
  by_cases g : p ∈ pages k
  · rw [e k g,map_zero]
  · exact part_zero _ _ _ _ g

lemma pass_local (hz : AlivePlate z) (hp : AliveCycle p)
    (h : ∀ k : Hy ℤ, AliveStack k → Ev (p ∈ pages k) → Pack rowDepth a (x k)) :
    Pack senseDepth (a - q0/100) (pass z x p) := by
  simp only [pass_page]
  refine Pack.sum_card (cost_card_trio p) (fun k hk => ?_)
  by_cases e : Ev (p ∈ pages k)
  · exact pack_part hz (trio_alive hp hk) (h k (trio_alive hp hk) e) _
  · exact .of_zero ((ev_not.mpr e).mono (part_zero _ _ _ _))

section

variable (hz : AlivePlate z) (hz' : AlivePlate z') (e : Ev (cal.Adj z z'))
include hz hz' e

omit [DeviceOK] in
lemma close_travel {X : Hy EndW} (sd : Std YY X.depth) (h : Cost 0 X)
    {s t : Hy ℝ} (n : NearTime s t) :
    WordClose (travel z s t X) (travel z' s t X) :=
  .move hz.ok (.refl sd (h.bound_one.mono sub_le_powb)) n (RatesOk.bound hz)
    (RatesOk.close hz hz' e)

omit [DeviceOK] in
lemma echo_close {X : Hy EndW} (h : Cost 0 X) {s t : Hy ℝ} (n : NearTime s t)
    (sd : Std YY a := by upar) :
    Cost a (echo z s t X - echo z' s t X) :=
  hz.ok.negl_iff.mp (close_travel hz hz' e (pack_glint h).std (pack_glint h).cost n).near _ sd

lemma Funded.close (hx : Funded 0 x) (p : Hy ℤ) (sd : Std YY a := by upar) :
    Cost a (pass z x p - pass z' x p) := by
  simp only [pass_page, ← Finset.sum_sub_distrib]
  refine Cost.sum_card (cost_card_trio p) (fun k _ => ?_)
  by_cases g : Ev (p ∈ pages k)
  swap
  · exact .diff_of_eq ((ev_not.mpr g).mono fun g => by
      rw [part_zero _ _ _ _ g, part_zero _ _ _ _ g])
  by_cases n : Ev (x k = 0)
  · exact .diff_of_eq (n.mono fun n => by rw [n, map_zero, map_zero])
  have hk := hx.alive (ev_not.mpr n)
  have t := close_travel hz hz' e (hx.pack k).std (hx.pack k).cost (pages_near hk g)
  have r : WordClose (assign z k p) (assign z' k p) :=
    ⟨(pack_assign hz hk p).std, (pack_assign hz' hk p).std,
      (pack_assign hz hk p).cost.bound_one.mono sub_le_powb, (twin hz hz' e).share hk p⟩
  exact hz.ok.negl_iff.mp (t.mul r).near _ sd

end

/-! ## The parent term

At a writing job, one of the stacks whose perturbation can be
monitored is an early stack, the parent. The held words are calibrated
to return the pure projection from the parent as a new perturbation
at destination.
-/

@[expose] def returnEcho : Hy (Plate → ℤ → Cue →ₗ[ℝ] EndW) :=
  fun z i => (echo z (edge (parent i)) (origin i)).comp (LinearMap.proj (parent i))

variable {i : Hy ℤ}

omit [DeviceOK] [RatesOk] in
lemma price_discount [Fact Scale.Ok] (i : Hy ℤ) (t : Hy ℝ) :
    ExactCost (bill i t) (discount i t) :=
  (ExactCost.base _).of_eq (discount_eq Fact.out i t)

omit [DeviceOK] in
lemma Balanced.packet {X : Hy Score} (h : Balanced i X) (hi : AliveStack i) (k : Hy ℤ) :
    Pack rowDepth (-(bill i (edge k))) (X.2 k) := by
  have := hi.ok.fact
  have c : Cost 0 (charge i X k (edge k)) :=
    .of_one ((h.front hi k).mono level_le_sub)
  refine ⟨h.depth _, ((price_discount i (edge k)).inv.cost.smul_right c).of_eq ?_⟩
  refine .of_forall ?_
  intro
  simp only [charge, sub_self, Frame.Rates.move_zero,
    inv_smul_smul₀ (discount_pos ..).ne']

lemma Balanced.returned {X : Hy Score} (h : Balanced i X) (hi : AliveStack i) :
    Pack (invHalf+1) (-3) (returnEcho (plate i) i X.2) := by
  apply pack_echo (plate_alive hi) (h.packet hi (parent i)).cost
  unfold bill
  upar [parent_stamp (plate_alive hi) hi]

omit [Scale] [DeviceOK] [RatesOk] in
lemma returnEcho_apply [UIdx] (z : Plate) (i : ℤ) (x : Cue) :
    returnEcho z i x = echo z (edge (parent i)) (origin i) (x (parent i)) := rfl

lemma Funded.return_close (h : Funded 0 x) (hz : AlivePlate z) (hz' : AlivePlate z')
    (e : Ev (cal.Adj z z')) (hi : AliveStack i) (s : Std YY a := by upar) :
    Pack (invHalf+1) a (returnEcho z i x - returnEcho z' i x) := by
  simp only [returnEcho_apply]
  refine ⟨?_, echo_close hz hz' e (h.pack _).cost
    (((parent_slot i).near hi).symm.trans ((start_near hi).trans (origin_near hi))) s⟩
  exact filter_all _ => WOp.depth_sub_le
    ¡(depth_echo z (edge (parent i)) (origin i) (x (parent i)))
    ¡(depth_echo z' (edge (parent i)) (origin i) (x (parent i)))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Low.Control
