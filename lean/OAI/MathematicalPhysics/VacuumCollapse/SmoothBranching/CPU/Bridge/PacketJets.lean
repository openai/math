module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Bridge.LaunchAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Bridge.PageCost
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Low.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CbJet
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.FrameRates
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetPow

/-!
# Estimates on comoving packets (Cl2)

We use raw packets with two kinds of bounds:

* finite-order spacetime jets, sufficient for passing to the wave
  operator and using wavefront tests on residuals;
* arbitrarily high spatial jets (orders standard at year level),
  allowing us to exclude spatial frequencies higher than the local
  dilation exponent.

In particular the latter don't require corresponding spacetime
regularity of the coefficients multiplying the comoving profile.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Bridge

set_option autoImplicit false
public section
noncomputable section

section
open scoped Ultra.Grow Ultra.UPar

open Ultra Param Weyl SmoothBranching.Frame Ultra.Frame
open scoped Matrix.Norms.Elementwise

variable [Scale]

section

variable {k q a : Hy ℝ}

lemma scaled_rpow (ok : Scale.Ok) (kp : Ev (0 < k)) (hk : k ≐[sub] hh ^ (-q)) (ha : Lim a) :
    k ^ a ≐[sub] hh ^ (-(q * a)) := by
  obtain ⟨C,hC,b⟩ := (Budget.bound_one _).mp ha
  have hs : Std YY ⌈|a|⌉₊ := (hC.map (fun c : ℝ => ⌈c⌉₊)).of_le (b.mono fun e => Nat.ceil_mono e)
  have h := hk.rpow' sub_powers hs kp (ok.rpow_pos _)
  have e : Ev ((hh ^ (-q)) ^ a = hh ^ (-(q * a))) :=
    ok.pos.mono fun hp => by rw [← Real.rpow_mul hp.le, neg_mul]
  exact ⟨h.1.trans (.of_ev_eq e), .trans (.of_ev_eq (e.mono fun h => h.symm)) h.2⟩

lemma amplitude_rate (ok : Scale.Ok) (kp : Ev (0 < k)) (hk : k ≐[sub] hh ^ (-q))
    (hq : Ev (q ∈ Set.Icc 0 1)) (ha : Ev ((S : ℝ) - 11 ≤ a ∧ a ≤ (S : ℝ) + 11)) :
    k ^ (-a) ≲[sub] hh ^ (q * S - 12) ∧ hh ^ (q * S + 12) ≲[sub] k ^ (-a) := by
  have lo : Std YY ((S : ℝ) - 11) := by upar
  have hi : Std YY ((S : ℝ) + 11) := by upar
  have hm := scaled_rpow (a := -a) ok kp hk (by unfold Lim; ugrow [ha, lo.level_bound, hi.level_bound])
  change Ev (0 ≤ q ∧ q ≤ 1) at hq
  have h : Ev (q*((S : ℝ)-11) ≤ q*a ∧ q*a ≤ q*((S : ℝ)+11)) :=
    (hq.and ha).mono fun h => ⟨mul_le_mul_of_nonneg_left h.2.1 h.1.1,
      mul_le_mul_of_nonneg_left h.2.2 h.1.1⟩
  exact ⟨hm.1.trans (ok.rpow_le (by upar [hq,h])),
    (ok.rpow_le (by upar [hq,h])).trans hm.2⟩

end

/-- Cost width exponent of a packet. -/
lemma dilation_bound {r : Hy Rates} {Δ q : Hy ℝ} (ok : Scale.Ok)
    (valid : Ev (r.Valid invHalf)) (hq : Ev (0 ≤ q))
    (hk : Real.exp (Δ * r.κ) ≐[sub] hh ^ (-q)) :
    ‖r.dil Δ‖ ≲[sub] hh ^ (-q) ∧ ‖r.dil (-Δ)‖ ≲[sub] hh ^ (q * (0.5 * α)) := by
  have both (i : Hy (Fin 3)) :
      r.dil Δ i ≲[sub] hh ^ (-q) ∧ r.dil (-Δ) i ≲[sub] hh ^ (q * (0.5 * α)) := by
    let w : Hy ℝ := r.weight i
    have hw : Ev (0.5 * α ≤ w ∧ w ≤ 1) := by
      have h : Ev (0.999 * α < w ∧ w ≤ 1) := valid.mono fun v =>
        ⟨lt_of_lt_of_le (v.α_lower' 0) (v.weight_min i), v.weight_le_one i⟩
      upar [h]
    have lim : w ≲[Budget.level YY] 1 := .of_le (by upar [hw]) (by upar [hw])
    have mul : Ev (q*(0.5*α) ≤ q*w ∧ q*w ≤ q*1) :=
      (hq.and hw).mono fun h =>
        ⟨mul_le_mul_of_nonneg_left h.2.1 h.1,mul_le_mul_of_nonneg_left h.2.2 h.1⟩
    have ep : Ev (0 < Real.exp (Δ*r.κ)) := .of_forall (Real.exp_pos _)
    refine ⟨?_, ?_⟩
    · refine .trans (.of_ev_eq ?_) ((scaled_rpow ok ep hk lim).1.trans (ok.rpow_le (by upar [mul])))
      exact valid.mono fun h => by
        rw [← Real.exp_mul, mul_assoc, h.κ_mul_weight]
        rfl
    · refine .trans (.of_ev_eq ?_) ((scaled_rpow ok ep hk lim.neg).1.trans (ok.rpow_le (by upar [mul])))
      exact valid.mono fun h => by
        rw [← Real.exp_mul, mul_neg, mul_assoc, h.κ_mul_weight]
        simp only [Rates.dil, neg_mul]
  have lift {z : Hy (V 3)} {c : Hy ℝ} (h : ∀ i : Hy (Fin 3), z i ≲[sub] c) : ‖z‖ ≲[sub] c := by
    obtain ⟨i, hi⟩ := ev_exists.mp (show Ev (∃ i, ‖z‖ = |z i|) from
      .of_forall (by
        intro
        obtain ⟨i,hi⟩ := Finite.exists_max (fun i => ‖z i‖)
        exact ⟨i, le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr hi)
          (norm_le_pi_norm z i)⟩))
    exact .trans (.of_ev_eq hi) (h i).abs
  exact ⟨lift (fun i => (both i).1), lift (fun i => (both i).2)⟩
section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fact Scale.Ok]

lemma frequency_comp {k : Hy ℕ} {q a : Hy ℝ} {x : Hy E} {f : Hy (E → V 3)}
    {g : Hy (V 3 → F)} (hg : Jet k 0 a g (f x)) (hf : Jet k 0 (-q) f x)
    (hq : Ev (0 ≤ q)) (hk : Std YY k) :
    Jet k q a (fun u => g (f u)) x := by
  have h := hf.center
  refine Jet.comp_centered hg ⟨h.cd, fun i hi => ?_⟩ hk
  by_cases hi₀ : Ev (i = 0)
  · exact .trans (.of_ev_eq (hi₀.mono fun e => by rw [e, norm_iteratedFDeriv_zero]; simp)) .zero
  refine (h.iter hi).trans (scaleOk.rpow_le ?_)
  filter_upwards [ev_not.mpr hi₀, hq] with _ hi hq
  simpa using mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ i by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi) hq

lemma time_jet {k : Hy ℕ} {p a : Hy ℝ} {x : Hy (V 4)} {g : Hy (ℝ → F)}
    (hg : Jet k p a g (x 0)) (hk : Std YY k) :
    Jet k p a (fun u => g (u 0)) x :=
  Jet.comp_centered (x := x) (f := fun u => u 0) hg ((Jet.id_sub (x := x)).apply (0 : Fin 4)) hk

end

/-- Slow time jets of an exponential from a single pointwise value. -/
lemma typed_exp [Fact Scale.Ok] {r a t T : Hy ℝ} (hr : Lim r)
    (h : Real.exp ((T - t) * r) ≲[sub] hh ^ a) :
    Typed 0 a (fun u => Real.exp ((T - u) * r)) t := by
  let arg : Hy (ℝ → ℝ) := fun u => (t - u) * r
  have A : Typed 0 0 arg t := by
    have hc : Typed 0 0 (fun _ => r) t :=
      Typed.const (by simpa only [Real.norm_eq_abs, Real.rpow_zero] using (hr.mono level_le_sub).abs)
    simpa only [neg_sub, add_zero] using Typed.id_sub.neg.mul hc
  have B : Typed 0 0 Real.exp (arg t) :=
    (Warm.of_lim (by simp only [arg, sub_self, zero_mul, norm_zero]; exact .zero)).typed
      (.const _) (.of_forall (fun _ _ => Real.contDiff_exp.contDiffAt))
  have C : Typed 0 a (fun _ => Real.exp ((T - t) * r)) t := Typed.const h.abs
  have D := C.mul (B.comp A)
  simp only [← Real.exp_add, arg, ← add_mul, sub_add_sub_cancel, add_zero] at D
  exact D

open Low Cal

variable [Device] [Playback]

/-- The part of the frequency band where we use detailed packet estimates. -/
structure Band (s : Hy Plate) (T t q : Hy ℝ) : Prop where
  alive : AlivePlate s
  unit : Ev (q ∈ Set.Icc 0 1)
  amp : lam s (T - t) ≐[sub] hh ^ (-q)

variable {s : Hy Plate} {T t q : Hy ℝ}
section
variable [RatesOk]

lemma m_range (hs : AlivePlate s) :
    Ev ((S : ℝ) - 11 ≤ (rates s).m ∧ (rates s).m ≤ (S : ℝ) + 11) := by
  filter_upwards [RatesOk.speed hs, RatesOk.valid hs] with _ h v
  rw [Rates.m, Rates.s, Rates.mean]
  rw [abs_le] at h
  constructor
  · linarith only [h.1, v.α_small 0, v.α_small 1]
  · linarith only [h.2, v.α_pos 0, v.α_pos 1]

lemma lim_κ (hs : AlivePlate s) : Lim (rates s).κ :=
  .trans (.of_abs_le (.of_forall ((norm_fst_le (rates s)).trans (le_abs_self _)))) (RatesOk.bound hs)

lemma lim_speed (hs : AlivePlate s) (i : Hy (Fin 3)) : Lim ((rates s).speed i) := by
  refine .trans (.of_abs_le (.of_forall ?_)) (RatesOk.bound hs)
  intro
  suffices ∀ j, ‖(rates s).speed j‖ ≤ ‖rates s‖ from (this i).trans (le_abs_self _)
  exact Fin.cases (norm_fst_le _) fun j =>
    (norm_le_pi_norm (rates s).b j).trans ((norm_fst_le _).trans (norm_snd_le _))

lemma lim_m (hs : AlivePlate s) : Lim (rates s).m := by
  have lo : Std YY ((S : ℝ) - 11) := by upar
  have hi : Std YY ((S : ℝ) + 11) := by upar
  unfold Lim
  ugrow [m_range hs, lo.level_bound, hi.level_bound]
end

namespace Band
variable (bq : Band s T t q)
include bq

lemma nn : Ev (0 ≤ q) := bq.unit.mono fun h => h.1
lemma le : Ev (q ≤ 1) := bq.unit.mono fun h => h.2
lemma ok : Scale.Ok := bq.alive.ok

variable [RatesOk]

lemma volume : vol s (T - t) ≲[sub] hh ^ (q * S - 12) :=
  (amplitude_rate bq.ok (.of_forall (Real.exp_pos _)) bq.amp bq.unit (m_range bq.alive)).1

lemma vol_typed : Typed 0 (q * S - 12) (fun u => vol s (T - u)) t := by
  have := bq.ok.fact
  have h := bq.volume
  simp only [vol, lam, ← Real.exp_mul, mul_assoc] at h ⊢
  exact typed_exp ((lim_κ bq.alive).mul_left (lim_m bq.alive).neg) h

lemma lam_typed : Typed 0 (-q) (fun u => lam s (T - u)) t := by
  have := bq.ok.fact
  exact typed_exp (lim_κ bq.alive) bq.amp.1

lemma dil : ‖(rates s).dil (T - t)‖ ≲[sub] hh ^ (-q) :=
  (dilation_bound bq.ok (RatesOk.valid bq.alive) bq.nn bq.amp).1

lemma dil_typed : Typed 0 (-q) (fun u => (rates s).dil (T - u)) t := by
  have := bq.ok.fact
  exact Typed.pi fun i => typed_exp (lim_speed bq.alive i)
    (.trans (.of_abs_le (.of_forall ((norm_le_pi_norm ((rates s).dil (T-t)) i).trans
      (le_abs_self _)))) bq.dil)

end Band

/-! ### Jets with variable operators -/

open Topology Filter
variable {a b : Hy ℝ}

namespace Atomize
omit [Device] [Playback]

variable {m n : Type} [Fintype m] [Fintype n]

omit [Scale] in
lemma expand_apply (W : WOp m n) {d : ℕ} (h : W.depth ≤ d) (f : Profile n) (z : V 3) :
    W.act f z = ∑ i ∈ box m n d, project i W • (cell i).act f z := by
  rw [← expand_act W h, sum_apply]
  rfl

omit [Scale] in
lemma continuousAt {E : Type} [TopologicalSpace E] {x : E} {z : E → V 3} {W : E → WOp m n}
    (hz : ContinuousAt z x) (h : ContinuousAt W x)
    {d : ℕ} (hW : ∀ᶠ u in 𝓝 x, (W u).depth ≤ d) (f : Profile n) :
    ContinuousAt (fun u => (W u).act f (z u)) x := by
  refine ContinuousAt.congr_of_eventuallyEq ?_ (hW.mono fun u hu => expand_apply (W u) hu f (z u))
  exact tendsto_finsetSum _ fun i _ =>
    ((projectCL i).continuous.continuousAt.comp h).smul
      (((cell i).act f).continuous.continuousAt.comp hz)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nonempty m] [Nonempty n]

lemma jet_act [Fact Scale.Ok] {x : Hy E} {k d : Hy ℕ} {z : Hy (E → V 3)}
    {W : Hy (E → WOp m n)} {f : Hy (Profile n)} (hq : Ev (0 ≤ q)) (hk : Std YY k)
    (hz : Jet k 0 (-q) z x) (h : Jet k q b W x) (hd : Std YY d)
    (hW : Ev (∀ᶠ u in 𝓝 x, (W u).depth ≤ d)) (hf : Fine a f) :
    Jet k q (b + a) (fun u => (W u).act f (z u)) x := by
  let g : Hy (Idx m n → E → m → ℝ) := fun i u => project i (W u) • (cell i).act f (z u)
  refine ((Jet.sum (f := g) (s := box m n d) (a := b + a) (b := 0) ?_
    (by simp only [Real.rpow_zero]; exact card hd)).congr_cost (.of_forall (add_zero _))).congr
          (hW.mono fun hd => hd.mono fun _ h => expand_apply _ h ..)
  intro i hi
  have hs : Std YY ‖projectCL i‖ := by ustd [std hd hi]
  exact (h.clm (hs.level_bound.mono level_le_sub)).smul
    (frequency_comp (((hf.map ((cell i).act) (by ustd [std hd hi])).typed _).jet hk) hz hq hk) hk

end Atomize

/-! ### Packet estimates -/

variable [RedRead]

@[expose] def feet : Hy (Plate → V 4 → V 3) :=
  fun s x => sp (RedRead.unchart s x)

@[expose] def aperture : Hy (Plate → V 4 → ℝ) :=
  fun s x => RedRead.cut s (feet s x)

@[expose] def finger : Hy (Plate → ℝ → V 4 → V 3) :=
  fun s T x => (rates s).dil (T - x 0) * feet s x

variable {n : Type} [Fintype n]

/-- Packet before cutoff. -/
@[expose] def body : Hy (Plate → ℝ → (ℝ → Word n) → Profile n → Fld) :=
  fun s T P f x => vol s (T - x 0) • (P (x 0)).act f (finger s T x)

omit [Device] [Scale] in
lemma packet_open [UIdx] (s : Plate) (T : ℝ) (P : ℝ → Word n) (f : Profile n) :
    packet s T P f = fun x => aperture s x • body s T P f x := by
  funext x
  rw [packet, mul_smul]
  rfl

variable {x : Hy (V 4)} {y : Hy (V 3)} {P : Hy (ℝ → Word n)}
    {f : Hy (Profile n)} {k d : Hy ℕ}

section
variable [RedOK]
omit [Playback]

lemma feet_lim (hs : AlivePlate s) (hx : Lim ‖sp x‖) : Lim ‖feet s x‖ :=
  (RedOK.geom hs).unchart.pos hx

lemma feet_jet (hs : AlivePlate s) (hx : Lim ‖sp x‖) : Jet (giant 1252) 0 0 (feet s) x :=
  (RedOK.geom hs).unchart.jet hx

lemma feet_sp (hs : AlivePlate s) (t : Hy ℝ) (hy : Lim ‖y‖) :
    Typed 0 0 (fun z => feet s (tx t z)) y :=
  (RedOK.geom hs).unchart.space t hy

lemma aperture_jet (hs : AlivePlate s) (hx : Lim ‖sp x‖) :
    Jet (giant 1252) 0 0 (aperture s) x := by
  have := hs.ok.fact
  exact (((RedOK.geom hs).cut (feet_lim hs hx)).jet (by upar)).comp (feet_jet hs hx) (by upar)

lemma aperture_sp (hs : AlivePlate s) (t : Hy ℝ) (hy : Lim ‖y‖) :
    Typed 0 0 (fun z => aperture s (tx t z)) y := by
  have := hs.ok.fact
  have hy' : Lim ‖sp (tx t y)‖ := by simpa using hy
  exact ((RedOK.geom hs).cut (feet_lim hs hy')).comp (f := fun z => feet s (tx t z)) (feet_sp hs t hy)

end

namespace Band
variable [RatesOk] [RedOK]

lemma finger_jet (bq : Band s T (x 0) q) (hx : Lim ‖sp x‖) :
    Jet (giant 1252) 0 (-q) (finger s T) x := by
  have := bq.ok.fact
  have hk : Std YY (giant 1252) := by upar
  exact ((time_jet (bq.dil_typed.jet hk) hk).mul (feet_jet bq.alive hx) hk).congr_cost
    (.of_forall (add_zero _))

lemma finger_sp (bq : Band s T t q) (hy : Lim ‖y‖) :
    Typed 0 (-q) (fun z => finger s T (tx t z)) y := by
  have := bq.ok.fact
  exact ((Typed.const bq.dil).mul (feet_sp bq.alive t hy)).congr_cost (.of_forall (add_zero _))

lemma packet_jet [Nonempty n] (bq : Band s T (x 0) q) (hx : Lim ‖sp x‖)
    (hk : Ev (k ≤ giant 1252)) (hP : Jet k q b P (x 0))
    (hd : Std YY d) (hD : Ev (∀ᶠ t in 𝓝 (x 0), (P t).depth ≤ d)) (hf : Fine a f) :
    Jet k q (q * S - 12 + (b + a)) (packet s T P f) x := by
  simp only [packet_open]
  have := bq.ok.fact
  have hk' : Std YY k := Std.of_le (by upar) hk
  have h : Jet k q (q * S - 12 + (b + a)) (body s T P f) x :=
    ((time_jet (bq.vol_typed.jet hk') hk').mono_p bq.nn).smul
      (Atomize.jet_act bq.nn hk' ((bq.finger_jet hx).of_le hk) (time_jet hP hk') hd
        (hD.mono fun h => (continuous_apply 0).continuousAt.eventually h) hf) hk'
  exact ((((aperture_jet bq.alive hx).of_le hk).mono_p bq.nn).smul h hk').congr_cost
    (.of_forall (zero_add _))

lemma body_sp (bq : Band s T t q) (hy : Lim ‖y‖)
    (hd : Std YY (P t).depth) (hP : ‖P t‖ ≲[sub] hh ^ b) (hf : Fine a f) :
    Typed q (q * S - 12 + (b + a)) (fun z => body s T P f (tx t z)) y := by
  have := bq.ok.fact
  exact fun _ hk => (Jet.const bq.volume.abs).smul
    (frequency_comp (x := y) (f := fun z => finger s T (tx t z))
      (((hf.act bq.ok hd hP).typed _).jet hk) ((bq.finger_sp hy).jet hk) bq.nn hk) hk

lemma packet_sp (bq : Band s T t q) (hy : Lim ‖y‖)
    (hd : Std YY (P t).depth) (hP : ‖P t‖ ≲[sub] hh ^ b) (hf : Fine a f) :
    Typed q (q * S - 12 + (b + a)) (fun z => packet s T P f (tx t z)) y := by
  have := bq.ok.fact
  simp only [packet_open]
  exact (((aperture_sp bq.alive t hy).mono_p bq.nn).smul (bq.body_sp hy hd hP hf)).congr_cost
    (.of_forall (zero_add _))

lemma packet_val (bq : Band s T (x 0) q) (hx : Lim ‖sp x‖)
    (hd : Std YY (P (x 0)).depth) (hP : ‖P (x 0)‖ ≲[sub] hh ^ b) (hf : Fine a f) :
    ‖packet s T P f x‖ ≲[sub] hh ^ (q * S - 12 + (b + a)) := by
  simpa using (bq.packet_sp hx hd hP hf).val

lemma body_cont (bq : Band s T (x 0) q) (hx : Lim ‖sp x‖)
    (hP : Ev (ContinuousAt P (x 0))) (hD : Ev (∀ᶠ t in 𝓝 (x 0), (P t).depth ≤ d)) :
    Ev (ContinuousAt (body s T P f) x) := by
  have := bq.ok.fact
  filter_upwards [(bq.finger_jet hx).cd, (bq.vol_typed.jet (.const 0)).cd, hP, hD] with _ hz hv hp hd
  have ht : ContinuousAt (fun u => u 0) x := (continuous_apply 0).continuousAt
  exact (hv.continuousAt.comp (f := fun u : V 4 => u 0) ht).smul
    (Atomize.continuousAt hz.continuousAt (hp.comp (f := fun u : V 4 => u 0) ht) (ht.eventually hd) f)

lemma packet_cont (bq : Band s T (x 0) q) (hx : Lim ‖sp x‖)
    (hP : Ev (ContinuousAt P (x 0))) (hD : Ev (∀ᶠ t in 𝓝 (x 0), (P t).depth ≤ d)) :
    Ev (ContinuousAt (packet s T P f) x) := by
  simp only [packet_open]
  exact ((aperture_jet bq.alive hx).cd.and (bq.body_cont hx hP hD)).mono fun h =>
    h.1.continuousAt.smul h.2

end Band

/-! ### Concentration where packet is visible -/

omit [Device] [Playback] [RedRead] in
/-- A subpower position estimate in comoving coordinates. -/
lemma Fine.position (ok : Scale.Ok) (hf : Fine a f) (ha : Std YY a)
    (h : ¬ ‖f y‖ ≺[powb] 1) :
    ‖y‖ ≲[CPU.sub] 1 := by
  by_contra h'
  have d : ¬ ‖y‖ ≲[CPU.sub] hh ^ (0 : ℝ) := by simpa only [Real.rpow_zero] using h'
  obtain ⟨r,sr,rp,z⟩ : ∃ r : Hy ℝ, Std YY r ∧ Ev (0 < r) ∧ hh ^ (-r) ≲[CPU.sub] ‖y‖ := by
    rw [ok.bound_iff] at d
    push Not at d
    obtain ⟨r,sr,rp,z⟩ := d
    simp only [zero_sub] at z
    exact ⟨r,sr,rp, by ugrow [z, ok.rpow_pos (-r)]⟩
  apply h
  refine ok.negl_iff.mpr fun b hb => ?_
  let N : Hy ℕ := ⌈(b - a) / r⌉₊
  have sN : Std YY N := by unfold N; ustd [hb,ha,sr]
  refine ((hf.typed_far ok z sN).val).trans (ok.rpow_le ?_)
  exact rp.mono fun hr =>
    sub_le_iff_le_add'.mp ((div_le_iff₀ hr).mp (Nat.le_ceil _))

omit [Device] [Playback] [RedRead] in
lemma moderate {z : Hy ℝ} (ok : Scale.Ok) (h : z ≲[sub] hh ^ a) (ha : Std YY a) :
    z ≲[powb] 1 :=
  (h.mono sub_le_powb).trans (ok.powb_rpow ha).1

namespace Band
variable [RatesOk]

lemma body_pin (bq : Band s T (x 0) q) (sq : Std YY q)
    (hd : Std YY (P (x 0)).depth) (hP : ‖P (x 0)‖ ≲[sub] hh ^ b)
    (hf : Fine a f) (ha : Std YY a) (hb : Std YY b)
    (h : ¬ ‖body s T P f x‖ ≺[powb] 1) :
    ‖feet s x‖ ≲[sub] hh ^ (q * (0.5 * α)) := by
  have mv := moderate bq.ok bq.volume (by ustd [sq, show Std YY S from by upar])
  unfold body at h
  have hf' : ‖finger s T x‖ ≲[sub] 1 :=
    Fine.position bq.ok (hf.act bq.ok hd hP) (by ustd [ha,hb]) (by vgrow [h,mv])
  have e : Ev ((rates s).dil (-(T - x 0)) * finger s T x = feet s x) :=
    .of_forall (by intro; rw [finger, ← mul_assoc, ← Rates.dil_add, neg_add_cancel, Rates.dil_zero, one_mul])
  vgrow [e, hf', (dilation_bound bq.ok (RatesOk.valid bq.alive) bq.nn bq.amp).2]

end Band

omit [Device] [Playback] [RedRead] in
lemma lim_mic {E : Type} [NormedAddCommGroup E] {x y : Hy E}
    (hx : Lim ‖x‖) (h : Mic a x y) : Lim ‖y‖ := by
  unfold Lim at *
  vgrow! [hx, h.tiny]

omit [Playback] in
lemma centered [RedOK] (hs : AlivePlate s) (ha : Std YY a) (hp : Ev (0 < a))
    (hx : ‖feet s x‖ ≲[sub] hh ^ a)
    (ht : Mic a t (x 0)) :
    Mic a (RedRead.chart s (tx t 0)) x := by
  have := hs.ok.fact
  have hr := RedOK.geom hs
  have hy : Mic a 0 (feet s x) := .of_pos ha hp (by simpa)
  have hu : Mic a (tx t (0 : V 3)) (RedRead.unchart s x) :=
    (ht.tx hy).trans (.of_eq (hr.unchart.time.mono fun h => by
      rw [feet, ← h x, tx_sp]))
  have hh : Lim ‖sp (tx t (0 : V 3))‖ := by simp; exact .zero
  have hm := hu.of_jet (fun _ h => (hr.chart.jet (lim_mic hh h.sp)).of_le (by upar)) ha hp (by upar)
  refine Mic.trans (.of_eq ?_) ((ht.tx hm).trans (.of_eq ?_))
  · exact hr.chart.time.mono fun h => by
      have e := tx_sp (RedRead.chart s (tx t 0))
      rw [h] at e
      exact e.symm
  · exact hr.right.mono fun h => by rw [h x, tx_sp]

namespace Band

lemma packet_pin [RatesOk] [RedOK] (bq : Band s T (x 0) q) (sq : Std YY q)
    (hx : Lim ‖sp x‖)
    (hd : Std YY (P (x 0)).depth) (hP : ‖P (x 0)‖ ≲[sub] hh ^ b)
    (hf : Fine a f) (ha : Std YY a) (hb : Std YY b)
    (h : ¬ ‖packet s T P f x‖ ≺[powb] 1)
    (hp : Ev (ρ ≤ q * (0.5 * α))) (ht : Mic ρ t (x 0)) :
    Mic ρ (RedRead.chart s (tx t 0)) x := by
  have ha' := moderate bq.ok (aperture_jet bq.alive hx).val (.const 0)
  simp only [packet_open] at h
  exact centered bq.alive (by upar) (by upar)
    ((bq.body_pin sq hd hP hf ha hb (by vgrow [h,ha'])).trans (bq.ok.rpow_le hp)) ht

end Band

/-! ### Coherence -/

section

omit [Device] [Playback] [RedRead]

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- Equal at any standard cost. -/
structure Together (x y : Hy E) : Prop where
  modest : ‖x‖ ≲[powb] 1
  gap : ‖x - y‖ ≺[powb] 1

namespace Together
variable {x y z : Hy E}

lemma real {x y : Hy ℝ} (h : x ≲[powb] 1) (g : x - y ≺[powb] 1) : Together x y :=
  ⟨h.abs, by ugrow [g]⟩

lemma real_gap {x y : Hy ℝ} (h : Together x y) : x - y ≺[powb] 1 := by
  ugrow [h.gap]

lemma symm (h : Together x y) : Together y x :=
  ⟨by vgrow! [h.modest, h.gap],
   by simpa only [norm_sub_rev] using h.gap⟩

lemma trans (h : Together x y) (g : Together y z) : Together x z := by
  have e : Ev (x - y + (y - z) = x - z) := .of_forall (sub_add_sub_cancel ..)
  exact ⟨h.modest, by vgrow [h.gap, g.gap, e]⟩

lemma mul {R : Type} [NormedRing R] {x y z w : Hy R} (h : Together x y) (g : Together z w) :
    Together (x * z) (y * w) := by
  have e : Ev ((x - y) * w + x * (z - w) = x * z - y * w) :=
    .of_forall (by intro; rw [sub_mul, mul_sub]; abel)
  exact ⟨by vgrow [h.modest,g.modest], by vgrow [e,h.modest,g.symm.modest,h.gap,g.gap]⟩

lemma smul [NormedSpace ℝ E] (h : Together a b) (g : Together x y) :
    Together (a • x) (b • y) := by
  have e : Ev ((a - b) • y + a • (x - y) = a • x - b • y) :=
    .of_forall (by intro; rw [sub_smul, smul_sub]; abel)
  exact ⟨by vgrow [h.modest,g.modest], by vgrow [e,h.modest,g.symm.modest,h.gap,g.gap]⟩

lemma mic (h : Together x y) : Mic 0 x y :=
  Mic.of_zero (by ugrow [level_le_powb, h.symm.gap])

lemma jet [NormedSpace ℝ E] [NormedSpace ℝ F] {f : Hy (E → F)}
    (h : Together x y) (ok : Scale.Ok) (ha : Std YY a)
    (hf : ∀ z : Hy E, Mic 0 x z → Jet 1 0 a f z) :
    Together (f x) (f y) := by
  have := ok.fact
  refine ⟨moderate ok (hf x (.refl _)).val ha, ?_⟩
  have m : ‖f x - f y‖ ≲[powb] 1 * ‖x - y‖ := by
    refine h.mic.symm.mean_value fun z hz => ?_
    have hfz := hf z (h.mic.trans hz)
    exact ⟨hfz.cd.mono (fun d => d.differentiableAt (by simp)),
      moderate ok (Jet.fderiv (k := 0) hfz).val (by ustd [ha])⟩
  ugrow [h.gap,m]

lemma exp (h : Together a b) (ok : Scale.Ok) (ha : Real.exp a ≲[powb] 1) :
    Together (Real.exp a) (Real.exp b) := by
  have hd : Together 0 (b - a) :=
    .real .zero (by simpa only [zero_sub, neg_sub] using h.real_gap)
  have t : Together (Real.exp 0) (Real.exp (b - a)) := hd.jet ok (.const 0) fun z hz =>
    ((Warm.of_lim (lim_mic (by simp only [norm_zero]; exact .zero) hz)).typed
      (.const _) (.of_forall (fun _ _ => Real.contDiff_exp.contDiffAt))).jet (.const 1)
  have u : Together (Real.exp a) (Real.exp a) := .real ha (by ugrow [])
  simpa only [← Real.exp_add, zero_add, sub_add_cancel] using t.mul u

end Together

end

section
omit [Device] [Playback] [RedRead]

variable {m : Type} [Fintype m] {f' : Hy (Profile n)}

/-- Propagation of tape agreement. -/
lemma Together.tape (ok : Scale.Ok) {W W' : Hy (WOp m n)} (h : Together W W')
    (hd : Std YY W.depth) (hd' : Std YY W'.depth)
    (hf : Fine a f) (ha : Std YY a) (e : ∀ c : Hy ℝ, Std YY c → Fine c (f - f'))
    {c : Hy ℝ} (hc : Std YY c) :
    Fine c (W.act f - W'.act f') := by
  have hs : Std YY (W - W').depth :=
    (hd.map₂ hd' max).of_le (.of_forall (WOp.depth_sub_le (le_max_left ..) (le_max_right ..)))
  have hg : Fine c ((W - W').act f) := by
    simpa only [sub_add_cancel] using hf.act ok hs
      (ok.negl_iff.mp h.gap (c - a) (by ustd [hc,ha]))
  obtain ⟨r,hr,b⟩ := ok.moderate_iff.mp h.symm.modest
  have hg' : Fine c (W'.act (f - f')) := by
    simpa only [add_sub_cancel] using (e (c - r) (by ustd [hc,hr])).act ok hd' b
  simpa only [WOp.act_sub,LinearMap.sub_apply,map_sub,sub_add_sub_cancel] using hg.add hg'

lemma Together.act (ok : Scale.Ok) {W W' : Hy (WOp m n)} (h : Together W W')
    (hd : Std YY W.depth) (hd' : Std YY W'.depth)
    (hf : Fine a f) (ha : Std YY a) (e : ∀ c : Hy ℝ, Std YY c → Fine c (f - f'))
    {y' : Hy (V 3)} (hy : Together y y') :
    Together (W.act f y) (W'.act f' y') := by
  obtain ⟨r,hr,b⟩ := ok.moderate_iff.mp h.modest
  have hm := hy.jet ok (hr.map₂ ha (· + ·)) (fun z _ => ((hf.act ok hd b).typed z).jet (.const 1))
  exact hm.trans ⟨hm.symm.modest, ok.negl_iff.mpr (fun _ hc => (h.tape ok hd hd' hf ha e hc).value y')⟩

end

/-- Adjacent station choices. -/
structure Paired (s z : Hy Plate) : Prop where
  left : AlivePlate s
  right : AlivePlate z
  adj : Ev (cal.Adj s z)

variable {z : Hy Plate}

namespace Band

omit [RedRead]

lemma lam_pow (bq : Band s T t q) (sq : Std YY q) :
    lam s (T - t) ≐[powb] 1 :=
  by ugrow [bq.amp, bq.ok.powb_rpow (sq.map Neg.neg), sub_le_powb]

lemma near [FlightOk] (bq : Band s T t q) (sq : Std YY q) :
    NearTime t T := (FlightOk.at_plate bq.alive).to_near (bq.lam_pow sq)

lemma near₀ [FlightOk] (bq : Band s T t q) (sq : Std YY q) :
    NearTime 0 (T - t) := by
  unfold NearTime
  simp only [sub_zero]; exact bq.near sq

lemma roll [FlightOk] (bq : Band s T t q) {u : Hy ℝ} (h : Lim (u - t)) : Band s T u q := by
  have g : lam s (t - u) ≐[sub] 1 :=
    (FlightOk.at_plate bq.alive).limited (by simpa only [neg_sub] using h.neg)
  refine ⟨bq.alive,bq.unit,?_⟩
  have e : Ev (lam s (T - t) * lam s (t - u) = lam s (T - u)) :=
    .of_forall (by intro; simp only [lam, ← Real.exp_add, ← add_mul, sub_add_sub_cancel])
  ugrow [bq.amp,g,e]

end Band

namespace Paired
variable (h : Paired s z)
include h

section
omit [Playback]

lemma red [RedOK] : AgreesRed s z := RedOK.agrees h.left h.right h.adj

lemma loc [RedOK] (hx : Lim ‖sp x‖) : Together (feet s x) (feet z x) := by
  have e : Ev (‖feet s x - feet z x‖ ≤ ‖RedRead.unchart s x - RedRead.unchart z x‖) :=
    .of_forall (norm_sp_le (RedRead.unchart s x - RedRead.unchart z x))
  exact ⟨(feet_lim h.left hx).mono level_le_powb, by ugrow [e, h.red.unchart hx]⟩

lemma cut [RedOK] (hx : Lim ‖sp x‖) : Together (aperture s x) (aperture z x) := by
  have hc := (h.loc hx).jet h.left.ok (.const 0) (fun _ hy =>
    ((RedOK.geom h.left).cut (lim_mic (feet_lim h.left hx) hy)).jet (.const 1))
  exact hc.trans ⟨hc.symm.modest, by unfold aperture; ugrow [h.red.cut (feet_lim h.right hx)]⟩

lemma mixed [RedOK] (t : Hy ℝ) : Together (RedRead.mixed s t) (RedRead.mixed z t) :=
  .real (((RedOK.geom h.left).mixed t).1.mono level_le_powb) (h.red.mixed t)

end

variable [FlightOk]
section
omit [RedRead]

lemma flight : TwinFlight s z := FlightOk.twin h.left h.right h.adj

lemma wave (bq : Band s T t q) (sq : Std YY q) :
    Together (lam s (T - t)) (lam z (T - t)) :=
  .real (bq.lam_pow sq).1 (h.flight.exp _ (bq.near₀ sq))

lemma band (bq : Band s T t q) (sq : Std YY q) :
    Band z T t q := by
  refine ⟨h.right,bq.unit,?_⟩
  ugrow [(h.wave bq sq).real_gap,bq.lam_pow sq,bq.amp,sub_le_powb]

variable [RatesOk]

lemma dil (bq : Band s T t q) (sq : Std YY q) :
    Together ((rates s).dil (T - t)) ((rates z).dil (T - t)) :=
  ⟨moderate bq.ok bq.dil (sq.map Neg.neg), h.flight.dil _ (bq.near₀ sq)⟩

lemma volume (bq : Band s T t q) (sq : Std YY q) :
    Together (vol s (T - t)) (vol z (T - t)) := by
  have m : Together (-(rates s).m) (-(rates z).m) :=
    .real ((lim_m h.left).neg.mono level_le_powb) (by
      have e : Ev (-(rates s).m - -(rates z).m = -((rates s).m - (rates z).m)) :=
        .of_forall (by intro; abel)
      ugrow [e,h.flight.m])
  have k : Together (rates s).κ (rates z).κ :=
    ⟨((lim_κ h.left).mono level_le_powb).abs, by
      change ‖(rates s - rates z).1‖ ≺[powb] 1
      vgrow [RatesOk.close h.left h.right h.adj]⟩
  have mt : T - t ≲[powb] 1 :=
    ((bq.near sq).mono level_le_powb).trans (bq.ok.L_sub.1.mono sub_le_powb)
  have time : Together (T - t) (T - t) := .real mt (by ugrow [])
  have v := moderate bq.ok bq.volume (by ustd [sq, show Std YY S from by upar])
  simp only [vol,lam,← Real.exp_mul] at v ⊢
  exact ((time.mul k).mul m).exp bq.ok v

end

/-- Adjacent station choices give negligibly different packets. -/
lemma packet_pair [RedOK] [RatesOk] {P' : Hy (ℝ → Word n)} {f' : Hy (Profile n)}
    (bq : Band s T (x 0) q) (sq : Std YY q) (hx : Lim ‖sp x‖)
    (hP : Together (P (x 0)) (P' (x 0)))
    (hd : Std YY (P (x 0)).depth) (hd' : Std YY (P' (x 0)).depth)
    (hf : Fine a f) (ha : Std YY a) (e : ∀ c : Hy ℝ, Std YY c → Fine c (f - f')) :
    Together (packet s T P f x) (packet z T P' f' x) := by
  simp only [packet_open]
  exact (h.cut hx).smul <| (h.volume bq sq).smul <|
    hP.act bq.ok hd hd' hf ha e ((h.dil bq sq).mul (h.loc hx))

end Paired

/-! ### Pointwise packet algebra -/

@[expose] def ringUp :
    Hy (Plate → ℝ → ℝ → Word n →ₗ[ℝ] Word n) :=
  fun s T t =>
    (RedRead.mixed s t * lam s (T - t)) •
    { toFun := fun W => Dz * W
      map_add' := WOp.mul_add Dz
      map_smul' := fun c W => WOp.mul_smul Dz W c }

@[expose] def lamp :
    Hy (Plate → ℝ → Profile n → V 4 → Word n →ₗ[ℝ] (EAlg.SymIx → ℝ)) :=
  fun s T f x =>
    (aperture s x * vol s (T - x 0)) •
    { toFun := fun W => W.act f (finger s T x)
      map_add' := by intro W W'; rw [WOp.act_add]; rfl
      map_smul' := by intro c W; rw [WOp.act_smul]; rfl }

@[expose] def strike :
    Hy (Plate → ℝ → Profile n → V 4 → Word n →ₗ[ℝ] (EAlg.SymIx → ℝ)) :=
  fun s T f x => (lamp s T f x).comp (ringUp s T (x 0))
section
omit [Device] [Scale]
variable [UIdx] (s : Plate) (T : ℝ) (P : ℝ → Word n) (f : Profile n) (x : V 4)

lemma packet_eq : packet s T P f x = lamp s T f x (P (x 0)) := by rw [packet]; rfl

lemma signal_packet : signal s T P f = packet s T (fun t => ringUp s T t (P t)) f := by
  rw [signal]; rfl

lemma signal_eq : signal s T P f x = strike s T f x (P (x 0)) := by
  rw [signal_packet, packet_eq]; rfl

lemma lamp_apply (W : Word n) : lamp s T f x W =
    (aperture s x * vol s (T - x 0)) • W.act f (finger s T x) := rfl

omit [Fintype n] in
lemma ringUp_apply (t : ℝ) (W : Word n) :
    ringUp s T t W = (RedRead.mixed s t * lam s (T - t)) • (Dz * W) := rfl

lemma strike_apply (W : Word n) :
    strike s T f x W = lamp s T f x (ringUp s T (x 0) W) := rfl

lemma strike_prod {m : Type} [Fintype m] (h : ∀ N, Mom N f) (W : Word m) (U : WOp m n) :
    strike s T f x (W * U) = strike s T (U.act f) x W := by
  simp only [strike_apply, lamp_apply, ringUp_apply]
  rw [← WOp.mul_assoc, ← WOp.smul_mul, WOp.act_mul (h _)]

end

lemma Band.lamp_val [RedOK] [RatesOk] (bq : Band s T (x 0) q) (hx : Lim ‖sp x‖)
    {W : Hy (Word n)} (hd : Std YY W.depth) (h : ‖W‖ ≲[sub] hh ^ b) (hf : Fine a f) :
    ‖lamp s T f x W‖ ≲[sub] hh ^ (q * S - 12 + (b + a)) := by
  simpa only [packet_eq] using bq.packet_val (P := fun _ => W) hx hd h hf

lemma Paired.lamp_pair [FlightOk] [RedOK] [RatesOk] (h : Paired s z)
    (bq : Band s T (x 0) q) (sq : Std YY q) (hx : Lim ‖sp x‖)
    {W W' : Hy (Word n)} (hw : Together W W') (hd : Std YY W.depth) (hd' : Std YY W'.depth)
    {f' : Hy (Profile n)} (hf : Fine a f) (ha : Std YY a)
    (e : ∀ c : Hy ℝ, Std YY c → Fine c (f - f')) :
    Together (lamp s T f x W) (lamp z T f' x W') := by
  simpa only [packet_eq] using h.packet_pair (P := fun _ => W) (P' := fun _ => W')
    bq sq hx hw hd hd' hf ha e

/-! ### Pitch -/

section
omit [RedRead]
variable {i p : Hy ℤ}

omit [Device] [Playback] in
lemma exponent_unique (ok : Scale.Ok) {r q c : Hy ℝ} (sr : Std YY r) (sq : Std YY q)
    (h : c ≐[sub] hh ^ (-r)) (g : c ≐[sub] hh ^ (-q)) : Ev (r = q) := by
  have a := (ok.rpow_le_rpow (sr.map Neg.neg) (sq.map Neg.neg)).mp (h.2.trans g.1)
  have b := (ok.rpow_le_rpow (sq.map Neg.neg) (sr.map Neg.neg)).mp (g.2.trans h.1)
  upar [a,b]

omit [Playback] in
lemma start_short (i : Hy ℤ) : Ev (start i ∈ shortBand i) :=
  .of_forall ⟨sub_le_self _ (by positivity),
    (cal.time_strictMono (cal.write_lt_check i)).le.trans (le_add_of_nonneg_right (by positivity))⟩

lemma pitch_window [FlightOk] (hi : AliveStack i) (hp : Ev (p ∈ pages (dest i))) :
    ∃ q : Hy ℝ, PageExp i p q ∧ Ev (q ∈ Set.Icc (1 - 1.03 * δ) (1 - 0.97 * δ)) := by
  obtain ⟨q,sq,hq,g⟩ := (FlightOk.at_plate hi.plate).page hi p hp _ (start_short i)
  exact ⟨q,⟨sq,g⟩,hq⟩

omit [Scale] in
theorem pitch [FlightOk] [RatesOk] : Pitch where
  amplitude h kp hk hq := amplitude_rate h.ok kp hk hq (m_range h)
  exp hi hp := (pitch_window hi hp).imp fun _ => And.left
  window hi hp h := by
    obtain ⟨r,hr,e⟩ := pitch_window hi hp
    filter_upwards [e, exponent_unique hi.plate.ok h.1 hr.1 h.2 hr.2] with _ e g
    rwa [g]
  page {_ i p q t} hi h ht := by
    have g := (FlightOk.at_plate hi.plate).limited (d := start i - t) (by
      simpa only [neg_sub] using ht.neg)
    have e : Ev (pageK i p (start i) * Real.exp ((start i - t) * (rates (cal.labelStack i)).κ) =
        pageK i p t) :=
      .of_forall (by intro; simp only [pageK,lam,← Real.exp_add,← add_mul,sub_add_sub_cancel])
    ugrow [e,h.2,g]
end

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Bridge.pitch

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Bridge
