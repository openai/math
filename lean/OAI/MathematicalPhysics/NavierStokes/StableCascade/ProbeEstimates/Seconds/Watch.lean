module

public import OAI.Analysis.IncompressibleFlow.Vorticity.Chamber.SpeedJetTheory
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ProbeEstimates.Slice
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Trend
import OAI.MathematicalPhysics.NavierStokes.StableCascade.MaterialEstimates
import OAI.MathematicalPhysics.NavierStokes.StableCascade.Activation.Spacetime.SmoothingUnderFeedback

/-!
# Clocking a session

This will supply a literal raw speed film through cavity time.
Its printing will cost only polynomially much (even Taylor
control). Then we can issue a derivative *tape* tracking the
actual burn, and quote sharper prices in `Ticking`.

For the compensation calculation, see Paper IV (clock transport).
Through an interval with smooth weather, the right-hand side is
a smooth field (up to a change at the final instant). Given a
speed variation and its integral, differentiate weather accordingly;
the variation of vorticity is the right-hand side multiplied by
this integral. We check directly with linearized uniqueness.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.Calculus.JointSpatial OAI.Analysis.Calculus.RightDerivative
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.ProbeEstimates

open Set Filter Topology
open scoped FastVector ContDiff

namespace Seconds

open Chamber
open scoped FastVorticity

@[expose] public section

abbrev Field := ℝ → R3 → R3

def inflow (L : ℝ) (H w : Field) : Field :=
  fun t => H t + biotSavart L (w t)

def turn (ν : ℝ) (v w : Field) : Field :=
  fun t => ν • coordLaplacian (w t) - lieTwo (v t) (w t)

end

/-! ## Smooth segment -/

section

def turn' (ν : ℝ) (v v' w p : Field) : Field :=
  fun t => ν • coordLaplacian (p t) - (lieTwo (v' t) (w t) + lieTwo (v t) (p t))

structure Weather (L a b : ℝ) (H H' : Field) : Prop where
  cx : CxPer ∞ L H (Icc a b)
  cx' : CxPer ∞ L H' (Icc a b)
  dt : HasDtR H H' (Icc a b)

structure Fair (L ν a b : ℝ) (A : Chamber.Load) (H H' : Field) : Prop
    extends Weather L a b H H' where
  speed : ∀ t ∈ Ico a b, A.σ t = 1
  visc : ∀ t ∈ Ico a b, A.ν t = ν
  wind : EqOn A.H H (Ico a b)

structure Shift (ν a b : ℝ) (B : Chamber.Load) (H H' : Field) (r : ℝ → ℝ) : Prop where
  speed : HasDerivR r B.σ (Icc a b)
  visc : ∀ t ∈ Ico a b, B.ν t = B.σ t * ν
  wind : ∀ t ∈ Ico a b, B.H t = B.σ t • H t + r t • H' t

variable {L ν a b : ℝ} {A B : Chamber.Load} {H H' w p u : Field} {r : ℝ → ℝ}

local notation "I" => Icc a b

lemma Weather.of_smooth (h : Material.SmoothPer L univ H) :
    Weather L a b H (fun t x => deriv (fun r => H r x) t) :=
  ⟨h.cx.mono (subset_univ _), (h.dt isOpen_univ).cx.mono (subset_univ _),
    h.hasDtR.mono (subset_univ _)⟩

lemma modify {f g g' : Field} (h : HasDtR f g I)
    (e : ∀ t ∈ Ico a b, ∀ x, g t x = g' t x) : HasDtR f g' I :=
  h.congr_Ico (fun _ _ => rfl) (fun t ht => (funext (e t ht)).symm)

lemma Weather.turn {v v' : Field}
    (hv : Weather L a b v v') (hw : Weather L a b w p) (hL : 0 < L) (ν : ℝ) :
    HasDtR (turn ν v w) (turn' ν v v' w p) I := by
  have dl := HasDtR.lin hw.dt hL (.coordLaplacian ℝ) (hw.cx.of_le (by per_order))
    ((hw.cx'.of_le (by per_order)).cxRPer hL isCompact_Icc)
  exact (dl.map (ν • ContinuousLinearMap.id ℝ R3)).sub
    (HasDtR.bil hv.dt hw.dt hL .lieTwo (hv.cx.of_le (by per_order)) (hw.cx.of_le (by per_order))
      ((hv.cx'.of_le (by per_order)).cxRPer hL isCompact_Icc)
      ((hw.cx'.of_le (by per_order)).cxRPer hL isCompact_Icc))

lemma Fair.velocity (h : Fair L ν a b A H H') {t} (ht : t ∈ Ico a b) (w) :
    Chamber.vel L A w t = inflow L H w t := by
  rw [Chamber.vel, inducedSpeed, h.wind ht, h.speed t ht, one_smul]
  rfl

variable [KernelTheory]

lemma inflow_cx (hL : 0 < L) (h : CxPer ∞ L H I) (hw : CxPer ∞ L w I) :
    CxPer ∞ L (inflow L H w) I :=
  h.add (hw.lin hL (.biotSavart hL) (by per_order))

lemma Weather.inflow (h : Weather L a b H H') (hw : Weather L a b w p) (hL : 0 < L) :
    Weather L a b (inflow L H w) (inflow L H' p) :=
  ⟨inflow_cx hL h.cx hw.cx, inflow_cx hL h.cx' hw.cx',
    h.dt.add (HasDtR.lin hw.dt hL (.biotSavart hL) (hw.cx.of_le (by per_order))
      ((hw.cx'.of_le (by per_order)).cxRPer hL isCompact_Icc))⟩

local notation "Pw" => turn ν (inflow L H w) w

lemma Fair.rates (h : Fair L ν a b A H H') (hw : Chamber.Sol L A w I) :
    Weather L a b w Pw := by
  refine ⟨hw.cx, ?_, ?_⟩
  · have lapcx : CxPer ∞ L (fun t => coordLaplacian (w t)) I :=
      hw.cx.lin hw.pos (.coordLaplacian ℝ) (by per_order)
    exact (lapcx.smul_time (continuousOn_const (c := ν))).sub
      ((inflow_cx hw.pos h.cx hw.cx).bil hw.cx hw.pos .lieTwo (by per_order) (by per_order))
  · refine modify hw.eqn (fun t ht x => ?_)
    rw [h.visc t ht, h.velocity ht]
    rw [Pi.zero_apply, Pi.zero_apply, add_zero]
    rfl

lemma Fair.changes (h : Fair L ν a b A H H') (hw : Chamber.Sol L A w I) :
    HasDtR Pw (turn' ν (inflow L H w) (inflow L H' Pw) w Pw) I :=
  (h.toWeather.inflow (h.rates hw) hw.pos).turn (h.rates hw) hw.pos _

omit [KernelTheory] in
lemma response (h : Fair L ν a b A H H') (hs : Shift ν a b B H H' r)
    {t} (ht : t ∈ Ico a b) (w p : Field) :
    Chamber.vel₁ L A w B (fun t => r t • p t) t =
      B.σ t • inflow L H w t + r t • inflow L H' p t := by
  rw [Chamber.vel₁, Chamber.vel, inducedSpeed, biotSavart_smul, h.speed t ht, one_smul, hs.wind t ht,
    inflow, inflow, smul_add, smul_add]
  abel

omit [KernelTheory] in
lemma dt_smul {p q : Field} {d} (hr : HasDerivR r d I) (hp : HasDtR p q I) :
    HasDtR (fun t => r t • p t) (fun t => r t • q t + d t • p t) I :=
  fun x => ⟨hr.cont.smul (hp x).cont, fun t ht =>
    (hr.deriv t ht).smul ((hp x).deriv t ht)⟩

lemma shifted (h : Fair L ν a b A H H') (hw : Chamber.Sol L A w I)
    (hs : Shift ν a b B H H' r) (hb : B.Reg L I) :
    Chamber.Linearized L A w B (fun t => r t • Pw t) I := by
  refine ⟨hw, hb, (h.rates hw).cx'.smul_time hs.speed.cont, ?_⟩
  refine modify (dt_smul hs.speed (h.changes hw)) (fun t ht x => ?_)
  have hv := h.toWeather.inflow (h.rates hw) hw.pos
  have h1 : DifferentiableAt ℝ (B.σ t • inflow L H w t) x :=
    ((hv.cx.slice t (Ico_subset_Icc_self ht)).smooth.differentiable (by simp) x).const_smul _
  have h2 : DifferentiableAt ℝ (r t • inflow L H' Pw t) x :=
    ((hv.cx'.slice t (Ico_subset_Icc_self ht)).smooth.differentiable (by simp) x).const_smul _
  rw [Chamber.force₁, response h hs ht, h.velocity ht, h.visc t ht, hs.visc t ht,
    lieTwo_op.const_smul_right_pi, Pi.sub_apply, lieTwo_op.add_left_pi h1 h2,
    lieTwo_op.const_smul_left_pi, lieTwo_op.const_smul_left_pi,
    show coordLaplacian (r t • Pw t) x = _ from coordLaplacian_const_smul (r t) (Pw t) x]
  simp only [turn', turn, Pi.smul_apply, Pi.add_apply, Pi.sub_apply]
  module

variable [Chamber.SpeedJetTheory]

lemma with_clock (h : Fair L ν a b A H H') (hs : Shift ν a b B H H' r)
    (hab : a ≤ b) (hr : r a = 0) (hlin : Chamber.Linearized L A w B u I) (h0 : u a = 0) :
    EqOn u (fun t => r t • Pw t) I :=
  Chamber.linearized_unique hab hlin (shifted h hlin.toSol hs hlin.reg₁) (by rw [hr, zero_smul, h0])

omit [KernelTheory] in
lemma asleep (hab : a ≤ b) (hlin : Chamber.Linearized L A w B u I) (h0 : u a = 0)
    (hb : ∀ t ∈ Ico a b, B.σ t = 0 ∧ B.ν t = 0 ∧ B.H t = 0) :
    EqOn u 0 I := by
  refine Chamber.linearized_unique hab hlin ⟨hlin.toSol, hlin.reg₁, .zero, ?_⟩ h0
  refine modify (.const 0 I) (fun t ht x => ?_)
  obtain ⟨e, f, g⟩ := hb t ht
  simp [Chamber.force₁, Chamber.vel₁, Chamber.vel, inducedSpeed, e, f, g, biotSavart_zero,
    lieTwo_op.zero_left, lieTwo_op.zero_right]

end

/-! ## Watching the activation -/

open Analysis.AsymptoticField Activation PhysicalCascade CavityDisplay

@[expose] public section

variable [Scale] [Params]

abbrev test (i : ℕ) := Ico 1 (lastTime i)
abbrev first : ℝ := 0.18

def slope (i : ℕ) (H w : Field) : Field :=
  turn (vpow (-2) i) (inflow (AmbientField.P i) H w) w

omit [Scale] [Params] in
lemma first_one : first ≤ 1 := by unfold first; norm_num

section

omit [Params]

lemma test_closed {i} : test i ⊆ pockets i := Ico_subset_Icc_self

lemma pockets_life {i} : pockets i ⊆ R.life i := Icc_subset_Icc_left first_one

lemma test_life {i} : test i ⊆ R.life i := test_closed.trans pockets_life

end

variable [Tests.Cuts] [Main.Downbeat] [Almanac] [Screens] [PressureFeedback.Cage.Cloud]

structure Watch {i : ℕ} (x : R.Inp i) (H w : Field) (B : ℝ) (f : R.Fax i) : Prop where
  base : AmbientField.Clockbase i x.2 H B
  sol : Chamber.Sol (AmbientField.P i) (R.load x.2) w (R.life i)
  start : w first = curl x.1
  marks : R.Marks i w f
  fee : R.Fee i w (R.load x.2)
  stop : Main.Downbeat.stop i ≤ 1
  end_ge : 1 ≤ lastTime i

end

variable [Scale] [p : Params]

def accel (i : ℕ) (H w : Field) : Field :=
  let p := slope i H w
  turn' (vpow (-2) i) (inflow (AmbientField.P i) H w)
    (inflow (AmbientField.P i) (AmbientField.dt H) p) w p

section

variable [Tests.Cuts] [Main.Downbeat] [Almanac] [Screens] [PressureFeedback.Cage.Cloud]

namespace Watch

variable {i : ℕ} {x : R.Inp i} {H w : Field} {B : ℝ} {f : R.Fax i}
variable (h : Watch x H w B f)

include h

lemma speed (t) : (R.load x.2).σ t = 1 := by
  simp [R.load, R.speed, R.rate, h.base.rate]

public lemma wind {t} (ht : t ∈ test i) : (R.load x.2).H t = H t := by
  rw [R.load, Load.H_mk, ite_eq_left ht.2, h.base.read ht]

lemma fair :
    Fair (AmbientField.P i) (vpow (-2) i) 1 (lastTime i) (R.load x.2) H (AmbientField.dt H) where
  toWeather := Weather.of_smooth ⟨fun _ _ _ => h.base.smooth.contDiffAt, fun t _ => h.base.per t⟩
  speed t _ := h.speed t
  visc t _ := by
    rw [R.load, Load.ν_mk, show R.speed x.2 t = 1 from h.speed t, h.base.rate]
    simp
  wind _ := h.wind

section
variable [KernelTheory]

lemma rates : Weather (AmbientField.P i) 1 (lastTime i) w (slope i H w) :=
  h.fair.rates (h.sol.mono pockets_life)

lemma changes : HasDtR (slope i H w) (accel i H w) (pockets i) :=
  h.fair.changes (h.sol.mono pockets_life)

end

variable {e : AmbientField.Raw.WEnv i} (he : AmbientField.Clockrise i H e)
include he

omit h [Tests.Cuts] [Almanac] [Screens] [PressureFeedback.Cage.Cloud] [Main.Downbeat] in
lemma rate (t) : R.rate e t = e.2.2 t := by
  unfold R.rate
  split
  · rfl
  · exact (he.off ‹_›).2.symm

lemma shift (reg : BRCOn (R.dload x.2 e).σ (R.life i)) :
    Shift (vpow (-2) i) 1 (lastTime i) (R.dload x.2 e) H (AmbientField.dt H)
      (fun t => ∫ s in 1..t, e.2.2 s) where
  speed := by
    have r := reg.mono pockets_life
    rw [← show (R.dload x.2 e).σ = ⇑(e.2.2) from funext (rate he)]
    exact r.cont.hasDerivR_integral (r.intervalIntegrable h.end_ge)
  visc t _ := by
    rw [R.dload, Load.ν_mk, Load.σ_mk, he.post, h.base.rate]
    simp [mul_comm]
  wind t ht := by
    rw [R.dload, Load.H_mk, Load.σ_mk, ite_eq_left ht.2, R.read, ite_eq_right
      (not_lt.mpr (h.stop.trans ht.1)), he.read _ ht, rate he]

lemma off {t} (ht : t < 1) :
    (R.dload x.2 e).σ t = 0 ∧ (R.dload x.2 e).ν t = 0 ∧ (R.dload x.2 e).H t = 0 := by
  obtain ⟨h1, h2⟩ := he.off (t := t) (fun h => ht.not_ge h.1)
  simp [R.dload, rate he, h2, he.post, ht.trans_le h.end_ge, R.read, he.low, h1]
  split <;> rfl

variable [Chamber.SpeedTheory]

variable [KernelTheory] [Chamber.SpeedJetTheory]

lemma clock {w' u : Field} {f' g}
    (p : R.Plays x (0, e) 0 0 w' u f' g) :
    EqOn u 0 (Icc first 1) ∧
    ∀ t ∈ test i, u t = (∫ s in 1..t, e.2.2 s) • slope i H w t := by
  have start : u first = 0 := by
    rw [p.begin, add_zero]
    exact funext (curl_op.const 0)
  have zero := asleep first_one (p.sol.mono (Icc_subset_Icc_right h.end_ge))
    start (fun _ ht => h.off he ht.2)
  refine ⟨zero, fun t ht => ?_⟩
  have us := with_clock h.fair (h.shift he p.sol.reg₁.speed) h.end_ge
    (by simp) (p.sol.mono pockets_life) (zero ⟨first_one, le_rfl⟩) (test_closed ht)
  have eq := p.sol.toSol.unique h.sol (first_one.trans h.end_ge)
    ((p.start.trans (add_zero _)).trans h.start.symm) (test_life ht)
  rw [us]
  simp only [slope, turn, inflow, eq]

end Watch

end

/-! ## Taylor receipts -/

open Spacetime (Stock)

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b C : ℝ} {f g h : ℝ → E}

omit [Scale] p in
lemma bend (df : HasDerivR f g (uIcc a b)) (dg : HasDerivR g h (uIcc a b))
    (p : ∀ s ∈ uIcc a b, ‖h s‖ ≤ C) :
    ‖f b - f a - (b - a) • g a‖ ≤ C * (b - a) ^ 2 := by
  have hlin : HasDerivR (fun t => (t - a) • g a) (fun _ => g a) (uIcc a b) := by
    refine hasDerivR_of_deriv fun t _ => ?_
    simpa using (((hasDerivAt_id' t).sub_const a).smul_const (g a)).hasDerivWithinAt
      (s := uIcc a b)
  have hc := (norm_nonneg _).trans (p _ left_mem_uIcc)
  rw [← sq_abs, sq, ← mul_assoc, sub_right_comm]
  convert (df.sub hlin).norm_sub (C := C * |b - a|) ?_ right_mem_uIcc left_mem_uIcc using 1
  · simp
  intro s hs
  have hm := Ico_subset_Icc_self hs
  have sub := uIcc_subset_uIcc left_mem_uIcc hm
  exact (dg.norm_sub (fun _ hu => p _ (Ico_subset_Icc_self hu)) hm left_mem_uIcc).trans
    (mul_le_mul_of_nonneg_left (abs_sub_le_of_uIcc_subset_uIcc sub) hc)

end

section

def wharf : Spacetime.Venue :=
  ⟨AmbientField.P, holds_of_all fun i => scalePower_pos _ i, polyGrowth_scalePower _⟩

lemma transport {k} {f g}
    (hf : Stock wharf (k + 1) f) (hg : Stock wharf (k + 1) g) :
    Stock wharf k (fun i => lieTwo (f i) (g i)) :=
  (hf.weaken (Nat.le_succ _)).transport (hg.weaken (Nat.le_succ _)) hf hg

lemma diff {k} {f g} (hf : Stock wharf k f) (hg : Stock wharf k g) :
    Stock wharf k (fun i => f i - g i) := by
  simp_rw [sub_eq_add_neg]
  exact hf.add hg.neg

lemma store {k} {f} {C : RepresentativeSequence ℝ}
    (hc : PolyGrowth C)
    (hf : Ev i, SpatiallyPeriodic ∞ (AmbientField.P i) (f i) ∧ bcNorm k (f i) ≤ C i) :
    Stock wharf k f :=
  ⟨hf.mono fun _ h => h.1, C, hc, hf.mono fun _ h => h.2.trans_eq (mul_one _).symm⟩

variable [Tests.Cuts] [Main.Downbeat] [Almanac] [Screens] [PressureFeedback.Cage.Cloud]
  [KernelTheory]

variable {x : ∀ i, R.Inp i} {B : RepresentativeSequence ℝ}
  {H w : RepresentativeSequence Field} {f : ∀ i, R.Fax i}
  (hb : PolyGrowth B)
  (hw : Ev i, Watch (x i) (H i) (w i) (B i) (f i))

include hb hw

lemma fuel {t : RepresentativeSequence ℝ} (ht : Ev i, t i ∈ test i) :
    Stock wharf 0 (fun i => slope i (H i) (w i) (t i)) ∧
    Stock wharf 0 (fun i => accel i (H i) (w i) (t i)) := by
  have sw : Stock wharf 20 (fun i => w i (t i)) := by
    refine store (C := high 929) (polyGrowth_scalePower _) ?_
    filter_upwards [hw, ht] with i h hti
    exact ⟨h.sol.cx.slice _ (test_life hti), h.fee.cost _ (test_life hti)⟩
  have sh : Stock wharf 20 (fun i => H i (t i)) := by
    refine store (C := big 511) (polyGrowth_scalePower _) ?_
    filter_upwards [hw, ht] with i h hti
    rw [← h.fair.wind hti]
    exact ⟨h.sol.reg.ambient.slice _ (test_life hti), h.fee.ambient _ (test_life hti)⟩
  have dh : Stock wharf 1 (fun i => AmbientField.dt (H i) (t i)) := by
    refine store hb ?_
    filter_upwards [hw, ht] with i h hti
    exact ⟨h.fair.cx'.slice _ (test_closed hti), (h.base.fee _ (test_closed hti)).2⟩
  have sv := sh.add sw.bs
  have ν : PolyGrowth (vpow (-2)) := polyGrowth_scalePower _
  have p : Stock wharf 2 (fun i => slope i (H i) (w i) (t i)) :=
    diff (((sw.weaken (by decide)).lin (.coordLaplacian ℝ)).smul ν)
      (transport (sv.weaken (by decide)) (sw.weaken (by decide)))
  have dv := dh.add (p.weaken (by decide)).bs
  exact ⟨p.weaken (by decide),
    diff ((p.lin (.coordLaplacian ℝ)).smul ν)
      ((transport dv (sw.weaken (by decide))).add
        (transport (sv.weaken (by decide)) (p.weaken (by decide))))⟩

def Bill (i : ℕ) (H w : Field) (c : ℝ) : Prop :=
  ∀ t ∈ test i, (∀ y, ‖slope i H w t y‖ ≤ c) ∧ ∀ y, ‖accel i H w t y‖ ≤ c

lemma bill : ∃ C, PolyGrowth C ∧ (∀ i, 1 ≤ C i) ∧ (Ev i, Bill i (H i) (w i) (C i)) := by
  let bd i t c :=
    (∀ y, ‖slope i (H i) (w i) t y‖ ≤ c) ∧
    ∀ y, ‖accel i (H i) (w i) t y‖ ≤ c
  have cost : ∀ t : RepresentativeSequence ℝ, (Ev i, t i ∈ test i) →
      ∃ C, PolyGrowth C ∧ (Ev i, bd i (t i) (C i)) := by
    intro t ht
    obtain ⟨p, q⟩ := fuel hb hw ht
    refine ⟨_, p.poly.add q.poly, ?_⟩
    filter_upwards [p.slice 0, q.slice 0, wharf.pos] with i s a pos
    exact ⟨fun y => (s.norm_le pos y).trans
        (le_add_of_nonneg_right (Spacetime.bc_nn ..)),
      fun y => (a.norm_le pos y).trans
        (le_add_of_nonneg_left (Spacetime.bc_nn ..))⟩
  exact Spacetime.uniform_on bd (fun _ _ _ _ le h =>
    ⟨fun y => (h.1 y).trans le, fun y => (h.2 y).trans le⟩) cost

end

/-! ## Printing the speed -/

omit p in
lemma test_window {i} : test i ⊆ R.window i :=
  Ico_subset_Ico_left first_one

public structure Needle {i} (f g : R.Fax i) (p : Field) (D : ℝ) : Prop where
  on {t} : t ∈ test i → ⇑(g t) = peek i (p t)
  norm_le : ‖g‖ ≤ D
  bend (s) : s ∈ test i → ∀ t ∈ test i,
    ‖f t - f s - (t - s) • g s‖ ≤ D * (t - s) ^ 2

variable [Tests.Cuts] [Main.Downbeat] [Almanac] [Screens] [PressureFeedback.Cage.Cloud] [KernelTheory]

lemma needle {i} {x : R.Inp i} {H w B f} (h : Watch x H w B f)
    {C} (hc : 0 ≤ C) (bd : Bill i H w C) (v : Vantage i) :
    ∃ g, Needle f g (slope i H w) (big 355 i * C) := by
  obtain ⟨g, read, off⟩ := BoxTheory.print_Ico (post_pos i) (usable i).small h.rates.cx' 1000200
  have cw (s) (hs : s ∈ test i) := (h.sol.cx.slice s (test_life hs)).smooth.continuous
  have cp (s) (hs : s ∈ test i) := (h.rates.cx'.slice s (test_closed hs)).smooth.continuous
  refine ⟨g, read _, SmTime.norm_le_iff.mpr (fun s => ?_), ?_⟩
  · by_cases hs : s ∈ test i
    · rw [SolX.norm_le_iff, read s hs]
      exact v.whole (usable i) (cp s hs) (bd s hs).1
    · rw [off s hs, norm_zero]
      exact mul_nonneg (scalePower_pos ..).le hc
  intro s hs t ht
  apply SolX.norm_le_iff.mpr
  change JetBoundOn _ _ _ (⇑(f t) - ⇑(f s) - (t - s) • ⇑(g s)) _ _
  rw [h.marks.box _ (test_window ht), h.marks.box _ (test_window hs), read s hs]
  have c := (cp s hs).const_smul (t - s)
  rw [← BoxTheory.box_smul, ← BoxTheory.box_sub (post_pos i) (reach_pos i) (cw t ht) (cw s hs),
    ← BoxTheory.box_sub (post_pos i) (reach_pos i) ((cw t ht).sub (cw s hs)) c,
    mul_assoc]
  refine v.whole (usable i) (((cw t ht).sub (cw s hs)).sub c) fun y => ?_
  have sub := ordConnected_Ico.uIcc_subset hs ht
  exact bend ((h.rates.dt y).mono (sub.trans test_closed))
    ((h.changes y).mono (sub.trans test_closed))
    (fun _ hu => (bd _ (sub hu)).2 y)

public lemma print [HarmonicTransfer.FarApart]
    {x : ∀ i, R.Inp i} {H w : RepresentativeSequence Field} {B} {f : ∀ i, R.Fax i} (hb : PolyGrowth B)
    (hw : Ev i, Watch (x i) (H i) (w i) (B i) (f i)) :
    ∃ D, PolyGrowth D ∧ ∃ g : ∀ i, R.Fax i, Ev i, Needle (f i) (g i) (slope i (H i) (w i)) (D i) := by
  obtain ⟨C, hc, nn, bd⟩ := bill hb hw
  suffices h : Ev i, ∃ g, Needle (f i) g (slope i (H i) (w i)) (big 355 i * C i) from
    ⟨_, (polyGrowth_scalePower (p.B 355)).mul hc, holds_exists_dep.mp h⟩
  filter_upwards [hw, bd, vantage] with i h b v
  exact needle h (zero_le_one.trans (nn i)) b v

public lemma Needle.compensate [Chamber.SpeedTheory] [Chamber.SpeedJetTheory]
    {i} {x : R.Inp i} {H w B f g D}
    (d : Needle f g (slope i H w) D) (h : Watch x H w B f)
    {e} (he : AmbientField.Clockrise i H e)
    {w' u f' g'} (l : R.Plays x (0, e) 0 0 w' u f' g') (t) :
    (t ∈ test i → g' t = (∫ s in 1..t, e.2.2 s) • g t) ∧
    (t ∉ test i → g' t = 0) := by
  obtain ⟨pre, late⟩ := h.clock he l
  constructor
  · intro ti
    apply DFunLike.coe_injective
    rw [l.dmarks.box _ (test_window ti), late t ti, BoxTheory.box_smul]
    exact congrArg (_ • ·) (d.on ti).symm
  · intro ti
    by_cases tw : t ∈ R.window i
    · apply DFunLike.coe_injective
      have early : t ∈ Icc first 1 := ⟨tw.1, le_of_not_ge (fun ge => ti ⟨ge, tw.2⟩)⟩
      rw [l.dmarks.box _ tw, pre early, Pi.zero_apply, BoxTheory.box_zero]
      rfl
    · exact l.dmarks.off _ tw

end Seconds

end StableCascade.ProbeEstimates

end

end OAI.MathematicalPhysics.NavierStokes
