module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLineInj
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthInteriorSlots

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Pour.CalcComplexChord -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHSum -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcNeglExtras -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcPolyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Epoch.EpochBundle -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.PostAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.SealDefs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotPolarCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthInteriorStateAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewExtra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewRegular -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewWorkAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceWeight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitInkAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.BurstCPAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketBurstListenAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketHumAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelRolling -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWorldAPI -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLineInj -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.InjOne

-- internal

/-!
# Estimates for the linear prescription

Continuity and causality up to exponential weights as needed
in the power inversion.

* Per-birth `delta`: linearization by plot coefficient on `Disk`; linear mod negligible.
* `loaded`, `Balanced`: globalize even with immoderate weights. Normalize by
  sup of samples (including a floor), then convert freely to `coin` normalizers
  which put input in disk.
* Apply: prefix bounds with gain on values; additivity, modulation, echo.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

-- begin internal

noncomputable section
namespace Line.Stamp
open scoped Dominance Epoch Price VDom

open scoped Accelerate FastAdditive

open ER Packet Fourth.I Fifth Filter Set Topology

epoch_bundle Kit where
  lad := ladder
  ear := isEar
  post := postKit
  chorale := isChorale
  roster := Ep.roster
  ink := ink_good
  wedges := Ep.wedges
  good := rates_good
  kappa := rates_κ

-- For Ladder proofs, use an explicit local hypothesis to activate price
-- plugins; for ordinary typeclass inference this declaration suffices.

attribute [local instance] Kit.lad Kit.ear Kit.post Kit.chorale

variable [Epoch]

variable {i : ℋ BID} {v w : ℋ Pair} {c c' : ℝ} {y : ℋ (X 4)}
variable {u : ℋ XState} {γ : ℋ ℝ}

/-! ## Per birth: polarization -/

abbrev Disk (i : ℋ BID) (v : ℋ Pair) : Prop :=
  Paid i v.1 v.2

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem scale_sym {A B r : ℋ ℝ} {f : ℋ (X 4 → E)} {x : ℋ (X 4)}
    (hf : K.g.Sym ⊤ f x (fun _ => K.val ^ z) A)
    (hab : K.g.Dom (r * A) B) :
    K.g.Sym ⊤ (r • f) x (fun _ => K.val ^ z) B :=
  ((Gauge.Sym.const (.refl (a := r))).smul hf).mono hab

theorem scale_sym_zero {r : ℋ ℝ} {f : ℋ (X 4 → E)} {x : ℋ (X 4)}
    (hr : K.Bd 0 r) (hf : K.Sym z c f x) : K.Sym z c (r • f) x :=
  scale_sym hf (by dominance only [hr])

theorem disk : K.IsDisk (Disk i) where
  zero := ⟨fun _ _ _ _ => .zero, .zero⟩
  add hv hw := ⟨fun t ht x hx => (hv.quiet t ht x hx).add (hw.quiet t ht x hx),
    hv.frame.add hw.frame⟩
  smul hr hv := ⟨fun t ht x hx => scale_sym_zero hr (hv.quiet t ht x hx),
    (hr.smul hv.frame).mono (zero_add _).le⟩

omit [Epoch] in
theorem plot_arc {x y : ℋ E} (hx : K.Bd c x) (hy : K.Bd c y) :
    K.Plot .arc (fun t => x + t • y) :=
  (Scale.Plot.const hx.modt).add ((K.plot_id _).smul (.const hy.modt))

theorem delta_apply [Cur] (i : BID) (v : Pair) (y : X 4) :
    delta i v y = K.pcoeff .arc (fun t => stamp i (t • v.1) (t • v.2) y) 1 :=
  Scale.pcoeff_apply ..

theorem polar_zero [Cur] (i : BID) (v : Pair) (y : X 4) :
    K.polarD v (fun w => stamp i w.1 w.2 y) 0 = delta i v y := by
  simp only [Scale.polarD, zero_add, delta_apply]; rfl

theorem delta_zero [Cur] (i : BID) : delta i 0 = 0 := by
  simp [delta, Scale.pcoeff_const]

variable [Kit]

theorem arc (hi : Born i) (y : ℋ (X 4)) :
    K.ArcMap (Disk i) (fun v => stamp i v.1 v.2 y) := by
  intro v w hv hw
  exact (PostKit.each hi).stamp_plot
    (fun t ht => disk.add hv (disk.smul ht hw))
    (fun t ht x hx => plot_arc (Scale.Bd.of_dom (hv.quiet t ht x hx).val)
      (Scale.Bd.of_dom (hw.quiet t ht x hx).val)) (plot_arc hv.frame hw.frame) y

theorem delta_add (hi : Born i) (hv : Disk i v) (hw : Disk i w) (y : ℋ (X 4)) :
    K.Negl (delta i (v + w) y - (delta i v y + delta i w y)) := by
  simpa only [polar_zero] using (arc hi y).polarD_add disk hv hw disk.zero

theorem delta_smul (hi : Born i) (hv : Disk i v) {r : ℋ ℝ} (hr : K.Bd 0 r) (y : ℋ (X 4)) :
    K.Negl (delta i (r • v) y - r • delta i v y) := by
  simpa only [polar_zero] using (arc hi y).polarD_smul hr hv disk.zero

theorem stamp_out : Ev (∀ i y, y 0 ∉ window (birth i) → ∀ l F, stamp i l F y = 0) := by
  evt [PostKit.supp] with h
  intro i y hy l F
  exact Classical.byContradiction fun hn => hy (h i _ _ _ _ hn)

theorem delta_out : Ev (∀ i y, y 0 ∉ window (birth i) → ∀ v, delta i v y = 0) := by
  evt [stamp_out] with h
  intro i y hy v; simp only [delta_apply, h _ _ hy, Scale.pcoeff_zero]

theorem delta_mail (hi : Born i) (hv : Disk i v) :
    Mail i (30*p) (delta i v) := by
  let f : ℋ (ℝ → CLight) := fun t =>
    K.plotWeight .arc 1 t • stamp i (t • v.1) (t • v.2)
  have hf (t : ℋ ℝ) (ht : Ev (t ∈ K.plotNodes)) : Mail i (30*p) (f t) :=
    ((PostKit.each hi).stamp_mail (disk.smul (K.plotNodes_dom (m := .arc) ht).bd hv)).smul hi
      (fun _ => by dominance only [K.plotWeight_bd .arc 1 t])
  have he [Cur] : delta i v = fun x => ∑ t ∈ K.plotNodes, f t x :=
    funext fun _ => delta_apply ..
  simp only [he]
  constructor
  · have hs : Ev (∀ t ∈ K.plotNodes, ∀ x, f t x ≠ 0 → x ∈ cpBody (birth i)) :=
      Ev.forall_imp.mpr fun t ht => (hf t ht).supp
    evt [hs]
    intro x hx
    obtain ⟨t, ht, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    exact hs t ht x h
  · intro s
    exact Roll.sum (Kit.roster.proper hi).shape K.plotNodes_card (fun t ht => (hf t ht).roll s)

theorem delta_echo (hi : Born i) (j : ℋ ℤ) (hv : Disk i v) (hw : Disk (i.shift j) w)
    (hd : LFEcho i j v.1 w.1) (hF : K.Negl (v.2 - w.2)) (y : ℋ (X 4)) :
    K.Negl (delta i v y - delta (i.shift j) w (y + X.cons (mark j) 0)) := by
  simp only [delta_apply, ← Scale.pcoeff_sub]
  intro c
  apply Scale.pcoeff_bd
  intro r hr
  exact (PostKit.each hi).stamp_echo j (disk.smul hr.bd hv) (disk.smul hr.bd hw)
    (fun t ht x hx => hr.bd.modt.smul_negl_sub (hd t ht x hx))
    (hr.bd.modt.smul_negl_sub hF) y c

theorem bill_range (hi : Born i) (hy : Ev (y 0 ∈ window (birth i))) :
    K.Lo (0.5*s*p) (bill i y) ∧ K.Modt (bill i y) := by
  have : Ladder := Kit.lad
  have hs : rates.s = Ep.s := by rw [Cyl.Rates.s, Ep.s, Kit.kappa]
  obtain ⟨lo, up⟩ := (Kit.roster.timed hi).span (t := y 0) (by
    evt [hy, (Kit.roster.timed hi).time] with hy ht
    constructor <;> price! only [hy.1, hy.2, ht.1, ht.2.1])
  have hd : Ev (0 < (birth i).d (y 0)) := .all ((birth i).d_pos _)
  let r := 1 - Source.m rates
  have hm : r ≤ -0.9*s := by price! only [hs, Kit.good.m_bounds.1]
  have hr : r ≤ 0 := hm.trans (by price only)
  change K.Lo _ ((birth i).d (y 0) ^ r) ∧ _
  constructor
  · refine Scale.Lo.mono (a := -0.65*p*r) ?_ (by price only [hm])
    dominance only [up, hd, hr]
  · refine ⟨-1.01*p*r, ?_⟩
    change K.Bd _ ((birth i).d (y 0) ^ r)
    dominance only [lo, hd, hr]

theorem taylor (hi : Born i) (hv : Disk i v) {r : ℋ ℝ} (hr : K.Bd c r) (hc : c ≤ 0)
    (y : ℋ (X 4)) :
    K.Bd (30*p + 2*c) (bill i y •
      (stamp i (r • v.1) (r • v.2) y - stamp i 0 0 y - r • delta i v y)) := by
  by_cases hy : Ev (y 0 ∈ window (birth i))
  · have hp : K.Plot .arc (fun t => stamp i (t • v.1) (t • v.2) y) := by
      simpa only [zero_add, Prod.smul_fst, Prod.smul_snd] using (arc hi y _ _ disk.zero hv)
    have hh := (Scale.Plot.const (bill_range hi hy).2).smul hp
    have ht := hh.linear (b := 30*p) (fun s hs =>
      PostKit.charge hi ((PostKit.each hi).stamp_mail (disk.smul hs hv))
        (by evt [PostKit.supp] with h; exact fun y hy => h i _ _ _ _ hy) y) hr hc
    apply ht.congr
    evt []
    rw [Scale.pcoeff_smul, smul_comm r, delta_apply, zero_smul, zero_smul, smul_sub, smul_sub]
  · apply Scale.Bd.zero.congr
    evt [stamp_out, delta_out, Ev.not_iff.mpr hy] with hs hd hy
    simp [hs _ _ hy, hd _ _ hy]

/-! ## Read sites and weights -/

structure Close (i : ℋ BID) (t : ℋ ℝ) : Prop where
  before : Ev (t ≤ (birth i).slot + 10)
  span : Ev (|t - (birth i).slot| ≤ 3 * slotLag)

theorem lag_large : Ev (10 + Δ ≤ slotLag) := by
  have : Ladder := Kit.lad
  evt [K.large (Real.exp ((10 + Δ) / DP))] with h
  have he := Real.log_le_log (Real.exp_pos _) h
  rw [Real.log_exp] at he
  exact (div_le_iff₀' (by price only)).mp he

variable {t t' : ℋ ℝ}

theorem window_close (ht : Ev (t ∈ window (birth i))) : Close i t := by
  constructor <;> evt [ht, lag_large] with ht hl <;> price only [ht.1, ht.2, hl, Δ_pos]

theorem seg_close (ht : Ev (t ∈ seg (birth i)))
    (h : Ev (t' ≤ t ∧ t - (Δ+2) ≤ t')) : Close i t' := by
  constructor <;> evt [ht, h, lag_large] with ht h hl <;>
    price only [ht.1, ht.2, h, hl, Δ_pos, show (birth i).slot = _ from Birth.slot.eq_def ..]

theorem frame_close (hi : Born i) : Close i (mark i.1) := by
  obtain ⟨_, _, g⟩ := Kit.ink
  constructor <;>
    evt [hi, Kit.roster.early, g.mono (fun h => h.window false), lag_large] with hi he ht hl <;>
    rw [Birth.slot, he i hi, earlyTime] <;> price only [ht.1, ht.2, hl]

theorem frame_stamp (hi : Born i) : Ev (earlyTime i.1 ≤ (birth i).slot) := by
  evt [hi, Kit.roster.early, lag_large] with hi he hl
  rw [Birth.slot, he i hi]; price only [hl, Δ_pos]

variable {x : ℋ (X 4)}

theorem axis_zone (hx : AxisBox t x) : Ev (chart x ∈ readZone) := by
  have : Ladder := Kit.lad
  have h := (show K.Bd _ _ from hx).dom.clm (X.tailL 3)
  simp only [axisEvent, map_sub, X.tailL_apply, X.tail_cons] at h
  have he : Ev (‖X.tail x - Cyl.focus‖ ≤ K.val ^ (-1.1 * z)) := by dominance only [h]
  obtain ⟨_, w⟩ := Kit.wedges.geom
  evt [he, w]
  change ‖_ - _‖ ≤ _
  rwa [w.left _]

theorem axis_time (hx : AxisBox t x) :
    Ev (|x 0 - t| ≤ 0.1 * K.val ^ (-z) ∧ K.val ^ (-z) ≤ 1) := by
  have : Ladder := Kit.lad
  have h := (show K.Bd _ _ from hx).dom.clm (ContinuousLinearMap.proj 0)
  change K.g.Dom (x 0 - t) _ at h
  exact Ev.and (by dominance only [h, show (0 : ℝ) < 0.1 by norm_num]) (by dominance only)

theorem sample_close (ht : Ev (t ∈ seg (birth i))) (hx : AxisBox t x)
    (hy : Ev (y ∈ readSamples (x 0))) :
    Close i (y 0) ∧ Ev (y 0 ≤ t) ∧ (listens 0).bulk.has y := by
  have h : Ev (y 0 ≤ t ∧ t - (Δ+2) ≤ y 0) := by
    evt [hy, axis_time hx] with hy hx
    constructor <;> price! only [hy.1.1, hy.1.2, hx, Δ_pos]
  refine ⟨seg_close ht h, h.mono And.left, ?_, readSamples_near hy⟩
  evt [hy, readSamples_geom] with hy hg; exact (hg _).2 hy

theorem scale_close (ht : Ev (t ∈ seg (birth i))) (hx : AxisBox t x) {j : ℋ ℤ}
    (hj : Ev (hitsScale (x 0) j)) :
    Close i (mark j) ∧ Ev (scaleStamp j ≤ t) := by
  have h : Ev (scaleStamp j ≤ t) := by
    evt [hj, axis_time hx] with hj hx; price only [hx, hj.before]
  refine ⟨seg_close ht ?_, h⟩
  evt [hj, axis_time hx, h] with hj hx h
  constructor
  · price only [(scaleStamp_window j).1, h]
  · price only [hj.window.2, hx]

theorem cont (hu : (wedS 20 γ).Cap 2 u) (t : ℋ ℝ) :
    Ev (ContinuousOn u.h (readSamples t)) := by
  obtain ⟨_, hu⟩ := hu
  refine Ev.forall_imp.mpr fun x hx => ?_
  have hw : Ev (x ∈ wedge 20) := by
    evt [hx, readSamples_geom] with hx hg; exact (hg _).2 hx
  exact ((hu.h 0 x hw).uc 0 le_rfl).mono fun h => h.continuousAt.continuousWithinAt

theorem read_sym (ht : Ev (t ∈ seg (birth i))) (hx : AxisBox t x) {A : ℋ ℝ}
    (hc : Ev (ContinuousOn u.h (readSamples (x 0))))
    (hh : ∀ y : ℋ (X 4), Close i (y 0) → ((listens 0).through t).bulk.has y → K.g.Dom (u.h y) A)
    (hm : ∀ j : ℋ ℤ, Close i (mark j) → Ev (scaleStamp j ≤ t) → K.g.Dom (u.M j) A) :
    K.g.Sym ⊤ (listen u) (chart x) (fun _ => K.val ^ z) A := by
  have : Ladder := Kit.lad
  have hr := packetRead_sym (axis_zone hx) hc (A := A) (by
    intro y hy
    obtain ⟨h1, h2, h3⟩ := sample_close ht hx hy
    exact hh y h1 ⟨h3, h2⟩)
  have hs := scaleAux_sym (M := u.M) (x := chart x) (b := A) (by
    intro j hj
    obtain ⟨h1, h2⟩ := scale_close ht hx hj
    exact hm j h1 h2)
  exact hr.prodMk ((hs.cost (by intro; change K.g.Dom (1 : ℋ ℝ) _; dominance only)).prodMk .zero)

/-! ## A common scale

`budget` is internal, positive on valid inputs, and controlled by
any growing exponential which controls the state. It is simultaneously
large enough for all the sample bounds defining a birth's disk.
-/

def coin [Cur] (γ : ℝ) (i : BID) (a : ℝ) : ℝ :=
  weight γ i * K.val ^ a

omit [Kit] in
theorem coin_pos [Cur] (γ : ℝ) (i : BID) (c : ℝ) : 0 < coin γ i c :=
  mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos K.pos _)

omit [Kit] [NormedSpace ℝ E] in
theorem coin_dom {f : ℋ E} (hg : Weight γ)
    (ht : Ev (t ≤ (birth i).slot + 10))
    (hb : K.g.Dom f (Real.exp (γ*t) * K.val ^ c)) :
    K.g.Dom f (coin γ i c) :=
  hb.trans ((hg.exp_le ht).mul .refl)

omit [Epoch] [Kit] in
theorem dust_pos [Cur] (t : ℝ) : 0 < dust t :=
  mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos K.pos _)

omit [Kit] in
theorem dust_dom (hg : Weight γ) : K.g.Dom (dust (birth i).slot) (coin γ i c) := by
  obtain ⟨a, ha⟩ := hg.bounded
  have h : Ev (dust (birth i).slot ≤ coin γ i c) := by
    evt [ha, hg.nonneg, K.large a, K.large (-c)] with ha hg hk hc
    exact mul_le_mul (Real.exp_le_exp.mpr (by price only [ha, hg, hk]))
      (Real.rpow_le_rpow_of_exponent_le K.one_lt.le (by price only [hc]))
      (Real.rpow_nonneg K.pos.le _) (Real.exp_pos _).le
  dominance only [h, Ev.all (dust_pos (birth i).slot)]

theorem samples_dom (hg : Weight γ) (hu : (wedS 20 γ).Bd c u) (hi : Born i)
    (r : ℋ ℝ) (hr : Ev (r ∈ samples u i)) :
    K.g.Dom r (coin γ i c) := by
  simp only [samples, mem_ofPred_eq, Ev.or_iff, Ev.exists_iff, Ev.and_iff] at hr
  rcases hr with hr | hr | ⟨x, hx, ht, hr⟩ | ⟨j, ht, hr⟩
  · exact (dust_dom hg).congr (hr.mono Eq.symm)
  · exact (coin_dom hg (frame_close hi).before (hu.F i.1 trivial)).norm.congr (hr.mono Eq.symm)
  · exact (coin_dom hg ht (hu.h x hx)).norm.congr (hr.mono Eq.symm)
  · exact (coin_dom hg ht (hu.M j trivial)).norm.congr (hr.mono Eq.symm)

theorem sample_bounds (hg : Weight γ) (hu : (wedS 20 γ).Bd c u) (hi : Born i) :
    Ev (0 < sSup (samples u i) ∧ BddAbove (samples u i)) ∧
      K.g.Dom (sSup (samples u i)) (coin γ i c) := by
  obtain ⟨a, ha, he⟩ := Gauge.Dom.uniform (x := fun r => r) (a := fun _ => coin γ i c)
    (samples_dom hg hu hi)
  have h : Ev ((0 < sSup (samples u i) ∧ BddAbove (samples u i)) ∧
      sSup (samples u i) ≤ a * |coin γ i c|) := by
    evt [he]
    have hb (r : ℝ) (hr : r ∈ samples u i) := (le_abs_self r).trans (he.2 r hr)
    have hd : dust (birth i).slot ∈ samples u i := .inl rfl
    have hm : BddAbove (samples u i) := ⟨_, fun r => hb r⟩
    exact ⟨⟨(dust_pos _).trans_le (le_csSup hm hd), hm⟩, csSup_le ⟨_, hd⟩ hb⟩
  obtain ⟨h1, h2⟩ := Ev.and_iff.mp h
  exact ⟨h1, by dominance only [ha, (Ev.and_iff.mp h1).1, h2]⟩

omit [Kit] [NormedSpace ℝ E] in
theorem dom_sup {f : ℋ E} (hb : Ev (BddAbove (samples u i))) (h : Ev (‖f‖ ∈ samples u i)) :
    K.g.Dom f (sSup (samples u i)) := by
  have hh : Ev (‖f‖ ≤ sSup (samples u i)) := by evt [hb, h]; exact le_csSup hb h
  dominance only [hh]

def small [Cur] (u : XState) (i : BID) (q : ℝ) : Pair :=
  q⁻¹ • input u i

structure Loaded (γ : ℋ ℝ) (c : ℝ) (u : ℋ XState) (i : ℋ BID) : Prop where
  growth : Weight γ
  born : Born i
  pos : Ev (0 < budget u i)
  dom : K.g.Dom (budget u i) (coin γ i (c + 100*p))
  paid : Disk i (small u i (budget u i))

theorem loaded (hg : Weight γ) (hu : (wedS 20 γ).Band 0 2 c u) (hi : Born i) :
    Loaded γ c u i := by
  obtain ⟨h, hb⟩ := sample_bounds hg hu.bd hi
  obtain ⟨hp, hm⟩ := Ev.and_iff.mp h
  have he : K.g.Dom ((budget u i)⁻¹ * sSup (samples u i)) (K.val ^ (-100*p)) := by
    unfold budget; dominance only [hp]
  refine ⟨hg, hi, hp.mono (fun h => mul_pos h (Real.rpow_pos_of_pos K.pos _)), ?_, ⟨?_, ?_⟩⟩
  · unfold coin at hb ⊢
    unfold budget; dominance only [hb]
  · intro t ht x hx
    refine scale_sym (read_sym ht hx (cont hu.cap (x 0)) ?_ ?_) he
    · intro y hcl hy
      refine dom_sup hm ?_
      evt [hcl.before, hy.1.1] with ht hw
      exact .inr (.inr (.inl ⟨y, hw, ht, rfl⟩))
    · intro j hcl _
      exact dom_sup hm (hcl.before.mono fun ht => .inr (.inr (.inr ⟨j, ht, rfl⟩)))
  · change K.Bd _ ((budget u i)⁻¹ • u.F i.1)
    have hf := dom_sup (f := u.F i.1) hm (.all (.inr (.inl rfl)))
    dominance only [he, hf]

theorem inj_out : Ev (∀ u i y, y 0 ∉ window (birth i) → injOne u i y = 0) := by
  evt [delta_out] with h
  intro u i y hy
  simp [injOne, h i y hy]

theorem Loaded.slot (h : Loaded γ c u i) :
    CPAt (birth i) (Source.m rates - 1) (slotWeight γ (c + 0.000001)) (injOne u i) := by
  have : Ladder := Kit.lad
  -- Scale to constant diminutive weight first, then compare on the active span.
  have hh := (delta_mail h.born h.paid).smul (r := budget u i)
    (w' := fun _ => budget u i * K.val ^ (30*p)) h.born fun _ => .refl
  refine hh.relax h.born fun t ht => ?_
  have he := h.growth.exp_le (s := (birth i).slot) (t := t) (r := 10) (by
    evt [ht]; price only [ht.1])
  have hd := h.dom
  unfold coin weight at hd
  unfold slotWeight
  dominance only [he, hd]

omit [Kit] in
theorem disk_congr (hv : Disk i v) (he : Ev (v = w)) : Disk i w := by
  refine ⟨fun t ht x hx => (hv.quiet t ht x hx).congr ?_,
    hv.frame.congr (he.mono (congrArg Prod.snd))⟩
  evt [he]
  rw [he]

theorem delta_scalar (hi : Born i) (hv : Disk i v) (hw : Disk i w) {r : ℋ ℝ}
    (hr : K.Modt r) (he : Ev (r • v = w)) (y : ℋ (X 4)) :
    K.Negl (delta i w y - r • delta i v y) := by
  by_cases hb : K.Bd 0 r
  · exact (delta_smul hi hv hb y).congr (by evt [he]; rw [he])
  · have hn : Ev (r ≠ 0) := by dominance only [hb]
    have hh := delta_smul hi hw (r := r⁻¹) (by dominance only [hb, hn]) y
    apply (hr.smul_negl_sub hh).symm.congr
    evt [he, hn]
    rw [smul_inv_smul₀ hn, ← he, inv_smul_smul₀ hn]

variable {a : ℝ}

structure Balanced (γ : ℋ ℝ) (a : ℝ) (u : ℋ XState) (i : ℋ BID) : Prop where
  paid : Disk i (small u i (coin γ i a))
  convert (y : ℋ (X 4)) :
    K.Negl ((coin γ i a)⁻¹ • injOne u i y - delta i (small u i (coin γ i a)) y)

omit [Kit] in
theorem Loaded.ratio (h : Loaded γ c u i) (a : ℝ) :
    K.Bd (c + 100*p - a) ((coin γ i a)⁻¹ * budget u i) ∧
      Ev (((coin γ i a)⁻¹ * budget u i) • small u i (budget u i) =
        small u i (coin γ i a)) := by
  constructor
  · have hw : Ev (0 < weight γ i) := .all (Real.exp_pos _)
    have hd := h.dom
    unfold coin at hd ⊢
    dominance only [hd, hw]
  · evt [h.pos] with hp
    rw [small, small, ← smul_smul, smul_inv_smul₀ hp.ne']

theorem Loaded.custom (h : Loaded γ c u i) (hw : Disk i (small u i (coin γ i a))) :
    Balanced γ a u i := by
  refine ⟨hw, fun y => ?_⟩
  apply (delta_scalar h.born h.paid hw (h.ratio a).1.modt (h.ratio a).2 y).symm.congr
  evt []; rw [←smul_smul]; rfl

theorem Loaded.balanced (h : Loaded γ c u i) (ha : c + 100*p ≤ a) :
    Balanced γ a u i :=
  h.custom (disk_congr (disk.smul ((h.ratio a).1.mono (sub_nonpos.mpr ha)) h.paid) (h.ratio a).2)

/-! ## Prefix propagation (and weak anchor) -/

theorem delta_prefix (hi : Born i) (hv : Disk i v)
    (hd : ∀ t : ℋ ℝ, Ev (t ∈ seg (birth i)) → Ev (t ≤ y 0) →
      ∀ x : ℋ (X 4), AxisBox t x → K.Sym z c v.1 (chart x))
    (hF : K.Bd c v.2) (hy : Ev (y 0 ∈ window (birth i))) :
    K.Bd (c - 0.3*s*p) (delta i v y) := by
  have : Ladder := Kit.lad
  suffices h : K.Bd (c + 200*p) (bill i y • (delta i v y - delta i 0 y)) by
    simp only [delta_zero, Pi.zero_apply, sub_zero] at h
    dominance only [h, (bill_range hi hy).1]
  simp only [delta_apply, ← Scale.pcoeff_sub, ← Scale.pcoeff_smul]
  apply Scale.pcoeff_bd
  intro r hr
  refine (PostKit.each hi).stamp_lip (disk.smul hr.bd hv) (disk.smul hr.bd disk.zero) y ?_ ?_
  · intro t ht he x hx
    simpa using! scale_sym_zero hr.bd (hd t ht he x hx)
  · simpa using! hr.bd.smul hF

omit [Kit] in
theorem coin_ratio (γ : ℋ ℝ) (i : ℋ BID) (a c : ℝ) :
    K.Mag (c - a) ((coin γ i a)⁻¹ * coin γ i c) := by
  unfold coin
  dominance only [show Ev (0 < weight γ i) from .all (Real.exp_pos _)]

omit [Kit] in
theorem cash {e : ℋ (Ten ℂ)} (hg : Weight γ) (ht : Ev (t ∈ window (birth i)))
    (h : K.Bd (c-a) ((coin γ i a)⁻¹ • e)) :
    K.g.Dom e (slotWeight γ c t) := by
  have hw := hg.exp_mono (ht.mono fun h => h.1)
  unfold slotWeight
  unfold coin weight at h
  dominance only [h, hw, Ev.all (Real.exp_pos (γ * (birth i).slot))]

theorem prefix_one (hg : Weight γ) (hu : (wedS 20 γ).Cap 2 u) (hi : Born i)
    (hb : ((listens γ).through t).Bd c u) (hy : Ev (y 0 ≤ t)) :
    K.g.Dom (injOne u i y) (slotWeight γ (c - 0.3*s*p) (y 0)) := by
  by_cases he : Ev (y 0 ∈ window (birth i))
  swap
  · refine Gauge.Dom.zero.congr ?_
    evt [inj_out, Ev.not_iff.mpr he] with h he; exact (h u i y he).symm
  obtain ⟨a, ha⟩ : ∃ a, Balanced γ a u i := by
    obtain ⟨_, h⟩ := hu; exact ⟨_, (loaded hg h hi).balanced le_rfl⟩
  have hδ : K.Bd (c-a-0.3*s*p) (delta i (small u i (coin γ i a)) y) := by
    refine delta_prefix hi ha.paid ?_ ?_ he
    · intro v hv hle x hx
      refine scale_sym (read_sym hv hx (cont hu _) ?_ ?_) (coin_ratio γ i a c).bd.dom
      · exact fun w hw hn => coin_dom hg hw.before (hb.h w ⟨hn.1, by
          evt [hn.2, hle, hy] with h hle hy; exact h.trans (hle.trans hy)⟩)
      · exact fun j hw hn => coin_dom hg hw.before (hb.M j ⟨trivial, by
          evt [hn, hle, hy]; exact hn.trans (hle.trans hy)⟩)
    · change K.Bd _ ((coin γ i a)⁻¹ • u.F i.1)
      have hf := coin_dom hg (frame_close hi).before (hb.F i.1 ⟨trivial, by
        evt [frame_stamp hi, he, hy] with h he hy; exact h.trans (he.1.trans hy)⟩)
      dominance only [hf, coin_ratio γ i a c]
  exact cash (a := a) hg he (by vdom [hδ, ha.convert y])

def response [Cur] (u : XState) : TenF :=
  inject u.h u.F u.M

open Packet.Pour (pairCLM)

def back [Cur] (i : BID) (x : X 4) : X 4 :=
  (birth i).uncom (chartInv x)

omit [Kit] in
theorem back_time [Cur] (i : BID) (x : X 4) : back i x 0 = x 0 := rfl

theorem sings (hg : Weight γ) (hu : (wedS 20 γ).Band 0 2 c u) :
    Sings (Source.m rates - 1) (fun _ => slotWeight γ (c + 0.000001)) (injOne u) :=
  fun _ hi => (loaded hg hu hi).slot

theorem slot (hg : Weight γ) (hu : (wedS 20 γ).Band 0 2 c u) :
    Slot γ (c + 0.000001) (response u) :=
  ⟨injOne u, .all rfl, sings hg hu⟩

theorem cap (hg : Weight γ) (hu : (wedS 20 γ).Cap 2 u) :
    (globalV γ).Cap 2 (response u) := by
  have : Ladder := Kit.lad
  obtain ⟨_, hu⟩ := hu
  exact ((slot hg hu).band_growth le_rfl).cap.mono (by price only)

theorem sum_response (hg : Weight γ) (hu : (wedS 20 γ).Cap 2 u) :
    Ev (∀ x, response u x = ∑ i ∈ watch (x 0), pairCLM (injOne u i (back i x))) := by
  obtain ⟨_, hu⟩ := hu
  exact (sings hg hu).now

theorem prefix_bd (hg : Weight γ) (hu : (wedS 20 γ).Cap 2 u)
    (hb : ((listens γ).through t).Bd c u) :
    ((full 50 γ).through t).Bd (c - 0.3*s*p) (response u) := by
  intro x hx
  obtain ⟨_, hu⟩ := hu
  exact (sings hg hu).dom fun i hi =>
    (prefix_one (y := back i x) hg hu.cap hi hb hx.2).clm pairCLM

theorem prefix_null (hg : Weight γ) (hu : (wedS 20 γ).Cap 2 u)
    (hb : ((listens γ).through t).Null u) :
    ((full 50 γ).through t).Null (response u) := by
  have reg := Kit.wedges.work_through_reg (a := 50) (x := 2)
    (.all ⟨by norm_num, by norm_num⟩) t
  refine (reg.growth hg.bd).null ((cap hg hu).restrict fun _ _ => ⟨trivial, .refl⟩) fun c => ?_
  simpa only [add_sub_cancel_right] using! prefix_bd (c := c+0.3*s*p) hg hu hb.bd

theorem anchor (hg : Weight γ) (hu : (wedS 20 γ).Cap 2 u)
    (hb : ((wedS 20 γ).through t).Bd c u) :
    ((full 50 γ).through t).Bd (c - 0.3*s*p) (response u) :=
  prefix_bd hg hu (hb.restrict
    ⟨fun _ hx => ⟨⟨hx.1.1, hx.2⟩, .refl⟩, .refl, .refl⟩)

/-! ## Assembly criterion -/

theorem null_out {f : ℋ TenF} (hg : Weight γ) (hc : (globalV γ).Cap 2 f)
    (err : ℋ (BID → CLight))
    (he : Ev (∀ x, f x = ∑ i ∈ watch (x 0), pairCLM (err i (back i x))))
    (ht : ∀ i : ℋ BID, Born i → ∀ (y : ℋ (X 4)) (c : ℝ),
      K.g.Dom (err i y) (slotWeight γ c (y 0))) :
    (full 50 γ).Null f := by
  suffices (globalV γ).Null f from this.restrict fun _ _ => ⟨trivial, .refl⟩
  refine (View.all_reg.growth hg.bd).null hc fun c x _ => ?_
  change K.g.Dom _ (slotWeight γ c (x 0))
  refine Gauge.Dom.congr ?_ (he.mono fun h => (h x).symm)
  refine (Gauge.Dom.hsum_card (w := slotWeight γ c (x 0)) ?_).trans
    (by dominance! only [Kit.roster.watch (x 0)])
  exact fun i hi => (ht i (by evt [Kit.roster.keys, hi] with h hi; exact h _ _ hi) _ c).clm pairCLM

theorem delta_congr (hi : Born i) (hv : Disk i v) (hw : Disk i w)
    (hd : ∀ t : ℋ ℝ, Ev (t ∈ seg (birth i)) →
      ∀ x : ℋ (X 4), AxisBox t x → K.Negl (v.1 (chart x) - w.1 (chart x)))
    (hF : K.Negl (v.2 - w.2)) (y : ℋ (X 4)) :
    K.Negl (delta i v y - delta i w y) := by
  have he [Cur] : i.shift 0 = i := by simp [BID.shift]
  simpa only [he, mark_zero, X.cons_zero_zero, add_zero] using delta_echo hi 0 hv
    (w := w) (by simpa only [he] using hw) (by simpa [LFEcho] using hd) hF y

/-! ## Additivity -/

variable {u' : ℋ XState}

theorem listen_add (hu : (wedS 20 γ).Cap 2 u) (hv : (wedS 20 γ).Cap 2 u')
    (hx : AxisBox t x) :
    Ev (listen (u + u') (chart x) = listen u (chart x) + listen u' (chart x)) := by
  evt [packetRead_add (E := Ten ℝ), axis_zone hx, cont hu (x 0), cont hv (x 0)] with h hx hu hv
  refine Prod.ext ((h hx hu hv).self_of_nhds) (Prod.ext ?_ (zero_add _).symm)
  exact congrFun (scaleAux_add u.M u'.M) _

theorem add_one (hi : Born i)
    (hu : (wedS 20 γ).Cap 2 u) (hv : (wedS 20 γ).Cap 2 u')
    (hb : Balanced γ a u i) (hb' : Balanced γ a u' i)
    (hb'' : Balanced γ a (u+u') i) (y : ℋ (X 4)) :
    K.Negl ((coin γ i a)⁻¹ • (injOne (u+u') i y - (injOne u i y + injOne u' i y))) := by
  have hh := delta_congr hi hb''.paid (disk.add hb.paid hb'.paid)
    (fun _ _ x hx => Scale.Negl.zero.congr (by
      evt [listen_add hu hv hx] with he
      simp only [small, input, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply]
      rw [he, smul_add, sub_self]))
    (Scale.Negl.zero.congr (by
      evt []
      simp [small, input, State.F, smul_add])) y
  simp only [smul_sub, smul_add]
  have d := delta_add hi hb.paid hb'.paid y
  refine (hb''.convert y).trans (hh.trans (d.trans ?_))
  simpa only [sub_add_sub_comm] using ((hb.convert y).symm.add (hb'.convert y).symm)

theorem add (hg : Weight γ)
    (hu : (wedS 20 γ).Cap 2 u) (hv : (wedS 20 γ).Cap 2 u') :
    (full 50 γ).Null (response (u+u') - (response u + response u')) := by
  have hs := hu.add hv
  refine null_out hg ((cap hg hs).sub ((cap hg hu).add (cap hg hv)))
    (injOne (u+u') - (injOne u + injOne u')) ?_ ?_
  · evt [sum_response hg hu, sum_response hg hv, sum_response hg hs] with h k l
    simp [h, k, l, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  · intro i hi y c
    by_cases hy : Ev (y 0 ∈ window (birth i))
    · obtain ⟨p₁, h1⟩ := hu
      obtain ⟨p₂, h2⟩ := hv
      let a := max p₁ p₂
      have h1 := h1.grow (b := a) (le_max_left ..)
      have h2 := h2.grow (b := a) (le_max_right ..)
      exact cash hg hy (add_one hi h1.cap h2.cap
        ((loaded hg h1 hi).balanced le_rfl)
        ((loaded hg h2 hi).balanced le_rfl)
        ((loaded hg (h1.add h2) hi).balanced le_rfl) y _)
    · refine Gauge.Dom.zero.congr ?_
      evt [inj_out, Ev.not_iff.mpr hy] with h hy
      simp [h _ i y hy]

/-! ## Modulation -/

variable {γ' : ℋ ℝ} {m : ℋ (ℝ → ℝ)}

omit [Epoch] [Kit] in
theorem exp_dom (γ γ' t : ℋ ℝ) :
    K.g.Dom (Real.exp ((γ'-γ)*t) * Real.exp (γ*t)) (Real.exp (γ'*t)) := by
  simp only [← Real.exp_add, ← add_mul, sub_add_cancel]
  exact .refl

omit [Epoch] [Kit] in
theorem mod_prod {f : ℋ E} {k : ℋ ℝ}
    (hk : K.g.Dom k (Real.exp ((γ'-γ)*t) * K.val ^ c'))
    (hf : K.g.Dom f (Real.exp (γ*t) * K.val ^ c)) :
    K.g.Dom (k • f) (Real.exp (γ'*t) * K.val ^ (c'+c)) := by
  dominance only [hk, hf, exp_dom γ γ' t]

abbrev ModBounds (γ γ' : ℋ ℝ) (m : ℋ (ℝ → ℝ)) (c : ℝ) :=
  (globalV (γ'-γ)).Band 0 2 c (fun x => m (x 0))

omit [Epoch] [Kit] in
theorem ModBounds.dom (hm : ModBounds γ γ' m c) (t : ℋ ℝ) :
    K.g.Dom (m t) (Real.exp ((γ'-γ)*t) * K.val ^ c) :=
  hm.bd (X.cons t 0) trivial

omit [Epoch] [Kit] in
theorem mod_field {d : View K (X 4)} {f : ℋ TenF}
    (hm : ModBounds γ γ' m c') (hf : (d.growth γ).Band 0 2 c f) :
    (d.growth γ').Band 0 2 (c'+c) (modField m f) :=
  hm.bilin hf (.lsmul ℝ ℝ) (fun x hx => ⟨trivial, hx, exp_dom γ γ' (x 0)⟩)

omit [Kit] in
theorem mod_state (hm : ModBounds γ γ' m c') (hu : (wedS 20 γ).Band 0 2 c u) :
    (wedS 20 γ').Band 0 2 (c'+c) (modState m u) :=
  ⟨mod_field (d := wedgeV 20) hm hu.h,
    fun j _ => mod_prod (hm.dom (mark j)) (hu.F j trivial),
    fun j _ => mod_prod (hm.dom (mark j)) (hu.M j trivial)⟩

omit [Kit] in
theorem mod_near {f : ℋ E} (hg : Weight γ') (hm : Modulator (γ'-γ) m)
    (ht : Close i t) (ht' : Close i t')
    (hf : K.g.Dom f (Real.exp (γ*t) * K.val ^ c)) (a : ℝ) :
    K.g.Dom (m t • f - m t' • f) (coin γ' i a) := by
  simp only [← sub_smul]
  refine coin_dom hg ht.before ?_
  have hh := ((hm.near t' (6*DP)).bd (a-c)) (X.cons t 0) ⟨trivial, by
    simp only [X.cons_zero]
    evt [ht.span, ht'.span] with h h'
    unfold slotLag at h h'; price only [h, h']⟩
  simpa only [sub_add_cancel] using! mod_prod (k := m t - m t') (c' := a-c) (γ' := γ') hh hf

omit [Kit] in
theorem scale_sub (M N : ℤ → ℝ) (r : ℝ) :
    scaleAux (M - r • N) = scaleAux M - r • scaleAux N := by
  rw [eq_sub_iff_add_eq, ← scaleAux_smul, ← scaleAux_add, sub_add_cancel]

theorem read_diff (ht : Ev (t ∈ seg (birth i))) (hx : AxisBox t x) {A : ℋ ℝ} {r : ℋ ℝ}
    (hu : (wedS 20 γ).Cap 2 u) (hv : (wedS 20 γ').Cap 2 u')
    (hh : ∀ y : ℋ (X 4), Close i (y 0) → Ev (y ∈ wedge 20) → K.g.Dom (u'.h y - r • u.h y) A)
    (hm : ∀ j : ℋ ℤ, Close i (mark j) → K.g.Dom (u'.M j - r • u.M j) A) :
    K.g.Dom (listen u' (chart x) - r • listen u (chart x)) A := by
  have hc : Ev (ContinuousOn (r • u.h) (readSamples (x 0))) :=
    (cont hu _).mono fun h => h.const_smul r
  refine (read_sym (u := u' - r • u) ht hx (by
    evt [cont hv (x 0), hc] with hv hc; exact hv.sub hc)
    (fun y hy he => hh y hy he.1.1) (fun j hj _ => hm j hj)).val.congr ?_
  evt [packetRead_sub (E := Ten ℝ), packetRead_smul (E := Ten ℝ), axis_zone hx,
    cont hv (x 0), cont hu (x 0), hc] with h hs hx hv hu hc
  simp only [listen, State.h, State.M, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd]
  rw [(h hx hv hc).self_of_nhds]
  rw [Pi.sub_apply, (hs hx hu r).self_of_nhds, scale_sub]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  simp

variable {r : ℋ ℝ} {a' : ℝ}

omit [Kit] in
theorem factor_err {f g : ℋ E} {k : ℋ ℝ}
    (he : Ev (k * (coin γ i a)⁻¹ = (coin γ' i a')⁻¹ * r))
    (h : ∀ b, K.g.Dom (f - r • g) (coin γ' i b)) :
    K.Negl ((coin γ' i a')⁻¹ • f - k • (coin γ i a)⁻¹ • g) := by
  intro b
  have hh : K.Bd b ((coin γ' i a')⁻¹ • (f - r • g)) := by
    dominance only [h (b+a'), coin_ratio γ' i a' (b+a')]
  apply hh.congr
  evt [he]
  rw [smul_sub, smul_smul, smul_smul, he]

omit [Kit] in
theorem factor (hg : Weight γ) (hg' : Weight γ') (hm : ModBounds γ γ' m c')
    (ht : Ev (t ∈ window (birth i))) (ha : a+c' ≤ a') :
    ∃ k : ℋ ℝ, K.Bd 0 k ∧ Ev (k * (coin γ i a)⁻¹ = (coin γ' i a')⁻¹ * m t) := by
  have h₁ := hg.exp_mono (ht.mono fun h => h.1)
  have h₂ := hg'.exp_le (ht.mono fun h => h.2)
  refine ⟨(coin γ' i a')⁻¹ * m t * coin γ i a, ?_, ?_⟩
  · unfold coin weight
    dominance only [h₁, h₂, hm.dom t, ha, exp_dom γ γ' t,
      Ev.all (Real.exp_pos (γ' * (birth i).slot))]
  · evt []
    rw [mul_assoc, mul_inv_cancel₀ (coin_pos ..).ne', mul_one]

theorem mod_one (hg : Weight γ) (hg' : Weight γ') (hm : Modulator (γ'-γ) m)
    (hmc : ModBounds γ γ' m c') (hu : (wedS 20 γ).Band 0 2 c u)
    (hi : Born i) (hy : Ev (y 0 ∈ window (birth i))) :
    K.Negl ((coin γ' i (c'+c + 100*p))⁻¹ •
      (injOne (modState m u) i y - m (y 0) • injOne u i y)) := by
  have hv := mod_state hmc hu
  have hb := (loaded hg hu hi).balanced le_rfl
  have hb' := (loaded hg' hv hi).balanced le_rfl
  obtain ⟨k, hk, he⟩ := factor hg hg' hmc hy (a := c+100*p) (a' := c'+c+100*p) (by price only)
  have ht' := window_close hy
  have hh := delta_congr hi hb'.paid (disk.smul hk hb.paid)
    (fun t ht x hx => factor_err he fun b => read_diff ht hx hu.cap hv.cap
      (fun z hz hz' => mod_near hg' hm hz ht' (c := c) (hu.bd.h z hz') b)
      (fun j hj => mod_near hg' hm hj ht' (c := c) (hu.M j trivial) b))
    (factor_err he (mod_near hg' hm (frame_close hi) ht' (c := c) (hu.F i.1 trivial))) y
  have d := delta_smul hi hb.paid hk y
  have hu := hk.modt.smul_negl_sub (hb.convert y)
  apply ((hb'.convert y).trans (hh.trans (d.trans hu.symm))).congr
  evt [he]; rw [smul_sub, smul_smul, smul_smul, he]

theorem modulate (hg : Weight γ) (hg' : Weight γ') (hm : Modulator (γ'-γ) m)
    (hu : (wedS 20 γ).Cap 2 u) :
    (full 50 γ').Null (response (modState m u) - modField m (response u)) := by
  obtain ⟨_, hmc⟩ := hm.cap.mono (show (0 : ℝ) ≤ 2 by norm_num)
  obtain ⟨_, hu⟩ := hu
  have hv := mod_state hmc hu
  obtain ⟨_, hc⟩ := cap hg hu.cap
  refine null_out hg' ((cap hg' hv.cap).sub
    (mod_field (d := View.all K (X 4)) hmc hc).cap)
    (fun i y => injOne (modState m u) i y - m (y 0) • injOne u i y) ?_ ?_
  · evt [sum_response hg hu.cap, sum_response hg' hv.cap] with f g
    simp [modField, f, g, Finset.smul_sum, back_time, Finset.sum_sub_distrib]
  · intro i hi y a
    by_cases hy : Ev (y 0 ∈ window (birth i))
    · exact cash hg' hy (mod_one hg hg' hm hmc hu hi hy _)
    · refine Gauge.Dom.zero.congr ?_
      evt [inj_out, Ev.not_iff.mpr hy] with h hy
      simp [h _ i y hy]

/-! ## Echo -/

theorem shift_state (j : ℋ ℤ) (hu : (wedS 20 0).Band 0 2 c u) :
    (wedS 20 0).Band 0 2 c (shiftState j u) := by
  rw [wedS.zero] at hu ⊢
  refine ⟨hu.h.translate (fun x hx => ⟨?_, .refl⟩),
    fun i _ => hu.F _ trivial, fun i _ => hu.M _ trivial⟩
  obtain ⟨_, h⟩ := Kit.wedges.geom
  evt [hx, h]
  exact ((h.level 20 ⟨by norm_num, by norm_num⟩).echo.int_mul j x).mpr hx

theorem listen_shift : Ev (∀ u j x,
    listen (shiftState j u) x = listen u (x + X.cons (mark j) 0)) := by
  evt [packetRead_shift (E := Ten ℝ)] with h
  intro u j x
  exact Prod.ext (congrFun (h j u.h) x) (Prod.ext (congrFun (scaleAux_shift u.M j) x) rfl)

omit [Kit] in
theorem coin_zero [Cur] (i : BID) (a : ℝ) :
    coin 0 i a = K.val ^ a := by simp [coin, weight]

theorem shift_one (j : ℋ ℤ) (hu : (wedS 20 0).Band 0 2 c u) (hi : Born i) (y : ℋ (X 4)) :
    K.Negl (injOne (shiftState j u) i y - injOne u (i.shift j) (y + X.cons (mark j) 0)) := by
  have hb := (loaded Weight.zero (shift_state j hu) hi).balanced le_rfl
  have hb' := (loaded Weight.zero hu (i := i.shift j) hi).balanced le_rfl
  have he := delta_echo hi j hb.paid hb'.paid
    (fun _ _ x _ => Scale.Negl.zero.congr (by
      evt [listen_shift] with h
      simp [small, input, h, coin_zero]))
    (Scale.Negl.zero.congr (by
      evt []
      simp [small, input, shiftState, State.F, BID.shift, coin_zero])) y
  let z : ℋ (X 4) := y + X.cons (mark j) 0
  have h : K.Negl ((K.val ^ (c+100*p))⁻¹ •
      (injOne (shiftState j u) i y - injOne u (i.shift j) z)) := by
    apply ((hb.convert y).trans (he.trans (hb'.convert z).symm)).congr
    evt []; rw [smul_sub, coin_zero, coin_zero]
  unfold z at h
  dominance only [h]

omit [Kit] in
theorem watch_shift [Cur] (i : BID) (j : ℤ) (t : ℝ) (hi : i ∈ watch t) :
    i.shift j ∈ watch (t + mark j) := by
  have he (a b : ℝ) : (t+mark j-a+b)/Δ = (t-a+b)/Δ + j := by
    have := Δ_pos.ne'
    unfold mark; field_simp; ring
  simp only [watch, Finset.mem_product, Finset.mem_Icc, BID.shift] at hi ⊢
  rw [he, Int.ceil_add_intCast, show t+mark j-printTime false-watchLength = _ from
    sub_eq_add_neg _ _, he, Int.floor_add_intCast]
  exact ⟨⟨add_le_add_left hi.1.1 _, add_le_add_left hi.1.2 _⟩, hi.2⟩

omit [Kit] in
theorem uncom_shift (b : Birth) (t : ℝ) (x : X 4) :
    (b.shift t).uncom (x + X.cons t 0) = b.uncom x + X.cons t 0 := by
  simp [Birth.uncom, Birth.shift, Wedge.uncom, Wedge.depth, ← X.cons_add]

theorem back_shift : Ev (∀ x, ∀ i ∈ watch (x 0), ∀ j,
    back (i.shift j) (x + X.cons (mark j) 0) = back i x + X.cons (mark j) 0) := by
  obtain ⟨_, w⟩ := Kit.wedges.geom
  evt [Kit.roster.echo, Kit.roster.keys, w] with he hk w
  intro x i hi j
  have h : (chartInv - id : X 4 → X 4) (x + X.cons (mark j) 0) = _ := w.inv.int_mul j x
  simp only [Pi.sub_apply, id_eq] at h
  unfold back
  rw [he i (hk _ _ hi), sub_eq_iff_eq_add.mp h, ←add_assoc, sub_add_cancel, uncom_shift]

theorem sum_shift (hu : (wedS 20 0).Cap 2 u) :
    Ev (∀ j x, ER.shift (mark j) (response u) x =
      ∑ i ∈ watch (x 0), pairCLM (injOne u (i.shift j) (back i x + X.cons (mark j) 0))) := by
  evt [sum_response Weight.zero hu, back_shift] with h he
  intro j x
  symm
  rw [ER.shift, h, Pi.add_apply, X.cons_zero]
  refine Finset.sum_bij' (fun i _ => i.shift j) (fun i _ => i.shift (-j))
    (fun i hi => watch_shift _ _ _ hi) ?_ ?_ ?_ ?_
  · exact fun i hi => by simpa using watch_shift i (-j) _ hi
  · simp [BID.shift]
  · simp [BID.shift]
  · intro i hi; rw [he x i hi]

theorem echo (hu : (stateV (wedgeV 20)).Cap 2 u) (j : ℋ ℤ) :
    (workV 50).Null (response (shiftState j u) - ER.shift (mark j) (response u)) := by
  rw [← wedS.zero] at hu
  obtain ⟨_, hu⟩ := hu
  have hv := (shift_state j hu).cap
  have hc := cap Weight.zero hu.cap
  have hc' : (globalV 0).Cap 2 (ER.shift (mark j) (response u)) := by
    rw [globalV.zero] at hc ⊢
    exact hc.translate fun _ _ => ⟨trivial, .refl⟩
  rw [← full.zero]
  refine null_out Weight.zero ((cap Weight.zero hv).sub hc')
    (fun i y => injOne (shiftState j u) i y - injOne u (i.shift j) (y + X.cons (mark j) 0)) ?_ ?_
  · evt [sum_response Weight.zero hv, sum_shift hu.cap] with h k
    simp [h, k, Finset.sum_sub_distrib]
  · intro i hi y c
    simpa [slotWeight] using (shift_one j hu hi y c).dom

theorem spec : InjectSpec response where
  slot := fun hg _ _ hu => slot hg hu
  prefix_tiny := fun hg _ hu _ hb => prefix_null hg hu hb
  add := fun hg _ _ hu hv => add hg hu hv
  modulate := fun hg hg' _ hm _ hu => modulate hg hg' hm hu
  shift := echo
  anchor := fun hg _ hu _ _ hb => anchor hg hu hb

end Line.Stamp
end

-- end internal

public section

open scoped Tactic.Generic
open Fourth.I

theorem injectSpec : Usually (InjectSpec (fun u => inject u.h u.F u.M)) := /-impl-/ by
  generic e =>
    have : Line.Stamp.Kit := demand% Line.Stamp.Kit.usually
    exact Line.Stamp.spec

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
