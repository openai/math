module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericComplex
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorJSysRollCall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.RunnerAccess
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Chamber.SysLoadWarp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierTheory

/-!
# Optical spectrum and marker resolution on the armor tape

This addresses a condition for the optical weld in ADS. At any
one awake chart point, an atom is heard as a single modulated
signal (and axial character) times a beat signal. This lets us
take any one Fourier coefficient and infer localization and
allowance tests, which being linear constraints pass to the
whole tape. We also collect the lens-width and slab conditions.

For reuse with projections, some of this calculation also
includes an arbitrary extra modulation. We base the phase on
Cartesian time at the measuring apparatus.

These very same tests let us resolve any armored data into
single-marker data (as heard in the wake), with the exact widths.
We use a kernel for this, keeping the price and preserving
tensorial compatibility. This supports high recovery (ADS
dstations).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Chamber

set_option autoImplicit false

-- Throughout this internal implementation, work with a common set
-- of hypotheses or theories even when a lemma uses just a few.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

open scoped XPay KArith

open ZoomCalc D

variable [Request] [Design] [Forecast] [Zoom]

variable [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]
variable [PlaneTheory] [BookTheory] [FaintTheory] [BarkTheory] [RoomTheory]
variable [IntegrationTheory] [HullTheory] [FourierTheory] [GenericTheory]
section
variable {c : Chamber} {s : Stage} {d : Slip} {G : Rest}
variable {b : Book} {v : Speed b} {l : ℝ} {m n : Ink b.Wave}
variable (A : c.Stock s d G v l)
variable {q u : K4} {f : SkyField}

/-! ## Measurements -/

/-- A sky-depth pair. -/
abbrev Mic := Sky × K4

def dialTime (x : Mic) := x.2 0 + x.1 0

def tune (x : Mic) (t z : K) : Mic := (x.1 + ![t, z, 0], x.2)

@[simp] theorem tune_zero (x : Mic) : tune x 0 0 = x := by
  unfold tune
  rw [show ![(0:K), 0, 0] = 0 from by funext i; fin_cases i <;> rfl, add_zero]

variable (s)

def freqTime (p : K × K) : K := s.period * p.1
def freqTurn (p : K × K) : K := 2 * K.pi * p.2

def sweepSky (x : Mic) (p : K × K) : Mic := tune x (freqTime s p) (freqTurn p)

/-- Angle cost at the mic from a measuring turn and an extra modulation.
Subtracted in the kernel. -/
def micAngle (v : Speed b) (w : Word b.Wave) (ν : Freq) (T : K) (p : K × K) :=
  ν.1 * freqTime s p + ν.2 * freqTurn p +
  (v.phase s w (T + freqTime s p) - v.phase s w T)

def micCoeff (v : Speed b) (w : Word b.Wave) (ν : Freq) (x : Mic) (f : SkyField) :=
  ∫ᶻ p, KC.phase (-micAngle s v w ν (dialTime x) p) * f (sweepSky s x p) ∂unitZ

variable {s}

section
variable {I R : Type} [Reps I R] {U : Set I}
variable {x : I → Mic} {p : I → K × K}

theorem dialTime_lifts (hx : LiftsOn x U) : LiftsOn (fun i => dialTime (x i)) U :=
  (hx.snd.apply _).add (hx.fst.apply _)

theorem sweepSky_lifts (s : Stage) (hx : LiftsOn x U) (hp : LiftsOn p U) :
    LiftsOn (fun i => sweepSky s (x i) (p i)) U := by
  refine (hx.fst.add (LiftsOn.pi ?_)).pair hx.snd
  intro j
  fin_cases j
  · exact (LiftsOn.const _).mul hp.fst
  · exact (LiftsOn.const _).mul hp.snd
  · exact LiftsOn.const _

include A in
theorem Stock.mic_lifts {w : I → Word b.Wave} {ν : I → Freq} {T : I → K}
    (hw : LiftsOn w U) (hν : LiftsOn ν U) (ht : LiftsOn T U) (hp : LiftsOn p U) :
    LiftsOn (fun i => micAngle s v (w i) (ν i) (T i) (p i)) U := by
  have ht' := (LiftsOn.const s.period).mul hp.fst
  exact ((hν.fst.mul ht').add (hν.snd.mul ((LiftsOn.const _).mul hp.snd))).add
    (((hw.pair (ht.add ht')).post A.motion.lifts_phase).sub
      ((hw.pair ht).post A.motion.lifts_phase))

end

namespace Stock
include A

theorem eye_mic (k : K × K) (f : SkyField) (X : K4) :
    fourierCoeffZ (fun a => f (Eye.sky s.mesh a, X)) k =
      micCoeff s v 0 (k.1*s.mesh, k.2) (0, X) f := by
  rw [fourierCoeffZ_apply]
  refine integralZ_congr fun p _ => ?_
  rw [show (Eye.sky s.mesh p, X) = sweepSky s (0, X) p by
    simp only [sweepSky, tune, Eye.sky, freqTime, freqTurn, Clk.period, zero_add]
    rw [mul_comm p.1, mul_comm p.2]]
  simp only [micAngle, Speed.phase_zero, sub_self, add_zero, smul_eq_mul, waveZ, KC.wave,
    freqTime, freqTurn, Clk.period, pairZ_prod, pairZ_k, Prod.fst_neg, Prod.snd_neg]
  have hn := A.stage.clk.mesh_pos.ne'
  congr 2
  field_simp
  ring

end Stock

/-! ## Atom spectrum -/

/-- Angle increment in time. -/
def shiftTime (s : Stage) (v : Speed b) (w : Word b.Wave) (T t : K) :=
  KC.phase (v.phase s w (T + t) - v.phase s w T)

/-- An atom registered at a mic: axial character times a
beat signal against the Cartesian-clocked carrier. -/
def Heard (s : Stage) (v : Speed b) (l : ℝ) (m : Ink b.Wave) (x : Mic) (f : SkyField) :=
  ∃ g : K → KC, s.Faint l g ∧ ∀ t z,
    f (tune x t z) = KC.phase ((b.charge m.word).1 * t + (b.charge m.word).2 * z) *
      shiftTime s v m.word (dialTime x) t * g t

namespace Stock
include A

theorem clock_near (hq : q ∈ c.Q s) :
    Price (-s.fy 10) (s.frame.t (c.upChart s q) - c.ann.chart q 0) := by
  rw [A.proper.regular.time (A.kit.Q_band hq), ← neg_sub]
  exact (A.clock_diff hq).neg.mono (by xpay s.weight_pos [])

omit A in
private theorem combine (r b w X Y t z a h : K) (F : K → K) :
    r + b*(a+t) + w*(h+z) + F (Y+(a+t)) =
      b*t + w*z + (F (X+a+t)-F (X+a)) +
      (r + b*a + w*h + F (Y+a) - F (Y+a) + F (X+a) +
        (F (t+(X+a)+(Y-X)) - F (t+(X+a)))) := by
  rw [add_comm t, show X+a+t+(Y-X) = Y+(a+t) by ring]
  ring

theorem heard (hf : c.Rind s v l m f) (hq : c.Wake s (c.ann.x (q 2))) (a) :
    Heard s v l m (a, c.ann.chart q) f := by
  let P := s.frame.t (c.upChart s q)
  let T := dialTime (a, c.ann.chart q)
  have hd := A.motion.delay m.word _ (A.clock_near (A.range_chart (A.wake_range hq)))
  obtain ⟨g, hg, e⟩ := hf.beats hq
  let C := c.foil s v m a q - v.phase s m.word (P+a 0) + v.phase s m.word T
  refine ⟨_, A.ear.mul A.full
    (A.ear.mul A.full (A.ear.const l (KC.phase C)) (A.ear.translate T hd))
    (A.ear.translate (a 0) hg), fun t z => ?_⟩
  rw [tune, c.unbast s v m f, e, ← mul_assoc (_ * _), shiftTime]
  simp only [← KC.phase_add]
  simp only [C, foil, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, T, P, dialTime]
  exact congrArg₂ (· * ·) (congrArg KC.phase (combine ..)) (congrArg _ (add_comm ..))

end Stock

/-- Mesh convention at the mic: full axial rotation. -/
def Plumb (s : Stage) (ν : Freq) : Prop :=
  s.onGrid ν.1 ∧ IntK ν.2

variable {ν : Freq} {x : Mic} {w : Word b.Wave}

namespace Stock
variable (ax : IntK s.axial)
include A ax

theorem plumb (hn : s.OnMesh ν) : Plumb s ν :=
  ⟨hn.1, by
    simpa only [div_mul_cancel₀ _ A.stage.clk.axial_pos.ne'] using hn.2.mul ax⟩

/-- Picking a frequency on an atom, first integrating axially. -/
theorem mic_eq (hf : Lifts f)
    {g : K → KC}
    (ha : ∀ t z, f (tune x t z) =
      KC.phase ((b.charge m.word).1 * t + (b.charge m.word).2 * z) *
        shiftTime s v m.word (dialTime x) t * g t)
    (hn : Plumb s ν) :
    micCoeff s v w ν x f =
      if ν.2 = (b.charge m.word).2 then
        s.pick (fun t => g t * shiftTime s v (m.word-w) (dialTime x) t)
          (ν.1 - (b.charge m.word).1)
      else 0 := by
  unfold micCoeff
  rw [unitZ_prod]
  swap
  · exact (A.mic_lifts (.const _) (.const _) (.const _) .id).neg.phase.mul
      ((sweepSky_lifts s (.const _) .id).post hf)
  let i := (b.charge m.word).2 - ν.2
  have hi : CartInt i :=
    cartInt_k.mpr ((A.plumb ax (A.laws.charge_mesh m.word)).2.sub hn.2)
  let G t := KC.phase (-((ν.1 - (b.charge m.word).1) * t)) *
    (g t * shiftTime s v (m.word-w) (dialTime x) t)
  have prod (p z) :
      KC.phase (-micAngle s v w ν (dialTime x) (p, z)) * f (sweepSky s x (p, z)) =
      waveZ i z * G (s.period * p) := by
    simp only [sweepSky, ha, G, waveZ, pairZ_k, KC.wave, shiftTime,
      micAngle, freqTime, freqTurn, Speed.phase_sub]
    rw [mul_comm (g _) (KC.phase _)]
    simp only [← mul_assoc, ← KC.phase_add, i]
    congr 2
    ring
  simp only [prod, integralZ_mul_const_c, unitZ_waveZ hi]
  simp only [show i = 0 ↔ ν.2 = (b.charge m.word).2 from sub_eq_zero.trans eq_comm]
  split
  · simp only [one_mul]
    rfl
  · simp only [zero_mul, integralZ_zero]

omit ax in
theorem shift_cost (w : Word b.Wave) (T : K) :
    UniformZ (-s.fy 100) (shiftTime s v w T) ∧ s.Per (shiftTime s v w T) := by
  unfold shiftTime
  simp only [sub_eq_add_neg, KC.phase_add]
  refine ⟨⟨?_, fun x => ?_⟩, fun t k hk => ?_⟩
  · exact (((LiftsOn.const _).add .id).post (A.motion.uniform_exp w).lifts).mul (.const _)
  · refine (((A.motion.uniform_exp w).hol (T+x)).comp
      ((Hol.const _).add .id) (fun y hy => ?_)).mul (Hol.const _)
    simpa only [mem_disc, add_sub_add_left_eq_sub] using hy
  · dsimp only
    rw [← add_assoc]
    exact congrArg (· * _) (A.motion.periodic w _ k hk)

/-- Spectral localization for a mic coefficient. -/
theorem mic_price (hf : Lifts f) (hg : Heard s v l m x f) (hn : Plumb s ν)
    (he : micCoeff s v w ν x f ≠ 0) :
    ν.2 = (b.charge m.word).2 ∧
      ∃ j, s.Allows l j ∧ Price (s.fy 100) (ν.1 - (b.charge m.word).1 - s.sound j) := by
  obtain ⟨g, hg, h⟩ := hg
  rw [A.mic_eq ax hf h hn] at he
  split at he
  case isFalse => exact (he rfl).elim
  refine ⟨by assumption, ?_⟩
  have hh := A.shift_cost (m.word-w) (dialTime x)
  have grid := hn.1.sub (A.plumb ax (A.laws.charge_mesh m.word)).1
  obtain ⟨j, hj, _, hp⟩ := A.ear.mixed A.full hg hh.1.lifts hh.2 grid he
  refine ⟨j, hj, ?_⟩
  simpa only [neg_neg] using A.ear.pick_support hh.1 hh.2
    (grid.sub (A.stage.sound_mesh _)) hp

end Stock

theorem mic_zero (h : ∀ a, f (a, x.2) = 0) :
    micCoeff s v w ν x f = 0 := by
  simp only [micCoeff, sweepSky, tune, h, mul_zero, integralZ_zero]

end

/-! ## The part of tape relevant for spectral tests -/

open Hull

/-- Hull of fields with the rind test, at a given count.
No record of where the terms came from. -/
def grainBag (c : Chamber) (s : Stage) {b : Book} (v : Speed b) (l : ℝ) (k : ℕ)
    (f : SkyField) :=
  Hull (fun g : Unit → SkyField => ∃ m : Ink b.Wave, m.card ≤ k ∧ c.Rind s v l m (g ()))
    (leaf f)

section

variable {c : Chamber} {s : Stage} {d : Slip} {G : Rest} {b : Book} {v : Speed b}
variable {r l : ℝ} (A : c.Batch s d G v r l)
variable {k : ℕ} {f : SkyField}

theorem grainBag.lifts (h : c.grainBag s v l k f) : Lifts f :=
  Hull.lifts h ()

namespace Batch
include A

theorem armor_bag (hk : k ≤ s.armCap) {f} (hf : c.Armor s v k r l f) :
    c.grainBag s v l k (f true) := by
  unfold grainBag
  refine Hull.map hf (normal_pull (u := fun _ x => x) (fun _ => true) (fun _ => .id)) ?_
  rintro g ⟨m, hm⟩ hg
  by_cases h : g = 0
  · subst g; exact Hull.zero
  exact Hull.mem ⟨m, hm.count h, A.plank_rind A.visa hm hk true⟩ (fun _ => hg true)

theorem copper_bag (hk : k ≤ s.armCap) (hf : c.Copper s v k r l f) :
    c.grainBag s v l k f :=
  A.armor_bag hk hf

theorem trunk_bag {t} (hk : k*t.size ≤ s.armCap) {f} (hf : c.trunk s v r l k t f) :
    c.grainBag s v l (k*t.size) (f ()) :=
  Hull.elim hf Hull.stable
    (by rintro _ ⟨g, hg, rfl⟩ _; exact A.armor_bag hk hg)

end Batch
end

/-! ## Optical tin -/

variable {c : Chamber} {s : Stage} {d : Slip} {G : Rest}
variable {b : Book} {v : Speed b} {l : ℝ} {m n : Ink b.Wave}
variable (A : c.Stock s d G v s.lastBand)
variable {f : SkyField} {k : ℕ} {u : K4}

namespace Stock
include A

theorem slab_wake {X : K4} (hx : X ∈ Eye.slab s.toParams c.toRoom) :
    c.Wake s (c.ann.level X) := by
  obtain ⟨lo, hi⟩ := hx
  have hz : 0 ≤ c.ann.level X := le_trans (mul_nonneg (by karith) (front_sign s).le) lo
  apply A.haze_wake _ hz
  unfold Haze
  have h : Price (s.fy (0.324*s.w)) (c.ann.level X) := (ExactPrice.mon _).price.of_le hz hi
  exact h.mono (by xpay s.weight_pos [A.base_bounds])

theorem slab_width {X : K4}
    (hf : c.grainBag s v s.lastBand k f) (hk : k ≤ s.armCap)
    (hx : X ∈ Eye.slab s.toParams c.toRoom) :
    Hol (fun Z => f (0, Z)) (disc (s.fy (SmoothBranching.ADS.c 75)) X) := by
  suffices h : Hol f (disc (s.fy 20) (0, X)) by
    rw [disc_prod] at h
    exact h.comp ((Hol.const _).pair .id)
      (fun _ hx => ⟨mem_disc_self, disc_anti (by xpay s.weight_pos []) hx⟩)
  refine (Test.hol () _).check hf ?_
  rintro g ⟨m, hc, hm⟩ -
  exact A.rind_rough (hc.trans hk) hm (A.slab_wake hx)

theorem slab_axis {X : K4}
    (hf : c.grainBag s v s.lastBand k f) (hk : k ≤ s.armCap)
    (hx : X ∈ Eye.slab s.toParams c.toRoom)
    (hp : X ∉ Eye.pocket s.toParams c.toRoom) (z : K) :
    f (![0, z, 0], X) = f (0, X) := by
  have hw := A.slab_wake hx
  obtain ⟨q, hq, rfl⟩ := A.chart_onto (A.range_sleeve (A.wake_range hw))
  rw [A.level_chart hq] at hw
  refine (Test.eqAt () _ () _).check hf ?_
  rintro g ⟨m, hc, hm⟩ -
  conv_lhs => rw [← zero_add ![0, z, 0], hm.spin hw 0 (by rfl)]
  by_cases h : (b.charge m.word).2 = 0
  · rw [h, zero_mul, KC.phase_zero, one_mul]
  by_cases hn : g () (0, c.ann.chart q) = 0
  · rw [hn, mul_zero]
  exfalso
  apply hp
  have y := hm.active hw hn
  unfold Eye.pocket
  rw [Set.mem_ofPred_eq]
  rw [A.proper.regular.pitch_chart (A.kit.Q_band hq), ← neg_sub, neg_div]
  exact (((A.bud y.1 (hc.trans hk)).near h y.2).mono (by xpay s.weight_pos [])).neg

omit A in
theorem eye_n (s : Stage) : s.ny 1 = s.bandN := by rw [Params.ny, mul_one]

theorem eye_lens {w : K}
    (hf : c.grainBag s v s.lastBand k f) (hk : k ≤ s.armCap)
    (hw : Price (s.ny (-s.v 230.36)) w) (hu : Price 0 (u 2)) :
    Hol (fun z => f (0, c.pen s (s.site w z))) (disc (s.ny 1) u) := by
  rw [eye_n]
  have p : Spy s w u := ⟨hw.mono (by xpay s.weight_pos []), hu⟩
  have g : Hol (fun z => c.pen s (s.site w z)) (disc s.bandN u) :=
    (A.kit.φ_rate.hol _ (A.dilates (p.pen A))).comp
      (hol_pi_iff.mpr fun i => .mul (.const _) (A.site_hol.apply i))
      (fun _ mz => disc_anti (by xpay s.weight_pos []) (A.lens_dil p mz))
  intro z hz hz'
  refine (Hull.elim hf (stable_arc () ((Hol.const (0 : Sky)).pair g hz hz')) ?_).2
  rintro t ⟨m, hc, hm⟩ ht
  exact ⟨ht, A.lens p (hc.trans hk) hm 0 hz hz'⟩

/-! ### Spectrum -/

/-- Test the bag at a wake point to infer localization of
a marker when a frequency occurs. -/
theorem bag_marker
    (ax : IntK s.axial) (hf : c.grainBag s v s.lastBand k f) (hk : k ≤ s.armCap)
    {q : K4} (hq : c.Wake s (c.ann.x (q 2)))
    {ν : Freq} (hn : Plumb s ν)
    (he : micCoeff s v 0 ν (0, c.ann.chart q) f ≠ 0) :
    ∃ n : Ink b.Wave, n.card ≤ k ∧ b.Local s n ∧ (ν.2 = 0 → n = 0) ∧
      c.LiveAt s b n (q 2) ∧ ν.2 = (b.charge n.word).2 ∧
      ∃ j, s.Allows s.lastBand j ∧ Price (s.fy 100) (ν.1 - (b.charge n.word).1 - s.sound j) := by
  obtain ⟨S, hS⟩ := A.laws.markers k (hk.trans (arm_shelves _))
  let op (g : Unit → SkyField) i x := micCoeff s v 0 ν x (g i)
  have hop : IsNormal op :=
    normal_kernel unitZ id
      (fun _ => (A.mic_lifts (.const _) (.const _) (dialTime_lifts (.fst .id))
        (.snd .id)).neg.phase)
      (fun _ => sweepSky_lifts s (.fst .id) (.snd .id))
  refine ((Test.active () (0, c.ann.chart q) _).comap hop).check hf ?_ he
  rintro g ⟨m, hc, hm⟩ hg hne
  obtain ⟨n, hn', hl, ha⟩ := A.rind_marker hk hS hc hm
  obtain ⟨eqn, hj⟩ := A.mic_price ax (hg ()) (A.heard ha hq 0) hn hne
  refine ⟨n, hS.size hn', hl, fun en => hS.axial hn' (eqn.symm.trans en), ?_, eqn, hj⟩
  exact of_not_not fun h => hne (mic_zero fun _ => of_not_not fun ne => h (ha.active hq ne))

theorem ray_probe (hp : Price (s.ny (-s.v 230.35)) (u 2)) :
    u ∈ s.U ∧ c.Wake s (c.ann.x (c.downChart s u 2)) := by
  have hu : Price (s.fy (-0.01)) (u 2) := hp.mono (by xpay s.weight_pos [])
  have hm : Mist s (garthFee s) u :=
    ((alpha_exact s).price.mul hu).mono (by xpay s.weight_pos [])
  refine ⟨Quay.mist_pen hm, ?_⟩
  have hc := (A.core_down (Quay.mist_pen hm)).mpr hu
  have hq : Price (s.fy 0.45) (c.pJ - c.downChart s u 2) := by
    unfold CoreSpot wand at hc
    rw [← div_mul_cancel₀ (c.pJ - _) (alpha_exact s).ne_zero]
    exact (hc.mul (alpha_exact s).price).mono (by xpay s.weight_pos [])
  exact (A.beacon_core hq).wake

theorem fast_noise {i : Beat} (hi : s.Allows s.lastBand i) :
    Price (s.fy 100) (s.sound i - i.1.val*s.fast) := by
  rw [Stage.sound, Clk.tone]
  simp only [Beat.pair_fst, Beat.pair_snd, add_sub_cancel_left]
  exact (hi.snd.mul A.stage.clk.slow_price).mono (by xpay s.weight_pos [])

omit A in
private theorem band_loc {q x : K} (hq : Book.qBand s q)
    (he : Price (-s.bandN) (q*x^2)) :
    Price (s.ny (-0.5)) x ∧ (¬ Price 0 q → Price 0 x) := by
  rcases hq with h | h
  · have hx : Price 0 x := by zprice [h, he]
    exact ⟨hx.mono (by xpay s.weight_pos []), fun _ => hx⟩
  · have hx : Price (-s.bandN/2) x := by zprice [h, he]
    exact ⟨hx.mono (by xpay s.weight_pos []), fun nh => (nh h.price).elim⟩

theorem eye_location
    (hu : u ∈ s.U) (hc : m.card ≤ s.armCap) (ha : (b.charge m.word).2 ≠ 0)
    (hl : c.LiveAt s b m (c.downChart s u 2)) :
    let D := u 2 - s.ξ (u 3) * (flag s b m).pitch
    Price (s.ny (-0.5)) D ∧ (¬ Price 0 (flag s b m).q → Price 0 D) := by
  dsimp only
  apply band_loc ((A.bud hl.1 hc).q_band ha)
  have he := ((A.live_down hc hu).mp hl).2
  unfold Params.Energy at he
  rw [← mul_div_cancel₀ (u 2) (A.xi_exact (u 3)).ne_zero,
    ← mul_sub, mul_pow, mul_left_comm]
  simpa only [mul_zero, zero_add] using ((A.xi_exact (u 3)).price.pow 2).mul he

omit A in
theorem arm_ray (s : Stage) : s.armCap ≤ s.m.v 241.42 := by
  rw [← Nat.cast_le (α := ℝ)]
  xpay []

theorem tin (ax : IntK s.axial) (hf : c.grainBag s v s.lastBand k f) (hk : k ≤ s.armCap)
    (j : Ray.Junction) (hs : j.toStage = s) (hb : j.book = b) :
    Eye.Tin j c.toRoom s.mesh f := by
  subst s b
  refine ⟨fun _ => A.slab_width hf hk, fun _ => A.slab_axis hf hk,
    fun _ _ => A.eye_lens hf hk, ?_⟩
  intro u hu k hi he
  obtain ⟨h, w⟩ := A.ray_probe hu
  change fourierCoeffZ (fun a => f (Eye.sky j.mesh a, c.ann.chart (c.downChart j.toStage u)))
    k ≠ 0 at he
  rw [A.eye_mic] at he
  have hn : Plumb j.toStage (k.1*j.mesh, k.2) := by
    obtain ⟨hi, hi'⟩ := cartInt_prod.mp hi
    refine ⟨?_, cartInt_k.mp hi'⟩
    change IntK (k.1*j.mesh/j.mesh)
    rw [mul_div_cancel_right₀ _ A.stage.clk.mesh_pos.ne']
    exact cartInt_k.mp hi
  obtain ⟨n, hc, hLoc, hax, hl, e, i, hi, hp⟩ := A.bag_marker ax hf hk w hn he
  refine ⟨n, hc.trans (hk.trans (arm_ray _)), hLoc, i.1.val, i.1.int, hi.fst.mono
    (by xpay j.weight_pos []), e, ?_, hax, fun hq =>
      A.eye_location h (hc.trans hk) (e ▸ hq) hl⟩
  simpa only [sub_add_sub_cancel] using hp.add (A.fast_noise hi)

end Stock

theorem Batch.axial {r} (A : c.Batch s d G v r l) : IntK s.axial :=
  let ⟨_, _, t⟩ := A.ingress
  t.eligible.trains.axial

theorem Batch.fitting [RindTheory] {r} (A : c.Batch s d G v r s.lastBand)
    {w} (hk : k ≤ s.m.v 241.33) (hw : c.Fort s v k r s.lastBand w)
    (j : Ray.Junction) (hs : j.toStage = s) (hb : j.book = b) :
    Eye.Fitting j c.toRoom s.mesh w := by
  have hw' := hw.mono hk le_rfl le_rfl
  have hk' : 1 ≤ s.m.v 241.33 := by rw [← Nat.cast_le (α := ℝ)]; xpay []
  have hc : s.m.v 241.33 * j.m.v 241.29 ≤ s.armCap := by
    subst s
    rw [← Nat.cast_le (α := ℝ), Nat.cast_mul]
    xpay []
  refine ⟨_, ⟨A.trunk_bank hc, fun i j => A.trunk_mem (A.chest_met hk' hw' i j),
    fun i => A.trunk_mem (A.chest_pro hk' hw' i)⟩, ?_⟩
  intro f hf
  have h : s.m.v 241.33 * (tick (j.m.v 241.29)).size ≤ s.armCap := by simpa using hc
  exact A.tin A.axial (A.trunk_bag h hf) h j hs hb

/-! ## Resolving armor by markers

At the last band. For each mic, for a marker:

1. apply a kernel summing the modulated mic coefficients at
   the charge plus beat shifts;
2. on wake data this fixes the corresponding single marker
   and kills the others, by spectral exclusion;
3. thus it pulls hulls apart into single markers;
4. any price information, even localized, is inherited with
   a loss which only counts beat shifts (not the number of
   markers or inks).

The kernel parameter is just dial time in Cartesian coordinates,
so we only need the embedding of the mic, not its chart lift.
-/

open scoped ComplexConjugate ZoomCalc.Tablet

open Classical in
/-- Hook kernel at one beat. -/
def barb (s : Stage) {b : Book} (v : Speed b) (m : Ink b.Wave)
    (i : Beat) (T : K) (p : K × K) :=
  if s.Guard i then KC.phase (-micAngle s v m.word (b.strand m (s.sound i)) T p)
  else 0

def hookKey (s : Stage) {b : Book} (v : Speed b) (m : Ink b.Wave) (T : K) (p : K × K) :=
  ∫ᶻ i, barb s v m i T p ∂s.beats

def hook (s : Stage) {b : Book} (v : Speed b) (m : Ink b.Wave) (f : SkyField) : SkyField :=
  fun x => ∫ᶻ p, hookKey s v m (dialTime x) p * f (sweepSky s x p) ∂unitZ

theorem guard_neg (s : Stage) (i : Beat) :
    s.Guard (-i) ↔ s.Guard i := by simp [Stage.Guard]

theorem barb_flip (s : Stage) (v : Speed b) (m : Ink b.Wave) (i : Beat) (T : K) (p : K × K) :
    conj (barb s v m (-i) T p) = barb s v m.flip i T p := by
  unfold barb
  split
  · rename_i h
    rw [ite_eq_left ((guard_neg s i).mp h), KC.conj_phase]
    congr 1
    rw [show s.sound i = -s.sound (-i) by rw [s.sound_neg, neg_neg], b.strand_flip]
    simp only [micAngle, Ink.word_flip, Speed.phase_neg, Prod.fst_neg, Prod.snd_neg]
    ring
  · rename_i h
    rw [ite_eq_right (mt (guard_neg s i).mpr h), map_zero]

namespace Stock
include A

section
variable {I R : Type} [Reps I R] {U : Set I}
variable {M : I → Ink b.Wave} {i : I → Beat} {T : I → K} {p : I → K × K}

theorem charge_lifts (hm : LiftsOn M U) :
    LiftsOn (fun x => b.charge (M x).word) U :=
  hm.ink_word.post A.book.lifts_charge

open Classical in
theorem barb_lifts (hm : LiftsOn M U) (hi : LiftsOn i U)
    (ht : LiftsOn T U) (hp : LiftsOn p U) :
    LiftsOn (fun x => barb s v (M x) (i x) (T x) (p x)) U :=
  (hi.post A.ear.guard_lifts).if_then_else
    (A.mic_lifts hm.ink_word ((A.charge_lifts hm).add ((s.lifts_sound hi).pair (.const _)))
      ht hp).neg.phase
    (.const _)

theorem key_lifts (hm : LiftsOn M U) (ht : LiftsOn T U) (hp : LiftsOn p U) :
    LiftsOn (fun x => hookKey s v (M x) (T x) (p x)) U :=
  LiftsOn.integralZ_finite (A.barb_lifts
    (hm.comp (.fst .id) (fun _ h => h.1)) (.snd .id)
    (ht.comp (.fst .id) (fun _ h => h.1)) (hp.comp (.fst .id) (fun _ h => h.1)))

end

theorem key_flip (T : K) (p : K × K) :
    conj (hookKey s v m T p) = hookKey s v m.flip T p := by
  unfold hookKey
  rw [← Stage.beats_neg (A.barb_lifts (.const m) .id (.const T) (.const p)),
    conj_integral]
  simp only [barb_flip]

theorem key_price (m : Ink b.Wave) (T : K) (p : K × K) :
    Price (-s.fy 1) (hookKey s v m T p) := by
  unfold hookKey
  refine (s.price_beats (p := 0)
    (A.barb_lifts (.const _) .id (.const _) (.const _)) ?_).mono (by xpay s.weight_pos [])
  intro i _
  unfold barb
  split
  · exact .phase _
  · exact .zero

theorem hook_normal (m : Ink b.Wave) {β : Type} :
    IsNormal (fun f (i : β) => hook s v m (f i)) :=
  normal_kernel unitZ id
    (fun _ => A.key_lifts (.const _) (dialTime_lifts (.fst .id)) (.snd .id))
    (fun _ => sweepSky_lifts s (.fst .id) (.snd .id))

end Stock

namespace Stock
open Classical
include A

theorem hook_eq (hf : Lifts f) (x : Mic) :
    hook s v m f x = ∫ᶻ i,
      (if s.Guard i then micCoeff s v m.word (b.strand m (s.sound i)) x f else 0)
      ∂s.beats := by
  unfold hook hookKey
  simp only [← integralZ_mul_const_c]
  rw [integralZ_swap_finite]
  · refine integralZ_congr fun i _ => ?_
    unfold barb
    by_cases h : s.Guard i
    · simp only [ite_eq_left h]; rfl
    · simp only [ite_eq_right h, zero_mul, integralZ_zero]
  · exact (A.barb_lifts (.const _) (.snd .id) (.const _) (.fst .id)).mul
      ((sweepSky_lifts s (.const _) (.fst .id)).post hf)

variable (ax : IntK s.axial) {x : Mic}
include ax

theorem strand_plumb (m : Ink b.Wave) (i : Beat) :
    Plumb s (b.strand m (s.sound i)) :=
  A.plumb ax (A.laws.charge_sound_mesh _ _)

/-- Hook fixes its own ink. -/
theorem hook_fix (hf : Lifts f) (hh : Heard s v s.lastBand m x f) :
    hook s v m f x = f x := by
  obtain ⟨g, hg, eq⟩ := hh
  have base : f x = g 0 := by simpa [shiftTime] using eq 0 0
  rw [A.hook_eq hf, base, ← congrFun (A.ear.synth_read A.full hg) 0]
  refine integralZ_congr fun i _ => ?_
  simp only [Stage.readBeat, mul_zero, KC.phase_zero, one_smul]
  rw [A.mic_eq ax hf eq (A.strand_plumb ax m i)]
  simp [shiftTime, Book.strand_fst, Book.strand_snd]

variable {S : Set (Ink b.Wave)}

/-- Other markers are ruled out by separation, as heard at one mic. -/
theorem hook_miss (hS : b.Marks s k S) (hm : m ∈ S) (hn : n ∈ S)
    (hf : Lifts f) (hh : Heard s v s.lastBand n x f) (ne : m ≠ n) :
    hook s v m f x = 0 := by
  rw [A.hook_eq hf]
  refine Eq.trans (integralZ_congr (fun i hi => ?_)) (integralZ_zero _)
  split
  case isFalse => rfl
  refine of_not_not fun h => ne ?_
  obtain ⟨eq, j, hj, hp⟩ := A.mic_price ax hf hh (A.strand_plumb ax m i) h
  rw [Book.strand_snd] at eq
  rw [Book.strand_fst, add_sub_right_comm] at hp
  refine hS.unique hm hn eq ?_
  have hi' := A.stage.price_sound (Stage.price_mem_beats hi)
  have hj' := A.stage.price_sound (Stage.price_mem_beats (hj.mem_beats A.full))
  simpa only [sub_add_cancel, add_sub_cancel_right] using
    (((hp.mono (by xpay s.weight_pos [])).add hj').sub hi').mono
      (show -(s.fy (50*s.b')) ≤ _ by xpay s.weight_pos [])

theorem resolved (hk : k ≤ s.armCap) (hS : b.Marks s k S)
    (hf : c.grainBag s v s.lastBand k f) (hm : m ∈ S) :
    c.Rind s v s.lastBand m (hook s v m f) := by
  refine ((A.test_rind () m).comap (A.hook_normal m)).check hf ?_
  rintro g ⟨_, hc, hr⟩ hg
  obtain ⟨n, hn, _, hn'⟩ := A.rind_marker hk hS hc hr
  by_cases e : m = n
  · subst n
    exact A.rind_congr hn' fun a _ hq =>
      (A.hook_fix ax (hg ()) (A.heard hn' hq a)).symm
  · exact A.rind_congr A.rind_zero fun a _ hq =>
      (A.hook_miss ax hS hm hn (hg ()) (A.heard hn' hq a) e).symm

/-- Marks needn't all be local, only the audible ones. -/
theorem resolved_local (hk : k ≤ s.armCap) (hS : b.Marks s k S)
    (hf : c.grainBag s v s.lastBand k f) (hm : m ∈ S)
    (hx : c.Wake s (c.ann.level x.2)) :
    hook s v m f x ≠ 0 → b.Local s m := by
  rcases x with ⟨a, X⟩
  change c.Wake s (c.ann.level X) at hx
  obtain ⟨q, hq, rfl⟩ := A.chart_onto (A.range_sleeve (A.wake_range hx))
  rw [A.level_chart hq] at hx
  refine ((Test.active () _ _).comap (A.hook_normal m)).check hf ?_
  rintro g ⟨_, hc, hr⟩ hg hne
  obtain ⟨n, hn, hl, hn'⟩ := A.rind_marker hk hS hc hr
  by_cases e : m = n
  · exact e.symm ▸ hl
  · exact (hne (A.hook_miss ax hS hm hn (hg ()) (A.heard hn' hx a) e)).elim

/-- Reconstruction from all markers. -/
theorem resolve (hk : k ≤ s.armCap) (hS : b.Marks s k S)
    (hf : c.grainBag s v s.lastBand k f) (hx : c.Wake s (c.ann.level x.2)) :
    (∫ᶻ m, (if m ∈ S then hook s v m f x else 0) ∂Ink.countZ b.Wave k) = f x := by
  let K m z p := if m ∈ S then hookKey s v m (dialTime z) p else 0
  let R z p := ∫ᶻ m, K m z p ∂Ink.countZ b.Wave k
  let T (f : Unit → SkyField) i z := ∫ᶻ p, R z p * f i (sweepSky s z p) ∂unitZ
  have hT : IsNormal T :=
    normal_kernel unitZ id (fun _ => LiftsOn.integralZ_finite
      (((LiftsOn.snd .id).post hS.lifts).if_then_else
        (A.key_lifts (.snd .id) (dialTime_lifts (.fst (.fst .id))) (.snd (.fst .id))) (.const _)))
      (fun _ => sweepSky_lifts s (.fst .id) (.snd .id))
  have eq (g : Unit → SkyField) (hg : Good g) :
      T g () x =
      (∫ᶻ m, (if m ∈ S then hook s v m (g ()) x else 0) ∂Ink.countZ b.Wave k) := by
    simp only [T, R, ← integralZ_mul_const_c]
    rw [integralZ_swap_finite]
    · refine integralZ_congr fun m _ => ?_
      by_cases h : m ∈ S
      · simp only [K, ite_eq_left h]; rfl
      · simp only [K, ite_eq_right h, zero_mul, integralZ_zero]
    · exact (((LiftsOn.snd .id).post hS.lifts).if_then_else
        (A.key_lifts (.snd .id) (.const _) (.fst .id)) (.const _)).mul
        ((sweepSky_lifts s (.const _) (.fst .id)).post (hg ()))
  refine (eq (leaf f) (Hull.good hf)).symm.trans ?_
  apply sub_eq_zero.mp
  refine ((Test.zeroAt () x).comap (hT.sub isNormal_id)).check hf ?_
  rintro g ⟨_, hc, hr⟩ hg
  change T g () x - g () x = 0
  rw [eq g hg, sub_eq_zero]
  obtain ⟨n, hn, _, hn'⟩ := A.rind_marker hk hS hc hr
  have hear : Heard s v s.lastBand n x (g ()) := by
    rcases x with ⟨a, X⟩
    change c.Wake s (c.ann.level X) at hx
    obtain ⟨q, hq, rfl⟩ := A.chart_onto (A.range_sleeve (A.wake_range hx))
    rw [A.level_chart hq] at hx
    exact A.heard hn' hx _
  rw [Ink.counts_countZ.single (Ink.mem_countZ.mpr (hS.size hn))]
  · rw [ite_eq_left hn, A.hook_fix ax (hg ()) hear]
  · intro m _ ne
    split
    · rename_i hm
      exact A.hook_miss ax hS hm hn (hg ()) hear ne
    · rfl

end Stock

/-! ## Marker decomposition of a through-residual

Applied to an armored matrix density. Prepare data for
single-ink decoding by using the high rear cutoff and the
marking hooks. These operations commute, so we can always
work on the tape for the uncut function.
-/

open Rotate
open scoped Matrix

/-- Sky extension. -/
abbrev skyM (g : MF) (x : Mic) : KM := x.1.turn.pull g x.2

theorem skyM_zero (g : MF) (X) : skyM g (0, X) = g X := by simp [skyM]

/-- Conditions on a slice of cart data for high precision. -/
structure Sheaf (c : Chamber) (s : Stage) {b : Book} (v : Speed b)
    (r p : ℝ) (k : ℕ) (g : MF) (h : Ink b.Wave → MF) : Prop where
  lifts : Lifts (fun z : Ink b.Wave × Mic => skyM (h z.1) z.2)
  sparse : b.Sparse s h
  stamp (m i j) : c.Rind s v s.lastBand m (fun x => skyM (h m) x i j)
  active {m : Ink b.Wave} : h m ≠ 0 →
    m.card ≤ k ∧ b.Local s m ∧ ((b.charge m.word).2 = 0 → m = 0)
  footprint (m a X) : skyM (h m) (a, X) ≠ 0 →
    c.Haze (s.fy r) (c.ann.level X) ∧ 0.76 * s.front ≤ c.ann.level X
  sym (m : Ink b.Wave) : SymF (h m)
  real (m : Ink b.Wave) : bar (h m) = h m.flip
  price : Price (p - s.fy 1) h
  cover {X} : X ∈ c.Trail s (0.9 * s.front) →
    (∫ᶻ m, h m X ∂Ink.countZ b.Wave k) = g X

/-- Hook operation on tensors. -/
def hooked (s : Stage) {b : Book} (v : Speed b) (m : Ink b.Wave) (g : MF) : MF :=
  fun X => ∫ᶻ p, hookKey s v m (X 0) p • skyM g (sweepSky s (0, X) p) ∂unitZ

/-- The rotation action on the tensor only. -/
def unframe (a : Sky) : KM →ₗ[KC] KM where
  toFun := a.turn.unmat
  map_add' _ _ := by rw [Iso.unmat, Matrix.mul_add, Matrix.add_mul]; rfl
  map_smul' _ _ := by rw [Iso.unmat, Matrix.mul_smul, Matrix.smul_mul]; rfl

theorem skyM_add (a b : Sky) (X) (g) :
    skyM g (a+b, X) = unframe a (skyM g (b, a.turn.pos X)) := by
  dsimp only [skyM]; rw [Sky.turn_add, Iso.pull_trans]; rfl

theorem unframe_sweep (s : Stage) (a : Sky) (g : MF) (X p) :
    unframe a (skyM g (sweepSky s (0, a.turn.pos X) p)) = skyM g (sweepSky s (a, X) p) := by
  simp only [sweepSky, tune, zero_add]
  rw [skyM_add]

theorem turn_dial (a : Sky) (X) :
    a.turn.pos X 0 = dialTime (a, X) := by
  rw [Quay.turn_pos]
  rfl

/-- Evaluation linear map. -/
def ij (i j : Fin 4) : KM →ₗ[KC] KC where
  toFun m := m i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem ij_sum {I : Type} (μ : MeasureZ I) (f : I → KM) (i j) :
    (∫ᶻ t, f t ∂μ) i j = ∫ᶻ t, f t i j ∂μ :=
  map_integralZ μ f ((ij i j).restrictScalars K)

theorem skyM_hooked (g : MF) (x : Mic) (i j) :
    skyM (hooked s v m g) x i j = hook s v m (fun z => skyM g z i j) x := by
  rcases x with ⟨a, X⟩
  change ((unframe a).restrictScalars K (hooked s v m g (a.turn.pos X))) i j = _
  rw [hooked, map_integralZ, ij_sum]
  simp only [LinearMap.restrictScalars_apply, map_smul, turn_dial, unframe_sweep]
  rfl

open Classical in
def drawer (c : Chamber) (s : Stage) {b : Book} (v : Speed b) (S : Set (Ink b.Wave)) (g : MF)
    (m : Ink b.Wave) : MF :=
  if m ∈ S then fun X => s.χhi (c.ann.level X) • hooked s v m g X else 0

namespace Batch

variable [RindTheory] [RawTheory]
variable {r p : ℝ} (B : c.Batch s d G v r s.lastBand)
variable {S : Set (Ink b.Wave)} {g : MF}

open Classical
include B

theorem drawer_entry (x : Mic) (i j) :
    skyM (c.drawer s v S g m) x i j =
      c.lid s.χhi x * (if m ∈ S then hook s v m (fun z => skyM g z i j) x else 0) := by
  unfold drawer
  split
  · rw [← skyM_hooked]
    dsimp only [skyM]
    rw [B.pull_lid]
    rfl
  · rw [skyM, turn_zero_field, mul_zero]
    rfl

variable (hk : k ≤ s.armCap) (hS : b.Marks s k S) (hg : c.Cargo s v k r s.lastBand g)
include hk hS hg

theorem drawer_lifts : Lifts (fun z : Ink b.Wave × Mic => skyM (c.drawer s v S g z.1) z.2) := by
  refine LiftsOn.matrix fun i j => ?_
  simp only [B.drawer_entry]
  exact ((LiftsOn.snd .id).post (B.lid_lifts (Batten.high s))).mul
    (((LiftsOn.fst .id).post hS.lifts).if_then_else
      (LiftsOn.integralZ_finite
        ((B.key_lifts (.fst (.fst .id)) (dialTime_lifts (.snd (.fst .id))) (.snd .id)).mul
          ((sweepSky_lifts s (.snd (.fst .id)) (.snd .id)).post
            (B.copper_bag hk (hg i j)).lifts)))
      (.const _))

theorem drawer_stamp (i j) :
    c.Rind s v s.lastBand m (fun x => skyM (c.drawer s v S g m) x i j) := by
  by_cases hm : m ∈ S
  · simp only [B.drawer_entry, ite_eq_left hm]
    simpa only [zero_add] using! B.rind_mul
      (by simpa using ((hS.size hm).trans hk).trans (arm_shelves s))
      (B.rind_lid (Batten.high s)) (B.resolved B.axial hk hS (B.copper_bag hk (hg i j)) hm)
  · simp only [B.drawer_entry, ite_eq_right hm, mul_zero]
    exact B.rind_zero

def Bed (c : Chamber) (s : Stage) (r : ℝ) (X : K4) :=
  c.Haze (s.fy r) (c.ann.level X) ∧ 0.76 * s.front ≤ c.ann.level X

omit hk hS hg
variable {X : K4}

theorem bed_trail (h : Bed c s r X) (a : Sky) :
    a.turn.pos X ∈ c.Trail s (0.74 * s.front) := by
  apply B.haze_trail <;> rw [B.level_turn]
  · exact haze_mono h.1 ((show _ ≤ clusterFee s by xpay s.weight_pos []).trans B.r_slot.1)
  · karith [h.2, front_sign s]

theorem bed_wake (h : Bed c s r X) : c.Wake s (c.ann.level X) :=
  B.haze_wake
    (haze_mono h.1 ((show _ ≤ clusterFee s by xpay s.weight_pos []).trans B.r_slot.1))
    (by karith [h.2, front_sign s])

include hg

theorem drawer_off (h : ¬ Bed c s r X) (a : Sky) :
    skyM (c.drawer s v S g m) (a, X) = 0 := by
  apply Matrix.ext; intro i j
  rw [B.drawer_entry, lid, Matrix.zero_apply]
  by_cases he : s.χhi (c.ann.level X) = 0
  · simp [he]
  have lo := (screen_high s).bound _ he
  have off : X ∉ c.forest s r :=
    fun e => h ⟨B.forest_haze e (by karith [front_sign s, lo]), lo⟩
  have zero (p) : skyM g (sweepSky s (a, X) p) i j = 0 :=
    (hg i j).rear _ off
  simp [hook, zero]

include hk hS

theorem drawer_member (hne : c.drawer s v S g m ≠ 0) : m ∈ S :=
  of_not_not (fun h => hne (by rw [drawer, ite_eq_right h]))

theorem drawer_local (hne : c.drawer s v S g m ≠ 0) : b.Local s m := by
  have hm := B.drawer_member hk hS hg hne
  by_contra h
  apply hne
  funext X
  rw [← skyM_zero (c.drawer s v S g m)]
  by_cases hX : Bed c s r X
  · apply Matrix.ext; intro i j
    rw [B.drawer_entry, ite_eq_left hm,
      of_not_not (mt (B.resolved_local B.axial hk hS (B.copper_bag hk (hg i j)) hm
        (x := (0, X)) (B.bed_wake hX)) h), mul_zero]
    rfl
  · exact B.drawer_off hg hX _

theorem drawer_cover (hx : X ∈ c.Trail s (0.9 * s.front)) :
    (∫ᶻ m, c.drawer s v S g m X ∂Ink.countZ b.Wave k) = g X := by
  have hw := B.trail_wake (by karith [front_sign s]) hx
  have hl : c.lid s.χhi (0, X) = 1 := by
    rw [show (0.9:K)=0.90 by karith] at hx
    simp [lid, (screen_high s).one _ hx.2]
  apply Matrix.ext; intro i j
  rw [ij_sum, ← skyM_zero g X]
  simp only [← skyM_zero (c.drawer s v S g _) X, B.drawer_entry, hl, one_mul]
  exact B.resolve B.axial hk hS (B.copper_bag hk (hg i j)) hw

omit hS

theorem drawer_price (hp : Raw.PriceOn (c.Trail s (0.74*s.front)) p g) :
    Price (p - s.fy 1) (c.drawer s v S g) := by
  intro m X i j
  rw [← skyM_zero (c.drawer s v S g m)]
  by_cases h : Bed c s r X
  swap
  · rw [B.drawer_off hg h]; exact .zero
  rw [B.drawer_entry]
  have lo : Price 0 (c.lid s.χhi (0, X)) := ((Batten.high s).price _).ofK
  rw [← zero_add (p - _)]
  apply lo.mul
  split
  case isFalse => exact .zero
  rw [← zero_add (p - _)]
  refine price_integralZ_finite (by rw [unitZ_mass]; exact .one)
    ((B.key_lifts (.const _) (.const _) .id).mul
      ((sweepSky_lifts s (.const _) .id).post (B.copper_bag hk (hg i j)).lifts)) ?_
  intro y _
  rw [sub_eq_add_neg, add_comm]
  exact (B.key_price ..).mul (price_matrix_iff.mp
    (unmat_price _ (hp _ (B.bed_trail h _))) i j)

omit hk

theorem drawer_sym (hs : ∀ X ∈ c.Trail s (0.74*s.front), (g X).IsSymm) :
    SymF (c.drawer s v S g m) := by
  intro X
  rw [← skyM_zero (c.drawer s v S g m)]
  by_cases h : Bed c s r X
  · apply Matrix.IsSymm.ext; intro i j
    rw [B.drawer_entry, B.drawer_entry]
    split
    · congr 1
      exact integralZ_congr fun _ _ => congrArg (_ * ·)
        ((unmat_sym _ (hs _ (B.bed_trail h _))).apply _ _)
    · rfl
  · rw [B.drawer_off hg h]; rfl

include hS

theorem drawer_bar (he : Set.EqOn (bar g) g (c.Trail s (0.74*s.front))) :
    bar (c.drawer s v S g m) = c.drawer s v S g m.flip := by
  funext X; apply Matrix.ext; intro i j
  change conj (c.drawer s v S g m X i j) = _
  rw [← skyM_zero (c.drawer s v S g m), ← skyM_zero (c.drawer s v S g m.flip)]
  by_cases h : Bed c s r X
  · have iff : m.flip ∈ S ↔ m ∈ S :=
      ⟨fun hm => by simpa using hS.flip hm, hS.flip⟩
    rw [B.drawer_entry, B.drawer_entry, map_mul, lid, KC.conj_ofK]
    congr 1
    by_cases hm : m ∈ S
    · rw [ite_eq_left hm, ite_eq_left (iff.mpr hm), hook, conj_integral]
      refine integralZ_congr fun _ _ => ?_
      rw [map_mul, B.key_flip]
      congr 1
      exact unmat_real _ (Matrix.ext_iff.mpr (he (B.bed_trail h _))) i j
    · rw [ite_eq_right hm, ite_eq_right (mt iff.mp hm), map_zero]
  · simp [B.drawer_off hg h]

omit hS
include hk

theorem sheaf
    (hs : ∀ X ∈ c.Trail s (0.74*s.front), (g X).IsSymm)
    (he : Set.EqOn (bar g) g (c.Trail s (0.74*s.front)))
    (hp : Raw.PriceOn (c.Trail s (0.74*s.front)) p g) :
    ∃ h, c.Sheaf s v r p k g h := by
  obtain ⟨S, hS⟩ := B.laws.markers k (hk.trans (arm_shelves _))
  obtain ⟨z, ht, hz⟩ := hS.card
  refine ⟨_, B.drawer_lifts hk hS hg,
    ⟨S, hS.lifts, ⟨z, hz.mono (by xpay s.weight_pos []), ht⟩,
      fun _ => B.drawer_member hk hS hg⟩,
    fun _ => B.drawer_stamp hk hS hg, ?_,
    fun _ a _ hne => of_not_not (fun h => hne (B.drawer_off hg h a)),
    fun _ => B.drawer_sym hg hs,
    fun _ => B.drawer_bar hS hg he,
    B.drawer_price hk hg hp,
    fun hx => B.drawer_cover hk hS hg hx⟩
  intro m hm
  have h := B.drawer_member hk hS hg hm
  exact ⟨hS.size h, B.drawer_local hk hS hg hm, hS.axial h⟩

end Batch

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Chamber
