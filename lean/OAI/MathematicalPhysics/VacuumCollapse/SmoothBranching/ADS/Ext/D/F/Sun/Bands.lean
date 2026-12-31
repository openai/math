module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Sun.Billing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Eye.Forge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Prism
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Pict.Ground
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI

/-!
# Taking the optical solution to the ray normalization

At the station probes, read the optical solution as a graph from the annular
side. Its retained spectrum, through the lens and probe chambers, is admissible
for ray normalization. Also supply support, price, and holomorphic bounds and use
the normalization receipt and installation machinery.

## Spectator-angle frequency accounting

We specialize a passive angle to zero; we control spectra of that
specialization via inherited screw periodicity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Sun

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open ZoomCalc T.Glide

variable [Zoom]

namespace Spectator

/-- Turns of time and axial angle, respectively, followed by
turns of the spectator angle. -/
abbrev T := (K × K) × K

/-- Frame for an individual sector. -/
structure Frame where
  period : K
  step : K
  slow : K
  fee : ℝ
  tone : K
  hz : K

namespace Frame
variable (q : Frame)

def slot (a : T) : Sky :=
  ![a.1.1 * (2*K.pi/q.period), a.1.2 * (2*K.pi), a.2 * (2*K.pi)]

def phase (a : Sky) := q.tone * a 0 + q.hz * a 1

def print (f : Sky → KC) : T → KC := f ∘ q.slot

structure Law (f : Sky → KC) : Prop where
  ok : 0 < q.period
  pos : 0 < q.step
  lifts : Lifts f
  torus : PeriodicZ (q.print f)
  axial (a b) : f (a + ![0, b, 0]) = KC.phase (q.hz*b) * f a
  screw (a : Sky) {v t} : Round q.step q.slow v t →
    f (a + ![t, 0, v]) = KC.phase (q.tone*t) * f a
  strip (a) : Hol (fun b => KC.phase (-q.phase b) * f b) (disc q.fee a)

def wind (v : Sky) : T :=
  ((v 0 * q.period / (2*K.pi), v 1 / (2*K.pi)), v 2 / (2*K.pi))

theorem slot_step (a : T) (v : Sky) (p : 0 < q.period) :
    q.slot (a + q.wind v) = q.slot a + v := by
  ext i
  have hp := K.pi_pos.ne'
  fin_cases i <;> simp [slot, wind] <;> field_simp

def rate (k : T) (v : Sky) : K :=
  (k.1.1*q.period-q.tone)*v 0 + (k.1.2-q.hz)*v 1 + k.2*v 2

def echo (f : Sky → KC) (v : Sky) (a : T) :=
  KC.phase (-q.phase v) * q.print f (a + q.wind v)

namespace Law
variable {q} {f : Sky → KC} (h : q.Law f)
include h

theorem lifts_slot : Lifts (q.print f) := by
  apply h.lifts.comp _ (fun _ _ => trivial)
  unfold Frame.slot
  exact LiftsOn.pi (by
    intro i; fin_cases i
    exact LiftsOn.id.fst.fst.mul (.const _)
    exact LiftsOn.id.fst.snd.mul (.const _)
    exact LiftsOn.id.snd.mul (.const _))

theorem lifts_echo (v) : Lifts (q.echo f v) :=
  (LiftsOn.const _).mul (h.lifts_slot.comp (LiftsOn.id.add (.const _)) (fun _ _ => trivial))

theorem periodic_echo (v) : PeriodicZ (q.echo f v) := by
  intro a w hw
  unfold Frame.echo
  rw [add_right_comm, h.torus _ w hw]

theorem hol_echo (a) : Hol (fun v => q.echo f v a) (disc q.fee 0) := by
  have g := (h.strip (q.slot a)).comp
    ((Hol.const (q.slot a)).add (Hol.id (U := disc q.fee 0))) (by
      intro v hv; simpa [disc] using hv)
  refine ((Hol.const (KC.phase (q.phase (q.slot a)))).mul g).congr fun v _ => ?_
  dsimp only [Frame.echo, Frame.print, Function.comp_apply]
  rw [q.slot_step a v h.ok, ← mul_assoc, ← KC.phase_add]
  simp only [Frame.phase, Pi.add_apply]; congr 2; ring

variable [FourierTheory] {k : T} (hk : CartInt k)
include hk

theorem echo_coeff (v) :
    fourierCoeffZ (q.echo f v) k =
      KC.phase (q.rate k v) * fourierCoeffZ (q.print f) k := by
  refine (fourierCoeffZ_smul ..).trans ?_
  rw [fourierCoeffZ_translate h.lifts_slot h.torus _ hk, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    waveZ, KC.wave, ← KC.phase_add]
  congr 2
  simp [pairZ_prod, Frame.wind, Frame.phase, Frame.rate]
  have hp := K.pi_pos.ne'
  field_simp; ring

variable (hn : fourierCoeffZ (q.print f) k ≠ 0)
include hn

theorem char : Hol (fun v => KC.phase (q.rate k v)) (disc q.fee 0) := by
  intro v hv m
  have a := (arc_iff_fourierCoeffZ (fun t _ => h.lifts_echo (v t))
    (fun t _ => h.periodic_echo (v t))).mp (fun a => h.hol_echo a hv m) _ hk
  exact (a.mul (.const (fourierCoeffZ (q.print f) k)⁻¹)).congr fun _ _ => by
    dsimp only
    rw [h.echo_coeff hk, mul_assoc,
    mul_inv_cancel₀ hn, mul_one]

theorem period {v} (p : ∀ a, f (a+v) = KC.phase (q.phase v) * f a) :
    KC.phase (q.rate k v) = 1 := by
  have e : q.echo f v = q.print f := by
    funext a
    dsimp only [Frame.echo, Frame.print, Function.comp_apply]
    rw [q.slot_step a v h.ok, p, ← mul_assoc, ← KC.phase_add, neg_add_cancel,
      KC.phase_zero, one_mul]
  exact mul_right_cancel₀ hn (by rw [← h.echo_coeff hk, e, one_mul])

theorem spin : k.1.2 = q.hz := by
  by_contra n
  let a := K.pi / (k.1.2-q.hz)
  have e := h.period hk hn (v := ![0, a, 0]) fun b => by simpa [Frame.phase] using h.axial b a
  rw [show q.rate _ _ = K.pi by simp [Frame.rate, a]; field_simp [sub_ne_zero.mpr n],
    KC.phase_pi] at e
  norm_num at e

theorem lattice : IntK ((k.1.1*q.period-q.tone-k.2*q.slow)/q.step) := by
  let t := 2*K.pi/q.step
  let v := -(q.slow*t)
  have p := h.pos.ne'
  have r : Round q.step q.slow v t := by
    refine ⟨?_, by simp [v]⟩
    rw [show _/(2*K.pi) = (1:K) by unfold t; field_simp [K.pi_pos.ne']]
    exact IntK.one
  have e := h.period hk hn (v := ![t, 0, v]) fun b => by simpa [Frame.phase] using h.screw b r
  rw [← KC.wave_eq_one_iff, KC.wave, ← e]
  congr 1; simp [Frame.rate, t, v]; ring

variable [ArcTheory]

theorem price_of (i : Fin 3) {x} (g : ∀ v, q.rate k (Pi.single i v) = x*v) :
    Price (-q.fee) x := by
  by_contra n
  have nx : x ≠ 0 := by rintro rfl; exact n Price.zero
  have v : Pi.single i (K.pi/x) ∈ disc q.fee (0:Sky) := by
    rw [disc, Set.mem_ofPred_eq, sub_zero, high_pi_iff]
    intro j
    obtain rfl|w := eq_or_ne j i
    · rw [Pi.single_eq_same]; zprice [n]
    · rw [Pi.single_eq_of_ne w]; exact High.zero
  have h' := (h.char hk hn).high_sub_disc (fun _ _ => Price.phase _) v (by simp [disc]) v
  rw [g, mul_div_cancel₀ _ nx, show q.rate k 0 = 0 by simp [Frame.rate],
    KC.phase_zero, KC.phase_pi, show (-1:KC) - 1 = -2 by ring] at h'
  zprice [h']

theorem tone : Price (-q.fee) (k.1.1*q.period-q.tone) :=
  h.price_of hk hn 0 (fun _ => by simp [Frame.rate])

theorem jitter : Price (-q.fee) k.2 :=
  h.price_of hk hn 2 (fun _ => by simp [Frame.rate])

omit hk hn

theorem sample {z : K × K} (hz : CartInt z)
    (act : fourierCoeffZ (fun x => q.print f (x, 0)) z ≠ 0) :
    z.2 = q.hz ∧ Price (-q.fee) (z.1*q.period-q.tone) ∧
    ∃ j, Price (-q.fee) j ∧ IntK ((z.1*q.period-q.tone-j*q.slow)/q.step) := by
  suffices ∃ j, CartInt j ∧ fourierCoeffZ (q.print f) (z, j) ≠ 0 by
    obtain ⟨j, hj, n⟩ := this
    have w : CartInt (z, j) := cartInt_prod.mpr ⟨hz, hj⟩
    exact ⟨h.spin w n, h.tone w n, j, h.jitter w n, h.lattice w n⟩
  let g y := fourierCoeffZ (fun x => q.print f (x, y)) z
  have l : Lifts g := liftsOn_fourierCoeffZ
    (h.lifts_slot.comp (LiftsOn.id.snd.pair LiftsOn.id.fst) (fun _ _ => trivial)) (.const _)
  have p : PeriodicZ g := by
    intro x y hy
    unfold g; congr 2
    funext r
    simpa using h.torus (r, x) (0, y) (cartInt_prod.mpr ⟨.zero, hy⟩)
  by_contra! n
  have e : g = fun _ => 0 := by
    refine fourierCoeffZ_inj l p (.const _) (fun _ _ _ => rfl) (fun j hj => ?_)
    rw [fourierCoeffZ_zero]
    have v := n j hj
    rw [fourierCoeffZ_prod' (h.lifts_slot.mono (Set.subset_univ _))] at v
    exact v
  exact act (congrFun e 0)

end Law

end Frame
end Spectator

/-! ## Unrolling the retained station spectrum

In the central scene of ray normalization the retained packet
has only glider harmonics, besides the zero label, thanks to `kept`.

At any probe in that scene this forces the harmonics to belong
to that station; sum the corresponding chimes. This gives holomorphy
on the probe window and, using sky shifts of the chimes and the
spectator angle, computes containing time/axial spectra for the ray
normalization.
-/

open J.Ray Glider Lens

variable [Request] [Design] [Forecast]

/-- Rendering after adding the pilot. -/
structure Photo (f : Gateway) (U : Film) : Prop where
  pose : Pose f.c U
  price : Bid f.c 0 (U - pilotFilm f.c)
  texture : Texture f f.c.wall (dye U)
  kept : Kept f (dye U)
  cyclic : Cyclic f.c U
  lifts : Raises (dye U) (ribbon f.c)

/-- Each ticket's chime in the packet, stamp parameter zero. -/
def line (f : Gateway) (U : Film) (ℓ : f.register.Label) (z : Pt) (a : Sky) :=
  f.road.chime (tone f (dye U) 0 (a, z)) ℓ

variable {f : Gateway} {U : Film} {ℓ : f.register.Label} {z : Pt}

theorem line_env (a) : line f U ℓ z a =
    KC.phase (f.road.phase ℓ a z.1) * env f (dye U) ℓ 0 (a, z) :=
  Road.chime_sound (clef f (a, z)) _

theorem line_ne {a} : line f U ℓ z a ≠ 0 ↔ env f (dye U) ℓ 0 (a, z) ≠ 0 :=
  (not_congr Road.sound_eq_zero).symm

def dialFrame (f : Gateway) (ℓ : f.register.Label) : Spectator.Frame where
  period := f.c.y.time.merged

  step := f.c.y.time.inherited
  slow := f.c.y.time.slow
  tone := f.road.tone ℓ
  hz := f.road.freq ℓ
  fee := f.c.η

namespace Photo
variable (h : Photo f U) (d : Daylight f) (hz : Place f.c z) (tk : f.road.Tickets ℓ)

include h hz tk

theorem screw (a) {v t} (r : Round f.c.y.time.inherited f.c.y.time.slow v t) :
    line f U ℓ z (a + ![t, 0, v]) = KC.phase (f.road.tone ℓ * t) * line f U ℓ z a := by
  have k : f.road.Deck ![t, 0, v] := ⟨by simp [Turn], r⟩
  rw [line_env, line_env, h.texture.deck hz tk k, Road.phase_shift]
  simp only [KC.phase_add, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero]
  ring

include d
omit tk

theorem pause {b} (k : Beat .merged f.c.y.time f.c.mz b) (a) :
    line f U ℓ z (a + still b) = line f U ℓ z a := by
  unfold line
  congr 1
  funext x
  have e : ∀ t : Param,
      (0, a + still b)+t = act b ((0, a)+t) := by simp [act, add_comm a, add_assoc]
  simp only [tone, ray, e, dye, h.cyclic k _ _ (d.clock.ribbon_place hz)]

local notation "F" => dialFrame f ℓ

include tk in
theorem torus : PeriodicZ ((F).print (line f U ℓ z)) := by
  obtain ⟨_, tim⟩ := d.v.time
  intro x y hy
  simp only [cartInt_prod, cartInt_k] at hy
  let a := ![y.1.1 * (2*K.pi/f.c.y.time.merged), y.1.2 * (2*K.pi), 0]
  let b := y.2 * (2*K.pi)
  have e : (F).slot (x+y) = ((F).slot x + still a) + ![0, 0, b] := by
    ext i; fin_cases i <;> simp [Spectator.Frame.slot, a, b, add_mul, dialFrame] <;> rfl
  have hp := K.pi_pos.ne'
  have k : Beat .merged f.c.y.time f.c.mz a := by
    constructor
    · change IntK (_ * (y.1.2*_) / _)
      rw [← mul_assoc, mul_div_cancel_right₀ _ (mul_ne_zero (by norm_num) hp)]
      exact d.v.mz_int.mul hy.1.2
    · refine ⟨rfl, ?_⟩
      rw [show _/(2*K.pi) = y.1.1 by
        simp only [a, Matrix.cons_val_zero]; field_simp [tim.merged_pos.ne']]
      exact hy.1.1
  have r : Round f.c.y.time.inherited f.c.y.time.slow b 0 :=
    ⟨by simp, by simpa [b, hp] using hy.2⟩
  simp only [Spectator.Frame.print, Function.comp_apply, e, h.screw hz tk _ r, h.pause d hz k,
    mul_zero, KC.phase_zero, one_mul]

variable [FourierTheory]

theorem axial (a : Sky) (b) :
    line f U ℓ z (a + ![0, b, 0]) = KC.phase (f.road.freq ℓ * b) * line f U ℓ z a := by
  let y := (b/(2*K.pi), (0 : K))
  have hp := K.pi_pos.ne'
  have e : (0, a) + trail (dial f) y = (0, a + ![0, b, 0]) := by
    rw [show ![(0:K), b, 0] = Pi.single 1 b by ext i; fin_cases i <;> simp]
    simp [trail, y]; field_simp
  have g : tone f (dye U) 0 (a+![0, b, 0], z) =
      fun x => tone f (dye U) 0 (a, z) (x+y) := by
    funext x; simp only [tone, ray_add, e]
  unfold line
  rw [g, (h.texture.hums hz 0 a).chime_translate d.won.keyed,
    waveZ, KC.wave, smul_eq_mul]
  congr 2
  simp [Road.pairFreq, y, pairZ_prod]
  field_simp

include tk in
theorem law : (F).Law (line f U ℓ z) where
  ok := d.v.time.choose_spec.merged_pos
  pos := d.v.time.choose_spec.inherited_pos
  lifts := by
    refine liftsOn_fourierCoeffZ ?_ (.const _)
    exact h.lifts.comp ((((LiftsOn.const _).pair LiftsOn.id.fst).add
      ((lifts_trail _).comp LiftsOn.id.snd (fun _ _ => trivial))).pair (.const _))
        (fun _ _ => ⟨trivial, d.clock.ribbon_place hz⟩)
  torus := h.torus d hz tk
  axial := h.axial d hz
  screw _ := h.screw hz tk _

  strip a := by
    have e := (h.texture.hol hz tk 0 a).comp
      ((Hol.id (U := disc f.c.η a)).pair (.const z)) (fun _ hb => ⟨hb, room_self⟩)
    refine ((Hol.const (KC.phase (f.road.phase ℓ 0 z.1))).mul e).congr fun b _ => ?_
    rw [line_env, ← mul_assoc, ← KC.phase_add]
    have g : f.road.phase ℓ b z.1 = f.road.phase ℓ 0 z.1 + (F).phase b := by
      simpa only [zero_add] using! f.road.phase_shift ℓ 0 b z.1
    rw [g, neg_add_eq_sub, add_sub_cancel_right]

/-- Synthesise over any finite set of tickets containing the live chimes. -/
theorem synth (a) (s : Finset f.register.Label)
    (good : ∀ ℓ ∈ s, f.road.Tickets ℓ)
    (full : ∀ ℓ, f.road.Tickets ℓ → line f U ℓ z a ≠ 0 → ℓ ∈ s) :
    (U (0, a) (view f.c z) : KC) = ∑ ℓ ∈ s, line f U ℓ z a := by
  classical
  let p := booth f a z
  have k := d.won.chamber p
  have g := (h.texture.hums hz 0 a).expand_zero k le_rfl
  rw [tone, ray_zero] at g
  refine g.trans ?_
  change ∑ ℓ ∈ f.road.roll p, line f U ℓ z a = _
  symm
  refine (Finset.sum_subset (Finset.inter_subset_left (s₂ := f.road.roll p)) ?_).symm.trans ?_
  · intro ℓ hl n
    by_contra e
    exact n (Finset.mem_inter.mpr ⟨hl, k.mem.mpr
      (h.texture.active d hz (good _ hl) (line_ne.mp e))⟩)

  · apply Finset.sum_subset Finset.inter_subset_right
    intro ℓ hl n
    by_contra e
    exact n (Finset.mem_inter.mpr ⟨full ℓ (k.tickets hl) e, hl⟩)

theorem flat (n : ∀ a ℓ, f.road.Tickets ℓ → line f U ℓ z a ≠ 0 → ℓ = 0) (b) :
    U (0, ![0, b, 0]) (view f.c z) = U 0 (view f.c z) := by
  have e (a) : (U (0, a) (view f.c z) : KC) = line f U 0 z a := by

    rw [h.synth d hz a {0}
      (fun ℓ m => Finset.mem_singleton.mp m ▸ Payee.Allowed.zero _)
      (fun ℓ k t => Finset.mem_singleton.mpr (n a ℓ k t)), Finset.sum_singleton]
  have v := h.axial (ℓ:=0) d hz 0 b
  rw [zero_add, Road.freq_zero, zero_mul, KC.phase_zero, one_mul, ← e, ← e] at v
  simpa using! congrArg KC.re v

end Photo

/-- Finite list of labels needed for a given station. -/
structure Owns (f : Gateway) (i : f.Stop) (ℓ : f.register.Label) : Prop where
  ticket : f.road.Tickets ℓ
  noD : ℓ.D = 0
  noE : ℓ.E = 0
  loc : LocalWord f.toKiosk i ℓ.G

namespace Owns

variable {i : f.Stop} (h : Owns f i ℓ)

include h

theorem len : ℓ.G.len ≤ f.c.wall :=
  ℓ.size_G.trans ((Payee.cost_of_D _ h.noD).symm.le.trans h.ticket.cost)

theorem freq : f.road.freq ℓ = ℓ.G.dot (fun j => (f.g j).freq) := by
  simp only [Road.freq, Score.read, h.noD, h.noE, J.Word.zero_dot, zero_add]
  rfl

theorem tone : f.road.tone ℓ = ℓ.G.dot (fun j => (f.g j).tone) := by
  simp only [Road.tone, Score.read, h.noD, h.noE, J.Word.zero_dot, zero_add]
  rfl

omit h

theorem finite (f : Gateway) (i) : {ℓ | Owns f i ℓ}.Finite := by
  have k : {j : f.Glider | j.1 = i}.Finite :=
    (Set.finite_range (Prod.mk i)).subset (fun j e => ⟨j.2, Prod.ext (Eq.symm e) rfl⟩)
  refine Set.Finite.of_injOn (f := fun ℓ : f.register.Label => ℓ.G) ?_ ?_
    (Road.finite_words k f.c.wall)
  · intro ℓ (hl : Owns f i ℓ)
    exact ⟨hl.len, hl.loc⟩
  · intro ℓ (hl : Owns f i ℓ) m (hm : Owns f i m) e

    exact Prod.ext (hl.noD.trans hm.noD.symm) (Prod.ext (hl.noE.trans hm.noE.symm) e)

end Owns

def listing (f : Gateway) (i) := (Owns.finite f i).toFinset

theorem listed {i} : ℓ ∈ listing f i ↔ Owns f i ℓ := Set.Finite.mem_toFinset _

abbrev printAt (f : Gateway) (i : f.Stop) (r : K) (x : Key) :=
  Plate.zoom r (eye f i x)

namespace Photo
variable (h : Photo f U) (d : Daylight f) {a : Sky}
include h d

theorem close (hz : Place f.c z) (p : Here f.c (z.1 2))
    (tk : f.road.Tickets ℓ) (ne : ℓ ≠ 0) (t : line f U ℓ z a ≠ 0) :
    ∃ i, f.c.Halo (f.xSlot i) (z.1 2) ∧ looks f.c z = angular f.c ∧ Owns f i ℓ := by
  obtain ⟨g, v⟩ := h.kept.center hz p tk ne (line_ne.mp t)
  obtain ⟨i, u, j⟩ := d.close_word (h.texture.active d hz tk (line_ne.mp t)) g
  exact ⟨i, u, v, tk, g.noD, g.noE, j⟩

variable {i : f.Stop} {r : K} {x : Lens.Key}
  [FourierTheory] (k : Lens.Frame f i x r)
local notation "pp" => printAt f i r

include k

/-- Unroll at a station. -/
theorem unroll (a) :
    (U (0, a) (view f.c (pp x)) : KC) = ∑ ℓ ∈ listing f i, line f U ℓ (pp x) a := by
  refine h.synth d k.band _ _ (fun _ hl => (listed.mp hl).ticket) ?_
  intro ℓ tk t
  rw [listed]
  by_cases e : ℓ = 0
  · subst ℓ; exact ⟨tk, rfl, rfl, fun _ n => (n rfl).elim⟩
  obtain ⟨j, u, _, v⟩ := h.close d k.band (k.read d.lens).here tk e t

  have eq := d.lens.tent_unique (d.lens.tent_halo u) (d.lens.eye_tent i k.region)
  rwa [eq] at v

variable [ArcTheory] [FilterTheory] [TransferTheory] [Silo.Warden.LowTheory] [ElemTheory]

omit [FourierTheory] in
theorem hol_line (hl : Owns f i ℓ) :
    Hol (fun y => line f U ℓ (pp y) 0) (f.emission.window x) := by
  have p := d.lens.phase d.usable.geometry hl.noD hl.noE hl.loc k.region
  exact (p.mul ((h.texture.hol k.band hl.ticket 0 0).comp
    ((Hol.const _).pair (k.hol d.lens))
    (fun _ hy => ⟨mem_disc_self, k.maps d.lens hy⟩))).congr
    (fun y _ => (line_env (f:=f) (U:=U) (ℓ:=ℓ) (z:=pp y) 0).symm)

theorem hol :
    Hol (fun y => U 0 (view f.c (pp y))) (f.emission.window x) := by
  have g : Hol (fun y => (U 0 (view f.c (pp y)) : KC)) (f.emission.window x) :=
    (Hol.sum (fun _ hl => h.hol_line d k (listed.mp hl))).congr
      (fun _ hy => (h.unroll d (k.step d.lens hy) 0).symm)
  exact (g.linear KC.reₗ).congr fun _ _ => KC.ofK_re _

end Photo

/-! ## The rendered graph -/

abbrev beat (c : Chance) : Tempo := ⟨c.y.time.merged, c.mz⟩

/-- A graph in annular coordinates for the rendering. -/
structure Negative (f : Gateway) (U : Film) (H : Graph) : Prop extends Photo f U where
  valid : (beat f.c).Valid f.emission.toParams
  conic : Plate.Conic H
  periodic : (beat f.c).Periodic H
  image : ∃ R : Pt → K, LiftsOn R Plate.slit ∧
    (∀ z ∈ ribbon f.c, Here f.c (depth f.c z.1) → R z = U 0 z) ∧
    ∀ z ∈ Plate.slit, f.emission.On z → H z = R (cart f.emission.b z)

namespace Negative

omit [Request] [Design] [Forecast] in
private theorem slit_zoom {r : K} (g : z.2 ≠ 0) (a : 0 < r) : Plate.zoom r z ∈ Plate.slit :=
  smul_ne_zero a.ne' g

variable {H : Graph} (h : Negative f U H) (d : Daylight f)
include h d

local notation "e" => f.emission
local notation "b" => beat f.c
local notation "k" => f.toKiosk

variable {r : K} {v : Pt} (p : Dialed.Read f.toKiosk z r v)
include p

theorem render :
    r * H z = U 0 (view f.c v) := by
  obtain ⟨R, _, center, img⟩ := h.image
  rw [← h.conic p.ne p.pos, img _ (slit_zoom p.ne p.pos) p.on,
      p.chart d.lens.toDialed]
  exact center _ (d.clock.ribbon_place p.place) ((d.clock.depth_view p.place).symm ▸ p.here)

variable [ArcTheory]

theorem record (t s) :
    r * H (slide t s z.1, z.2) = U (0, ![t, s, 0]) (view f.c v) := by
  obtain ⟨R, _, center, img⟩ := h.image

  let a : Sky := ![t, s, 0]
  have g : (slide t s z.1, z.2).2 ≠ 0 := p.ne
  have cv : cart (e).b (Plate.zoom r (slide t s z.1, z.2)) =
      J.Eye.yaw a (view f.c v) := p.chart_slide d.lens.toDialed a
  have y := d.clock.ribbon_place p.place
  rw [← h.conic g p.pos, img _ (slit_zoom g p.pos) (p.on_slide ..), cv,
    center _ (d.clock.ribbon_yaw y a), ← h.pose.yaw 0 y,
    show act a 0 = (0, a) by
      rw [act, Prod.snd_zero, add_zero]
      exact Prod.ext rfl (by ext i; fin_cases i <;> rfl)]
  rw [J.Eye.yaw_eq, d.clock.depth_turn, d.clock.depth_view p.place]
  exact p.here

omit p
variable {i : f.Stop} {x : Key}

theorem graph_lifts [TransferTheory] [FilterTheory] :
    LiftsOn (fun y => H ((e).probe y.1 y.2)) (Set.univ ×ˢ (e).region) := by
  obtain ⟨R, lift, _, img⟩ := h.image
  refine (lift.comp d.lens.chart_lifts
    (fun _ hy => d.lens.chart_slit _ hy.2)).congr fun w hw => ?_
  obtain ⟨_, pk⟩ := d.lens.frame w.1 hw.2
  have g := pk.read d.lens
  exact (img _ g.ne g.on).symm

theorem paid [TransferTheory] [FilterTheory] [Silo.Warden.LowTheory]
    (i) (hx : x ∈ (e).region) :
    Price (e).fund (H ((e).probe i x) - pil (e).b ((e).probe i x)) := by
  obtain ⟨r, pk⟩ := d.lens.frame i hx
  have p := pk.read d.lens
  have v := h.price 0 _ (d.clock.ribbon_place p.place)
  rw [d.clock.depth_view p.place, risk, ite_eq_right p.place.watch.west, add_zero, Pi.sub_apply,
    Pi.sub_apply, ← h.render d p, pilotFilm, p.pil_eq d.lens.toDialed, ← mul_sub] at v
  rw [show (e).fund = 0.5 * coreFee f.c from mul_left_comm ..]
  zprice [v, pk.low d.lens, clock_ranks f.c]

variable [FourierTheory]

theorem probe_hol [TransferTheory] [FilterTheory] [Silo.Warden.LowTheory] [ElemTheory]
    (i) (hx : x ∈ (e).region) :
    Hol (fun y => H ((e).probe i y)) ((e).window x) := by
  obtain ⟨r, pk⟩ := d.lens.frame i hx
  refine ((Hol.const r⁻¹).mul (h.toPhoto.hol d pk)).congr fun y hy => ?_
  have eq := h.render d ((pk.step d.lens hy).read d.lens)
  dsimp only
  rw [← eq, inv_mul_cancel_left₀ pk.pos.ne']

theorem support [Silo.Warden.LowTheory] (hz : (e).On z) (ne : z.2 ≠ 0) (t : Hard H z) :
    0 < z.2 0 ∧ ∃ i, (e).Close z i := by
  obtain ⟨r, v, p⟩ := d.lens.read hz ne
  by_contra n
  have flat (a ℓ) (tk : f.road.Tickets ℓ) (u : line f U ℓ v a ≠ 0) : ℓ = 0 := by
    by_contra w
    obtain ⟨i, hj, l, _⟩ := h.toPhoto.close d p.place p.here tk w u
    have g := p.support d.lens.toDialed hj l
    exact n ⟨g.1, i, g.2⟩
  obtain ⟨s, hs⟩ := t
  exact hs (mul_left_cancel₀ p.pos.ne' (by
    rw [h.record d p, h.render d p, h.toPhoto.flat d p.place flat s]))

omit h d [FourierTheory] [ArcTheory] [Request] [Design] [Forecast] in
private theorem coeff_sum {ι : Type*} (s : Finset ι) (g : ι → Duo → KC) (v) :
    fourierCoeffZ (fun x => ∑ i ∈ s, g i x) v = ∑ i ∈ s, fourierCoeffZ (g i) v := by
  classical
  induction s using Finset.induction with
  | empty => simp [fourierCoeffZ_zero]
  | insert _ _ h ih => simp only [Finset.sum_insert h, fourierCoeffZ_add, ih]

theorem frequencies (hx : x ∈ (e).region) {ν}
    (use : (b).Active H ((e).probe i x) ν) :
    ∃ ℓ, Owns f i ℓ ∧ ν.2 = f.road.freq ℓ ∧
      Price (-f.c.η) (ν.1 - f.road.tone ℓ) ∧
      ∃ j, Price (-f.c.η) j ∧
        IntK ((ν.1 - f.road.tone ℓ - j * f.c.y.time.slow) / f.c.y.time.inherited) := by
  obtain ⟨m, hm, rfl, n⟩ := use
  obtain ⟨r, pk⟩ := d.lens.frame i hx
  let z := (e).probe i x
  let v := printAt f i r x
  let slot (u : Duo) := ![u.1 * (2*K.pi/(b).freq), u.2 * (2*K.pi), 0]
  let g (u : Duo) := KC.ofK (H (slide (slot u 0) (slot u 1) z.1, z.2))
  have p := pk.read d.lens
  have eq : (fun u => (r : KC) • g u) =
      fun u => ∑ ℓ ∈ listing f i, line f U ℓ v (slot u) := by
    funext u
    unfold g
    rw [smul_eq_mul, ← KC.ofK_mul, h.record d p]
    exact h.toPhoto.unroll d pk (slot u)
  have a : fourierCoeffZ (fun u => (r : KC) • g u) m ≠ 0 := by
    rw [fourierCoeffZ_smul, smul_eq_mul]
    exact mul_ne_zero (by simpa using pk.pos.ne') n

  rw [eq, coeff_sum _ (fun ℓ u => line f U ℓ v (slot u))] at a
  obtain ⟨ℓ, hl, act⟩ := Finset.exists_ne_zero_of_sum_ne_zero a
  have t := listed.mp hl
  refine ⟨_, t, (h.toPhoto.law d pk.band t.ticket).sample hm ?_⟩
  have q (u : Duo) : (dialFrame f ℓ).slot (u, 0) = slot u := by
    simp only [slot, Spectator.Frame.slot, zero_mul]
    rfl
  simp only [Spectator.Frame.print, Function.comp_apply, q]
  exact act

open J.Ray.Emission

local notation "t" => f.c.y.time

omit h [FourierTheory] [ArcTheory] in
theorem round_price {r j} (hr : Price (-f.c.η) r) (hj : Price (-f.c.η) j) :
    let n := (r - j * (t).slow) / (t).inherited
    Price ((e).gy (-Emission.eta)) n ∧
      Price ((e).gy 100) (r - n / (t).inherited⁻¹) := by
  obtain ⟨_, q⟩ := d.v.time
  dsimp only
  have s : Price (f.c.ω * 100) (j * (t).slow) :=
    (hj.mul q.slow_price).mono (by ezprice [f.c.y.pos])
  constructor
  · change Price (f.c.ω * _) _
    have i := q.inherited_low
    ezprice [s, i, hr, f.c.y.pos]
  · rwa [div_inv_eq_mul, div_mul_cancel₀ _ q.inherited_pos.ne', sub_sub_cancel]

abbrev Preset (f : Gateway) (i) (A : K × K) :=
  Captures f.toKiosk (fun j => (f.g j).freq) (fun j => (f.g j).tone) i A

theorem spectrum {a} (cap : Preset f i a) :
    ∃ W σ C M, (e).Arithmetic i a W σ C M ∧
      ∀ x ∈ (e).region, ∀ ν, (b).Active H ((e).probe i x) ν → (e).Allowed W M ν := by
  obtain ⟨W, C, ar, cs⟩ := cap
  refine ⟨_, _, _, _, ar, fun x hx ν act => ?_⟩
  obtain ⟨ℓ, m, freq, g, j, hj, q⟩ := h.frequencies d hx act
  obtain ⟨n, hn, v⟩ := cs _ m.loc
  rw [← m.freq, ← m.tone] at v
  refine ⟨n, ar.mono (m.len.trans (show f.c.wall ≤ f.c.m.v 241.95 by ezprice [])) hn, ?_⟩
  rw [v]
  exact ⟨freq, _, q, (round_price d g hj).1, (round_price d g hj).2⟩

variable [TransferTheory] [FilterTheory] [Silo.Warden.LowTheory] [ElemTheory]

theorem input {A} (cap : ∀ i, Preset f i (A i)) : (e).Input A b H where
  valid := h.valid
  conic := h.conic
  periodic := h.periodic
  support _ := h.support d
  paid i _ := h.paid d i
  hol i _ := h.probe_hol d i
  lifts := h.graph_lifts d
  spectrum i := h.spectrum d (cap i)

theorem normalize [Rule] (gem : Gem f) :
    ∃ H', Route (e).toScene b H H' ∧ Gift (e).toScene b H' := by
  obtain ⟨A, _, cap, main⟩ := gem.normalize
  exact main _ _ (h.input d cap)

end Negative

namespace Daylight
variable (d : Daylight f)

include d

theorem paper_kept [FourierTheory] (q) : Kept f (Sun.wash q) where
  rest _ _ _ _ := rfl
  center {z _ _ _} _ _ tk ne t :=
    (t (Road.sound_eq_zero.mpr
      ((Road.chime_const d.won.keyed tk (q (view f.c z) : KC)).trans (ite_eq_right (Ne.symm ne))))).elim

variable [FourierTheory] [ArcTheory] [TransferTheory] [FilterTheory] [Silo.Warden.LowTheory]
  [ElemTheory] [IntegrationTheory]

theorem photo {n} (a : Asset f.c d.box n 0 U) (h : d.box.retains U) :
    Photo f (pilotFilm f.c + U) := by
  let s : Piece d _ (dye U) := a.has
  let g : Piece d _ (dye (pilotFilm f.c)) := d.casts.pilot

  have v : Piece d (unitCount f.c n) (dye (pilotFilm f.c + U)) := by
    rw [dye_add]
    exact (g.mono (by simp [unitCount]) s.le).add s
  refine ⟨d.clock.pilot_pose.add a.pose, by rw [add_sub_cancel_left]; exact a.bid,
    v.texture.mono d v.texture.wall le_rfl, ?_,
    cyclic (d:=d) (n:=n) v, v.wear.lifts⟩
  rw [dye_add]
  exact (d.paper_kept (pilot f.c.b.gCart)).add h

end Daylight

end

/-! ## Running through normalization

Recognition with an existing `House`. After landing (surgery), run
the normalization and install at the single plot. This produces
the optical earnings of emission from an interior project.
-/

open ZoomCalc J

namespace Landing

variable [Request] [Design] [Forecast] [Zoom] {r : Pict.House} {f : Gateway}
variable (sync : f.c = r.c)
include sync

local notation "s" => f.emission.toScene

theorem center_eq : (s).center = noon r.c := by
  change noon f.c = _
  rw [sync]

theorem plot : Eye.Plot r.toPurse s where
  menu := by change f.c.m = _; rw [sync]; rfl
  weight := by change f.c.f = _; rw [sync]; rfl
  ann := by change f.c.b = _; rw [sync]; rfl
  center := mon_pos _
  price := (ExactPrice.mon (f.c.ω * 0.275)).price.mono
    (by change f.c.f * (f.c.m.v 233 : ℝ)⁻¹ ≤ _; ezprice [f.c.y.pos])
  low := (ExactPrice.mon (f.c.ω * 0.275)).low.mono
    (by change _ ≤ f.c.f * (f.c.m.v 229 : ℝ)⁻¹; ezprice [f.c.y.pos])

theorem step : beat f.c = Eye.tempo r.toPurse := by rw [sync]; rfl

theorem region (X) : Eye.Here s X ↔ Here r.c (depth r.c X) := by
  change Here f.c (depth f.c X) ↔ _
  rw [sync]

theorem clearance : slipway r.c < 0.99 * (s).center := by
  rw [center_eq sync]
  zprice +sign [clock_ranks r.c, mon_pos (r.c.ω * 0.275)]

theorem rear (ok : r.Lawful) : 1.01 * (s).center < r.wall := by
  rw [center_eq sync, Purse.wall, ok.dial]
  zprice +sign [r.c.L_pos, r.c.L_exact, clock_ranks r.c]

variable [Block] [Ray.Rule] {rule : Plate.Rule} {day : Plate.Date}
  (factory : Eye.Forge r.toPurse rule day)
variable [Plate.GraftTheory] [ArcTheory] [ElemTheory] [FourierTheory] [IntegrationTheory]
  [FilterTheory] [TransferTheory] [Silo.Warden.LowTheory] {d : Daylight f}
  {w : Wind r.active} {p q : Plate K} {e : Film}
  (h : Landing r w p d.box e q)

include factory h

theorem seen :
    Negative f (pilotFilm r.c + e) (Eye.draw s q) where
  toPhoto := by
    have g := h.signal
    rw [← sync] at g ⊢
    exact d.photo g h.retained
  valid := (step sync).symm ▸ factory.tempo_valid (plot sync)
  conic := factory.conic (plot sync) h.lee.valid.graph.conic
  periodic := (step sync).symm ▸ factory.periodic (plot sync) h.lee.toKeel
  image := by
    refine ⟨q.H, h.lee.valid.graph.lifts_slit, ?_, Eye.draw_shows s q⟩
    rw [sync]
    exact h.center

variable [Plate.Theory] [Plate.PrecomposeTheory]

theorem install (ok : r.Lawful) (gem : Glider.Gem f) {lo} (cut : lo ≤ slipway r.c) :
    ∃ q', r.Lee r.goal 0.47 (r.width 76) w q' ∧ r.Calm lo q' ∧
      r.Dent rule day r.wall lo p q' := by
  have k := (h.seen sync factory).normalize d gem
  rw [step sync] at k
  obtain ⟨_, route, gift⟩ := k
  have run := factory.install (plot sync) h.lee
    (cut.trans_lt (clearance sync)) (rear sync ok)
    (fun _ hz g => h.calm _ hz (g.trans cut))
    (fun z hz g n => h.axis z hz g ((region sync _).not.mp n))
    (Eye.draw_shows s q) ⟨_, .single route, gift⟩
    (by ezprice [r.z.pos]) (by ezprice [r.z.pos]) (by norm_num)
  obtain ⟨q', a, b, c⟩ := run
  exact ⟨q', a, c, b.before h.patch⟩

end Landing

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Sun
