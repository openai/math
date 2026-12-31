module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Flight.Casting.Casting
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI

/-!
# Reconstruction and slot clipping — echoes

How `journey`, clipped outputs
and `home` compare across epoch shifts. Allows comparing through
an intermediate time under just local-in-time comparisons of the low
field. Part of `Clip`; uses basic estimates in `Casting`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Flight.Casting

set_option autoImplicit false
open scoped Accelerate FastAdditive FastComplex

@[expose] public section
noncomputable section
open scoped EvRW Price VPrice

open Packet Fifth ER PS Set Filter
open scoped Matrix.Norms.Elementwise Topology

variable [Epoch]

set_option linter.unusedSectionVars false -- uniform equipment

set_option linter.overlappingInstances false -- redundant Ladder (Prop), local for 'price'

variable [Ladder] [Equipment]

variable {b : ℋ Birth} {i : ℋ BID} {I : ℋ (Set ℝ)} {t : ℋ ℝ}
    {l : ℋ LF} {q : ℋ State} {u : ℋ CLight} {A : ℋ ℝ} {w : ℝ}

/-! ## Geometry under integer epoch shifts -/

def offset (j : ℤ) : X 4 := X.cons (mark j) 0

omit [Ladder] [Equipment] in
theorem offset_cons (j : ℤ) (t : ℝ) (x : X 3) :
    X.cons t x + offset j = X.cons (t + mark j) x := by
  rw [offset, ← X.cons_add, add_zero]

section
omit [Ladder] [Equipment]
variable [Cur] (j : ℤ)

theorem offset_period (f : X 4 → X 4) (hf : Cyl.Periodic (f - id) Δ) (y : X 4) :
    f (y + offset j) = f y + offset j := by
  apply sub_eq_iff_eq_add.mp
  simpa only [Pi.sub_apply, id_eq, sub_add_eq_sub_sub_swap, sub_left_inj] using! hf.int_mul j y

structure Rotates : Prop where
  chart_at (x : X 4) : chart (x + offset j) = chart x + offset j
  inv_at (x : X 4) : chartInv (x + offset j) = chartInv x + offset j
  axis_at (t : ℝ) : axisMatrix (t + mark j) = axisMatrix t

variable {j} in
theorem Rotates.pull (h : Rotates j) (x : X 4) : pullJ (x + offset j) = pullJ x := by
  simp only [pullJ, jac_of_shift h.chart_at]

variable {j} in
theorem Rotates.push (h : Rotates j) (x : X 4) : pushJ (x + offset j) = pushJ x := by
  simp only [pushJ, h.chart_at, jac_of_shift h.inv_at]

end

theorem rotates (j : ℋ ℤ) : Ev (Rotates j) := by
  evt [Equipment.maps.periodic_chart, Equipment.maps.periodic_inv, FlightFilm.axis_periodic]
    with h k a
  exact ⟨offset_period j chart h, offset_period j chartInv k, a.int_mul j⟩

theorem film_shift (j : ℋ ℤ) (x : ℋ (X 4)) {l l' : ℋ LF}
    (h : K.Negl (l (chart x) - l' (chart x + offset j))) :
    K.Negl ((glass l).film x - (glass l').film (x + offset j)) := by
  let y : ℋ (X 4) := x - vertexAt false 0
  have e : ∀ [Cur], y + vertexAt false 0 = x := sub_add_cancel ..
  have e' : ∀ [Cur], y + vertexAt false j = x + offset j := by
    intro
    have v : vertexAt false j = vertexAt false 0 + offset j := by
      simp [vertexAt, offset_cons, mark]
    rw [v, ← add_assoc, e]
  have hp : K.Negl (l (fromPrint false 0 y) - l' (fromPrint false j y)) :=
    h.congr (by evt [rotates j] with hr; simp only [fromPrint, e, e', hr.chart_at])
  have hd := FilmKit.shift false 0 j hp
  change K.Negl ((glass l).film (y + vertexAt false 0) -
    (glass l').film (y + vertexAt false j)) at hd
  simpa only [e, e'] using hd

/-- Across epochs, the birth parameters transform according to an ordinary time shift. -/
structure Tick (b b' : Birth) (j : ℤ) : Prop where
  eq : b' = b.shift (mark j)

namespace Tick
section
omit [Ladder] [Equipment]
variable [Cur] {b b' : Birth} {j : ℤ} (h : Tick b b' j)
include h

theorem early : b'.early = b.early + mark j := by rw [h.eq]; rfl

theorem parcel : b'.parcel = b.parcel := by rw [h.eq]; rfl

theorem slot : b'.slot = b.slot + mark j := by
  simp only [Birth.slot, h.early]; price only

theorem d (t : ℝ) : b'.d (t + mark j) = b.d t := by
  simp only [Birth.d, Wedge.depth, h.eq, Birth.shift, add_sub_add_right_eq_sub]

theorem com (t : ℝ) (x : X 3) :
    b'.com (X.cons (t+mark j) x) = b.com (X.cons t x) + offset j := by
  simp only [Birth.com_cons, Birth.pos, h.d, offset_cons]

theorem mode_eq (t : ℝ) (x : X 3) (k : Net.Key) :
    mode b' (t+mark j) x k =
      ((mode b t x k).1 + offset j, (mode b t x k).2) := by
  simp only [mode, Birth.pos, Birth.freq, h.d, offset_cons]

theorem stage_iff (t s : ℝ) :
    s + mark j ∈ stage b' (t + mark j) ↔ s ∈ stage b t := by
  simp only [stage, h.slot]; constructor <;> intro <;> price

theorem zone_iff (t : ℝ) (y : X 4) :
    y + offset j ∈ zone b' (stage b' (t+mark j)) ↔ y ∈ zone b (stage b t) := by
  rw [← X.cons_tail y, offset_cons]
  exact and_congr (h.stage_iff _ _) (by rw [h.parcel]; rfl)

theorem ramp (t : ℝ) : b'.ramp (t+mark j) = b.ramp t := by
  simp only [Birth.ramp, h.early, add_sub_add_right_eq_sub]

theorem ramp₁ (t : ℝ) : deriv b'.ramp (t+mark j) = deriv b.ramp t := by
  rw [← deriv_comp_add_const, funext h.ramp]

theorem ramp₂ (t : ℝ) : deriv (deriv b'.ramp) (t+mark j) = deriv (deriv b.ramp) t := by
  rw [← deriv_comp_add_const, funext h.ramp₁]

theorem window (t s : ℝ) :
    windowFn b' (t + mark j) (s + mark j) = windowFn b t s := by
  simp only [windowFn, h.ramp,
    show s + mark j - (t + mark j - 2.5) = s - (t-2.5) from by price only]

end

end Tick

variable {j : ℋ ℤ}

theorem tick (hi : Born i) (j : ℋ ℤ) : Ev (Tick (birth i) (birth (i.shift j)) j) := by
  evt [Crew.roster.echo, hi] with h hi
  exact ⟨h _ hi _⟩

theorem start_tick (hi : Born i) (ht : Start i t) (j : ℋ ℤ) :
    Start (i.shift j) (t+mark j) := by
  change Ev (t+mark j ∈ times (birth (i.shift j)))
  evt [ht, tick hi j] with ht h
  simp only [times] at ht
  simp only [times, h.early]
  price only [ht]

/-! ## Echo at a single slice -/

variable {b' : ℋ Birth} {l' : ℋ LF}

/-- Data to compare fields at time `t` with those an integer number of
epochs away. The medium input needs to agree in powers only near the
axis then. -/
structure EchoAt (b b' : ℋ Birth) (l l' : ℋ LF) (j : ℋ ℤ) (t : ℋ ℝ) : Prop where
  tick : Ev (Tick b b' j)
  sail : Sail b t
  left : Soft t l
  right : Soft (t+mark j) l'
  agree (x : ℋ (X 4)) : AxisBox t x → K.Negl (l (chart x) - l' (chart x + offset j))

section
variable {E : Type} [NormedAddCommGroup E]

def EchoPair (b : ℋ Birth) (j : ℋ ℤ) (t : ℋ ℝ) (u u' : ℋ (X 4 → E)) : Prop :=
  ∀ x : ℋ (X 3), Ev (x ∈ b.parcel.box) →
    Twin (u (X.cons t x)) (u' (X.cons (t+mark j) x))

def ModePair (b b' : ℋ Birth) (j : ℋ ℤ) (t : ℋ ℝ) (a a' : ℋ (Z4 → E)) : Prop :=
  ∀ x : ℋ (X 3), Ev (x ∈ b.parcel.box) → ∀ k : ℋ Net.Key, Ev (k ∈ b.parcel.band) →
    Twin (a (mode b t x k)) (a' (mode b' (t+mark j) x k))

end

namespace EchoAt
open scoped Dominance
variable (h : EchoAt b b' l l' j t)
include h

theorem box {x : ℋ (X 3)} (hx : Ev (x ∈ b.parcel.box)) : Ev (x ∈ b'.parcel.box) := by
  evt [hx, h.tick] with hx ht; rwa [ht.parcel]

theorem parcel : Ev (b.parcel = b'.parcel) := h.tick.mono fun ht => ht.parcel.symm

section
variable {A E F : Type}
  [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [Join A E F] [Join.OK A E F]

/-- Echo of the primitive symbols on a mode patch. Use
`Regular` after shifting the patch and matching glass films. -/
theorem modePair {a : ℋ (Glass → ℝ → Z4 → A)} (ha : pScope.Regular w a) :
    ModePair b b' j t (a (glass l) 1) (a (glass l') 1) := by
  intro x hx k hk
  obtain ⟨P, e, hp, _⟩ := h.sail.tip hx hk
  let v : ℋ (X 4) := offset j
  have ax := hp.axis
  have center : AxisBox (t+mark j) (P.z.1 + v) := by
    refine ax.center.congr ?_
    evt []
    rw [show axisEvent (t+mark j) = axisEvent t + v from (offset_cons _ _ _).symm,
      add_sub_add_right_eq_sub]
  have ax' : AxisPatch (t+mark j) (P.shift v) :=
    ⟨ax.freq, ax.slope, center, ax.dir⟩
  have ag : P.Agrees v (glass l).film (glass l').film := by
    intro y hy
    have hb : K.Bd (-0.8*Ep.l) (y - P.z.1) :=
      Scale.Bd.mono hy (show -0.02*p ≤ _ from by price only)
    exact film_shift _ _ (h.agree _ (by
      simpa only [sub_add_sub_cancel, AxisBox] using hb.add ax.center))
  have ht := reg_twins ha ((Soft.content h.left).fits ax) ((Soft.content h.right).fits ax') ag
  have e' : ∀ [Cur], P.z = mode b t x k := congrFun e _
  simp only [Patch.shift, e'] at ht
  exact ht.right (by evt [h.tick] with tk; rw [tk.mode_eq])

theorem cp {a a' : ℋ (Z4 → A)} {u u' : ℋ (X 4 → E)}
    (ha : ModePair b b' j t a a') (hu : EchoPair b j t u u') :
    EchoPair b j t (cpOpT b a u) (cpOpT b' a' u') :=
  fun x hx => cp_cmp h.sail.shape h.parcel (ha x hx) hu

theorem tint_echo {u u' : ℋ (X 4 → E)} (hu : EchoPair b j t u u') (w : ℝ) :
    EchoPair b j t (tint b w u) (tint b' w u') := by
  have hd : K.Modt (b.d t ^ w) := by
    have hp : Ev (0 < b.d t) := Ev.all (b.d_positive _)
    dominance only [hp, h.sail.air.1, h.sail.air.2]
  exact fun x hx => (hu x hx).smul hd (h.tick.mono fun tk => by simp only [X.cons_zero, tk.d])

end

theorem tail_pair : ModePair b b' j t (tailSym l) (tailSym l') := by
  intro x hx k hk
  have g := h.modePair pScope.regular_gen x hx k hk
  refine ⟨(h.sail.tail_mode h.left hx hk).modt, g.2.congr ?_⟩
  evt [h.tick, rotates j] with tk r
  simp only [tk.mode_eq, tailSym, dial, X.tail_add, offset, X.tail_cons, add_zero]
  change _ = _ - (_ - cx (axisMatrix ((mode b t x k).1 0 + mark j)))
  rw [r.axis_at, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right, add_sub_add_right_eq_sub]

variable {q' : ℋ State} {u' : ℋ CLight}

theorem rise_echo (hq : EchoPair b j t q q') :
    EchoPair b j t (rise b l q) (rise b' l' q') :=
  h.tint_echo (h.cp (h.modePair pScope.regular_lift) hq) _

theorem note_echo (hu : EchoPair b j t u u') :
    EchoPair b j t (note b l u) (note b' l' u') :=
  h.tint_echo (h.cp (h.modePair pScope.regular_read) hu) _

theorem alarm_echo (hu : EchoPair b j t u u') :
    EchoPair b j t (alarm b l u) (alarm b' l' u') := by
  intro x hx
  have hd := (ramp_sym b).deriv
  have hv : Twin (velo b l u (X.cons t x)) (velo b' l' u' (X.cons (t+mark j) x)) :=
    h.cp (h.modePair pScope.regular_vel) hu x hx
  have ha := h.cp (h.modePair pScope.regular_accel1) hu x hx
  have hc : K.Modt (2 : ℋ ℝ) := by dominance only
  simp only [alarm, X.cons_zero]
  exact ((hu x hx).smul (hd.deriv.bd t).modt (h.tick.mono fun tk => (tk.ramp₂ _).symm)).add
    (((hv.smul hc (.all rfl)).sub ha).smul (hd.bd t).modt
      (h.tick.mono fun tk => (tk.ramp₁ _).symm))

theorem cast_echo (hu : EchoPair b j t u u') :
    EchoPair b j t (castBack b u) (castBack b' u') := by
  intro x hx
  have p := (hu x hx).smul
    (Scale.Bd.zero_iff.mpr (h.sail.shape.cut x).val).modt
    (show Ev (b.parcel.cut x = b'.parcel.cut x) from
      h.parcel.mono (fun he => by rw [he]))
  obtain ⟨r, hp⟩ := p.1
  simp only [cast_eq, X.tail_cons]
  refine ⟨⟨r, .of_dom (push_dom _ hp.dom)⟩,
    (push_negl (b.com (X.cons t x)) p.2).congr ?_⟩
  evt [rotates j, h.tick] with r tk
  rw [map_sub, tk.com, r.push]

theorem blink_echo (hq : EchoPair b j t q q') :
    EchoPair b j t (blink b l q) (blink b' l' q') :=
  h.cast_echo (h.alarm_echo (h.rise_echo hq))

theorem sailWave_echo (hq : EchoPair b j t q q') (s : ℋ ℝ) :
    EchoPair b j t (sailWave b s l q) (sailWave b' (s+mark j) l' q') :=
  h.cast_echo fun x hx => (h.rise_echo hq x hx).smul ((window_sym b s).bd t).modt
    (h.tick.mono fun tk => (tk.window _ _).symm)

end EchoAt

/-! ## Echo of journeys -/

/-- Carry state from a shifted epoch by translation. -/
def carry (j : ℤ) (q : State) : State := fun y => q (y + offset j)

omit [Ladder] [Equipment] in
theorem carry_cons (j : ℤ) (q : State) (t : ℝ) (x : X 3) :
    carry j q (X.cons t x) = q (X.cons (t+mark j) x) := by rw [carry, offset_cons]

variable {q' : ℋ State}

theorem EchoAt.roll (h : EchoAt b b' l l' j t)
    (hq : Roll b'.parcel q' (t+mark j) fastT A) :
    Roll b.parcel (carry j q') t fastT A := by
  evrw [← h.parcel] at hq
  apply (hq.shift h.sail.shape).congr h.sail.shape
  refine Ev.all (fun _ _ => Eventually.of_forall fun y => ?_)
  simp only [carry, ← offset_cons, X.cons_tail]

theorem EchoAt.carry_flow (h : EchoAt b b' l l' j t)
    (hq : EchoPair b j t (carry j q') q') (x : ℋ (X 3)) (hx : Ev (x ∈ b.parcel.box)) :
    K.Negl (flow b l (carry j q') (X.cons t x) -
      flow b' l' q' (X.cons (t+mark j) x)) := by
  have hw := h.cp h.tail_pair hq x hx
  change Twin (wake b l (carry j q') (X.cons t x)) (wake b' l' q' (X.cons (t+mark j) x)) at hw
  apply hw.2.neg.congr
  evt [rotates j] with r
  have d : pd 0 (carry j q') (X.cons t x) = pd 0 q' (X.cons (t+mark j) x) := by
    unfold carry
    rw [pd, pd, fderiv_comp_add_right, offset_cons]
  simp only [flow, linear, Pi.sub_apply, d, carry_cons, X.cons_zero, r.axis_at]
  vprice! only

section
variable {I' : ℋ (Set ℝ)}
    (he : ∀ s : ℋ ℝ, Ev (s ∈ I) → EchoAt b b' l l' j s ∧ Ev (s+mark j ∈ I'))
include he

theorem carry_pair (hr : Rollable b' I' q') (ht : Ev (t ∈ I)) : EchoPair b j t (carry j q') q' := by
  intro x hx
  simp only [carry_cons]
  obtain ⟨h, ht'⟩ := he _ ht
  exact Twin.of_eq (hr.modt (.cons ht' (h.box hx))) (.all rfl)

/-- If we can echo throughout the reach, transferred state meets the
same evolution specification `Cruise`; use uniqueness in powers. -/
theorem cruise_echo (hs : Reach b I t)
    {f f' : ℋ Script} (hq : Cruise b I t l f q) (hq' : Cruise b' I' (t+mark j) l' f' q')
    (hf : ∀ x : ℋ (X 3), Ev (x ∈ b.parcel.box) → K.Negl (f x - f' x))
    (s : ℋ ℝ) (hs' : Ev (s ∈ I)) :
    EchoPair b j s q q' := by
  have hc : Cruise b I t l f (carry j q') := by
    constructor
    · obtain ⟨r, h⟩ := hq'.roll
      exact ⟨r, fun _ hv => (he _ hv).1.roll (h (he _ hv).2)⟩
    · intro y hy
      obtain ⟨h, ht'⟩ := he _ hy.time
      simpa only [X.cons_tail, sub_add_cancel] using
        (h.carry_flow (carry_pair he hq'.roll hy.time) _ hy.box).add
          (hq'.eqn _ (.cons ht' (h.box hy.box)))
    · intro x hx
      simp only [berth, carry_cons]
      have hn := hq'.start _ ((he _ hs.mem).1.box hx)
      unfold berth at hn
      simpa only [sub_sub_sub_cancel_right] using hn.sub (hf x hx)
  have hu := hs.unique (fun _ hv => (he _ hv).1.left) hq hc
  intro x hx
  exact ⟨hq.roll.modt (.cons hs' hx), by
    simpa only [Pi.sub_apply, carry_cons] using hu _ (.cons hs' hx)⟩

end

/-- Echo received up to a given time. -/
def Through (i : ℋ BID) (t s : ℋ ℝ) (j : ℋ ℤ) (l l' : ℋ LF) :=
  ∀ v : ℋ ℝ, Ev (v ∈ seg (birth i)) → Ev (v ≤ max t s) →
    ∀ x : ℋ (X 4), AxisBox v x → K.Negl (l (chart x) - l' (chart x + offset j))

section
variable (hi : Born i) (ht : Start i t)
    (hl : Quiet i l) (hl' : Quiet (i.shift j) l')
    {f f' : ℋ Script}
    (hf : Initial i f) (hf' : Initial (i.shift j) f')
    (he : ∀ z : ℋ (X 3), Ev (z ∈ (birth i).parcel.box) → K.Negl (f z - f' z))
include hi ht hl hl' hf hf' he

theorem journey_echo (s : ℋ ℝ) (hs : Ev (s ∈ stage (birth i) t))
    (hw : Through i t s j l l') :
    EchoAt (birth i) (birth (i.shift j)) l l' j s ∧
    EchoPair (birth i) j s (journey i t l f) (journey (i.shift j) (t+mark j) l' f') := by
  -- Apply on a restricted interval containing the launch and observation times.
  let I : ℋ (Set ℝ) := Icc (t-3) (max t s)
  have hr := reach hi ht
  have ht' := start_tick hi ht j
  have hi' := born_shift hi j
  have isub : Ev (I ⊆ stage (birth i) t) := by
    evt [hr.mem, hs] with h hs
    intro v hv
    simp only [I, stage] at h hs hv ⊢
    price only [h, hs, hv]
  have hs' : Ev (s ∈ I) := hs.mono (fun h => ⟨h.1, le_max_right _ _⟩)
  have hr' := hr.restrict isub
    (thick (by evt []; price only))
    (hr.mem.mono (fun h => ⟨h.1, le_max_left _ _⟩))
  have tk := tick hi j
  have e (v : ℋ ℝ) (hv : Ev (v ∈ I)) :
      EchoAt (birth i) (birth (i.shift j)) l l' j v ∧
      Ev (v+mark j ∈ stage (birth (i.shift j)) (t+mark j)) := by
    have hv₀ : Ev (v ∈ stage (birth i) t) := by evt [isub, hv]; exact isub hv
    have hv₁ : Ev (v ∈ seg (birth i)) := by
      evt [stage_seg hi ht, hv₀] with h hv₀; exact h hv₀
    have hv₂ : Ev (v+mark j ∈ stage (birth (i.shift j)) (t+mark j)) := by
      evt [tk, hv₀]; exact (tk.stage_iff _ _).mpr hv₀
    exact ⟨⟨tk, hr.sail hv₀, bearing_stage hi ht hl hv₀, bearing_stage hi' ht' hl' hv₂,
      hw v hv₁ (hv.mono fun h => h.2)⟩, hv₂⟩
  exact ⟨(e s hs').1, cruise_echo e hr' ((run hi ht hl le_rfl hf).1.restrict isub)
    (run hi' ht' hl' le_rfl hf').1 he s hs'⟩

theorem outputs_echo (y : ℋ (X 4)) (hw : Through i t (y 0) j l l') :
    K.Negl (swell i t l f y - swell (i.shift j) (t + mark j) l' f' (y + offset j)) ∧
    K.Negl (post i t l f y - post (i.shift j) (t + mark j) l' f' (y + offset j)) := by
  simp only [swell_eq, post_eq]
  by_cases hy : Here (birth i) (stage (birth i) t) y
  · obtain ⟨hA, hq⟩ := journey_echo hi ht hl hl' hf hf' he (y 0) hy.time hw
    simpa only [← offset_cons, X.cons_tail] using
      And.intro (hA.sailWave_echo hq t _ hy.box).2 (hA.blink_echo hq _ hy.box).2
  · rw [here_iff, ← Ev.not_iff] at hy
    have ht' := start_tick hi ht j
    have hi' := born_shift hi j
    have h := support (reach hi ht).shape (window_stage hi ht)
    have h' := support (reach hi' ht').shape (window_stage hi' ht')
    refine ⟨.congr .zero ?_, .congr .zero ?_⟩
    · evt [tick hi j, h, h', hy] with tk h h' hy
      rw [(h _ hy _ _).1, (h' _ (by rwa [tk.zone_iff]) _ _).1, sub_self]
    · evt [tick hi j, h, h', hy] with tk h h' hy
      rw [(h _ hy _ _).2, (h' _ (by rwa [tk.zone_iff]) _ _).2, sub_self]

theorem swell_echo (y : ℋ (X 4)) (hy : Ev (t-1 ≤ y 0))
    (hw : ∀ u : ℋ ℝ, Ev (u ∈ seg (birth i)) → Ev (u ≤ y 0 + 2) → ∀ x : ℋ (X 4), AxisBox u x →
      K.Negl (l (chart x) - l' (chart x + offset j))) :
    K.Negl (swell i t l f y -
      swell (i.shift j) (t + mark j) l' f' (y + offset j)) :=
  (outputs_echo hi ht hl hl' hf hf' he y
    (fun u hu hv => hw u hu (by evt [hy, hv]; price only [hy, hv]))).1

theorem echo (ha : LFEcho i j l l') : Echo i j t l l' f f' := by
  have hh (s : ℋ ℝ) : Through i t s j l l' := fun v hv _ => ha v hv
  refine ⟨?_, fun y => (outputs_echo hi ht hl hl' hf hf' he y (hh _)).1,
    fun y => (outputs_echo hi ht hl hl' hf hf' he y (hh _)).2⟩
  intro u hu htu y hy
  simp only [step_eq]
  have hs : Ev (u ∈ stage (birth i) t) := by
    evt [hu, htu, lag] with hu htu h
    simp only [stage, Birth.slot]
    price only [htu, hu.2, h]
  exact ((journey_echo hi ht hl hl' hf hf' he u hs (hh u)).2 y hy).2

end

theorem home_echo (hi : Born i) (j : ℋ ℤ) (y : ℋ (X 3)) (hy : Ev (y ∈ (birth i).parcel.box)) :
    K.Negl (home i y - home (i.shift j) y) := by
  have tk := tick hi j
  have ht := start hi
  have zero (t : ℋ ℝ) : Soft t 0 := fun _ _ => Gauge.Sym.zero
  have hA : EchoAt (birth i) (birth (i.shift j)) 0 0 j (birth i).early :=
    ⟨tk, sail hi ht, zero _, zero _, fun _ _ => by simp only [Pi.zero_apply, sub_self]; exact .zero⟩
  have hm := (recast_roll hi (Dock.beam hi)).1
  have hearly : Ev ((birth i).early ∈ seg (birth i)) := by
    evt [(reach hi ht).mem, stage_seg hi ht] with a e
    exact e a
  have hu : EchoPair (birth i) j (birth i).early
      (recast (birth i) (baseBeam i))
      (recast (birth (i.shift j)) (baseBeam (i.shift j))) := by
    intro x hx
    apply Twin.of_eq (hm.modt (.cons hearly hx))
    evt [tk, rotates j, Dock.echo, hi] with tk rot e hi
    rw [recast_eq, recast_eq]
    simp only [lab, Function.comp_apply, tk.com, rot.pull, rot.chart_at]
    rw [offset, e i hi j]
  simp only [home_eq, record, berth]
  exact (hA.note_echo hu y hy).2.congr (by evt [tk]; rw [tk.early])

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Flight.Casting
