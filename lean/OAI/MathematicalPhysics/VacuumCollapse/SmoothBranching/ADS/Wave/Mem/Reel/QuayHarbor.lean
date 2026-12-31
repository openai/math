module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.PrincipalOrdinary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal.QuayChamber
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Reel.Nimbus

/-!
# Ordinary membrane probes

Reflecting proof (ADS hcell). Deliver `Stages`. Here the reference chamber `Camp`
may have a passive satellite. We need detuning control even there.
Estimate two probes in particular by comparing to a flat chamber:

* Time probe: the transverse response contributes to the detuning including
  on passive species. Isolate this
  exchange tail (to be estimated later).
* Tilt probe: match the odd transverse response up to imbalance and
  longitudinal modulation errors.

We run these also with an abstract canvas (input on the equator),
enabling derivatives and sharp bounds near a cusp. For spatial probes
and other readings, use the general estimates from `Chamber`.
For sky scaling, use `Nimbus`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Reel

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

open Pack Hart Ultra

-- Work over the common background theory, as in Chamber

set_option linter.unusedSectionVars false

open scoped ZoomCalc.KGrow
open Principal
open Classical
variable [Request] [Design] [Block] [Loom] [Selection] [Limit] [Hart.Theory]
variable [ArcTheory] [IntegrationTheory] [GenericTheory] [KIPTheory] [SobTheory]
  [FogTrapTheory] [QuadTheory] [ElemTheory] [GalTheory] [CLogTheory]
  [FourierTheory] [ModeTheory] [Tied] [LinChangeTheory]
variable [OrdinaryTheory] [LinearTheory]
variable {p : Reel}

variable {W : KS2 → K} {frm : KS3} {χ : Word}
local notation "s₀" => p.seat W frm χ
local notation "V₀" => p.light W
local notation "response(" t ")" => Seat.resolvent s₀ false (Seat.strike s₀ t)

/-!
## 1. Ordinary probes: perturbing from an anchor

Run a probe on a canvas. Compare to a purely
transverse solution at zero canvas.
-/

namespace TentOK

variable {V : K → K}

theorem shift (h : p.TentOK V) (a) : (p.tent V).Shifted a (p.tent (fun ψ => V (ψ+a))) :=
  ⟨fun _ => h.m a _, fun _ => h.f a _, fun _ => h.u a _,
    fun _ => h.h a _, fun _ => h.rel a _, rfl⟩

theorem unique (h : p.TentOK V) {o y z z'}
    (a : p.troupe.all.Answer (p.tent V) o y z)
    (b : p.troupe.all.Answer (p.tent V) o y z') :
    z = z' :=
  let ⟨_, g⟩ := h.pace
  LinearTheory.unique g (LinearTheory.zero_static (.inl rfl)) (Bool.le_true _) a b

end TentOK

theorem Showcase.licensed (a : p.Showcase W frm χ) :
    (p.tent V₀).Licensed s₀ p.meter :=
  ⟨a.accord, 0, LinearTheory.zero_static (.inl rfl)⟩

namespace Harbor

theorem canzero : Canvas 0 :=
  ⟨.zero, fun _ => rfl, fun _ => .zero⟩

variable {P R : Type} [Reps P R] {V : K → K}

structure Boat (p : Reel) where
  /-- Parity (and lock). -/
  odd : Bool
  /-- Data recipe, applied at reference (false) or actual (true) parameter. -/
  play : Bool → Camp p.troupe → Baton
  /-- Cost of comparing across this switch. -/
  cost : K

namespace Boat
variable (b : Boat p)

def input (i : Bool) (V : K → K) :=
  (b.play i (p.tent V)).knock p.troupe

def reply (i : Bool) (V : K → K) :=
  p.troupe.all.answer (p.tent V) b.odd (b.input i V)

abbrev reference := b.reply false 0

structure Ready : Prop where
  reach : p.Reach
  grip {q : Camp p.troupe} : q.Standard → ∀ i, (b.play i q).Grip q b.odd
  large : p.k⁻¹ ≲ₖ[haze] b.cost
  small : b.cost ≲ₖ[haze] 1
  basic {P R : Type} [Reps P R] {s : Spot P} {q : P → Camp p.troupe} :
    Shade s q → ∀ i B, Volume p.troupe s 1 B (fun x => b.play i (q x))
  crossing {n} {q : Dial → Camp p.troupe} : Shade (arcSpot n small) q →
    Volume p.troupe (arcSpot n small) 1 0 (fun d => b.play d.bit (q d))

namespace Ready
variable {b} (r : b.Ready)
include r

theorem tent (g : Canvas V) : p.TentOK V := OrdinaryTheory.tent r.reach g

theorem matched_input (g : Canvas V) (i) :
    Matched (p.tent V) b.odd (b.input i V) :=
  (r.grip (r.tent g).std i).matched

theorem family {V : P → K → K} (g : ∀ x, Canvas (V x))
    (k : Lifts (Function.uncurry V)) (i) :
    (∀ x, p.troupe.all.Answer (p.tent (V x)) b.odd (b.input i (V x)) (b.reply i (V x))) ∧
      Vars.Joint (fun x => b.reply i (V x)) Set.univ := by
  choose D a using fun x => (r.tent (g x)).pace
  have j := OrdinaryTheory.joint r.reach k g
  refine LinearTheory.carriers (A := 1) b.odd rfl j a
    (fun x => (r.matched_input (g x) _).twist) ?_
  intro x u e
  exact (r.basic (j.skid ⟨haze, le_rfl, x, u⟩ (a x) e).toShade _ _).flash

theorem solves (g : Canvas V) (i) :
    p.troupe.all.Answer (p.tent V) b.odd (b.input i V) (b.reply i V) :=
  (r.family (fun _ : K => g) (LiftsOn.id.snd.post g.ribbon.lifts) i).1 0

theorem matched (g : Canvas V) (i) :
    Matched (p.tent V) b.odd (b.reply i V) :=
  let ⟨_, a⟩ := (r.tent g).pace
  (r.solves g i).matched (r.matched_input g i) a
    (LinearTheory.zero_static (.inl rfl)) (Bool.le_true _)

theorem stride (a : p.Showcase W frm χ) :
    Stride (p.tent V₀) p.meter b.odd 1 (b.input true V₀) :=
  (r.grip a.accord.std _).stride_of_shade a.accord (fun h => r.basic h _ _)

theorem agree (a : p.Showcase W frm χ) (g : Canvas V₀) :
    (s₀).resolvent b.odd (b.input true V₀) = b.reply true V₀ :=
  (r.tent g).unique ((r.stride a).invert a.licensed rfl (Bool.le_true _)).1
    (r.solves g _)

theorem joint {V : P → K → K} {U : Set P}
    (g : ∀ x ∈ U, Canvas (V x))
    (k : LiftsOn (Function.uncurry V) (U ×ˢ Set.univ)) :
    Vars.Joint (fun x => b.reply true (V x)) U := by
  have j (T : Test U) := (r.family (fun x => g _ (T.maps x)) (T.twin k) true).2
  have sub {B : Type} : {t : P × B | t.1 ∈ U} ⊆ U ×ˢ Set.univ := fun _ h => ⟨h, trivial⟩
  exact {
    nu := test_single fun T => (j T).nu
    b := test_single fun T => (j T).b
    geo := test_single fun T => (j T).geo
    m i l := .mono (test_twin fun T => (j T).m i l) sub
    f i l := .mono (test_twin fun T => (j T).f i l) sub
    u i l := .mono (test_twin fun T => (j T).u i l) sub
    harm i := (LiftsOn.const 0).congr fun _ h => by rw [(r.matched (g _ h.1) _).twist.harm]; rfl
  }

end Ready

abbrev coast (V : K → K → K) (d : Dial) :=
  p.tent (if d.bit then V d.time else 0)

theorem coast_lit (V : K → K → K) {t} (ht : t ∈ delta) :
    coast (p := p) V (tick true t) = p.tent (V t) :=
  congrArg (fun x => p.tent (V x)) (ite_eq_left ht)

structure Anchored : Prop extends b.Ready where
  m : b.reference.m = 0
  f : b.reference.f = 0

namespace Anchored
variable {b} (h : b.Anchored)
include h

theorem glow {n} {V : K → K → K}
    (g : ∀ t ∈ delta, Canvas (V t)) (f : ∀ ψ, Fog haze n 1 (fun t => V t ψ)) :
    Glow p.troupe.all n b.cost (coast V) 1 b.reference (fun t => b.reply true (V t)) := by
  obtain ⟨s, r⟩ := OrdinaryTheory.dual h.reach g f
  refine LinearTheory.moon (lock := b.odd) (y := fun d => (b.play d.bit (coast V d)).knock p.troupe) {
    ord := rfl
    scene := s
    shade := r h.large h.small
    flash := (h.crossing (r h.large h.small)).flash
    pace d := by
      refine (h.tent ?_).pace; split
      · exact g _ d.mem
      · exact canzero
    m := h.m
    f := h.f
    reference _ _ := h.solves canzero false
    solves t ht := by
      dsimp only
      rw [coast_lit V ht]
      exact h.solves (g t ht) true
  }

theorem glow_here (g : Canvas V) :
    Glow p.troupe.all 0 b.cost (coast (fun _ => V)) 1 b.reference (fun _ => b.reply true V) :=
  h.glow (fun _ _ => g) (fun _ => .constK (g.size _))

end Anchored
end Boat

/-! ### Identifying the reference wave -/

theorem use_active {i : Species} (hi : i ∈ active false) : p.used i :=
  (p.player i).mp (p.troupe.lo hi)

theorem voice {w : States}
    (a : ∀ i ∈ active false, Orb stillSkid.spot 0 1 (fun _ => w i))
    (b : ∀ i ∈ active false, ∀ ψ, Wing 1 i.parity (w i ψ) (w i (ψ+K.pi))) :
    ActiveWave false 0 w where
  periodic i hi := (a i hi).per 0
  band i hi := (a i hi).band 0
  lifts i hi := ((a i hi).lace 0).lifts
  half i hi ψ y := by
    have e := b i hi ψ
    rw [Wing] at e
    rw [e, Pi.smul_apply, mirror_apply, axis1]

namespace Boat

theorem Ready.flash {b : Boat p} (r : b.Ready) :
    Flash p.troupe.castOnly stillSkid.spot 0 1 1 (fun _ => b.reference) :=
  let ⟨_, a⟩ := (r.tent canzero).pace
  LinearTheory.flash rfl a (a := stillSkid.run)
    (by rw [Slide.Pays]; change _ * 0 ≲ₖ[_] _; rw [mul_zero]; exact .zero)
    ⟨le_rfl, zero_le_one⟩ (fun _ => rfl) (r.solves canzero false)
    (r.basic (r.tent canzero).std.shade false _).flash.live

/-- Giving the active transverse problem at reference. -/
structure Transcript (b : Boat p) (w : States) (g : Hart.Pin) : Prop extends b.Anchored where
  wave : ActiveWave false 0 w
  solves (j) : (p.pair 0).Solves false (p.U 0) w 0 (p.troupe.actors () b.reference.u j) g

namespace Transcript
variable {b : Boat p} {w g} (h : b.Transcript w g)
include h
local notation "v" => Hart.Theory.trans false (p.pair 0) w 0

theorem ok : TransOK Hart.Theory.service.toCrew false (p.pair 0) 0 w 0 := by
  have a := h.tent canzero
  rw [← a.pair_flat (fun _ _ => rfl)]
  exact (a.std.regular ()).trans 0 ⟨le_rfl, zero_le_one⟩ h.wave

theorem identifies (j) :
    (∀ i ∈ active false, b.reference.u (col i) j = v.1 i) ∧ g = v.2 :=
  h.ok.unique {
    ((h.toReady.solves canzero false).actors_wave (h.matched canzero false).twin () j)
    with band := fun _ hi => (h.flash.u (p.live_col hi) j).band 0 } (h.solves j)

theorem tame {i} (hi : i ∈ active false) (ψ) : LowTame (v.1 i ψ) := by
  rw [← (h.identifies 0).1 i hi]
  have f := h.flash.u (p.live_col hi) 0
  exact schwartzCap_iff_sob.mpr ⟨f.band 0 _, fun _ => f.start ψ permits_haze⟩

end Transcript
end Boat
end Harbor

namespace TentOK
variable (h : p.TentOK 0) {i : Species}
include h

theorem pair_zero : (p.tent 0).pair () = p.pair 0 := h.pair_flat (fun _ _ => rfl)
theorem states : (p.tent 0).states () = p.U 0 := by unfold Camp.states; rw [h.pair_zero]; rfl

theorem sounding (hi : p.used i) : (p.tent 0).u (col i) = p.U 0 i := by
  rw [← h.states]; exact (p.tent 0).u_cast () ((p.player i).mpr hi)

theorem pitch (hi : p.used i) (ψ) : (p.tent 0).f (col i) ψ = p.freq i := by
  erw [show (col i) = p.troupe.cast () i from rfl,
    Camp.f_cast _ _ ((p.player i).mpr hi), h.pair_zero]
  simp [pair]

theorem gauge (hi : p.used i) (ψ) : (p.tent 0).D (col i) ψ = K.sqrt (p.freq i) := by
  rw [Camp.D, Troupe.scaleF, h.pitch hi]
  exact congrArg K.sqrt (one_mul _)

end TentOK

/-!
## 2. Ordinary time probe

Construct `EchoOK` and detuning reading.
-/

namespace Harbor

def bellboat (p : Reel) (t : K) : Boat p where
  odd := false
  play _ q := q.bell () t
  cost := p.k⁻¹

variable {i : Species} {t : K}
local notation "b" => bellboat p t
local notation "q" => p.tent 0
local notation "v" => Boat.reference b

theorem tapForce_eq (a : p.TentOK 0) (hi : p.used i) :
    p.tapForce t i = fun ψ =>
      ((q).hop (col i))⁻¹ • Piper.cap t ((q).D (col i) ψ) ((q).u (col i) ψ) :=
  funext fun _ => by rw [tent_hop _ hi, a.gauge hi, a.sounding hi]; rfl

theorem bell_wave (a : p.TentOK 0) (ht : t ≲ₖ[haze] 1) :
    ActiveWave false 0 (p.tapForce t) := by
  have s := a.std
  refine voice (fun i hi => ?_) (fun i hi ψ => ?_)
  · have k := play_col (p := p) (use_active hi)
    simp only [tapForce_eq a (use_active hi)]
    have e : (q).hop (col i) ≐ₖ[haze] 1 := s.hop _
    exact (s.shade.cap ht k (s.shade.u k)).smulL (.constK (by change _ ≲ₖ[haze] _; kgrow [e]))
  · have u : p.used i := use_active hi
    have k := play_col u
    simp only [tapForce_eq a u, s.u_half k, s.D_free p.troupe.pi k]
    have e := s.centered k ψ
    rw [role_col u] at e
    exact (Wing.centered _ (centered_cap _ _ e)).smul _

variable (r : p.Reach) (ht : t ≲ₖ[haze] 1)
include r ht

theorem bell_ready : (b).Ready where
  reach := r
  grip a _ := a.bell_grip ..
  large := .rfl
  small := by change p.k⁻¹ ≲ₖ[haze] 1; kgrow [r.k_large]
  basic a _ _ := a.bell_volume ht _ _
  crossing a := a.bell_volume ht _ _

theorem chiming : (q).Chiming () t v :=
  let h := bell_ready r ht
  let ⟨_, g⟩ := (h.tent canzero).pace
  Camp.Chiming.of_answer g ((h.tent canzero).shift)
    (LinearTheory.zero_static (.inl rfl)) ht (h.solves canzero false)

/-- Active waves solve the pinned transverse equation. -/
theorem transcription : (b).Transcript (p.tapForce t) 0 where
  toReady := bell_ready r ht
  m := (chiming r ht).m
  f := (chiming r ht).f
  wave := bell_wave (OrdinaryTheory.tent r canzero) ht
  solves j := by
    have a := OrdinaryTheory.tent r canzero
    rw [← a.states, ← a.pair_zero]
    refine (chiming r ht).solves (fun i hi ψ => ?_) j
    dsimp only
    rw [tapForce_eq a (use_active hi)]
    exact smul_inv_smul₀ (a.std.hop_pos _).ne' _

theorem ref_eq (hi : i ∈ active false) (j) : (v).u (col i) j = p.tapped t i :=
  ((transcription r ht).identifies j).1 i hi

theorem tap_ok : p.TapOK t where
  solves := by
    have h := transcription r ht
    nth_rw 2 [(h.identifies 0).2]
    exact h.ok.solves
  wave := (transcription r ht).ok.wave
  tame _ hi := (transcription r ht).tame hi
  const i hi ψ := by
    rw [← ref_eq r ht hi 0]
    exact (chiming r ht).rest.u ..
  centered i hi ψ := by
    have g := chiming r ht
    have u : p.used i := use_active hi
    have e := g.matched.centered g.rest (play_col u) 0 ψ
    rwa [role_col u, ref_eq r ht hi] at e

theorem bell_agree (g : Canvas V₀) (a : p.Showcase W frm χ)
    {c} (hc : (s₀).Active c) :
    response(.tap c t) = (b).reply true V₀ := by
  rw [a.accord.tap_eq ((a.accord.play _).mp hc)]
  exact (bell_ready r ht).agree a g

theorem echo : p.EchoOK t ((b).reply true) where
  shift h z := by
    have d := bell_ready r ht
    have i := d.tent h
    have g := shift_canvas h z
    have j := d.tent g
    refine j.unique (d.solves g true) ?_
    change p.troupe.all.Answer _ _ ((p.tent _).ringOut () _) _
    erw [(i.shift z).ring i.std ht]
    exact LinearTheory.shift i.std j.std (i.shift z) (d.solves h true)
  joint l h := (bell_ready r ht).joint h l
  fog h f i hi j ψ := by
    have g := (transcription r ht).glow h f
    have u := p.live_col hi
    have e : (p.k^2)⁻¹ = p.k⁻¹*1*p.k⁻¹ := by ring
    rw [e, ← ref_eq r ht hi j]
    refine ⟨g.m u j ψ, g.f u j ψ, ?_⟩
    rw [← mul_one p.k⁻¹]
    exact g.u u j ψ
  agrees h frm χ _ hc i hi := by
    rw [bell_agree r ht h.light (OrdinaryTheory.showcase r h frm χ) hc]
    exact ⟨rfl, rfl, rfl⟩

variable (a : p.Showcase W frm χ) {c : Clr} (hc : (p.seat W frm χ).Active c) (hi : p.used i)
include a hc hi

/-- Exact reading at the flat camp; in addition to the probe's direct effect
there can be a contribution from transverse response. -/
theorem sounding :
    (v).nu (col i) / p.freq i = p.reed.listen (s₀).board (col i) c t + p.tail t i := by
  have h := chiming r ht
  have l : p.troupe.Lineup () (v).u (p.tapped t) :=
    fun x hx => (h.matched.twin.lineup _ _ 0 x hx).trans (ref_eq r ht hx 0)
  have e := h.reading l ((p.player i).mpr hi) 0
  have g := (bell_ready r ht).tent canzero
  dsimp only at e
  erw [show p.troupe.cast () i = col i from rfl,
    g.pitch hi, ite_eq_left rfl, g.gauge hi, g.sounding hi, tent_hop _ hi, g.states, g.pair_zero] at e
  have j : |(s₀).board.flag (col i)| = |(s₀).board.flag c| :=
    (a.accord.chamber (play_col hi) ((a.accord.play _).mp hc)).mpr rfl
  rw [e, Piper.Reed.listen, ite_eq_left j]
  simp only [reed, meanFreq, wire_col hi, tail, neg_mul, sub_eq_add_neg]
  rfl

theorem tap_estimate (g : Canvas V₀) :
    (response(.tap c t).nu (col i) / p.reed.freq (col i) -
      p.reed.listen (s₀).board (col i) c t) - p.tail t i ≲ₖ[haze] p.k⁻¹ := by
  rw [bell_agree r ht g a hc,
    show p.reed.freq (col i) = p.freq i from wire_col hi _ _,
    sub_sub, ← sounding r ht a hc hi, ← sub_div]
  have h := transcription r ht
  have d := (h.glow_here g).nu (play_col hi)
  rw [Boat.coast_lit _ zero_mem_delta, (h.tent g).F hi, mul_one] at d
  change _ ≲ₖ[haze] p.k⁻¹ * _ at d
  kgrow [d]

end Harbor

/-!
## 3. The tilt probe

Response to leading brake near vertical. Purely
transverse by odd reflection; compare to flat immediate forcing.
-/

namespace Harbor

/-- Odd probe after removing the scalar tilt amplitude.
Switch in a correction to cancel the ruling imbalance at reference,
to give exactly the Hartree stress problem. -/
def tipCoeff (p : Reel) (b : Bool) (i : Clr) :=
  p.σ * (p.troupe.σ i - if b then 0 else p.j) / 2

def heel (p : Reel) : Boat p where
  odd := true
  play b c := c.bend 1 3 (tipCoeff p b)
  cost := |p.j| + |p.k|⁻¹

local notation "b" => heel p
local notation "q" => p.tent 0
local notation "v" => Boat.reference b
local notation "w" => Pairing.oddForce (p.pair 0) (p.U 0)

variable {i : Species}

theorem tipCoeff_false (u : p.used i) :
    tipCoeff p false (col i) = (q).hop (col i) * p.troupe.σ (col i) := by
  rw [tent_hop _ u, share, tipCoeff, p.troupe.σ_role, role_col u, Species.σ, Species.σ]
  cases i.side <;> simp only [Species.main, Species.side, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte] <;> ring

section
variable (r : p.Reach)
include r

theorem coeff (z i) : tipCoeff p z i ≲ₖ[haze] 1 := by
  unfold tipCoeff
  split <;> kgrow [mass_unit r, r.j_small, p.troupe.σ_sq i]

theorem change_coeff (i) : tipCoeff p true i - tipCoeff p false i ≲ₖ[haze] (b).cost := by
  rw [show tipCoeff p true i - tipCoeff p false i = p.σ*p.j/2 from by simp [tipCoeff]; ring]
  change _ ≲ₖ[_] |p.j| + |p.k|⁻¹
  kgrow [mass_unit r]

theorem heel_ready : (b).Ready where
  reach := r
  grip s _ := s.bend_grip ..
  large := by simp only [heel]; kgrow []
  small := by simp only [heel]; kgrow [r.j_small, r.k_large]
  basic {_ _ _ s} _ a z _ :=
    a.bend_volume .rfl (a := fun _ => tipCoeff p z)
      (fun i _ => Gem.constK ((coeff r _ _).mono s.hb)) _ _
  crossing a := by
    refine a.bend_volume .rfl (a := fun d => tipCoeff p d.bit) (fun i _ => ?_) _ _
    refine Gem.token (ice _) ⟨fun z => Fog.constK (coeff r z i), ?_⟩
    rw [mul_one]
    exact Fog.constK (change_coeff r i)

end

/-! ### Flat tip forces -/

def cause (p : Reel) : Baton := (p.tent 0).bend 1 3 (-(p.troupe.σ))

theorem cause_eq (h : p.TentOK 0) (u : p.used i) : w i = (cause p).u (col i) := by
  funext ψ
  rw [Pairing.oddForce]
  have e : (p.pair 0).width i ψ = (K.sqrt (p.freq i))⁻¹ := by
    simp [Pairing.width, Pairing.D, pair]
  simp only [cause, Camp.bend, e, h.gauge u, h.sounding u, Pi.neg_apply,
    p.troupe.σ_role, role_col u, pinLead]
  simp [Species.σ]
  split <;> module

theorem cause_wave (h : p.TentOK 0) : ActiveWave false 0 w := by
  have d := h.std.shade.bend_volume KBound.rfl (a := fun _ => -(p.troupe.σ))
    (fun k _ => Gem.constK (by change -_ ≲ₖ[haze] _; kgrow [p.troupe.σ_sq k])) 3 0
  have g : (cause p).Grip q true := h.std.bend_grip ..
  refine voice (fun i hi => ?_) (fun i hi ψ => ?_)
  · rw [cause_eq h (use_active hi)]
    exact d.u (play_col (use_active hi))
  · have e := g.flip (play_col (use_active hi)) ψ
    rw [role_col (use_active hi)] at e
    rwa [cause_eq h (use_active hi)]

theorem cause_force (h : p.TentOK 0) (u : p.used i) (j ψ) :
    -((b).input false 0).u (col i) j ψ =
      (q).hop (col i) • perp ((q).u (col i) ψ) (w i ψ) := by
  have g : (cause p).Grip q true := h.std.bend_grip ..
  rw [cause_eq h u, perp, g.tangent (play_col u), zero_smul, sub_zero,
    Boat.input, Baton.u_on _ (play_col u)]
  simp only [heel, Camp.bend, cause, Pi.neg_apply, tipCoeff_false u, smul_smul, smul_neg, neg_smul]

theorem trackTip (r : p.Reach) : (b).Transcript w ((q).bolt () (v).geo) := by
  have a := heel_ready r
  have t := a.tent canzero
  have s := a.solves canzero false
  have h := a.matched canzero false
  obtain ⟨m, f, _⟩ := h.parity.scalar rfl
  refine ⟨⟨a, m, f⟩, cause_wave t, fun j => ?_⟩
  have e := s.together t.std h.twin h.across m f rfl (c := ()) (j := j) (r := w)
    (fun i hi ψ => cause_force t (use_active hi) j ψ)
  rwa [t.states, t.pair_zero] at e

/-! ### Back at the seat -/

local notation "A" => 2*p.ell*p.w*p.s

theorem pin_empty (R σ d ψ j) : pinLead R σ d ψ j 0 = 0 := by
  simpa using pinLead_smul R σ d ψ j (u := 0) .zero 0

private theorem masked {X : Type} [Zero X] (T : Troupe) : T.mask (0 : Clr → X) = 0 :=
  funext fun _ => by simp [Troupe.mask]

theorem tipping (a : p.Showcase W frm χ) :
    -(s₀).tilt = A • (b).input true V₀ := by
  refine Vars.ext ?_ ?_ ?wave ?_ ?_ ?_ ?_
  case wave =>
    funext i j ψ
    simp only [Seat.tilt, Vars.neg_u, Vars.smul_u, Pi.neg_apply, Pi.smul_apply,
      Boat.input, Baton.knock, Troupe.mask]
    split
    · next hi =>
      rw [a.accord.u hi, a.accord.bowl_sign hi, a.accord.bowlD hi,
        show ((s₀).bowl (s₀).base i j).β = (s₀).β i from rfl,
        a.accord.abs_radius hi, a.accord.beta hi]
      simp only [heel, Camp.bend, tipCoeff,
        show p.troupe.R (p.troupe.room i) = 1 from rfl,
        show (s₀).w = p.spin from rfl, spin, beta,
        show (s₀).ell = p.ell from rfl]
      simp
      module
    · next hi =>
      have u := a.head.shape.off ((a.accord.play _).not.mpr hi)
      simp [u.2.2.1, pin_empty]
  all_goals simp [Seat.tilt, Boat.input, Baton.knock, heel, Camp.bend, masked]
  all_goals change 0 = _ • p.troupe.mask 0; rw [masked, smul_zero]

private theorem scaled {s : Seat} {M : Meter} {lock y}
    (a : s.Kernel M auxTop lock false) (g : s.Pool M auxTop false y) (c : K) :
    s.resolvent lock (c • y) = c • s.resolvent lock y := by
  have h := a.inv_pool g
  have e := a.inv_left ⟨h.1.smul c, by simp⟩
  rwa [a.jac_smul h, a.inv_right g] at e

theorem tip (r : p.Reach) (g : Canvas V₀) (a : p.Showcase W frm χ) :
    p.Tip ((s₀).resolvent true (-(s₀).tilt)) := by
  have h := trackTip r
  have k := a.head.kernel (lock := true)
    ⟨a.head.good.top, Bool.le_true _, Bool.false_le _, by simp⟩
  rw [tipping a, scaled k ((h.stride a).pool a.accord)]
  have e := h.agree a g
  change (s₀).resolvent true _ = _ at e
  rw [e]
  have m := h.matched g true
  obtain ⟨m₁, m₂, _⟩ := m.parity.scalar rfl
  refine ⟨by simp [m₁], by simp [m₂], by simp [m.twist.harm], fun _ hi => h.tame hi, ?_⟩
  intro i hi j ψ
  have u := (h.glow_here g).u (p.live_col hi) j ψ
  rw [mul_one, (h.identifies j).1 i hi] at u
  simp only [Vars.smul_u, Pi.smul_apply, ← smul_sub]
  exact (u.smul (Fog.constK (by kgrow []))).cap zero_mem_delta

end Harbor

/-!
## 4. Ordinary probes: assembling the results

Finish the ordinary principal membrane estimates.
-/

namespace Harbor

local notation "q" => p.tent V₀
local notation "T" => p.troupe

theorem scalar_stride {z : Vars} {M} (m : K → K)
    (hm : ∀ i, z.m i = if (T).Play i then fun _ : Fin 2 => m else 0)
    (off : ∀ i, ¬ (T).Play i → z.nu i = 0)
    (taxed : ∀ i, z.nu i ≲ₖ[haze] tax M)
    (f : z.f = 0) (u : z.u = 0) (b : z.b = 0) (g : z.geo = 0) (h : z.harm = 0)
    (half : ∀ ψ, m (ψ+K.pi) = m ψ) (band : Ribbon mar m)
    (small : sliding_haze 1 M m) :
    Stride q p.meter false M z := by
  let c : Baton := { m := fun _ => m, nu := z.nu }
  have r : c.Grip q false :=
    ⟨fun _ => half, fun _ _ => rfl, fun _ => circleZ_const 0,
      fun _ _ => .zero, fun _ _ _ => by simp [c], fun _ _ => by simp [c], by simp⟩
  have e : z = c.knock T := by
    refine Vars.ext (funext hm) ?_ ?_ ?_ b g h
    · funext; simp [f, c, Baton.knock, Troupe.mask]; split <;> rfl
    · funext; simp [u, c, Baton.knock, Troupe.mask]; split <;> rfl
    · funext; simp only [c, Baton.knock, Troupe.mask]; split; rfl; exact off _ ‹_›
  exact {
    toMatched := e.symm ▸ r.matched
    band i := {
      m j := by rw [hm]; split; exact band; exact .zero
      f _ := by rw [f]; exact .zero
      u _ := by rw [u]; exact .zero
    }
    beat k hk := by
      rw [e]
      exact Volume.flash ⟨fun _ => small k hk, fun _ => Gem.zero, fun _ => Orb.zero,
        fun _ => Gem.constK (taxed _)⟩
  }

/-- Cost of a probe with occupation forcing. -/
def fare : Tune → K
  | .shove δ => K.logSize^2 * δ
  | _ => 1

theorem fare_high {δ} (h : softTune (.shove δ)) : High 0 (fare (.shove δ)) := by
  change High 0 δ at h
  rw [fare]
  kgrow [h]

theorem fare_bound {t} (h : softTune t) : fare t ≲ₖ[haze] 1 := by
  cases t with
  | shove => kgrow [fare_high h]
  | _ => exact .rfl

structure Pier (p : Reel) (W : KS2 → K) (frm : KS3) (χ : Word) : Prop
    extends p.Showcase W frm χ where
  reach : p.Reach
  cloth : p.Cloth W

namespace Pier
variable (a : Pier p W frm χ)
include a

theorem sky_stride :
    Stride q p.meter false 1 ((s₀).strike .sky) := by
  let w := fun ψ => p.σ * V₀ ψ
  have e : (fun ψ => (s₀).W (lon 1 ψ 0)) = w := by
    have l (n : KS2) : KS2.rotate 1 n = n :=
      (Reads.one.ks2_rotate (.rep n)).eq (.rep n) (.of_forall (S2.rotate_one _))
    funext
    rw [lon, l]
    symm
    exact mul_div_cancel₀ _ (mass_pos a.reach).ne'
  refine scalar_stride (-nc w) (fun i => ?_) (fun _ _ => rfl)
    (fun _ => .zero) rfl rfl rfl rfl rfl ?_ ?_ ?_
  · unfold Seat.strike
    rw [e]
    simp only [a.accord.play]
    split; funext; simp [nc]; rfl
  · intro; simp [Pi.neg_apply, nc, w, a.cloth.light.half]
  · have h : Ribbon mar w := ((Ribbon.const _).mul a.cloth.light.ribbon).mono (by
      unfold mar; linarith [show 0 < a₀ by price []])
    exact (h.sub (.const _)).neg
  intro k hk
  have g : k.Pays p.size := by
    unfold Slide.Pays at *
    kgrow [size_one a.reach, hk]
  have c := cloth_slides a.cloth k g
  exact (Gem.mulL (.constK (mass_unit a.reach).1.up) c).nc.neg

theorem shove_stride {δ} (f : (Tune.shove δ).Fits (s₀).board) :
    Stride q p.meter false (fare (.shove δ)) ((s₀).strike (.shove δ)) := by
  refine scalar_stride 0 (fun i => ?_) ?_ ?_ rfl rfl rfl rfl rfl
    (fun _ => rfl) .zero (fun _ _ => Gem.zero)
  · split <;> rfl
  · intro i hi
    have h : i ≠ 1 := fun e => hi (e ▸ (a.accord.play _).mp f.1)
    have k : i ≠ 2 := fun e => hi (e ▸ (a.accord.play _).mp f.2)
    simp [Seat.strike, Tune.ears, h, k]
  · intro i
    simp only [Seat.strike, Tune.ears, Pi.sub_apply, Pi.single_apply, tax, fare]
    split_ifs <;> kgrow []

variable {t : Tune}

theorem stride (f : t.Fits (s₀).board) :
    Stride q p.meter (lowVoice t) (fare t) ((s₀).strike t) := by
  cases t with
  | sky => exact a.sky_stride
  | shove => exact a.shove_stride f
  | tap | odd | hush => exact a.accord.vocal_stride (by rfl) f

theorem resolve (f : t.Fits (s₀).board) :
    (T).all.Answer q false ((s₀).strike t) response(t) ∧
    Lyric q p.meter (lowVoice t) response(t) :=
  (a.stride f).invert a.licensed rfl (Bool.false_le _)

theorem tent : p.TentOK V₀ := OrdinaryTheory.tent a.reach a.cloth.light

theorem detuning (f : t.Fits (s₀).board) {i} (play : (s₀).Active i) :
    response(t).nu i / p.reed.freq i ≲ₖ[haze] fare t := by
  have pl := (a.accord.play _).mp play
  have h := (a.stride f).detuning a.accord rfl (a.resolve f).1 pl
  obtain ⟨i, hi, rfl⟩ := (p.play_active _).mp pl
  rw [a.tent.F hi] at h
  rw [show p.reed.freq (col i) = p.freq i from wire_col hi _ _]
  exact h

theorem factor (i) : p.reed.factor i = (q).reed.factor i := by
  have g (c : (T).C) : (q).chamberEnergy c = p.σ := by
    rw [Camp.chamberEnergy, Finset.filter_true_of_mem]
    · exact a.tent.total
    · exact fun _ _ => rfl
  simp only [reed, Camp.reed, g, show (T).R _ = 1 from rfl, inv_one]

variable [Nimbus]

theorem sky {j} (hj : (s₀).Active j) :
    p.SkyMatch V₀ response(.sky) response(.tap j 0) ∧
    ∀ i, (s₀).Active i → response(.sky).nu i / p.reed.freq i ≲ₖ[haze] p.k⁻¹ := by
  have f : (Tune.tap j 0).Fits (s₀).board := ⟨hj, .zero⟩
  obtain ⟨m, δ, h, d⟩ := Nimbus.scale a.reach a.cloth _ hj
    (a.sky_stride.pool a.accord) ((a.stride f).pool a.accord)
  refine ⟨m, fun i hi => ?_⟩
  have e := a.detuning f hi
  change _ ≲ₖ[_] 1 at e
  have g : (response(.sky).nu i - δ * response(.tap j 0).nu i) /
      p.reed.freq i ≲ₖ[haze] p.k⁻¹ := d i hi
  rw [sub_div, mul_div_assoc] at g
  kgrow [h, e, g]

variable [DimpleLaw]

theorem notes (f : t.Fits (s₀).board) (g : softTune t) (n : ∀ c v, t ≠ .tap c v) :
    p.reed.notes s₀ t response(t) := by
  obtain ⟨s, m⟩ := a.resolve f
  cases t with
  | hush => exact a.licensed.notes_hush s _
  | tap => exact (n _ _ rfl).elim
  | odd => exact Camp.notes_odd a.accord.toLayout f s m (fun _ => a.factor _)
  | sky =>
    constructor
    · intro i hi
      have h := (a.sky hi).2 _ hi
      change _ ≲ₖ[haze] 1
      have k : K.sqrt K.logSize ≲ₖ[haze] K.sqrt p.Λ := by
        kgrow [a.reach.Λ_pos, a.reach.Λ_same]
      kgrow [k.trans a.reach.left, h]
    · intro i _ k
      rw [m.parity.geo rfl]
      simp
  | shove =>
    constructor
    · intro i hi
      change High 0 _
      kgrow [a.detuning f hi, fare_high g]
    · intro i _ k
      rw [m.parity.geo rfl]
      simp

theorem probe (f : t.Fits (s₀).board) (g : softTune t) :
    p.Probe s₀ t response(t) := by
  obtain ⟨s, m⟩ := a.resolve f
  have d := a.stride f
  exact {
    off h := (m.twist.off ((a.accord.play _).not.mp h)).1
    harm := m.twist.harm
    tangent i j ψ := by
      by_cases h : (T).Play i
      · rw [a.accord.u h]; exact m.across i h j ψ
      · rw [(m.twist.off h).2.2.1]; simp
    band i _ := m.band i
    calm := d.calm a.accord rfl s (fare_bound g)
    shove e := by
      subst t
      exact ⟨_, fare_high g, d.calm a.accord rfl s KBound.rfl⟩
    hush e := by subst t; exact a.licensed.quiet s
    tap e := by
      subst t
      exact ⟨m.parity.geo rfl, fun _ hi =>
        tap_estimate a.reach f.2 a.toShowcase f.1 hi a.cloth.light⟩
    notes := a.notes f g
  }

theorem finale [TrapTheory] [OperaTheory] : p.Finale W frm χ where
  tip := tip a.reach a.cloth.light a.toShowcase
  probe _ := a.probe
  sky _ hi := (a.sky hi).1
  broad hi := (a.licensed.activation rfl hi).1
  spill hi := (a.licensed.activation rfl hi).2

end Pier

theorem stagesProvider [Nimbus] [DimpleLaw] [TrapTheory] [OperaTheory] : Stages :=
  OrdinaryTheory.assemble
    tap_ok
    (fun r h => ⟨_, echo r h⟩)
    (fun r g a => Pier.finale ⟨a, r, g⟩)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Mem.Reel.Harbor.stagesProvider

end Harbor

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Reel
