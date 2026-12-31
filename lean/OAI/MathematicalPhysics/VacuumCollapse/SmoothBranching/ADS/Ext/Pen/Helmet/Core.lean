module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Chain
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkBuilt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BAxisButtonTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.KSlotCopper
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Snap.SpotPair

/-!
# Prisms

Internal to the construction of a grammar for the ordinary pen
(ADS bchirp, especially the phases and ruling integration;
breact tiled patches). Here we set up our basic
sheet classes. We require an aperture constraint plus representation
as a pure hard clock character times a previously provided waveform
on the slot; we also include mask slots (frequency zero). These are
needed at an intermediate stage with an active ticket.

* First, the slot representations (`Stamp`). With the aperture
  condition in both coordinate systems, the stamp *recovers* its
  waveform: it coincides with the readable `clay`. Conversely the
  clay reproduces the field, by a branch sum (`beam`). In particular,
  we recover liftability of the fields.
* Thus membership boils down to explicit pullback tests; we use
  normality in the hull formalism to get stability.
* Stamp rigidity gives clock properties directly. Specifically,
  it allows changes of clock shifts including the earlier irrelevant
  ones (via the passive clock parameters), and the spots fit
  modulo periods (we drop the tile test altogether if not tiled).
* We can multiply, adding the hard labels, going down to mask
  in case of cancellation. Also multiply by the thermal grammar
  (through tile but not mask) at a lower ticket, and increase
  tickets.
* We make selectors at a wing or a lane; combined with hard
  harmonics, we get finite aperture decomposition even with hulls.
* Two criteria for generating new waves from formulas at all
  matching spots: seeding and ringing. These use the gilt and
  copper action; note that the ring, while nonlocal, only depends
  on a channel of the ruling (`Pass`), where stamps apply as well.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Helmet

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open DSL ZoomCalc Copper
open Score (Cases Board)

variable [Zoom] {t : Tune} {σ β ρ : Type} {s : Staff}

def scene (r : Rig t σ β ρ s) (o : Setup t σ β ρ s) : Tile.Scene β ρ :=
  ⟨o.gear, fun b v => (r.snap (b, v)).stave, fun b v => o.mast (b, v)⟩

/-- Desk inputs are referred to throughout the construction. -/
structure Desk (t : Tune) (σ β ρ : Type) (s : Staff) where
  r : Rig t σ β ρ s
  o : Setup t σ β ρ s
  B : Board t σ β ρ
  J : B.Page
  c : Rack r B
  sound : r.Sound o B
  ok : B.OK
  post : B.At (Set.Iic r.seat.packet) J
  holds : B.Holds o.book J
  input : (scene r o).Input r.seat (r.key.w 0) B.D
    (B.earlier (Set.Iio r.seat.packet)) J o.offset (J 0).base (fun b v => (r.snap (b, v)).nom)
  output : (scene r o).Output r.seat (r.key.w 0) B.D (B.earlier (Set.Iio r.seat.packet)) J o.offset
  furn : Furnace r o B J (scene r o) c

namespace Desk

variable (D : Desk t σ β ρ s)

abbrev S := scene D.r D.o
abbrev k := D.r.key
abbrev p := D.r.seat
abbrev snap := D.r.snap

abbrev Tk := Ticket t.Color D.B.cap
abbrev Gate := Copper.Gate D.r D.B
abbrev T : D.B.Page := fun q => D.S.heat D.p (D.o.offset q) (D.J q)

local notation "Prof" => Copper.Profile t β ρ
local notation "Sheets" => Sheet β t.key ρ
local notation "Clk" => Clocks t.key

/-! ## Stamp -/

/-- Wildcards on all clocks through this packet. -/
def Tail (θ ψ : Clk) : Prop := ∀ j, D.p.tile < j → θ j = ψ j

/-- Compatible clocks, with tile reading arbitrary if untiled. -/
structure Wild (e : Bool) (a : Cases β ρ) (θ : Clk) (x : Spot) : Prop where
  tile : D.o.gear.tiled = true → IntK (θ D.p.tile 0 - (D.snap a).clkT e x)
  mask : IntK (θ D.p.mask 0 - (D.snap a).clkM e x)

/-- The character factor. -/
def hue : Address s → Clk → KC
  | .hard _ _ h, θ => waveZ h.band (θ D.p.hard)
  | .mask _, _ => 1

/-- A representation. The quantification over clock shifts is
intentional, including over the slower tile clock when untiled. -/
def Stamp (I : Address s) (y : Sheets) (f : Prof) : Prop :=
  ∀ ⦃a θ ψ x⦄, D.Tail θ ψ → D.Wild I.wing a θ x → On D.r I a x →
    y.slice a (θ, (D.snap a).hit I.wing x) = D.hue I θ * f.see a ψ x

/-- Elementary waves at a gate. -/
structure Prism (q : D.Tk) (d : MI σ) (I : Address s) (y : Sheets) : Prop where
  gate : D.Gate q d I
  lit : I.Lit D.r y
  repr : ∃ f, D.c.wave q d I f ∧ D.Stamp I y f

theorem hue_ne (I θ) : D.hue I θ ≠ 0 := by
  cases I
  · simp only [hue]; exact waveZ_ne_zero _ _
  · exact one_ne_zero

theorem built [Finite ρ] (a) : (D.snap a).Built D.k D.o.gear :=
  (D.sound.prepared a.1).built a.2

theorem family [Finite ρ] [SpotTheory] (b) :
    Snap.SpotFamily D.k D.o.gear (fun v => D.snap (b, v)) :=
  (D.sound.prepared b).spotFamily

theorem spot [Finite ρ] [SpotTheory] (a) : (D.snap a).SpotAPI D.k D.o.gear :=
  (D.built a).spotAPI

variable {D}
variable {I I' : Address s} {q q' : D.Tk} {d d' : MI σ}
  {e : Bool} {i : s.Lane} {ℓ : Label} {y y' : Sheet β t.key ρ} {f : Copper.Profile t β ρ}
  {a : Cases β ρ} {θ θ' ψ : Clocks t.key} {x x' : Spot}

theorem Tail.refl (D : Desk t σ β ρ s) (θ) : D.Tail θ θ := fun _ _ => rfl
theorem Tail.symm (h : D.Tail θ ψ) : D.Tail ψ θ := fun j hj => (h j hj).symm
theorem Tail.trans (h : D.Tail θ θ') (g : D.Tail θ' ψ) : D.Tail θ ψ :=
  fun j hj => (h j hj).trans (g j hj)

theorem Tail.update {j} (h : D.Tail θ ψ) (hj : j ≤ D.p.tile) (u) :
    D.Tail (Function.update θ j u) ψ := fun k hk => by
  rw [Function.update_of_ne (hj.trans_lt hk).ne', h k hk]

theorem wild_of_fit (hf : I.Fit D.r a θ x) : D.Wild I.wing a θ x :=
  ⟨fun _ => hf.tile, hf.mask⟩

variable [Finite ρ]

theorem Wild.adjust (hw : D.Wild e a θ x) :
    ∃ x', (D.snap a).SpotPair x x' ∧ IntK (θ D.p.tile 0 - (D.snap a).clkT e x') := by
  cases ht : D.o.gear.tiled
  · let ct := θ D.p.tile 0
    let z := Wing.sign e * ct + ((D.snap a).wing e).theta x.l
    refine ⟨(z, x.a, x.t), ⟨rfl, rfl, Or.inr ⟨((D.built a).legal.tiled.trans ht),
      fun e => ((D.built a).legal.wing e).plain ht⟩⟩, ?_⟩
    change IntK (ct - Wing.sign e * (_ + _ - ((D.snap a).wing e).theta x.l))
    rw [add_sub_cancel_right]
    cases e <;> simp [Wing.sign, IntK.zero]
  · exact ⟨x, .refl .., hw.tile ht⟩

theorem Wild.adjust_on (hw : D.Wild I.wing a θ x) (ho : On D.r I a x) :
    ∃ x', (D.snap a).SpotPair x x' ∧ I.Fit D.r a θ x' := by
  obtain ⟨z, hz, ht⟩ := hw.adjust
  refine ⟨z, hz, ht, hz.clkM _ ▸ hw.mask, ?_⟩
  cases I
  · exact (hz.live _ _).mp ho
  · exact (hz.face _).mp ho

variable [SpotTheory]

theorem Wild.on_of_lit (hw : D.Wild I.wing a θ x)
    (hl : ((D.snap a).wing I.wing).Lit x.a)
    (hy : I.Lit D.r y)
    (hne : y.slice a (θ, (D.snap a).hit I.wing x) ≠ 0) :
    On D.r I a x := by
  obtain ⟨z, hz, ht⟩ := hw.adjust
  rw [hz.a] at hl
  cases I
  · exact (hz.live ..).mpr (((D.spot a).live_iff hl
      ⟨hz.hit _, ht, hz.clkM _ ▸ hw.mask⟩ _).mpr (hy _ _ _ hne))
  · exact (hz.face ..).mpr (((D.spot a).face_iff hl (hz.hit _) ht).mpr (hy _ _ _ hne))

theorem Stamp.on_lit (hs : D.Stamp I y f)
    (g : D.Gate q d I) (hy : I.Lit D.r y) (hf : D.c.wave q d I f)
    (ht : D.Tail θ ψ) (hw : D.Wild I.wing a θ x)
    (hl : ((D.snap a).wing I.wing).Lit x.a) :
    y.slice a (θ, (D.snap a).hit I.wing x) = D.hue I θ * f.see a ψ x := by
  by_cases ho : On D.r I a x
  · exact hs ht hw ho
  · rw [not_ne_iff.mp (mt (hw.on_of_lit hl hy) ho),
      not_ne_iff.mp (mt ((D.furn.station g).lit hf a ψ x) ho), mul_zero]

-- We keep instance parameters uniform in these internal lemmas.

set_option linter.unusedSectionVars false

theorem bright_flare {n : ℕ} {u : K} (h : flare n u ≠ 0) : Stave.Bright u := by
  refine ⟨1 / 2 ^ (n+1), by positivity, ?_⟩
  rw [map_div₀, map_pow, map_ofNat, map_one]
  rw [div_le_iff₀' (by positivity)]
  by_contra! hh
  apply h
  rw [flare, K.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hh.le)]
  norm_cast

private theorem flare_one : flare 1 1 = 1 := by
  rw [flare, K.smoothTransition.one_of_one_le (by norm_num)]
  norm_cast

variable (D)

/-! ## Retrieving the waveform -/

def set (θ : Clk) (ct cm : K) : Clk :=
  Function.update (Function.update θ D.p.tile (Clock.flat ct)) D.p.mask (Clock.flat cm)

theorem set_tile (θ ct cm) : D.set θ ct cm D.p.tile = Clock.flat ct := by
  rw [set, Function.update_of_ne D.p.mask_lt_tile.ne', Function.update_self]

theorem set_mask (θ ct cm) : D.set θ ct cm D.p.mask = Clock.flat cm :=
  Function.update_self ..

theorem set_hard (θ ct cm) : D.set θ ct cm D.p.hard = θ D.p.hard := by
  rw [set, Function.update_of_ne D.p.hard_lt_mask.ne,
    Function.update_of_ne D.p.hard_lt_tile.ne]

theorem set_tail (θ ct cm) : D.Tail (D.set θ ct cm) θ :=
  ((Tail.refl D θ).update le_rfl _).update D.p.mask_lt_tile.le _

def unset (e : Bool) (a : Cases β ρ) (θ : Clk) (x : Spot) : Clk :=
  D.set (Function.update θ D.p.hard 0) ((D.snap a).clkT e x) ((D.snap a).clkM e x)

theorem unset_tail (e a θ x) : D.Tail (D.unset e a θ x) θ :=
  (D.set_tail _ _ _ |>.trans ((Tail.refl D θ).update D.p.hard_lt_tile.le _))

theorem unset_wild (e a θ x) : D.Wild e a (D.unset e a θ x) x := by
  constructor <;> simp [unset, D.set_tile, D.set_mask, Clock.flat, IntK.zero]

theorem unset_hard (e a θ x) : D.unset e a θ x D.p.hard = 0 := by
  rw [unset, D.set_hard, Function.update_self]

theorem unset_hue (I a θ x) : D.hue I (D.unset I.wing a θ x) = 1 := by
  cases I
  · rw [hue, D.unset_hard]; exact waveZ_zero_right _
  · rfl

/-- Physical reading on spots, with light marker. -/
def clay (e : Bool) (y : Sheets) : Prof :=
  mark D.r e * arrange fun a θ x =>
    y.slice a (D.unset e a θ x, (D.snap a).hit e x)

variable {D}

theorem Prism.raw (hy : D.Prism q d I y) :
    D.c.wave q d I (D.clay I.wing y) ∧ D.Stamp I y (D.clay I.wing y) := by
  obtain ⟨w, hw, hs⟩ := hy.repr
  suffices D.clay I.wing y = w from this.symm ▸ And.intro hw hs
  refine Copper.Profile.ext fun a ψ x => ?_
  have ht := D.unset_tail I.wing a ψ x
  have hu := D.unset_wild I.wing a ψ x
  change flare 1 (((D.snap a).wing I.wing).chart.light x.a) *
    y.slice a (D.unset I.wing a ψ x, (D.snap a).hit I.wing x) = _
  by_cases ho : On D.r I a x
  · rw [hs ht hu ho, D.unset_hue, ((D.spot a).face ho.face).light, flare_one, one_mul, one_mul]
  · have hz : w.see a ψ x = 0 := not_ne_iff.mp (mt ((D.furn.station hy.gate).lit hw a ψ x) ho)
    rw [hz, mul_eq_zero]
    by_cases hl : ((D.snap a).wing I.wing).Lit x.a
    · exact Or.inr <| not_ne_iff.mp (mt (hu.on_of_lit hl hy.lit) ho)
    · exact Or.inl <| not_ne_iff.mp fun hn => hl (bright_flare hn)

theorem Prism.wave (hy : D.Prism q d I y) : D.c.wave q d I (D.clay I.wing y) := hy.raw.1

theorem Prism.stamp (hy : D.Prism q d I y) : D.Stamp I y (D.clay I.wing y) := hy.raw.2

theorem Prism.station (hy : D.Prism q d I y) :
    Station D.r D.o D.B D.J q d I (D.c.wave q d I) (D.c.gilt I) :=
  D.furn.station hy.gate

theorem Prism.on_face (hy : D.Prism q d I y)
    (ht : D.Tail θ ψ) (hw : D.Wild I.wing a θ x)
    (ho : (D.snap a).face I.wing x) :
    y.slice a (θ, (D.snap a).hit I.wing x) = D.hue I θ * (D.clay I.wing y).see a ψ x :=
  hy.stamp.on_lit hy.gate hy.lit hy.wave ht hw ((D.spot a).face ho).lit

/-! ## Broadcasting from spot readings -/

variable (D)

/-- Spot to use at a pickup. -/
def dial (a : Cases β ρ) (θ : Clk) (e : Bool) (z : K) (w : Coord K) : Spot :=
  (D.snap a).setMask e (z, w, 0) (θ D.p.mask 0)

/-- Broadcast from charts. -/
def radio (F : Bool → Prof) (a : Cases β ρ) (θ : Clk) (u : K4) : KC :=
  (D.snap a).stave.sound (θ D.p.tile 0) (fun e z w =>
    ((D.snap a).stave.gate e z w : KC) • (F e).see a θ (D.dial a θ e z w)) u

def beam (F : Bool → Prof) : Sheets :=
  fun b v => D.radio F (b, v.2.1) v.1 v.2.2

variable {D} [Stave.ShadeTheory] {u : K4}

theorem dial_mask (D : Desk t σ β ρ s) (a) (θ : Clk) (e z w) :
    IntK (θ D.p.mask 0 - (D.snap a).clkM e (D.dial a θ e z w)) := by
  rw [dial, Snap.clkM_setMask, sub_self]
  exact .zero

theorem beam_at {F : Bool → Prof} {v}
    (hm : (D.snap a).maskFoot e u (θ D.p.tile 0))
    (hv : ∀ x, (Address.mask e).Fit D.r a θ x → u = (D.snap a).hit e x →
      (F e).see a θ x = v) :
    (D.beam F).slice a (θ, u) = v := by
  obtain ⟨x, rfl, hx, ho⟩ := hm
  exact (D.spot a).rich.sound_gate (fun _ => (D.built a).mast)
    (u := fun e z w => (F e).see a θ (D.dial a θ e z w))
    ⟨ho, hx⟩ (fun z w h hw => hv (D.dial a θ e z w)
      ⟨h.leaf, D.dial_mask .., h.face⟩ hw.symm)

theorem beam_zero {F : Bool → Prof}
    (hv : ∀ e x, (D.snap a).fit e u (θ D.p.tile 0) (θ D.p.mask 0) x →
      (F e).see a θ x = 0) :
    (D.beam F).slice a (θ, u) = 0 := by
  refine (D.spot a).rich.sound_zero
    (u := fun e z w => ((D.snap a).stave.gate e z w : KC) • (F e).see a θ (D.dial a θ e z w)) ?_
  intro e z w hl _ hw
  rw [hv e (D.dial a θ e z w) ⟨hw.symm, hl, D.dial_mask ..⟩, smul_zero]

theorem sheets_eq (h : ∀ a θ u, y.slice a (θ, u) = y'.slice a (θ, u)) :
    y = y' :=
  funext fun b => funext fun v => h (b, v.2.1) v.1 v.2.2

theorem foot (hy : I.Lit D.r y) (hne : y.slice a (θ, u) ≠ 0) :
    (D.snap a).maskFoot I.wing u (θ D.p.tile 0) := by
  obtain ⟨x, hx, rfl⟩ := hy.fit hne
  exact ⟨x, rfl, hx.tile, On.face hx.face⟩

def tint (D : Desk t σ β ρ s) (I : Address s) : Sheets :=
  fun _ v => D.hue I v.1

theorem Prism.broadcast (hy : D.Prism q d I y) :
    y = D.tint I * D.beam (Pi.single I.wing (D.clay I.wing y)) := by
  refine sheets_eq fun a θ u => ?_
  change _ = D.hue I θ * (D.beam (Pi.single I.wing (D.clay I.wing y))).slice a (θ, u)
  by_cases hm : (D.snap a).maskFoot I.wing u (θ D.p.tile 0)
  · rw [mul_comm, ← div_eq_iff (D.hue_ne I θ)]
    symm
    refine beam_at hm ?_
    rintro x hx rfl
    rw [Pi.single_eq_same]
    symm
    rw [div_eq_iff (D.hue_ne I θ), mul_comm]
    exact hy.on_face (Tail.refl D θ) (wild_of_fit (I := .mask _) hx) hx.face
  · rw [not_ne_iff.mp (mt (foot hy.lit) hm), beam_zero, mul_zero]
    intro e x hx
    by_cases he : e = I.wing
    · subst e; rw [Pi.single_eq_same]
      by_contra hn
      exact hm ⟨x, hx.1, hx.2.1, (hy.station.lit hy.wave _ _ _ hn).face⟩
    · rw [Pi.single_eq_of_ne he]; rfl

/-! ## Liftability -/

variable (D) [Axis.ButtonTheory]
local notation "Param" => Clk × (ρ → K)
local notation "Aux" => (Clk × (ρ → K)) × K × Coord K

theorem lifts_dial (b : β) (e : Bool) :
    Lifts (fun z : (Aux) => D.dial (b, z.1.2) z.1.1 e z.2.1 z.2.2) := by
  have id : Lifts (fun z : (Aux) => z) := LiftsOn.id
  have h := (id.fst.snd.pair (id.snd.fst.pair (id.snd.snd.pair (.const (0 : K))))).post
    ((D.family b).lifts.clkM e)
  have hn := h.neg
  simp only [Snap.clkM, Spot.t, zero_sub, neg_neg] at hn
  have hh := id.snd.fst.pair (id.snd.snd.pair (((id.fst.fst.apply D.p.mask).apply 0).add hn))
  exact hh

theorem good_beam {F : Bool → Prof} (hf : ∀ e, Hull.Good (F e)) : Hull.Good (D.beam F) := by
  intro b
  let U (z : (Param)) (e : Bool) (t : K) (a : Coord K) : KC :=
    ((D.snap (b, z.2)).stave.gate e t a : KC) *
      (F e).see (b, z.2) z.1 (D.dial (b, z.2) z.1 e t a)
  have hu (e) : Lifts (fun z : (Aux) => U z.1 e z.2.1 z.2.2) := by
    have i : Lifts (fun z : (Aux) => z) := LiftsOn.id
    have hg := (i.snd.fst.pair (i.fst.snd.pair i.snd.snd)).post
      ((D.sound.good b).stave.gate_joint e).lifts
    have h := hg.ofK.mul ((i.fst.fst.pair (i.fst.snd.pair (D.lifts_dial b e))).post (hf e b))
    exact h
  have p : Lifts (fun z : (Param) => z) := LiftsOn.id
  have ht : Stave.Tonic Set.univ (fun z : (Param) => (D.snap (b, z.2)).stave) :=
    (D.sound.good b).stave.tonic_family p.snd (fun _ _ => rfl)
  have hr := ht.lifts_sound ((p.fst.apply D.p.tile).apply 0) (u := U) hu
  have i : Lifts (fun z : Site t.key ρ => z) := LiftsOn.id
  have h := ((i.fst.pair i.snd.fst).pair i.snd.snd).post hr
  exact h

theorem lifts_hue (I) : Lifts (D.hue I) := by
  cases I with
  | hard e i ℓ =>
    have h : Lifts (fun z : Clk => z) := LiftsOn.id
    have w := (LiftsOn.pairZ (.const ℓ.band) (h.apply D.p.hard)).wave
    exact w
  | mask => exact LiftsOn.const _

theorem tint_good (I) : Hull.Good (D.tint I) := by
  intro b
  have i : Lifts (fun z : Site t.key ρ => z) := LiftsOn.id
  have h := i.fst.post (D.lifts_hue I)
  exact h

variable {D}

theorem Prism.good (hy : D.Prism q d I y) : Hull.Good y := by
  rw [hy.broadcast]
  refine fun b => (D.tint_good I b).mul (D.good_beam (F := Pi.single I.wing _) ?_ b)
  intro e
  by_cases he : e = I.wing
  · rw [he, Pi.single_eq_same]
    exact hy.station.stable.good hy.wave
  · rw [Pi.single_eq_of_ne he]
    exact fun _ => LiftsOn.const _

variable (D)
local notation "Src" => Clk × (ρ → K) × Spot

theorem mark_good (e) : Hull.Good (mark D.r e) := by
  intro b
  have i : Lifts (fun z : (Src) => z) := LiftsOn.id
  have h := (i.snd.fst.pair i.snd.snd.snd.fst).post
    ((D.sound.good b).stave.wing e).chart.light.lifts
  have w := ((LiftsOn.mul (.const (2 ^ (1+1))) h).sub (.const 1)).smoothTransition.ofK
  exact w

theorem lifts_unset (b : β) (e : Bool) :
    Lifts (fun z : (Src) => D.unset e (b, z.2.1) z.1 z.2.2) := by
  have i : Lifts (fun z : (Src) => z) := LiftsOn.id
  unfold unset set
  apply liftsOn_update
  · apply liftsOn_update
    · exact liftsOn_update i.fst (.const _)
    · apply LiftsOn.pi
      intro _
      have h := i.snd.post ((D.family b).lifts.clkT e)
      exact h
  · apply LiftsOn.pi
    intro _
    have h := i.snd.post ((D.family b).lifts.clkM e)
    exact h

variable [HullTheory]

theorem normal_clay (e) : Hull.IsNormal (D.clay e) := by
  let g (b : β) (z : (Src)) := (D.unset e (b, z.2.1) z.1 z.2.2, z.2.1,
    (D.snap (b, z.2.1)).hit e z.2.2)
  have gp (b) : Lifts (g b) := by
    have i : Lifts (fun z : (Src) => z) := LiftsOn.id
    exact (D.lifts_unset b e).pair (i.snd.fst.pair (i.snd.post ((D.family b).lifts.hit e)))
  have h := (Hull.normal_mul (D.mark_good e)).seq (Hull.normal_pull id gp)
  exact h

/-! ## Stability -/

def Home (I : Address s) (a : Cases β ρ) (θ : Clk) (u : K4) : Prop :=
  ∃ x, I.Fit D.r a θ x ∧ u = (D.snap a).hit I.wing x

theorem lit_iff : I.Lit D.r y ↔ ∀ a θ u, ¬D.Home I a θ u → y.slice a (θ, u) = 0 := by
  constructor
  · exact fun h _ _ _ hn => not_ne_iff.mp fun he => hn (h.fit he)
  · intro h
    have p (a θ u) (he : y.slice a (θ, u) ≠ 0) : D.Home I a θ u :=
      not_not.mp fun hn => he (h a θ u hn)
    cases I <;> intro a θ u he <;> obtain ⟨x, hx, hxu⟩ := p a θ u he
    · exact ⟨x, ⟨hxu, hx.tile, hx.mask⟩, hx.face⟩
    · exact ⟨x, hxu, hx.tile, hx.face⟩

private theorem stable_lit (I : Address s) :
    Hull.Stable (fun y => Hull.Good y ∧ I.Lit D.r y) := by
  simp only [D.lit_iff]
  iterate 4
    apply Hull.stable_good.forall_of_and
    intro _
  rename_i a θ u _
  exact Hull.stable_zeroAt a.1 (θ, a.2, u)

private theorem stable_stamp (I) :
    Hull.Stable (fun y => Hull.Good y ∧ D.Stamp I y (D.clay I.wing y)) := by
  unfold Stamp
  iterate 7
    apply Hull.stable_good.forall_of_and
    intro _
  rename_i a θ ψ x _ _ _
  have t := Hull.normal_pull (fun _ : Unit => a.1) (fun _ =>
    LiftsOn.const (A := K) (θ, a.2, (D.snap a).hit I.wing x))
  have p := Hull.normal_pull (fun _ : Unit => a.1) (fun _ =>
    LiftsOn.const (A := K) (ψ, a.2, x))
  have h : Hull.Good (fun (_ : Unit) (_ : K) => D.hue I θ) := fun _ => LiftsOn.const _
  have u := (Hull.normal_mul h).seq (p.seq (D.normal_clay I.wing))
  refine (Hull.stable_good.comap_eq t u).congr fun y => and_congr Iff.rfl ⟨?_, ?_⟩
  · exact fun h => congrFun (congrFun h ()) 0
  · exact fun h => funext fun _ => funext fun _ => h

variable {D}

theorem stable (g : D.Gate q d I) : Hull.Stable (D.Prism q d I) := by
  have h := Hull.stable_good.comap (D.furn.station g).stable (D.normal_clay I.wing)
  refine (((D.stable_lit I).and h).and (D.stable_stamp I)).congr fun y => ⟨?_, ?_⟩
  · rintro ⟨⟨⟨-, hl⟩, -, hw⟩, -, hs⟩
    exact ⟨g, hl, _, hw, hs⟩
  · exact fun hy => ⟨⟨⟨hy.good, hy.lit⟩, hy.good, hy.wave⟩, hy.good, hy.stamp⟩

/-! ## Clock compatibility -/

structure Compat (D : Desk t σ β ρ s) (θ ψ : Clk) : Prop where
  tail : D.Tail θ ψ
  tile : D.o.gear.tiled = true → IntK (θ D.p.tile 0 - ψ D.p.tile 0)
  mask : IntK (θ D.p.mask 0 - ψ D.p.mask 0)

theorem Compat.symm (h : D.Compat θ ψ) : D.Compat ψ θ :=
  ⟨h.tail.symm, fun ht => by simpa only [neg_sub] using (h.tile ht).neg, by simpa only [neg_sub] using h.mask.neg⟩

theorem Compat.wild (h : D.Compat θ ψ) (hw : D.Wild e a ψ x) : D.Wild e a θ x :=
  ⟨fun ht => by simpa only [sub_add_sub_cancel] using (h.tile ht).add (hw.tile ht),
    by simpa only [sub_add_sub_cancel] using h.mask.add hw.mask⟩

namespace Prism

private theorem cross' (hy : D.Prism q d I y) (h : D.Compat θ ψ)
    (hne : y.slice a (θ, u) ≠ 0) :
    D.hue I ψ * y.slice a (θ, u) = D.hue I θ * y.slice a (ψ, u) := by
  obtain ⟨x, hx, rfl⟩ := hy.lit.fit hne
  have hw := wild_of_fit hx
  rw [hy.stamp h.tail hw hx.face, hy.stamp (Tail.refl D ψ) (h.symm.wild hw) hx.face,
    mul_left_comm]

theorem cross (hy : D.Prism q d I y) (h : D.Compat θ ψ) (a u) :
    D.hue I ψ * y.slice a (θ, u) = D.hue I θ * y.slice a (ψ, u) := by
  by_cases hn : y.slice a (θ, u) = 0
  case neg => exact hy.cross' h hn
  by_cases hp : y.slice a (ψ, u) = 0
  case neg => exact (hy.cross' h.symm hp).symm
  simp [hn, hp]

theorem eq_slice (hy : D.Prism q d I y) (h : D.Compat θ ψ)
    (he : D.hue I θ = D.hue I ψ) (a u) :
    y.slice a (θ, u) = y.slice a (ψ, u) :=
  mul_left_cancel₀ (D.hue_ne I θ) (by rw [he, hy.cross h, he])

theorem eq_stamp (hy : D.Prism q d I y) (h : D.Compat θ ψ)
    (he : θ D.p.hard = ψ D.p.hard) (a u) :
    y.slice a (θ, u) = y.slice a (ψ, u) :=
  hy.eq_slice h (by cases I <;> simp only [hue, he]) a u

theorem tile_update (hy : D.Prism q d I y) (a) (θ : Clk) (v : Clock (t.key D.p.tile))
    (h : D.o.gear.tiled = true → IntK (v 0 - θ D.p.tile 0)) (u) :
    y.slice a (Function.update θ D.p.tile v, u) = y.slice a (θ, u) := by
  refine hy.eq_stamp ⟨(Tail.refl D θ).update le_rfl _, ?_, ?_⟩ ?_ a u
  · rwa [Function.update_self]
  · rw [Function.update_of_ne D.p.mask_lt_tile.ne, sub_self]; exact .zero
  · exact Function.update_of_ne D.p.hard_lt_tile.ne ..

theorem mask_update (hy : D.Prism q d I y) (a) (θ : Clk) (v : Clock (t.key D.p.mask))
    (h : IntK (v 0 - θ D.p.mask 0)) (u) :
    y.slice a (Function.update θ D.p.mask v, u) = y.slice a (θ, u) := by
  refine hy.eq_stamp ⟨(Tail.refl D θ).update D.p.mask_lt_tile.le _, ?_, ?_⟩ ?_ a u
  · rw [Function.update_of_ne D.p.mask_lt_tile.ne', sub_self]; exact fun _ => .zero
  · rwa [Function.update_self]
  · exact Function.update_of_ne D.p.hard_lt_mask.ne ..

theorem repeats (hy : D.Prism q d I y) : D.r.Repeats y := by
  intro a θ u v z hz
  have h : IntK ((v+z) 0 - Function.update θ D.p.mask v D.p.mask 0) := by
    rw [Function.update_self, Pi.add_apply, add_sub_cancel_left]
    exact cartInt_k.mp (cartInt_pi.mp hz 0)
  have he := hy.mask_update a _ (v+z) h u
  rw [Function.update_idem] at he
  exact he

theorem wrap (hy : D.Prism q d I y) : D.S.Wrap D.p y where
  cyclic := by
    rintro b ⟨θ, w, u⟩ (v : Clock (t.key D.p.tile)) (z : Clock (t.key D.p.tile)) hz
    have h : IntK ((v+z) 0 - Function.update θ D.p.tile v D.p.tile 0) := by
      rw [Function.update_self, Pi.add_apply, add_sub_cancel_left]
      exact cartInt_k.mp (cartInt_pi.mp hz 0)
    have he := hy.tile_update (b, w) _ (v+z) (fun _ => h) u
    rw [Function.update_idem] at he
    exact he
  skip := by
    rintro ht b θ v ⟨w, u⟩
    exact hy.tile_update (b, w) θ v (fun h => Bool.noConfusion (ht.symm.trans h)) u

private theorem compat_update {j} (hj : j < D.p.mask) (θ z) :
    D.Compat (Function.update θ j z) θ := by
  have h := hj.trans D.p.mask_lt_tile
  refine ⟨(Tail.refl D θ).update h.le _, ?_, ?_⟩
  · rw [Function.update_of_ne h.ne', sub_self]; exact fun _ => .zero
  · rw [Function.update_of_ne hj.ne', sub_self]; exact .zero

theorem free (hy : D.Prism q d I y) (b) : Clocks.Free (Set.Iio (I.axis D.r)) (y b) := by
  rintro j hj θ v ⟨w, u⟩
  cases I
  · change j < D.p.hard at hj
    exact hy.eq_stamp (compat_update (hj.trans D.p.hard_lt_mask) ..)
      (Function.update_of_ne hj.ne' ..) (b, w) u
  · exact hy.eq_slice (compat_update hj ..) rfl (b, w) u

set_option backward.isDefEq.respectTransparency.types false in
theorem note (hy : D.Prism q d (.hard e i ℓ) y) : D.r.Note ℓ y := by
  intro a θ v u
  let p := Function.update θ D.p.hard 0
  have h := hy.cross (compat_update D.p.hard_lt_mask p v) a u
  unfold p at h
  rw [Function.update_idem, hue, hue, Function.update_self, Function.update_self] at h
  erw [waveZ_zero_right, one_mul] at h
  exact h

end Prism

section

variable [IntegrationTheory]

theorem band_orthog (hℓ : ℓ ≠ 0) (c : KC) :
    ∫ᶻ v, waveZ ℓ.band v * c ∂unitZ = 0 := by
  obtain ⟨x, hx⟩ := exists_waveZ_neg_one (mt Label.band_eq_zero.mp hℓ)
  have fper : PeriodicZ (fun v => waveZ ℓ.band v * c) := by
    intro v w hw
    dsimp only
    rw [periodicZ_waveZ ℓ.whole_band v w hw]
  have lift : Lifts (waveZ ℓ.band) := (LiftsOn.pairZ (.const ℓ.band) .id).wave
  have h := unitZ_translate x fper (lift.mul (.const _))
  simp only [waveZ_add_right, hx, mul_neg_one, neg_mul, integralZ_neg] at h
  exact neg_eq_self.mp h

theorem only_of_note (hℓ : ℓ ≠ 0) (hn : D.r.Note ℓ y)
    (hf : ∀ b, Clocks.Free (Set.Iio D.p.hard) (y b)) (e i) :
    (Address.hard e i ℓ).Only D.r y := by
  refine fun b => ⟨hf b, funext ?_⟩
  rintro ⟨θ, w, u⟩
  let F := Clocks.focus D.p.hard (y.slice (b, w)) θ
  change ∫ᶻ v : Clock (Fin 23), F (v, u) ∂unitZ = 0
  rw [← band_orthog hℓ (F (0, u))]
  exact integralZ_congr fun v _ => hn (b, w) θ v u

theorem Prism.only (hy : D.Prism q d (.hard e i ℓ) y) : (Address.hard e i ℓ).Only D.r y :=
  only_of_note hy.gate.license.1 hy.note hy.free e i

end

/-! ## Product and lower tickets -/

set_option backward.isDefEq.respectTransparency.types false in
theorem hue_merge {I''} (m : Merge I I' I'') (θ) :
    D.hue I'' θ = D.hue I θ * D.hue I' θ := by
  cases m with
  | mask => rw [show D.hue (.mask _) θ = 1 by rfl, mul_one]
  | hard => simp only [hue, Label.band_add, waveZ_add_left]
  | cancel _ _ he => rw [hue, hue, hue, ← waveZ_add_left, ← Label.band_add, he,
      Label.band_zero, waveZ_zero_left]

theorem Prism.mul {I''} (hy : D.Prism q d I y) (hy' : D.Prism q d' I' y')
    (hd : d + d' ∈ D.B.D) (m : Merge I I' I'') :
    D.Prism q (d+d') I'' (y*y') := by
  refine ⟨hy.gate.add hy'.gate hd m, D.lit_iff.mpr ?_, _,
    D.furn.mul hy.gate hy'.gate hd m hy.wave hy'.wave, ?_⟩
  · intro a θ u hn
    change y.slice a (θ, u) * _ = 0
    refine mul_eq_zero.mpr (Or.inl ((D.lit_iff.mp hy.lit) a θ u ?_))
    rintro ⟨x, hx, rfl⟩
    exact hn ⟨x, ⟨by rw [m.wing]; exact hx.tile, by rw [m.wing]; exact hx.mask,
      (m.follow hx.face).2⟩, by rw [m.wing]⟩
  · intro a θ ψ x ht hw ho
    have hf := ho.face
    have hw' : D.Wild I'.wing a θ x := by rw [m.wing_right, ← m.wing]; exact hw
    rw [m.wing] at hw hf ⊢
    change y.slice a _ * y'.slice a _ = _
    rw [hy.on_face ht hw hf]
    have h := hy'.on_face ht hw' (m.wing_right.symm ▸ hf)
    rw [see_mul, hue_merge m, mul_mul_mul_comm]
    rw [← h, m.wing_right]

/-- Two clock values with equal tail and compatible tile. -/
theorem tile_same (hf : ∀ b, Clocks.Free (Set.Iio D.p.tile) (y b))
    (hw : D.S.Wrap D.p y)
    (ht : D.Tail θ ψ)
    (hc : D.o.gear.tiled = true → IntK (θ D.p.tile 0 - ψ D.p.tile 0))
    (a u) : y.slice a (θ, u) = y.slice a (ψ, u) := by
  let c := θ D.p.tile
  let z := ψ D.p.tile
  let m := Function.update ψ D.p.tile c
  trans y.slice a (m, u)
  · have h : ∀ j ∉ Set.Iio D.p.tile, θ j = m j := by
      intro j hj
      change ¬ j < D.p.tile at hj
      rcases (le_of_not_gt hj).eq_or_lt with rfl|hlt
      · symm; exact Function.update_self ..
      · unfold m; rw [Function.update_of_ne hlt.ne', ht j hlt]
    exact congrFun ((hf a.1).eq h) (a.2, u)
  cases he : D.o.gear.tiled
  · exact hw.skip he a.1 ψ c (a.2, u)
  · have hz : CartInt (c - z) := cartInt_pi.mpr fun i => cartInt_k.mpr (by
      have r : i = 0 := @Subsingleton.elim (Fin 1) _ i 0
      subst i; exact hc he)
    have h := hw.cyclic a.1 (ψ, a.2, u) z (c-z) hz
    erw [add_sub_cancel] at h
    change y.slice a (m, u) = y.slice a (Function.update ψ D.p.tile (ψ D.p.tile), u) at h
    rwa [Function.update_eq_self] at h

theorem backdrop_at (hf : ∀ b, Clocks.Free (Set.Iio D.p.tile) (y b))
    (hw : D.S.Wrap D.p y) (ht : D.Tail θ ψ) (h : D.Wild e a θ x) :
    y.slice a (θ, (D.snap a).hit e x) = (backdrop D.r e y).see a ψ x :=
  tile_same hf hw (ht.symm.update le_rfl (Clock.flat ((D.snap a).clkT e x))).symm
    (by rw [Function.update_self]; exact h.tile) a _

theorem Prism.mul_left_lit (h : I.Lit D.r y') (y : Sheets) : I.Lit D.r (y*y') :=
  D.lit_iff.mpr fun _ _ _ hu =>
    mul_eq_zero.mpr (.inr (D.lit_iff.mp h _ _ _ hu))

theorem Prism.mul_thermal (h : D.Prism q' d' I y') (hlt : q < q')
    (hd : d ∈ D.B.D) (hy : D.T q d y) (hs : d + d' ∈ D.B.D) :
    D.Prism q' (d+d') I (y*y') := by
  refine ⟨h.gate.mono hs le_add_self, Prism.mul_left_lit h.lit y, _,
    D.furn.mul_thermal h.gate hs hlt hy h.wave, ?_⟩
  intro a θ ψ x ht hw ho
  change y.slice a _ * y'.slice a _ = _
  have he := backdrop_at ((D.output.theory.sound q).free hd hy)
    ((D.output.frame q hd).wrap hy) ht hw
  rw [he, h.stamp ht hw ho, see_mul, mul_left_comm]

theorem Prism.mono (h : D.Prism q d I y) (hle : q ≤ q')
    (ha : q'.Active (D.p.wing I.wing)) :
    D.Prism q' d I y :=
  have g : D.Gate q' d I := ⟨h.gate.degree, ha, h.gate.license⟩
  ⟨g, h.lit, _, D.furn.mono h.gate g hle h.wave, h.stamp⟩

/-! ## Lane selectors -/

variable (D)

/-- Cutouts at a wing and at a lane. -/
def screen (e : Bool) : Sheets :=
  D.beam (fun p => if p = e then 1 else 0)

def comb (i : s.Lane) : Sheets :=
  D.beam fun e => arrange fun a _ x => ((D.snap a).badge e i x).taper

theorem screen_good (e) : Hull.Good (D.screen e) := by
  apply D.good_beam
  intro p; split <;> exact fun _ => LiftsOn.const _

theorem comb_good (i) : Hull.Good (D.comb i) := by
  apply D.good_beam
  intro e b
  have l : Lifts (fun z : (Src) => z) := LiftsOn.id
  have h := (l.snd.post ((D.family b).lifts.taper e i)).ofK
  exact h

variable {D}

private theorem indicator {P : Prop} [Decidable P] {z : Sheets}
    (h : ∀ a θ u, y.slice a (θ, u) ≠ 0 → z.slice a (θ, u) = if P then 1 else 0) :
    z * y = if P then y else 0 := by
  refine sheets_eq fun a θ u => ?_
  change z.slice _ _ * y.slice a (θ, u) = _
  by_cases hn : y.slice a (θ, u) = 0
  · rw [hn, mul_zero]; split; exact hn.symm; rfl
  · rw [h _ _ _ hn]; split; exact one_mul _; exact zero_mul _

theorem screen_mul (hy : I.Lit D.r y) (e) :
    D.screen e * y = if I.wing = e then y else 0 := by
  refine indicator fun a θ u hn => beam_at (foot hy hn) ?_
  intro x _ _
  split <;> rfl

theorem comb_mul (hy : (Address.hard e i ℓ).Lit D.r y) (j) :
    D.comb j * y = if i = j then y else 0 := by
  refine indicator fun a θ u hn => beam_at (foot hy hn) ?_
  intro x hx hu
  have hb := (D.spot a).badge e i x
  have he := hb.taper_one (((D.spot a).live_iff
    ((D.spot a).face (e := e) hx.face).lit
    ⟨hu, hx.tile, hx.mask⟩ i).mpr (hy _ _ _ hn)).2
  change (((D.snap a).badge e j x).taper : KC) = _
  split
  · subst j; rw [he]; norm_cast
  · rename_i h
    have hs := hb.on (by rw [he]; exact one_ne_zero)
    have hz : ((D.snap a).badge e j x).taper = 0 :=
      not_ne_iff.mp (mt hs.unique h)
    rw [hz]; norm_cast

private theorem mul_disjoint {z : Sheets} (h : z*y = y) (h' : z*y' = 0) : y*y' = 0 := by
  rw [← h, mul_comm z, mul_assoc, h', mul_zero]

theorem mul_wing (hy : I.Lit D.r y) (hy' : I'.Lit D.r y') (hne : I.wing ≠ I'.wing) :
    y*y' = 0 :=
  mul_disjoint (z := D.screen I.wing)
    (by rw [screen_mul hy, ite_eq_left rfl]) (by rw [screen_mul hy', ite_eq_right hne.symm])

theorem mul_lane (hy : (Address.hard e i ℓ).Lit D.r y) {j k}
    (hy' : (Address.hard e j k).Lit D.r y') (hne : i ≠ j) : y*y' = 0 :=
  mul_disjoint (z := D.comb i)
    (by rw [comb_mul hy, ite_eq_left rfl]) (by rw [comb_mul hy', ite_eq_right hne.symm])

/-- Output on the same wing; if the inputs cannot mix, use zero at
the mask rather than requiring a particular hard label. -/
theorem Prism.product (hy : D.Prism q d I y) (hy' : D.Prism q d' I' y')
    (hd : d+d' ∈ D.B.D) :
    ∃ M : Address s, M.wing = I.wing ∧ D.Prism q (d+d') M (y*y') := by
  by_cases hn : y*y' = 0
  · rw [hn]
    exact ⟨.mask _, rfl, (stable (I := .mask I.wing) ⟨hd, hy.gate.active, trivial⟩).zero⟩
  have he : I.wing = I'.wing :=
    not_ne_iff.mp fun h => hn (mul_wing hy.lit hy'.lit h)
  cases I' with
  | mask e =>
    change I.wing = e at he
    subst e
    exact ⟨I, rfl, hy.mul hy' hd (.mask _)⟩
  | hard e i h =>
    cases I <;> dsimp only [Address.wing] at he <;> subst e
    case mask =>
      rw [add_comm, mul_comm]
      exact ⟨.hard _ i h, rfl, hy'.mul hy (add_comm d d' ▸ hd) (.mask _)⟩
    case hard e j k =>
      have hj : j = i := not_ne_iff.mp fun h => hn (mul_lane hy.lit hy'.lit h)
      subst j
      by_cases hz : k+h = 0
      · exact ⟨.mask _, rfl, hy.mul hy' hd (.cancel _ _ hz)⟩
      · exact ⟨.hard e i (k+h), rfl, hy.mul hy' hd (.hard _ _ hz)⟩

/-! ## Decomposition on a single axis -/

variable (D) [IntegrationTheory]

/-- Hard harmonic detector. -/
def ray (e : Bool) (i : s.Lane) (ℓ : Label) (y : Sheets) : Sheets :=
  D.tint (.hard e i ℓ) * Sheet.mean D.p.hard (D.tint (.hard e i (-ℓ)) * y)

/-- Operator to select a component among elementary waves on one axis. -/
def select : Address s → Sheets → Sheets
  | .hard e i ℓ, y => D.screen e * (D.comb i * D.ray e i ℓ y)
  | .mask e, y => D.screen e * y

theorem normal_ray (e i ℓ) : Hull.IsNormal (D.ray e i ℓ) :=
  (Hull.normal_mul (D.tint_good _)).seq
    ((Sheet.normal_mean _).seq (Hull.normal_mul (D.tint_good _)))

theorem normal_select (I) : Hull.IsNormal (D.select I) := by
  cases I
  · exact (Hull.normal_mul (D.screen_good _)).seq
      ((Hull.normal_mul (D.comb_good _)).seq (D.normal_ray ..))
  · exact Hull.normal_mul (D.screen_good _)

variable {D}

set_option backward.isDefEq.respectTransparency.types false in
theorem ray_note (hn : D.r.Note ℓ y) (e i k) :
    D.ray e i k y = if ℓ = k then y else 0 := by
  refine sheets_eq fun a θ u => ?_
  let r : Clock (Fin 23) := θ D.p.hard
  let c := y.slice a (Function.update θ D.p.hard 0, u)
  trans waveZ k.band r * ∫ᶻ v, waveZ (-k+ℓ).band v * c ∂unitZ
  · refine congrArg (waveZ k.band r * ·) (integralZ_congr fun v _ => ?_)
    change waveZ (-k).band ((Function.update θ D.p.hard v) D.p.hard) *
      y.slice a (Function.update θ D.p.hard v, u) = _
    have h : _ = waveZ ℓ.band v * c := hn a θ v u
    rw [Function.update_self, Label.band_add, waveZ_add_left, mul_assoc]
    exact congrArg _ h
  · split
    · subst k
      simp only [neg_add_cancel, Label.band_zero, waveZ_zero_left, one_mul, unitZ_const]
      have h : y.slice a (Function.update θ D.p.hard (θ D.p.hard), u) =
          waveZ ℓ.band r * c := hn a θ r u
      rw [Function.update_eq_self] at h
      exact h.symm
    · rename_i h
      rw [band_orthog (by rwa [add_comm, ← sub_eq_add_neg, Ne, sub_eq_zero]), mul_zero]; rfl

open scoped Classical in
set_option backward.isDefEq.respectTransparency.types false in
theorem Prism.select (hy : D.Prism q d I y) (ha : I.axis D.r = I'.axis D.r) :
    D.select I' y = if I = I' then y else 0 := by
  cases I <;> cases I'
  · rename_i e i k p j l
    rw [Desk.select, ray_note hy.note]
    by_cases hk : k = l
    · rw [ite_eq_left hk, comb_mul hy.lit]
      by_cases hi : i = j
      · rw [ite_eq_left hi, screen_mul hy.lit]
        simp [hk, hi, Address.wing]
      · simp [hi]
    · simp [hk]
  · exact (D.p.hard_lt_mask.ne ha).elim
  · exact (D.p.hard_lt_mask.ne ha.symm).elim
  · rw [Desk.select, screen_mul hy.lit]
    simp [Address.wing]

/-- For finitely many addresses on an axis, hulls of their
classes break into finite sums. -/
theorem decompose (axis : t.Note) {A : Set (Address s)} {W : Address s → Sheets → Prop}
    (hf : A.Finite) (ha : ∀ I ∈ A, I.axis D.r = axis)
    (hs : ∀ I ∈ A, Hull.Stable (W I))
    (hp : ∀ I w, W I w → ∃ q d, D.Prism q d I w)
    (hy : Hull (fun w => ∃ I ∈ A, W I w) y) :
    ∃ l : List _, (∀ w ∈ l, ∃ I, I.axis D.r = axis ∧ W I w) ∧ y = l.sum := by
  classical
  induction A, hf using Set.Finite.induction_on generalizing y with
  | empty =>
    refine ⟨[], by simp, hy.elim Hull.stable_eq_zero ?_⟩
    rintro _ ⟨_, hi, _⟩
    exact hi.elim
  | @insert I A hi _ ih =>
    have he := ha I (Set.mem_insert _ _)
    have hw := hs I (Set.mem_insert _ _)
    have hz : W I (D.select I y) := by
      refine hy.mapElim hw (D.normal_select I) ?_
      rintro w ⟨J, hj, h⟩ _
      obtain ⟨_, _, p⟩ := hp J w h
      rw [p.select ((ha J hj).trans he.symm)]
      split
      · subst J; exact h
      · exact hw.zero
    have hdiff : Hull (fun w => ∃ I ∈ A, W I w) (y - D.select I y) := by
      refine hy.map (Hull.isNormal_id.sub (D.normal_select I)) ?_
      rintro w ⟨J, hj, h⟩ hg
      obtain ⟨_, _, p⟩ := hp J w h
      rw [p.select ((ha J hj).trans he.symm)]
      split
      · rw [sub_self]; exact Hull.zero
      · rename_i hne
        rw [sub_zero]
        exact Hull.mem ⟨J, Or.resolve_left hj hne, h⟩ hg
    obtain ⟨l, hl, eq⟩ := ih (fun J hj => ha J (Or.inr hj)) (fun J hj => hs J (Or.inr hj)) hdiff
    refine ⟨D.select I y :: l, ?_, by rw [List.sum_cons, ← eq, add_sub_cancel]⟩
    intro w h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨I, he, hz⟩
    · exact hl w h

/-! ## Two generation operations -/

private theorem gold_pair {g : Cases β ρ × Spot → KC}
    (hp : (D.snap a).SpotPair x x')
    (ho : On D.r I a x) (ho' : On D.r I a x')
    (hg : (D.c.gilt I).Gold g) :
    g (a, x) = g (a, x') := by
  rcases hp.cases with rfl|⟨ht, -⟩
  · rfl
  · exact D.furn.plain I ((D.built a).legal.tiled.symm.trans ht) g hg a x x' ho ho' hp.a hp.t

/-! ### Seeding -/

section
variable {n : Nib s} {j : Bool → ℕ} {ink : Pigment t β ρ}

private def glaze (D : Desk t σ β ρ s) (n : Nib s) (j : Bool → ℕ) (ink : Pigment t β ρ)
    (a : Cases β ρ) (θ : Clk) (g : Glyph) : KC :=
  g.dial (D.r.veil a θ) n D.r.drum * g.extra (D.r.veil a θ) n (ink a θ) j

private theorem glaze_tail (hp : D.r.Legible D.o.u ink)
    (ht : D.Tail θ ψ) (g : Glyph) :
    D.glaze n j ink a θ g = D.glaze n j ink a ψ g := by
  have h : Clocks.Free D.p.packet.post (fun z => D.glaze n j ink a z.1 z.2) := by
    intro i hi k u g
    have hf := D.sound.veiled.skip a k i hi u
    have he := hp.skip a k i hi u
    simp only [glaze, Glyph.dial, Glyph.twist_same _ hf, Glyph.extra, Glyph.spot, Glyph.mark,
      Fog.angle, hf.ψ, he n.lane]
  rw [D.p.post_tile] at h
  exact congrFun (h.eq fun i hi => ht i (lt_of_not_ge hi)) g

private theorem glaze_pair (hp : D.r.Legible D.o.u ink)
    (h : (D.snap a).SpotPair x x') :
    D.glaze n j ink a θ ((D.snap a).record n.wing n.lane x) =
      D.glaze n j ink a θ ((D.snap a).record n.wing n.lane x') := by
  unfold glaze
  have hv := D.sound.veiled.trial.periodic a θ
  rw [h.dial _ _ _ hv, h.extra _ _ _ _ _ (hp.periodic a θ)]

private theorem clock_base (h : (D.snap a).SpotPair x x') (v) :
    (D.snap a).baseScalar e i ℓ v x' =
      waveZ ℓ.band v * (D.snap a).baseScalar e i ℓ 0 x := by
  simp only [Snap.baseScalar, waveZ, dotProduct, pairZ_pi, pairZ_k, h.rep, h.a, h.stave_glow,
    h.badge_glow, Pi.zero_apply, mul_zero, Finset.sum_const_zero, KC.wave_zero, one_mul, mul_assoc]

set_option backward.isDefEq.respectTransparency.types false in
theorem seed_prism {g : Cases β ρ × Spot → KC} (gate : D.Gate q d n.address)
    (hj : n.Takes j) (hd : n.degree D.r.stamp j = d)
    (hp : D.r.Permitted D.o D.B.D ink)
    (hg : (D.c.gilt n.address).Gold g)
    (hl : n.address.Lit D.r y)
    (hs : D.r.Start n j ink g y) :
    D.Prism q d n.address y := by
  refine ⟨gate, hl, _, (D.furn.station gate).coat (D.furn.seed gate hj hd hp) hg, ?_⟩
  intro a θ ψ x ht hw ho
  obtain ⟨z, hz, hf⟩ := hw.adjust_on ho
  rw [hz.hit _]
  refine (hs _ _ _ hf).trans ?_
  change D.glaze n j ink a θ ((D.snap a).record n.wing n.lane z) * (_ * g (a, z)) =
    waveZ n.label.band (θ D.r.seat.hard) *
      (g (a, x) * (D.glaze n j ink a ψ ((D.snap a).record n.wing n.lane x) *
        (D.r.snap a).baseScalar n.wing n.lane n.label 0 x))
  rw [glaze_tail hp.legible ht, glaze_pair hp.legible hz, gold_pair hz ho hf.face hg,
    clock_base hz]
  ac_rfl

end

/-! ### Ringing -/

variable [Axis.RingTheory]
variable {B : Cases β ρ × Spot → Bell} {o : Axis.Use} {z : Sheet β t.key ρ}

private theorem channel (ho : On D.r I a x) :
    ((D.r.snap a).wing I.wing).Channel x.l :=
  ((D.spot a).rich.pen _).channel ho.face.toOpen.shine_pos

private theorem slide_on (ho : On D.r I a x) {v}
    (hv : ((D.snap a).wing I.wing).Pass x.l x.r v) :
    On D.r I a (x.slide v) := by
  have h := (D.spot a).rich.face_pass ho.face hv
  cases I
  · exact ⟨h, ho.2⟩
  · exact h

private theorem bell_ext {b c : Bell}
    (hd : b.d = c.d) (he : ∀ i, b.echo i = c.echo i)
    (hs : ∀ i, b.send i = c.send i) : b = c := by
  cases b; cases c; congr 1; exact funext he; exact funext hs

private theorem pull_pair (h : (D.snap a).SpotPair x x') :
    I.pull D.r y a θ x = I.pull D.r y a θ x' := by
  cases I <;> simp only [Address.pull, h.hit, h.rep]

private theorem ripple_wild (hb : (D.c.gilt I).Hears B)
    (hr : I.Ripple D.r o B y y' z)
    (hw : D.Wild I.wing a θ x) (ho : On D.r I a x) :
    I.pull D.r z a θ x =
      chime ((D.r.snap a).wing I.wing) x.l o x.r (fun u => B (a, x.slide u))
        (I.pull D.r y a θ x) (fun u => I.pull D.r y' a θ (x.slide u)) := by
  obtain ⟨x', hp, hf⟩ := hw.adjust_on ho
  rw [pull_pair hp (y := z), hr _ _ _ hf, ← hp.l, ← hp.r, pull_pair hp]
  symm
  refine chime_congr (channel ho) ?_ fun v _ => pull_pair (hp.slide v)
  intro v hv
  have h' : On D.r I a (x'.slide v) :=
    slide_on hf.face (by rw [← hp.l, ← hp.r]; exact hv)
  have g {f} (hg : (D.c.gilt I).Gold f) := gold_pair (hp.slide v) (slide_on ho hv) h' hg
  exact bell_ext (g hb.d) (fun i => g (hb.echo i)) (fun i => g (hb.send i))

private theorem pull_eq :
    I.pull D.r y a θ x = y.slice a (θ, (D.snap a).hit I.wing x) / rep D.r I a x := by
  cases I
  · rfl
  · rw [Copper.rep, div_one]; rfl

private def ping (D : Desk t σ β ρ s) (I : Address s) (o : Axis.Use)
    (B : Cases β ρ × Spot → Bell) (f : Prof) (i : Fin 2) : Prof :=
  coat (fun z => (B z).echo i) * toll D.r I o (coat (fun z => (B z).send i) * f)

private theorem ping_wave (hy : D.Prism q d I y)
    (hb : (D.c.gilt I).Hears B)
    (hv : I.Virtual → ∀ v, (B v).echo = 0 ∧ (B v).send = 0)
    (i) : D.c.wave q d I (D.ping I o B (D.clay I.wing y) i) := by
  by_cases h : I.Virtual
  · convert hy.station.stable.zero using 1
    refine Copper.Profile.ext fun a θ x => ?_
    rw [ping, see_mul, coat, see_arrange, (hv h _).1, Pi.zero_apply, zero_mul]
    rfl
  · exact hy.station.coat (hy.station.toll (hy.station.coat hy.wave (hb.send i)) h o) (hb.echo i)

private theorem ring_through (hy : D.Prism q d I y) (ht : D.Tail θ ψ)
    (hw : D.Wild I.wing a θ x) (ho : On D.r I a x)
    (i) :
    let w := (D.r.snap a).wing I.wing
    let v := strip D.r I (coat (fun z => (B z).send i) * D.clay I.wing y)
    w.ring x.l o (fun u => (B (a, x.slide u)).send i * I.pull D.r y a θ (x.slide u)) x.r =
      D.hue I θ * w.ring x.l o (fun u => v.see a ψ (x.slide u)) x.r := by
  intro w v
  refine Eq.trans ?_ (w.map_ring x.l o _ x.r (LinearMap.mulLeft K (D.hue I θ))).symm
  refine (channel ho).ring_congr ?_ o
  intro u hu
  have hx : D.Wild I.wing a θ (x.slide u) := ⟨hw.tile, hw.mask⟩
  rw [pull_eq, hy.stamp ht hx (slide_on ho hu)]
  simp only [LinearMap.mulLeft_apply, v, strip, see_arrange, see_mul, coat]
  simp only [← mul_div_assoc]
  rw [mul_left_comm]

theorem ripple_prism (hy : D.Prism q d I y) (hy' : D.Prism q d I y')
    (hb : (D.c.gilt I).Hears B)
    (hv : I.Virtual → ∀ v, (B v).echo = 0 ∧ (B v).send = 0)
    (hl : I.Lit D.r z) (hr : I.Ripple D.r o B y y' z) :
    D.Prism q d I z := by
  have hs := hy.station.stable
  refine ⟨hy.gate, hl, coat (fun v => (B v).d) * D.clay I.wing y +
    ∑ i, D.ping I o B (D.clay I.wing y') i,
    hs.add (hy.station.coat hy.wave hb.d)
      (hs.sum fun i _ => ping_wave hy' hb hv i), ?_⟩
  intro a θ ψ x ht hw ho
  have hc := ripple_wild hb hr hw ho
  rw [pull_eq, chime, pull_eq, hy.stamp ht hw ho] at hc
  have hn := rep_ne D.r I a x
  rw [(div_eq_iff hn).mp hc]
  have hsli : x.slide x.r = x := rfl
  rw [hsli]
  simp_rw [ring_through hy' ht hw ho]
  have read (f : Prof) (g : Fin 2 → Prof) :
      (f + ∑ i, g i).see a ψ x = f.see a ψ x + ∑ i, (g i).see a ψ x := by
    simp only [Copper.Profile.see, Pi.add_apply, Finset.sum_apply]
  rw [read, mul_add, add_mul]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [mul_assoc, div_mul_cancel₀ _ hn, see_mul, coat, see_arrange, mul_left_comm]
  · rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [ping, see_mul, toll, coat, see_arrange]
    have ha : (x.l, x.r) = x.a := rfl
    rw [ha]
    ac_rfl

end Desk

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Helmet
