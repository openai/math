module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio.Cabinet.Chamber
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.Porter

/-!
# The cabinet: stage and studio

The `studio` of a cabinet is the WKB solver with terrain adjusted to
each individual sky, using the roster's programs and stamps.

For theory and usage: `Event` chooses sky variation and qualitative
mode (through downset, with or without tape; also controls motion
guards and sparse transmission). Its `agency` is for vertical
validation through the crown.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio.Cabinet

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Request] [Design] [Forecast] [Zoom]
variable {σ β ρ : Type} (b : Cabinet)

variable [Pen.Press] [Pen.Chief]

def score (a : Sky) : Score b.plan.tune :=
  Crown.Tape.score (b.tape a) (b.plan.years b.m)

def paint (a : Sky) (k : Crown.Play b.plan (σ ⊕ b.Stamp)) : Score.Ink b.plan.tune (σ ⊕ b.Stamp) :=
  Crown.Tape.ink (b.tape a) _ (b.stamps σ) 0 k

def studio : Studio where
  tune := b.plan.tune
  Λ := b.Λ
  cap := b.y.depth
  room := b.y.x * c 80
  w := b.y.x * c 190
  fee := b.y.x * c 195
  Stamp := b.Stamp
  flipStamp := b.flipStamp
  wave := b.wave
  cost := b.cost
  txn := b.txn
  Slot := b.Slot
  flipSlot := Roster.Slot.flip
  stamp := Roster.Slot.stamp
  air := b.air
  venue := b.venue
  loom a := (b.score a).loom
  seed a f := (b.paint a (b.castPlay 0 f)).seed

def play (t : b.studio.Take σ) := b.castPlay t.g t.f

def color (t : b.studio.Take σ) := b.paint t.sky (b.play t)

theorem color_eq [Finite σ] (t : b.studio.Take σ) : b.color t = ⟨t.g,t.seed⟩ := rfl

/-! ## Nerve: a take on the stage -/

section

variable (t : b.studio.Take σ)

/- These agreements should be definitional. -/

theorem score_loom : (b.score t.sky).loom = t.loom := rfl

theorem color_bed : (b.color t).bed = t.g := rfl

theorem color_meter : (b.color t).meter = t.meter := rfl

variable [Finite σ]

theorem color_seed : (b.color t).seed = t.seed := rfl

theorem wave_eq : (b.score t.sky).wave (b.color t) = t.y := rfl

theorem fabric_eq : (b.score t.sky).fabric (b.color t) = t.h := rfl

theorem corr_eq : (b.score t.sky).corr (b.color t) = t.corrGM := rfl

theorem dens_eq : (b.score t.sky).dens (b.color t) = t.dens := rfl

theorem eff_eq (d) :
    t.eff d = freeze ((b.score t.sky).e (b.color t) Set.univ d) 0 := rfl

/- Transfer with programming off. -/

theorem score_silent (a) : b.silent.score a = b.score a := rfl

omit [Finite σ] in
theorem paint_silent (a) (k : Crown.Play b.plan (σ ⊕ b.Stamp)) :
    b.silent.paint (σ := σ) a k = b.paint a k := rfl

def still (t : b.studio.Take σ) : b.silent.studio.Take σ :=
  ⟨t.sky,t.g,0⟩

theorem still_fine (h : t.Fine) : (b.still t).Fine where
  head := h.head
  g_uniform := h.g_uniform
  g_bounded := h.g_bounded
  f_uniform i := (b.silent_no_slots.false i).elim
  f_bounded i := (b.silent_no_slots.false i).elim

theorem still_single (a g f) :
    b.still (b.studio.single a g f) = b.silent.studio.single a g 0 := rfl

variable (hf : t.f = 0)
include hf

omit [Finite σ] in
theorem still_play : b.play t = b.silent.play (b.still t) := by
  unfold play
  rw [hf]
  simp only [still, castPlay]
  congr 1
  funext i x
  exact (b.ink_zero _).trans (b.silent.ink_zero _).symm

omit [Finite σ] in
theorem still_color : b.color t = b.silent.color (b.still t) :=
  congrArg _ (b.still_play t hf)

theorem still_seed : t.seed = (b.still t).seed :=
  let h := congrArg Score.Ink.seed (b.still_color t hf)
  h

theorem still_y : t.y = (b.still t).y :=
  congrArg (fun k => (b.score t.sky).wave k) (b.still_color t hf)

theorem still_h : t.h = (b.still t).h :=
  congrArg (fun k => (b.score t.sky).fabric k) (b.still_color t hf)

theorem still_dens : t.dens = (b.still t).dens :=
  congrArg (fun k => (b.score t.sky).dens k) (b.still_color t hf)

theorem still_eff : t.eff = (b.still t).eff := by
  rw [Take.eff, b.still_dens t hf]
  rfl

theorem still_F : t.F = (b.still t).F := by
  rw [Take.F, b.still_eff t hf]
  rfl

end

theorem single_F_silent (a g) :
    (b.studio.single a g 0).F = (b.silent.studio.single a g 0).F :=
  b.still_F _ rfl

theorem silent_studio : b.silent.studio.Silent := b.silent_no_slots

/-! ## Events for validating the stage

An event picks

* the sky as a function of seat;
* a down set of degrees;
* an eligibility test for qualitative information in the ground
  grammar (`P`);
* whether to relax the motion guards;
* whether to track sparse transmission over silent pens.

Typical choices: relax guards on all degrees for the price estimates;
no relaxation and fewer degrees for maintaining the qualitative
information.
-/

structure Event (σ β ρ : Type) where
  sky : Seat β ρ → Sky
  degrees : Set (MI (b.studio.Tag σ))
  P : Tape (b.studio.Tag σ) β ρ
  relax : Bool
  noPay : Bool

abbrev plays (r : b.studio.Scene σ β ρ) : Crown.Plays b.plan (b.studio.Tag σ) β ρ :=
  fun i => b.play (r i)

abbrev colors (r : b.studio.Scene σ β ρ) : Score.Inputs b.plan.tune (b.studio.Tag σ) β ρ :=
  fun i => b.color (r i)

namespace Event

variable {b} (e : b.Event σ β ρ)

variable [Finite σ]

/-- Agency for pen validations. -/
def agency : Crown.Agency b.plan (b.studio.Tag σ) β ρ where
  meter := b.meter
  stamps := b.stamps σ
  D := e.degrees
  Λ := b.Λ
  terrain := b.land e.sky
  air := b.chem e.sky
  wA := b.wA
  Ω _ := b.port
  ether := b.ether e.sky
  relax := e.relax
  frugal _ := {d | e.relax = false ∧ 0 < b.studio.count b.marc d}
  noPay _ := e.noPay

/-- The user has no rider, and we book the whole terminal at ticket zero. -/
def user (G : e.agency.Root) : Crown.User e.agency where
  root := G
  book := e.agency.last G 0
  guest h := (b.no_visits h).elim
  tone h := (b.no_rings h).elim

theorem tape (G : e.agency.Root) (i) :
    (e.user G).tape i = b.tape (e.sky i) :=
  b.tape_ext _ rfl (fun _ => rfl)

variable [Finite ρ]

/-- Available choices of qualitative test. -/
inductive Test : Prop
  | plain : e.P = (fun _ _ => True) → Test
  | rigid : e.P = (fun _ f => ∀ i j, f i = f j) → (∃ a, e.sky = fun _ => a) → Test
  | sharp : e.relax = false → b.studio.Deck e.sky e.P → Test

/-- Event checks. -/
structure Fit : Prop where
  mild : Mild e.sky
  down : MI.Down e.degrees
  domain : e.degrees ⊆ b.studio.domain σ
  thin : e.relax = false → e.degrees ⊆ b.studio.thin σ
  test : e.Test
  sparse : e.noPay = true → b.studio.Silent ∧ ∃ d, b.studio.count b.txn d ≤ 22 ∧ e.degrees ⊆ Set.Iic d

omit [Finite ρ]

/-- A good terminal grammar for this event: respects the test and
admits joint-width inputs meeting it. -/
structure Rooted (G : e.agency.Root) : Prop where
  booking : (e.user G).Booking
  respects {d t f} : d ∈ e.degrees → G t d f → e.P d f
  admits {d t f} : d ∈ e.degrees → e.P d f → (∀ i, UniformZ b.studio.room (f i)) → G t d f

abbrev Script (r : b.studio.Scene σ β ρ) : Prop := r.Script e.sky e.P

/-- Readiness, enabling vertical validations. -/
structure Admit (G : e.agency.Root) : Prop extends e.Rooted G where
  license : e.agency.Licensed
  play {r : b.studio.Scene σ β ρ} : e.Script r → (e.user G).Use (b.plays r)

abbrev lines (G : e.agency.Root) := (e.user G).lines 0

variable {e} {r : b.studio.Scene σ β ρ}

theorem Script.ink (hr : e.Script r) (G) :
    (e.user G).ink 0 (b.plays r) = b.colors r := by
  funext i
  unfold Crown.User.ink
  rw [e.tape, ← hr.sky]
  rfl

theorem Script.ink_at (hr : e.Script r) (G i) :
    (e.user G).ink 0 (b.plays r) i = b.color (r i) :=
  congrFun (Script.ink hr G) i

theorem Script.score (hr : e.Script r) (G i) :
    (e.user G).score i = b.score (r i).sky := by
  rw [Crown.User.score, e.tape, hr.sky]
  rfl

theorem Admit.score {G} (h : e.Admit G) (hr : e.Script r) (i) :
    e.agency.hall.score (e.lines G) i = b.score (r i).sky :=
  (h.booking.score ..).trans (Script.score hr ..)

end Event

/-! ## Standard events -/

variable (σ) [Finite σ]

def broad (π : Seat β ρ → Sky) : b.Event σ β ρ where
  sky := π
  degrees := b.studio.domain σ
  P := fun _ _ => True
  relax := true
  noPay := false

def narrow (π : Seat β ρ → Sky) : b.Event σ β ρ where
  sky := π
  degrees := b.studio.thin σ
  P := fun _ _ => True
  relax := false
  noPay := false

abbrev solo (a : Sky) : b.Event σ Unit Empty := b.broad σ (fun _ => a)

abbrev soloThin (a : Sky) : b.Event σ Unit Empty := b.narrow σ (fun _ => a)

/-- For replay with gesture parameter ℕ. -/
def encore (a : Sky) : b.Event σ ℕ Empty :=
  { b.broad σ (fun _ => a) with P := fun _ f => ∀ i j, f i = f j }

variable {σ}

def sharp (π : Seat β ρ → Sky) (P : Tape (b.studio.Tag σ) β ρ) :=
  { b.narrow σ π with P }

def box (π : Seat β ρ → Sky) (P : Tape (b.studio.Tag σ) β ρ)
    (d : MI (b.studio.Tag σ)) :=
  { b.sharp π P with degrees := Set.Iic d, noPay := true }

variable [Finite ρ] {π : Seat β ρ → Sky}

theorem fit_broad (h : Mild π) : (b.broad σ π).Fit where
  mild := h
  down := b.studio.down_domain
  domain := Set.Subset.rfl
  thin h := by cases h
  test := .plain rfl
  sparse h := by cases h

theorem fit_narrow (h : Mild π) : (b.narrow σ π).Fit where
  mild := h
  down := b.studio.down_thin
  domain _ hd := hd.1
  thin _ := Set.Subset.rfl
  test := .plain rfl
  sparse h := by cases h

omit [Request] [Design] [Forecast] [Pen.Press] [Pen.Chief] in
private theorem mild_const (a : Sky) : Mild (fun _ : Seat β ρ => a) :=
  fun _ i => ⟨a i,0,Price.zero,fun _ => by simp⟩

variable (σ)

theorem fit_solo (a) : (b.solo σ a).Fit :=
  b.fit_broad (mild_const a)

theorem fit_soloThin (a) : (b.soloThin σ a).Fit :=
  b.fit_narrow (mild_const a)

theorem fit_encore (a) : (b.encore σ a).Fit :=
  { b.fit_broad (σ := σ) (mild_const a) with test := .rigid rfl ⟨a,rfl⟩ }

variable {b σ} {P : Tape (b.studio.Tag σ) β ρ}

theorem fit_sharp (h : b.studio.Deck π P) : (b.sharp π P).Fit :=
  { b.fit_narrow (σ := σ) h.mild with test := .sharp rfl h }

theorem fit_box (h : b.studio.Deck π P) (hs : b.studio.Silent)
    {d} (hd : d.size ≤ b.studio.cap) (hn : b.studio.count b.txn d ≤ 22) :
    (b.box π P d).Fit where
  mild := h.mild
  test := .sharp rfl h
  down := ⟨fun i => Nat.zero_le (d i),fun h g => le_trans g h⟩
  domain _ := b.studio.down_domain.mem hd
  thin _ _ he := ⟨b.studio.down_domain.mem hd he, hs.keep _⟩
  sparse _ := ⟨hs,d,hn,Set.Subset.rfl⟩

omit [Finite ρ]
variable {r : b.studio.Scene σ β ρ} {a : Sky} {t : b.studio.Take σ}

theorem broad_script (h : r.Fine) (m : ∀ i, (r i).sky = π i) :
    (b.broad σ π).Script r where
  fine := h
  sky := m
  g _ _ _ := trivial
  f _ := trivial

theorem narrow_script (h : r.Fine) (m : ∀ i, (r i).sky = π i) :
    (b.narrow σ π).Script r :=
  broad_script h m

theorem solo_script (h : t.Fine) (m : t.sky = a) : (b.solo σ a).Script t.solo :=
  broad_script h.solo fun _ => m

theorem soloThin_script (h : t.Fine) (m : t.sky = a) : (b.soloThin σ a).Script t.solo :=
  narrow_script h.solo fun _ => m

theorem encore_script (h : t.Fine) (m : t.sky = a) :
    (b.encore σ a).Script ⟨fun _ => t⟩ where
  fine := {
    head := fun _ => h.head
    g_uniform := fun hd _ => h.solo.g_uniform hd ()
    f_uniform := fun j _ => h.solo.f_uniform j ()
    g_bounded := fun hd => let ⟨q,hq⟩ := h.g_bounded hd; ⟨q,fun _ => hq⟩
    f_bounded := fun j => let ⟨q,hq⟩ := h.f_bounded j; ⟨q,fun _ => hq⟩ }
  sky _ := m
  g _ _ _ _ _ := rfl
  f _ _ _ := rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio.Cabinet
