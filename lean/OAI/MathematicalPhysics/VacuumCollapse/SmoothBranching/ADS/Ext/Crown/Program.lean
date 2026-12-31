module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.Porter

/-!
# Staged solves: admitting programs

Helpers for checking eligibility of pen programs, especially those
not depending on other clocks. The input widths for the latter can
be specified directly. If the guard constraints are relaxed, the
no-pay mode is off, and we're using a broad terminal as book, then
these programs are allowed simply by specifying these widths,
periodicity, and some bound.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Pen Counter ZoomCalc DSL
open Score (Cases)

variable [Request] [Design] [Forecast] [Zoom]
variable {p : Plan} {σ β ρ : Type}

namespace Agency
variable [Press] (a : Agency p σ β ρ) (i : p.Leaf)

/-- Grade of a program marker. -/
abbrev mark := (a.rig 0 i).mark

theorem rig_periodic (f : a.Drapes) (b) :
    ((a.rig f i).snap b).Periodic = (a.snap i b).Periodic := by
  rw [← Snap.periodic_free, rig_free, Snap.periodic_free]

theorem permissive (hr : a.relax) (f : a.Drapes) (g l e n) :
    (a.rig f i).Permissive g l e n := by
  intro b θ z x w _ _
  dsimp only [w]
  dsimp only [rig, land]
  rw [hr]
  exact ⟨rfl, rfl⟩

variable {a i}

theorem Permits.zero {book} (h : ∀ n ∈ a.D, book n 0) : a.Permits book i 0 where
  permit := {
    legible := .zero _ _
    booked := fun _ _ _ hm _ => h _ hm
    guards := fun _ _ _ _ _ _ _ _ _ _ _ hh => (hh rfl).elim
    dry := fun _ _ _ _ _ _ _ _ => rfl }
  bound := ⟨0, .zero _ _⟩

theorem Permits.periodic {book g} (h : a.Permits book i g) (b θ) :
    (a.snap i b).Periodic (g b θ) := by
  rw [← a.rig_periodic i 0]
  exact h.permit.legible.periodic ..

theorem Permits.relax {book g}
    (hr : a.relax) (hn : ¬a.noPay i)
    (hl : (a.rig 0 i).Legible a.u g) (hb : ∃ r, g.Pays (i.staff a.m) r)
    (hk : ∀ l e n, a.mark i l n ∈ a.D → ∀ z, book (a.mark i l n) (g.sheet l e n z)) :
    a.Permits book i g where
  permit := {
    legible := hl
    booked := hk
    guards := fun _ _ _ _ _ _ => a.permissive i hr _ _ _ _ _
    dry := fun _ _ _ _ _ h => (hn h).elim }
  bound := hb

end Agency

/-! ### Clock-independent programs -/

abbrev Program (β ρ : Type) := Cases β ρ → Ink K KC

namespace Program
variable (P : Program β ρ)

abbrev pigment {t : Tune} : Pigment t β ρ := fun b _ => P b

abbrev joint (l : ℕ) (e n : Bool) (b : β) (x : K × ((ρ → K) × K4)) : KC :=
  P (b, x.2.1) l e n (x.1, x.2.2)

abbrev slice (l : ℕ) (e n : Bool) (z : K) : Ground β ρ :=
  fun b x => P.joint l e n b (z, x)

omit [Request] [Design] [Forecast] in
theorem sheet_eq (t : Tune) (l e n z) :
    (P.pigment (t := t)).sheet l e n z = (P.slice l e n z).inert :=
  rfl

/-- Direct checks (before booking). Require some bound, periodicity,
and widths: offset input at `a.u`, spectator-spacetime inputs at
the specified `r`. -/
structure Fresh [Press] (a : Agency p σ β ρ) (i : p.Leaf) (r : ℝ) : Prop where
  bound : ∃ v, ∀ b, (P b).Pays (i.staff a.m) v
  periodic (b) : (a.snap i b).Periodic (P b)
  lifts (l : (i.staff a.m).Lane) (e n b) : Lifts (P.joint l e n b)
  hol (l : (i.staff a.m).Lane) (e n b z x) :
    Hol (P.joint l e n b) (disc a.u z ×ˢ disc r x)

variable [Press] {a : Agency p σ β ρ} {i : p.Leaf} {P} {r : ℝ}

namespace Fresh

theorem zero : Fresh (0 : Program β ρ) a i r where
  bound := ⟨0, fun _ => .zero _ _⟩
  periodic _ := .zero _
  lifts _ _ _ _ := .const 0
  hol _ _ _ _ _ _ := .const 0

theorem mono {r'} (hp : P.Fresh a i r) (h : r ≤ r') : P.Fresh a i r' :=
  { hp with hol := fun _ _ _ _ _ _ => (hp.hol ..).mono (fun _ hz => ⟨hz.1, disc_anti h hz.2⟩) }

theorem wide (hp : P.Fresh a i r) (l : (i.staff a.m).Lane) (e n z b) :
    UniformZ r (P.slice l e n z b) where
  lifts := (hp.lifts l e n b).comp ((LiftsOn.const z).pair .id) (Set.mapsTo_univ _ _)
  hol x := (hp.hol l e n b z x).comp ((Hol.const z).pair .id) fun _ h => ⟨mem_disc_self, h⟩

theorem pays (hp : P.Fresh a i r) :
    ∃ v, (P.pigment (t := p.tune)).Pays (i.staff a.m) v := by
  obtain ⟨v, hv⟩ := hp.bound
  exact ⟨v, fun b _ => hv b⟩

theorem legible (hp : P.Fresh a i r) (hle : r ≤ (i.key a.m).w 200) (f : a.Drapes) :
    (a.rig f i).Legible a.u P.pigment where
  periodic b _ := by rw [Agency.rig_periodic]; exact hp.periodic b
  skip _ _ _ _ _ := .refl _ _
  lifts l e n b := (hp.lifts l e n b).comp
    (LiftsOn.id.fst.pair LiftsOn.id.snd.snd) (Set.mapsTo_univ _ _)
  hol l e n b z x := (hp.hol l e n b z x.2).comp (Hol.id.fst.pair Hol.id.snd.snd) fun _ h =>
    ⟨h.1, (show _ ∈ disc r x.1 ×ˢ disc r x.2 from disc_prod r x ▸ disc_anti hle h.2).2⟩

theorem permits {book} (hp : P.Fresh a i r) (hle : r ≤ (i.key a.m).w 200)
    (hr : a.relax) (hn : ¬a.noPay i)
    (hk : ∀ l e n, a.mark i l n ∈ a.D → ∀ z, book (a.mark i l n) (P.slice l e n z).inert) :
    a.Permits book i P.pigment :=
  .relax hr hn (hp.legible hle 0) hp.pays hk

theorem cup {G w} (hp : P.Fresh a i r) (hle : r ≤ (i.key a.m).w 200)
    (hr : a.relax) (hn : ¬a.noPay i) (hc : a.Cup G r w) :
    a.Permits (a.last G 0) i P.pigment :=
  hp.permits hle hr hn fun l e n _ z => hc.last_mem _ _ (hp.wide l e n z)

end Fresh
end Program

/-! ### Simple calls

Given programs and a bed (not a bed series), we tie the play to a
screen reply. This uses a tone-free plan with badge stamps.
-/

structure Screenplay (p : Plan) (β ρ : Type) where
  program : p.Leaf → Program β ρ
  bed : Cases β ρ → MF

namespace Screenplay
variable (c : Screenplay p β ρ)

abbrev plays : Plays p σ β ρ := fun b => {
  bed := Series.single 0 (c.bed b)
  pen := fun i => (c.program i).pigment b
  tone := fun _ _ => 0 }

def card (a : Agency p σ β ρ) (b : Cases β ρ) : Card p K KC where
  Λ := a.Λ
  stage := a.terrain.stage b
  pen i := c.program i b

variable {a : Agency p σ β ρ} {u : User a}

theorem tape (h : ¬p.rings) (u : User a) (b : Cases β ρ) :
    (c.card a b).tape h (u.tape b).guest = u.tape b :=
  congrArg (Tape.mk _ _ _) (funext fun hh => (h hh).elim)

theorem play (a : Agency p σ β ρ) (b : Cases β ρ) :
    ((c.card a b).play (c.bed b) : Play p σ) = c.plays b :=
  rfl

omit [Forecast] in
theorem lead : (c.plays (σ := σ)).lead = c.bed :=
  funext fun _ => Series.single_same ..

theorem usable [Press] (h : ¬p.rings) (hu : u.Booking)
    (hb : a.Header u.root c.bed) (ha : u.Accepts c.bed)
    (hp : ∀ i, a.Permits u.book i (c.program i).pigment) :
    u.Use c.plays where
  bed := hb.single hu.terminal.ground
  accepts := by rw [lead]; exact ha
  pen := hp
  tone hh := (h hh).elim
  bound hh := (h hh).elim

end Screenplay

/-- Certificate that this is indeed the badge alphabet, so we
don't have to spell that out in the argument types. -/
inductive Stamps.Badged {menus : p.Leaf → Menu} :
    {σ : Type} → Stamps p menus σ → Prop
  | badge : Badged (Stamps.badge p menus)

omit [Zoom] in
theorem Stamps.Badged.good {menus : p.Leaf → Menu} {s : Stamps p menus σ}
    (h : s.Badged) : s.Good := by
  cases h; exact good_badge ..

variable [Press] [Chief] [Finite σ]

theorem Stamps.Badged.screen (h : ¬p.rings) {m : Mileage}
    {s : Stamps p (p.menus m) σ} (hs : s.Badged)
    (c : Card p K KC) (v : Visitor p) (g : MF) :
    Crown.screen h m c v g = reply m.y.depth
      ((c.tape h v).score (p.years m))
      ((c.tape h v).ink (p.years m) s 0 (c.play g)) := by
  cases hs; rfl

theorem Screenplay.screen (c : Screenplay p β ρ) (h : ¬p.rings)
    {a : Agency p σ β ρ} (hs : a.stamps.Badged) (u : User a) (b : Cases β ρ) :
    Crown.screen h a.m (c.card a b) (u.tape b).guest (c.bed b) =
      reply a.cap (u.score b) (u.ink 0 c.plays b) := by
  rw [hs.screen h, c.tape, c.play]; rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown
