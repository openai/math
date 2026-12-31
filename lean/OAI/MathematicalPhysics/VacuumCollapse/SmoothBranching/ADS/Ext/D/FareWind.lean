module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.StudioCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Core

/-!
# Rotated station data and their ledger

In ADS dann (also demit), an important question left behind a station
computation is: what widths, or what kind of frequency support,
can a calculation in its wake have?

A `Wind` packages the slow metric and pulse program. They can depend on
one spectator (think of a slow time angle). For analytic *families* of
inputs, we also rotate the entire problem in two coordinates. We use
ordinary single-input calls to the WKB studio.

A `Ledger` is a family of tests of eligibility for future calculations.
They can check for spectral, width, and other properties in these rotating
families. Charging a degree every time the station data are reused is
important: e.g. time frequency bounds may experience losses that depend
on degree.

If our tests are sound (`Ledger.Owns`), we have a wind of the requisite
regularity etc., and the WKB studio is `Recordable`, we can perform the
WKB solves *on tape*, to the extent of testing the terms with at most
one program marker. This gives eligibility for the surrogate residual
`F1`; or more precisely, eligibility of each term by degree.

This file sets up the ledger interface, and this test of WKB outputs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc
open Rotate (Iso)

variable [Zoom] {β ρ σ : Type} {s : Studio}

/-! ## The rotating family -/

/-- Zero out the spectator. -/
def still (a : Sky) : Sky := fun i => if i = 2 then 0 else a i

/-- Use only the spectator `v`, with no rotation. -/
def Sky.rest (v : K) : Sky := fun i => if i = 2 then v else 0

/-- Time and axial rotation according to the sky. -/
def Sky.turn (a : Sky) : Iso := Iso.az (a 0) (a 1)

@[simp] theorem still_two (a : Sky) : still a 2 = 0 := rfl
@[simp] theorem still_zero_coord (a : Sky) : still a 0 = a 0 := rfl
@[simp] theorem still_one (a : Sky) : still a 1 = a 1 := rfl

@[simp] theorem still_zero : still 0 = 0 := by funext i; simp only [still, Pi.zero_apply, ite_self]

@[simp] theorem still_still (a : Sky) : still (still a) = still a := by
  funext i
  unfold still
  split <;> rfl

@[simp] theorem still_rest (v : K) : still (Sky.rest v) = 0 := by
  funext i; unfold still Sky.rest; split <;> rfl

namespace Sky

@[simp] theorem rest_two (v : K) : rest v 2 = v := rfl
@[simp] theorem rest_zero_coord (v : K) : rest v 0 = 0 := rfl
@[simp] theorem rest_one_coord (v : K) : rest v 1 = 0 := rfl
@[simp] theorem rest_zero : rest 0 = 0 := by funext i; unfold rest; split <;> rfl

@[simp] theorem turn_still (a : Sky) : turn (still a) = turn a := rfl
@[simp] theorem turn_zero : turn 0 = Iso.ident := Iso.az_zero
@[simp] theorem turn_rest (v : K) : turn (rest v) = Iso.ident := turn_zero
theorem turn_add (a b : Sky) : turn (a+b) = (turn a).trans (turn b) :=
  Iso.az_add ..

end Sky

/-- Mild use of all coordinates as spectators. -/
theorem mild_sky : Mild (fun p : β × Sky => p.2) := by
  intro b i
  refine ⟨0, fun j => if j = i then 1 else 0, fun _ => ?_, fun t => ?_⟩
  · beta_reduce; split
    · exact Price.one
    · exact Price.zero
  simp

theorem Mild.still_comp [Finite ρ] {π : β × (ρ → K) → Sky} (h : Mild π) :
    Mild (still ∘ π) := by
  intro b i
  by_cases hi : i = 2
  · subst i
    exact ⟨0, 0, Price.zero, by simp⟩
  simpa only [Function.comp_apply, still, ite_eq_right hi] using h b i

theorem mild_still : Mild (fun p : β × Sky => still p.2) := mild_sky.still_comp

/-- Slow metric and program as functions of the spectator. -/
structure Wind (s : Studio) where
  g : K → MF
  f : K → s.Program

namespace Wind

variable (w : Wind s)

/-- Metric family, rotating tensorially. -/
def metric (a : Sky) : MF := a.turn.pull (w.g (a 2))

/-- Program family, rotating as scalars. -/
def program (a : Sky) : s.Program :=
  fun i x => w.f (a 2) i (a.turn.pos x)

/-- Single call at the indicated sky. -/
def take (a : Sky) : s.Take Unit := s.single a (w.metric a) (w.program a)

/-- Scene — run with either all spectators (`π = id`), a frozen last
spectator (`π = still`), etc. -/
def scene (π : Sky → Sky) : s.Scene Unit Unit (Fin 3) :=
  ⟨fun q => w.take (π q.2)⟩

@[simp] theorem take_sky (a : Sky) : (w.take a).sky = a := rfl

@[simp] theorem scene_apply (π : Sky → Sky) (q) :
    w.scene π q = w.take (π q.2) := rfl

@[simp] theorem metric_rest (v : K) : w.metric (Sky.rest v) = w.g v := by
  rw [metric, Sky.turn_rest, Sky.rest_two, Iso.pull_ident]

@[simp] theorem program_rest (v : K) : w.program (Sky.rest v) = w.f v := by
  funext i x
  rw [program, Sky.turn_rest, Sky.rest_two, Iso.pos_ident]

@[simp] theorem metric_zero : w.metric 0 = w.g 0 := by simpa using w.metric_rest 0

@[simp] theorem program_zero : w.program 0 = w.f 0 := by simpa using w.program_rest 0

/-- Add a pure rotation. -/
theorem metric_turn (a b : Sky) :
    w.metric (still a + b) = a.turn.pull (w.metric b) := by
  rw [metric, Sky.turn_add, Sky.turn_still, Iso.pull_trans,
    Pi.add_apply, still_two, zero_add]
  rfl

theorem program_turn (a b : Sky) (i) (x) :
    w.program (still a + b) i x = w.program b i (a.turn.pos x) := by
  rw [program, Sky.turn_add, Sky.turn_still, Iso.pos_trans,
    Pi.add_apply, still_two, zero_add]
  rfl

end Wind

/-! ## Single-counter tapes

Associate a degree charge to a calculation. It can be as simple as its
total degree (see `Tape.page`).
-/

section
omit [Zoom]

/-- Single-counter degree. -/
def tick (n : ℕ) : MI Unit := fun _ => n

@[simp] theorem tick_size (n : ℕ) : (tick n).size = n := by
  have e : MI.letters Unit = {()} := by
    exact Finset.ext fun _ => iff_of_true (MI.mem_letters _) (Finset.mem_singleton_self ())
  rw [MI.size, e, Finset.sum_singleton]; rfl

@[simp] theorem tick_of_size (d : MI Unit) : tick d.size = d := by
  change tick (tick (d ())).size = _
  rw [tick_size]; rfl

@[simp] theorem tick_zero : tick 0 = 0 := rfl
theorem tick_one : tick 1 = MI.basis () := funext fun _ => (MI.basis_self ()).symm
theorem tick_add (m n) : tick (m+n) = tick m + tick n := rfl
@[simp] theorem tick_le {m n} : tick m ≤ tick n ↔ m ≤ n :=
  ⟨fun h => h (), fun h _ => h⟩

end

section

variable {B : Type}

/-- Single counter, with freedom to raise the cost. -/
structure Track.Bank (run : Track B) (π : β × (ρ → K) → B)
    (cap : ℕ) (P : Tape Unit β ρ) : Prop where
  sound : run.Sound π {d | d.size ≤ cap} P
  mono {d d' : MI Unit} : d ≤ d' → d'.size ≤ cap → ∀ {f}, P d f → P d' f

/-- Charge total degree. -/
def Tape.page [Finite σ] (P : Tape Unit β ρ) : Tape σ β ρ :=
  fun d => P (tick d.size)

namespace Track.Bank

variable {run : Track B} {π : β × (ρ → K) → B}
variable {cap : ℕ} {P : Tape Unit β ρ}
variable (h : run.Bank π cap P)
include h

theorem stable {m} (hm : m ≤ cap) : Hull.Stable (P (tick m)) :=
  h.sound.stable (show (tick m).size ≤ cap by rwa [tick_size])

theorem raise {m n f} (le : m ≤ n) (hn : n ≤ cap)
    (hf : P (tick m) f) : P (tick n) f :=
  h.mono (tick_le.mpr le) (by rwa [tick_size]) hf

theorem restrict {k} (hk : k ≤ cap) : run.Bank π k P where
  sound := h.sound.restrict (MI.down_size k) (fun _ hd => le_trans hd hk)
  mono le hd := h.mono le (hd.trans hk)

/-- Charge any additive weight in the budget. -/
theorem charge (v : MI σ → ℕ) (zero : v 0 = 0)
    (add : ∀ d e, v (d+e) = v d + v e)
    {D} (down : MI.Down D) (ok : ∀ d ∈ D, v d ≤ cap) :
    run.Sound π D (fun d => P (tick (v d))) :=
  h.sound.regrade (fun d => tick (v d)) (by rw [zero, tick_zero])
    (fun _ _ => by rw [add, tick_add]) down
    (fun _ hd => show (tick _).size ≤ cap by rw [tick_size]; exact ok _ hd)

theorem page [Finite σ] {k} (hk : k ≤ cap) :
    run.Sound π {d : MI σ | d.size ≤ k} P.page :=
  h.charge MI.size MI.size_zero MI.size_add (MI.down_size k) (fun _ hd => le_trans hd hk)

end Track.Bank

end

theorem Track.Bank.deck [Finite σ] [Finite ρ]
    {π : β × (ρ → K) → Sky} {cap : ℕ} {P : Tape Unit β ρ}
    (h : s.air.Bank π cap P) (hm : Mild π) (hc : s.cap ≤ cap) (pos : 1 ≤ cap) :
    s.Deck π (P.page (σ := s.Tag σ)) where
  mild := hm
  sound := h.page hc
  wave := by
    intro i _
    unfold Tape.page
    rw [MI.size_basis]
    exact h.raise (Nat.zero_le _) pos h.sound.one

/-! ## Ledgers -/

/-- Ledger: tests of eligibility at each cost, using the sky coordinates
as spectators. -/
abbrev Ledger := Tape Unit Unit (Fin 3)

/-- The ledger has the necessary closure properties up to `cap`,
and owns the wind's fields at unit cost. -/
structure Ledger.Owns (b : Ledger) (w : Wind s) (π : Sky → Sky) (cap : ℕ) : Prop
    extends Track.Bank s.air (π ∘ Prod.snd) cap b where
  met (i j) : b (MI.basis ()) (fun _ z => w.metric (π z.1) z.2 i j)
  pro (i) : b (MI.basis ()) (fun _ z => w.program (π z.1) i z.2)

namespace Ledger.Owns

variable {cap : ℕ} {b : Ledger} {w : Wind s} {π : Sky → Sky} (h : b.Owns w π cap)
include h

theorem restrict {k} (hk : k ≤ cap) : b.Owns w π k where
  toBank := h.toBank.restrict hk
  met := h.met
  pro := h.pro

theorem venue (ws : s.Specs) {d : MI Unit} (hd : d.size ≤ cap) (i j) :
    b d (fun _ z => s.venue (π z.1) z.2 i j) :=
  h.mono (show 0 ≤ d from fun _ => Nat.zero_le _) hd (h.sound.signal (ws.venue_cue i j))

/-- Run the scene on total-degree accounting. -/
theorem script (ws : s.Specs) (hc : s.cap ≤ cap) (fine : (w.scene π).Fine) :
    (w.scene π).Script (π ∘ Prod.snd) b.page where
  fine := fine
  sky _ := rfl
  g {d} hd i j := by
    simp only [Wind.scene_apply, Wind.take, Tape.page]
    have le : (tick d.size).size ≤ cap := by rw [tick_size]; exact hd.trans hc
    by_cases hd0 : d = 0
    · subst d; simp only [Studio.single_head]
      exact h.venue ws le i j
    by_cases hd1 : d = MI.basis (.inl ())
    · subst d; simp only [Studio.single_entry]
      have hm := h.met i j
      exact (h.sound.stable le).sub
        (show b (tick _) _ by rw [MI.size_basis, tick_one]; exact hm)
        (h.venue ws le i j)
    simp only [Studio.single_other _ _ _ _ hd0 hd1]
    exact (h.sound.stable le).zero
  f j := by
    unfold Tape.page
    rw [MI.size_basis, tick_one]
    exact h.pro j

/-! ## Two consequences

`bill`: the clipped correction is on the ledger.

`fOne`: test the whole evaluated surrogate at the studio's
maximum cost.
-/

variable (ws : s.Specs) (recnu : s.Recordable)
  (hm : Mild (fun p : Unit × Sky => π p.2)) (hc : s.cap ≤ cap)
  (fine : (w.scene π).Fine)
  {d : MI (s.Tag Unit)}
include ws recnu hm hc fine

theorem bill (hd : d.size ≤ s.cap) (i j) :
    b (tick d.size) (fun _ z => (w.take (π z.1)).bill d z.2 i j) :=
  recnu.bill (h.deck hm hc (le_trans ws.cap_pos hc))
    (h.script ws hc fine) ws hd i j

variable [RawTheory]

theorem bare (hd : d.size ≤ s.cap) (i j) :
    b (tick d.size) (fun _ z => (w.take (π z.1)).bare d z.2 i j) := by
  by_cases hk : s.Keep d
  · obtain ⟨_, r⟩ := recnu.thin (h.deck (σ := Unit) hm hc (le_trans ws.cap_pos hc))
    exact r.bare (h.script ws hc fine) ⟨hd,hk⟩ i j
  have hp : 0 < s.count s.marker d :=
    lt_trans Nat.zero_lt_one (lt_of_not_ge hk)
  simp only [Wind.take, ws.bare_single _ _ _ _ hp]
  exact (h.stable (hd.trans hc)).zero

theorem fOne (i j) :
    b (tick s.cap) (fun _ z => (w.take (π z.1)).F1 z.2 i j) := by
  let f (d : MI (s.Tag Unit)) : Strip Unit (Fin 3) :=
    fun _ z => let t := w.take (π z.1); (t.bare + t.bill) d z.2 i j
  have e : (fun (_ : Unit) (z : Perch (Fin 3)) => (w.take (π z.1)).F1 z.2 i j) =
      ∑ d ∈ MI.cap s.cap, f d := by
    funext _ z
    simp only [f, Studio.Take.F1, Series.eval, Finset.sum_apply, Matrix.sum_apply]
  rw [e]
  refine (h.stable hc).sum fun d hd => ?_
  have le := MI.mem_cap.mp hd
  exact h.raise le hc ((h.stable (le.trans hc)).add
    (h.bare ws recnu hm hc fine le i j) (h.bill ws recnu hm hc fine le i j))

end Ledger.Owns

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D
