module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Campaign
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Portrait
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.AMACubic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysPrimCast

/-!
# Layout for trace detection

ADS (jfabric, jbelt, janchor). Here are the specifications on an
experiment layout that will let us prove upper and lower bounds on
the trace measurements. Upper bounds can use layout conditions at a
single experiment. For lower bounds we ask for **Latin campaigns**
of matched experiments, and for additional tagging trials. We want
the lower bounds replicated, so we ask for many groups with such
coverage.

The specifications are purely at nominal frequencies. Actual
experiments will involve measured responses at slightly shifted
frequencies.

* The Tanner probe layouts depend on the net (including the choice
  of expansion coefficients) and on the powers.
* The reserve layouts don't, just on the locks themselves.

This module also introduces the pole-calibrated swap entries and
their variations for a book. Bond pairs are taken in increasing
charge order.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc

variable [Zoom]

namespace Book

open Det

variable [Request] [Design] [Forecast] (b : Book) (s : Stage)

/-! ## Bonds -/

def pair (i : b.Wave) : b.Wave × b.Wave :=
  let j := b.bond i
  if (b.reed s i).q < (b.reed s j).q then (i, j) else (j, i)

def coupon (i : b.Wave) : Bond :=
  (b.reed s (b.pair s i).1, b.reed s (b.pair s i).2)

def Pairs (t : ℝ) : Prop :=
  ∀ i, (b.coupon s i).Valid s t (s.pole (b.weight i))

variable (G : Rest) (n : b.Wave → Note)

def hand (i : b.Wave) : Hand :=
  Hand.of (n (b.pair s i).1) (n (b.pair s i).2)

/-- Swap entry. -/
def swap (i : b.Wave) : K :=
  ((b.hand s n i).m (s.keys G)).re

/-- Relative variation used in measurements. -/
def kappa (H : MF) (i : b.Wave) : KC :=
  (b.hand s n i).kappa (s.keys G) H

end Book

namespace Det

/-! ## Replication -/

/-- Sorting experimental indices into bins. -/
structure Roster (A : Type) where
  Bin : Tablet
  assign : A → Bin

variable [Request] [Design] [Forecast]

abbrev repFee (s : Stage) : ℝ := s.ny (s.v 230.215)
abbrev headcount (s : Stage) : ℝ := -repFee s - s.ny (s.v 230.202)

structure Roster.Valid {A R : Type} [Reps A R] (r : Roster A) (s : Stage) : Prop where
  lifts : Lifts r.assign
  many : ExactPrice (-repFee s) (tabCard r.Bin)

open Classical in
/-- Reserve lock count. -/
def rCount (b : Book) : K :=
  ∫ᶻ h, if b.lockTeam h = .reserve then 1 else 0 ∂tabZ b.Lock

/-! ## Reserve layout

A run specifies a seat and a train for a reserve lock, with r being
the number of satellites. The score tested for soundness is the one
after bringing the train to its destination.
-/

structure Run (b : Book) (r : ℕ) where
  d : K
  h : b.Lock
  σ : Cast b r
  tr : Train r

variable [Stencil] [Chime] {b : Book} {r : ℕ}

namespace Run

variable (u : Run b r) (s : Stage)

/-- Initial reeds before centering. -/
def initial : Score r := b.sreed s ∘ u.σ

def score : Score 0 := u.tr.terminalScore (u.σ.score s u.d)

def socket (j : Fin r) : Bond := u.tr.bond (u.σ.score s u.d) j

structure Valid (t : ℝ) : Prop where
  sits : Sits s u.d
  reserve : b.lockTeam u.h = .reserve
  cast : u.σ.Represents (b.lock u.h)
  seat (i : Quire r) : Price 0 ((asLeg s (u.initial s i)).y - u.d)
  train : u.tr.Valid s t (u.initial s)
  sounded : (u.score s).Sounded s

end Run

/-- Pair the attachments in the five row runs with those in the
five column runs. -/
def Laced (s : Stage) (u : Line → Run b r) : Prop :=
  ∃ e : Equiv.Perm (Fin 5 × Fin r), ∀ p,
    Price (tiny s) ((u (false, p.1)).socket s p.2 -
      (u (true, (e p).1)).socket s (e p).2)

/-- A reserve campaign at the normalized position z.
After bringing the trains to their destinations we want the
scores realizing the campaign (so N must be 0). -/
def RProgram (b : Book) (s : Stage) (t : ℝ) (accept : b.Lock → Prop) (z : K) : Prop :=
  Campaign s fun
    | 0, g => ∃ u : Line → Run b (s.L - 1), Laced s u ∧
        ∀ l, (u l).Valid s t ∧ near s z (u l).d ∧ accept (u l).h ∧ (u l).score s = g l
    | _+1, _ => False

/-- Reserve layout at bond scale t. -/
structure ReserveLayout (b : Book) (s : Stage) (t : ℝ) (r : Roster b.Lock) : Prop where
  roster : r.Valid s
  count : Price (headcount s) (rCount b)
  runs (h) : b.lockTeam h = .reserve →
    ∃ u : Run b (s.L - 1), u.h = h ∧ u.Valid s t
  program (i : r.Bin) : ∃ z : Node s → K, Roomy z ∧
    ∀ j, RProgram b s t (fun h => r.assign h = i) (z j)

/-! ## Tanner layout

In addition to pairing Tanner probes on Latin squares we need to
control the "nuisance terms" in the measurements: we pay for locks
used in a probe expansion and for bonds touched by that probe (or
by its dummy).
-/

namespace Tanner

/-! ### Locks -/

variable {N : ℕ}

/-- Sounding a lock in a chart. -/
def Hear (b : Book) (s : Stage) (d : K) (h : b.Lock) (g : Score N) : Prop :=
  g.Sounded s ∧ ∃ σ : Cast b N, σ.Represents (b.lock h) ∧ σ.score s d = g

def Heard (b : Book) (s : Stage) (d : K) (h : b.Lock) : Prop :=
  ∃ N, ∃ g : Score N, Hear b s d h g

def HearTwin (b : Book) (s : Stage) (d : K) (h : b.Lock) (d' : K) (h' : b.Lock) : Prop :=
  ∃ N, ∃ g g' : Score N, Hear b s d h g ∧ Hear b s d' h' g' ∧ Price (s.ny 2) (g - g')

/-- The remoteness price for terms we'll ignore. -/
abbrev remote (s : Stage) := s.fy 0.01

/-- Approximate expansion and control of the significant
coefficients in a single chart. -/
structure Playlist (k : b.Net) (s : Stage) (d : K) (p : b.Probe) : Prop where
  lifts : Lifts (k.link p)
  supported (h) : b.lockTeam h ≠ .tanner → k.link p h = 0
  mass : Price 0 (∫ᶻ h, |k.link p h| ∂tabZ b.Lock)
  close (i) : Price (remote s) ((b.probe p).vec i -
    ∫ᶻ h, k.link p h * (b.lock h).vec i ∂tabZ b.Lock)
  branch (h) : Price (remote s) (k.link p h) ∨ Heard b s d h

/-! ### Ports and their bonds -/

def here (b : Book) (s : Stage) (d : K) (i : b.Wave) : Reed :=
  localReed d (b.reed s i)

/-- A port wave and partner are both tall here. -/
structure Port (b : Book) (s : Stage) (d : K) (i : b.Wave) : Prop where
  weight : b.weight i = .tanPort
  tall : Tall s (here b s d i)
  mate : Tall s (here b s d (b.bond i))

/-- Twin up two waves with their bonds (in respective charts). -/
structure Twin (b : Book) (s : Stage) (d : K) (i : b.Wave) (d' : K) (i' : b.Wave) : Prop where
  reed : Price (tiny s) (here b s d i - here b s d' i')
  mate : Price (tiny s) (here b s d (b.bond i) - here b s d' (b.bond i'))
  gap : Price (s.pole .tanPort + tiny s) ((b.coupon s i).Gap s - (b.coupon s i').Gap s)

/-- Exactly one bond crossing to the dummy. -/
structure Hooked (k : b.Net) (p : b.Probe) (i : b.Wave) : Prop where
  in_probe : i ∈ (b.probe p).support
  targets : b.bond i ∈ (k.dummy p).support
  unique (j) : j ∈ (b.probe p).support → b.bond j ∈ (k.dummy p).support → j = i

/-! ### Single experiments -/

/-- Power tilt in units of nominal port power. -/
def tilt (a : Album) (s : Stage) (p : a.Probe) : K :=
  (a.probe p).dot (fun i => s.mouth / a.power i)

/-- Data for a Tanner probe experiment. -/
structure Booth (b : Book) (N : ℕ) where
  d : K
  p : b.Probe
  σ : Cast b N
  hook : Quire N

namespace Booth

variable (u : Booth b N)

def score (s : Stage) : Score N := u.σ.score s u.d

def wave (j : Quire N) : b.Wave := (u.σ j).2

def target : b.Wave := b.bond (u.wave u.hook)

/-- Basic qualifications. For phase bookkeeping, a non-fast probe
should have a good expansion at this very seat. For the dummy word
we allow general coefficients. -/
structure Valid (k : b.Net) (s : Stage) : Prop where
  sits : Sits s u.d
  cast : u.σ.Represents (b.probe u.p)
  sounded : (u.score s).Sounded s
  hook : Hooked k u.p (u.wave u.hook)
  port (j) : Port b s u.d (u.wave j)
  dummy (i) : i ∈ (k.dummy u.p).support → Port b s u.d i
  playlist : (b.tone u.p).1 = 0 → Playlist k s u.d u.p

end Booth

/-! ### Matching Latin squares -/

/-- Matched phase token: either both remote or we have the same
coefficient and can twin the locks. -/
def TunePair (k : b.Net) (s : Stage) (u : Booth b N) (h : b.Lock)
    (u' : Booth b N) (h' : b.Lock) : Prop :=
  (Price (remote s) (k.link u.p h) ∧ Price (remote s) (k.link u'.p h')) ∨
  (k.link u.p h = k.link u'.p h' ∧ HearTwin b s u.d h u'.d h')

def PowerPair (a : Album) (s : Stage) (u : Booth a.toBook N) (j : Quire N)
    (u' : Booth a.toBook N) (j' : Quire N) : Prop :=
  Twin a.toBook s u.d (u.wave j) u'.d (u'.wave j') ∧
  a.power (u.wave j) = a.power (u'.wave j')

/-- Pairing conditions (non-fast). -/
structure Match (a : Album) (s : Stage) (k : a.Net) (u : Line → Booth a.toBook N) : Prop where
  level (l) : tilt a s (u l).p = 0
  tune : ∃ e : Equiv.Perm (Fin 5 × a.Lock), Lifts e ∧ ∀ x,
    TunePair k s (u (false, x.1)) x.2 (u (true, (e x).1)) (e x).2
  power : ∃ e : Equiv.Perm (Fin 5 × Quire N), ∀ x,
    PowerPair a s (u (false, x.1)) x.2 (u (true, (e x).1)) (e x).2

/-! ### Frequency tags

For each spin we have targets on a grid in (charge, action).
We'll get at them using the distinguished leg of the dummy.
-/

/-- Accuracy at a target. The test uses the **unoriented** Reed
of a wave (thus positive charge). -/
structure Aimed (b : Book) (s : Stage) (spin q I : K) (i : b.Wave) : Prop where
  spin_eq : (b.reed s i).spin = spin
  charge : Price (s.ny 0.1) ((asLeg s (b.reed s i)).q - q)
  action : Price (s.ny 0.1) ((asLeg s (b.reed s i)).I - I)

/-- Background for tags: sign on the target and a fixed list of
extra targets with signs. -/
structure Card where
  M : ℕ
  sign : ℤˣ
  signs : Fin M → ℤˣ
  q : Fin M → K
  I : Fin M → K

def Card.Loaded (c : Card) : Prop :=
  (c.sign : ℤ) + ∑ j, (c.signs j : ℤ) ≠ 0

structure Tagged (c : Card) (s : Stage) (spin q I : K) (k : b.Net) (u : Booth b N) : Prop where
  aim : Aimed b s spin q I u.target
  extras : ∃ x : Fin c.M → b.Wave,
    (k.dummy u.p).ink =
      (c.sign, u.target) ::ₘ Finset.univ.val.map (fun j => (c.signs j, x j)) ∧
    (∀ j, Aimed b s spin (c.q j) (c.I j) (x j))

/-- Versions with different powers for tag readout: a reference
version u, one with *all* powers multiplied by four, and one with
just the hook power multiplied by four. For comparison with the
third version we refer to its hook. We ask that this third
version also has a nontrivial tilt; it's the experiment we tag.
-/
structure Versions (a : Album) (s : Stage) (u v w : Booth a.toBook N) : Prop where
  twin_v (j) : Twin a.toBook s u.d (u.wave j) v.d (v.wave j)
  twin_w (j) : Twin a.toBook s u.d (u.wave j) w.d (w.wave j)
  power_v (j) : a.power (v.wave j) = 4 * a.power (u.wave j)
  power_w (j) : a.power (w.wave j) = (if j = w.hook then 4 else 1) * a.power (u.wave j)
  tilted : Low (s.ny 50) (tilt a s w.p)

/-! ### All together -/

def Offered (k : b.Net) (s : Stage) (accept : b.Probe → Prop) (z : K) (u : Booth b N) : Prop :=
  u.Valid k s ∧ near s z u.d ∧ accept u.p

def TagTrial (a : Album) (s : Stage) (k : a.Net) (accept : a.Probe → Prop)
    (z : K) (c : Card) (spin q I : K) : Prop :=
  ∃ (N : ℕ) (u v w : Booth a.toBook N),
    Offered k s accept z u ∧ Offered k s accept z v ∧ Offered k s accept z w ∧
    Versions a s u v w ∧ Tagged c s spin q I k w

/-- Experiments at one normalized position, to test one tone. -/
structure Program (a : Album) (s : Stage) (k : a.Net) (tone : Beat)
    (accept : a.Probe → Prop) (z : K) : Prop where
  campaign : Campaign s fun N g =>
    ∃ u : Line → Booth a.toBook N,
      (tone.1 = 0 → Match a s k u) ∧
      ∀ l, Offered k s accept z (u l) ∧ (u l).score s = g l
  tags (spin : K) : tone.1 = 0 → SpinOK spin →
    ∃ (c : Card) (q : Node s → K) (I : Node s → Node s → K),
      c.Loaded ∧ Roomy q ∧ (∀ i, Roomy (I i)) ∧
      ∀ i j, TagTrial a s k accept z c spin (q i) (I i j)

def accept (r : Roster b.Probe) (layer : ℕ) (tone : Beat) (i : r.Bin) (p : b.Probe) : Prop :=
  b.layer p = layer ∧ b.tone p = tone ∧ r.assign p = i

end Tanner

open Tanner in
structure TannerLayout (a : Album) (s : Stage) (k : a.Net) (r : Roster a.Probe) : Prop where
  roster : r.Valid s
  count : Price (headcount s) (tabCard a.Probe)
  locks (h) : a.lockTeam h = .tanner → ∃ d, Sits s d ∧ Heard a.toBook s d h
  booths (p : a.Probe) : ∃ (N : ℕ) (u : Booth a.toBook N), u.p = p ∧ u.Valid k s
  program (l t) : s.Need l t → ∀ i : r.Bin, ∃ z : Node s → K, Roomy z ∧
    ∀ j, Program a s k t (accept r l t i) (z j)

end Det

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
