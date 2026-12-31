module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorJSysWord
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysBeat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldBand

/-!
# Data for junction catalogs

Vocabulary for ADS (jbelt, jfabric, janchor). These catalogs are used
to set up the **system** at one junction.

* `Book` contains the combinatorial labels of all primaries in use.
  Reserve/Solo-R are for the active side; Tanner/Solo-T for the quiet
  side. This data stays fixed across the quiet updates.
* `Album` adds the nominal amplitudes.
* Bootstrapping stages use extensions of catalogs.
* `Book.Net` gives the projection data for the real and imaginary
  slot equations in the final system.

Our probe layers have uniform price exponents for ease of digit selection.
Beat ranges increase in this selection process.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

/-! ## Data -/

set_option backward.isDefEq.respectTransparency.types false in
inductive Team
  | soloR | reserve | soloT | tanner
deriving DecidableEq, Fintype

set_option backward.isDefEq.respectTransparency.types false in
inductive Weight
  | soloR | resHi | resLo | soloT | tanPort | tanNode
deriving DecidableEq, Fintype

def Weight.team : Weight → Team
  | .soloR => .soloR
  | .resHi | .resLo => .reserve
  | .soloT => .soloT
  | .tanPort | .tanNode => .tanner

def Team.side : Team → ℤˣ
  | .soloR | .reserve => -1
  | .soloT | .tanner => 1

def Weight.side (w : Weight) : ℤˣ := w.team.side

instance : Reps Team Team := .standard _
instance : StandardZ Team := .ofStandard _
instance : DiscreteZ Team := .standard
instance [Zoom] : Tabular Team := .finite

instance : Reps Weight Weight := .standard _
instance : StandardZ Weight := .ofStandard _
instance : DiscreteZ Weight := .standard
instance [Zoom] : Tabular Weight := .finite

variable [Zoom]

structure Book where
  Wave : Tablet
  Lock : Tablet
  Probe : Tablet
  freq : Wave → Freq
  voice : Wave → Voice
  weight : Wave → Weight
  bond : Wave → Wave
  lock : Lock → Word Wave
  probe : Probe → Word Wave
  lockTeam : Lock → Team
  layer : Probe → ℕ
  tone : Probe → Beat

structure Album extends Book where
  amp : Wave → K

def Album.power (a : Album) (i : a.Wave) : K := a.amp i ^ 2

namespace Book
variable (b : Book)

def team (i : b.Wave) : Team := (b.weight i).team
def side (i : b.Wave) : ℤˣ := (b.weight i).side

def Only (t : Team) : Prop := ∀ i, b.team i = t

def charge (w : Word b.Wave) : Freq := w.dot b.freq

abbrev Code := Word (b.Lock ⊕ b.Probe)

def read (z : b.Code) : Word b.Wave := z.dot (Sum.elim b.lock b.probe)

end Book

/-! ## Shared prices

Prices here (except the integers) include the weight in `Params`.
-/

namespace Params
variable [Request] [Design] [Forecast] (p : Params)

abbrev shelves := p.m.v 241.5
abbrev storeCap := p.m.v 241.6

/-- Reserve locks have length L + 4. -/
abbrev L := p.m.v 230.05

/-- Tanner locks have length H or H + 1. -/
abbrev H := 5 * p.m.v 230.1

/-- Target spatial radius exponent. -/
abbrev belt := p.ny p.R

/-- Upper price bound on catalog sizes. -/
abbrev volume := p.ny (p.v 230.26)

/-- Solo amplitude enhancement. -/
abbrev boost := p.ny (p.v 230.30)

abbrev rCost := p.fy p.cost
abbrev tCost := (3 * (p.L : ℝ) - 1) * p.rCost

/-- Reference Tanner port power. -/
def mouth : K := mon (2 * p.tCost)

abbrev amplitude : Weight → ℝ
  | .soloR => p.rCost - p.boost
  | .resHi => p.L * p.rCost
  | .resLo => p.rCost
  | .soloT => p.tCost - p.boost
  | .tanPort => p.tCost
  | .tanNode => p.tCost + p.fy p.e' / 2

/-- Exponent for the bond gap. -/
def pole (w : Weight) : ℝ :=
  p.fy p.e + (if w = .tanNode then p.fy p.e' else 0)

/-- Starting probe price. -/
abbrev downbeat := p.fy (p.v 231.5)

/-- Target price for probes in layer `j`. -/
abbrev digit (j : ℕ) := p.downbeat + j * p.bandN

def probeLen (j : ℕ) := ⌈p.digit j / p.tCost⌉₊

abbrev goal := p.fy (p.v 240 * p.v 234.5)

/-- Last layer. -/
def finale := ⌊(500 * p.goal - p.downbeat) / p.bandN⌋₊

/-- Temporal exponent at entry to layer `j`. -/
def width (j : ℕ) : ℝ :=
  (1.2 + 0.4 * j / (p.finale + 2 : ℝ)) * p.fy p.b'

def cutoff (j : ℕ) : Zed :=
  Zed.floor (mon (-((p.width j + p.width (j+1)) / 2)))

end Params

variable [Request] [Design] [Forecast]

namespace Stage
variable (s : Stage)

/-- Common scale C of the hard leg amplitude normalization. -/
def scale : K := K.sqrt (s.n * s.τ)

/-- Leaf exponent for those Tanner-port waves used in a probe. Applies
to amp / scale. This is close to tCost since probes are long. -/
def leaf (j : ℕ) : ℝ := s.digit j / s.probeLen j

/-- Layer-tone combinations to provision in the library. -/
def Need (j : ℕ) (i : Beat) : Prop :=
  j ≤ s.finale ∧ i.Up ∧ (s.slow = 0 → i.2 = 0) ∧ i ∈ Beat.box (s.cutoff j)

end Stage

namespace Book
variable (b : Book)

def limit (n : ℕ) := (100 * n) ^ 10

def ClearVia (m : Ink b.Wave) (z : b.Code) : Prop :=
  m.word = b.read z ∧ z.len ≤ limit m.card

def Clear (m : Ink b.Wave) : Prop :=
  ∃ z, b.ClearVia m z

variable (s : Stage)

def lab (i : b.Wave) : Label := s.frame.lab (b.freq i)
def note (i : b.Wave) : Note := (b.lab s i).note (b.voice i)
def reed (i : b.Wave) : Reed := s.frame.reed (b.note s i)

def pitch (i : b.Wave) : K := (b.lab s i).pitch

def sites : Set K := insert 0 (Set.range (b.pitch s))

def Local (m : Ink b.Wave) : Prop :=
  ∀ i ∈ m, ∀ j ∈ m, Price 0 (b.pitch s i.2 - b.pitch s j.2)

/-- The sectors needed to index a hard or soft profile. The addend `n`
is the local part; `r` can include arbitrary returns and shifts the
frequency by a coarse tone only. -/
def Sector (m : Ink b.Wave) : Prop :=
  ∃ n r, m = n + r ∧ b.Local s n ∧ b.Clear r

end Book

/-! ## Extension -/

structure InBook (a b : Book) where
  wave : a.Wave ↪ b.Wave
  lock : a.Lock ↪ b.Lock
  probe : a.Probe ↪ b.Probe

structure InBook.Respects {a b : Book} (e : InBook a b) : Prop where
  freq (i : a.Wave) : b.freq (e.wave i) = a.freq i
  voice (i : a.Wave) : b.voice (e.wave i) = a.voice i
  weight (i : a.Wave) : b.weight (e.wave i) = a.weight i
  bond (i : a.Wave) : b.bond (e.wave i) = e.wave (a.bond i)
  lock (h : a.Lock) : b.lock (e.lock h) = (a.lock h).push e.wave
  lockTeam (h : a.Lock) : b.lockTeam (e.lock h) = a.lockTeam h
  probe (p : a.Probe) : b.probe (e.probe p) = (a.probe p).push e.wave
  tone (p : a.Probe) : b.tone (e.probe p) = a.tone p
  layer (p : a.Probe) : b.layer (e.probe p) = a.layer p

  lifts_wave : Lifts e.wave
  lifts_lock : Lifts e.lock
  lifts_probe : Lifts e.probe

/-- The embedding covers a team. -/
structure InBook.Full {a b : Book} (e : InBook a b) (t : Team) : Prop where
  wave (i : b.Wave) : b.team i = t → i ∈ Set.range e.wave
  lock (h : b.Lock) : b.lockTeam h = t → h ∈ Set.range e.lock
  probe : t = .tanner → Function.Surjective e.probe

structure InAlbum (a b : Album) extends InBook a.toBook b.toBook

structure InAlbum.Respects {a b : Album} (e : InAlbum a b) : Prop
    extends e.toInBook.Respects where
  amp (i : a.Wave) : b.amp (e.wave i) = a.amp i

def Book.append (a b : Book) : Book where
  Wave := a.Wave.sum b.Wave
  Lock := a.Lock.sum b.Lock
  Probe := a.Probe.sum b.Probe
  freq := Sum.elim a.freq b.freq
  voice := Sum.elim a.voice b.voice
  weight := Sum.elim a.weight b.weight
  bond := Sum.map a.bond b.bond
  lock := Sum.elim (fun h => (a.lock h).push Sum.inl) (fun h => (b.lock h).push Sum.inr)
  probe := Sum.elim (fun p => (a.probe p).push Sum.inl) (fun p => (b.probe p).push Sum.inr)
  tone := Sum.elim a.tone b.tone
  layer := Sum.elim a.layer b.layer
  lockTeam := Sum.elim a.lockTeam b.lockTeam

def Album.append (a b : Album) : Album where
  toBook := a.toBook.append b.toBook
  amp := Sum.elim a.amp b.amp

/-! ## Projection data

Two roots are added to the lock vectors. The duals give coordinates
on the whole span (in liftable arrays). There are distinguished dummy
ports for the restricted-swap response to each probe.
-/

namespace Book

abbrev Index (b : Book) := b.Lock ⊕ Bool

structure Net (b : Book) where
  time : Word b.Wave
  space : Word b.Wave
  dual : b.Index → b.Wave → K
  dummy : b.Probe → Word b.Wave

namespace Net

variable {b : Book} (k : b.Net)

/-- Basis vectors; false is the time root. -/
def basis : b.Index → Word b.Wave :=
  Sum.elim b.lock (fun t => if t then k.space else k.time)

def coeff (p : b.Probe) (u : b.Index) : K :=
  (b.probe p).dot (k.dual u)

/-- Expansion coefficient at a lock. -/
def link (p : b.Probe) (h : b.Lock) : K :=
  k.coeff p (.inl h)

/-- Mixed swap pairing for probe and dummy. -/
def cross (m : b.Wave → K) (p : b.Probe) : K :=
  (b.probe p).dot (fun i => m i * ((k.dummy p) (b.bond i) : K))

end Net
end Book

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
