module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysBook

/-!
# Catalog requirements

For the junction system, `Book.Valid` collects:
* discrete and quantitative structural requirements (including
  local expansion for Tanner returns);
* geography, clearance, and spectral gaps.

These are the basic conditions for assembling and estimating
the raw equations of the junction. They will hold stage by stage
while extending the catalog. Additional conditions for *closing*
the equations, e.g. arrangements for the detecting words, can
be overlaid.

`Album.Valid` adds prices for nominal amplitudes.

See ADS, in particular the belt, anchor, and fabrication arguments.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Zoom]

def Team.middle : Team → K
  | .soloR => -0.9
  | .reserve => -0.5
  | .soloT => 0.9
  | .tanner => 0.5

def Weight.high (w : Weight) : Bool :=
  w == .resHi || w.team == .tanner

namespace Book

variable (b : Book) {A : Type}

/-- Length at a specified weight. -/
def count (w : Word b.Wave) (c : Weight) : ℕ :=
  w.ink.countP (fun i => b.weight i.2 = c)

def locks (z : Word b.Lock) : Word b.Wave := z.dot b.lock

variable [Request] [Design] [Forecast] (s : Stage)

structure Structural : Prop where
  lifts_weight : Lifts b.weight
  lifts_bond : Lifts b.bond
  lifts_lock : Lifts b.lock
  lifts_lockTeam : Lifts b.lockTeam
  lifts_probe : Lifts b.probe
  lifts_layer : Lifts b.layer
  lifts_tone : Lifts b.tone

  wave_card : Price (-s.volume) (tabCard b.Wave)
  lock_card : Price (-s.volume) (tabCard b.Lock)
  probe_card : Price (-s.volume) (tabCard b.Probe)

  weight_bond (i) : b.weight (b.bond i) = b.weight i
  bond_bond (i) : b.bond (b.bond i) = i
  bond_ne (i) : b.bond i ≠ i

  need (p) : s.Need (b.layer p) (b.tone p)

  lock_team (h) : b.lockTeam h = .reserve ∨ b.lockTeam h = .tanner
  lock_support (h i) : i ∈ (b.lock h).support → b.team i = b.lockTeam h
  lock_simple (h i) : |b.lock h i| ≤ 1
  probe_support (p i) : i ∈ (b.probe p).support → b.weight i = .tanPort
  probe_simple (p i) : |b.probe p i| ≤ 1

  res_uniq (h h' i) : b.lockTeam h = .reserve →
    i ∈ (b.lock h).support → i ∈ (b.lock h').support → h = h'
  res_bond (h h' i) : b.lockTeam h = .reserve →
    i ∈ (b.lock h).support → b.bond i ∈ (b.lock h').support → h = h'
  probe_uniq (p p' i) :
    i ∈ (b.probe p).support → i ∈ (b.probe p').support → p = p'


  /-- Reserve payload counts. -/
  res_count (h) : b.lockTeam h = .reserve →
    b.count (b.lock h) .resHi = 5 ∧ b.count (b.lock h) .resLo = s.L - 1

  /-- One internal bond on low-cost waves. -/
  res_pair (h) : b.lockTeam h = .reserve →
    ∃ i ∈ (b.lock h).support, b.weight i = .resLo ∧
      ∀ k ∈ (b.lock h).support,
        (b.bond k ∈ (b.lock h).support ↔ k = i ∨ k = b.bond i)

  tan_count (h) : b.lockTeam h = .tanner →
    b.count (b.lock h) .tanNode = s.H ∧ b.count (b.lock h) .tanPort ≤ 1

  probe_len (p) : (b.probe p).len = s.probeLen (b.layer p)

  expansion (z : Word b.Lock) (small : z.len ≤ 2 * limit s.storeCap)
      (tan : ∀ h ∈ z.support, b.lockTeam h = .tanner) :
    10 * b.count (b.locks z) .tanPort ≤ b.count (b.locks z) .tanNode ∧
    (2 ≤ z.len → 6 * s.H ≤ 5 * b.count (b.locks z) .tanNode)

/-- Bands on charge. -/
def qBand (s : Stage) (q : K) : Prop :=
  ExactPrice (-s.bandN) q ∨ ExactPrice 0 q

structure Geography : Prop where
  lifts_freq : Lifts b.freq
  lifts_voice : Lifts b.voice

  voice_valid (i) : Voice.Valid (b.lab s i) (b.voice i)
  onMesh (i) : s.OnMesh (b.freq i)
  tuned (i) : s.Tuned (b.note s i)
  q_pos (i) : 0 < (b.lab s i).q
  q_price (i) :
    ExactPrice (if (b.weight i).high then -s.bandN else 0) (b.lab s i).q


  location (i) : |b.pitch s i / mon (-s.belt) - (b.team i).middle| ≤ 0.05
  bond_pitch (i) : Price 0 (b.pitch s (b.bond i) - b.pitch s i)
  lock_local (h) : b.Local s (b.lock h).ink
  probe_local (p) : b.Local s (b.probe p).ink
  spacing (i j) : b.team i ≠ .tanner →
    Price (-s.ny 10) (b.pitch s i - b.pitch s j) →
    Price 0 (b.pitch s i - b.pitch s j)

structure Balance : Prop where
  charge_lock (h) : b.charge (b.lock h) = 0
  charge_probe (p) : b.charge (b.probe p) = (s.sound (b.tone p), 0)
  clear {m : Ink b.Wave} : m.card ≤ s.storeCap → b.Local s m →
    (b.charge m.word).2 = 0 → b.Clear m
  near {m : Ink b.Wave} : m.card ≤ s.storeCap → b.Local s m →
    (b.charge m.word).2 ≠ 0 →
    ∀ i ∈ m, Price 0 ((s.frame.lab (b.charge m.word)).pitch - b.pitch s i.2)
  q_band {m : Ink b.Wave} : m.card ≤ s.storeCap → b.Local s m →
    (b.charge m.word).2 ≠ 0 →
    let q := (s.frame.lab (b.charge m.word)).q
    qBand s q ∧ ((∀ i ∈ m, b.team i.2 = .tanner) → ExactPrice (-s.bandN) q)

end Book

variable [Request] [Design] [Forecast]

namespace Params

variable (p : Params)

abbrev gapWidth := p.fy (40 * p.b')
abbrev rawGap := p.fy ((p.v 230.49)⁻¹)
abbrev pairGap := p.ny (p.v 230.465)

end Params

namespace Book

abbrev Letter (b : Book) := ℤˣ × b.Wave

variable (b : Book) (s : Stage)

def letterFreq (a : b.Letter) : Freq := (a.1 : ℤ) • b.freq a.2

def letterVoice (a : b.Letter) : Voice :=
  if a.1 = 1 then b.voice a.2 else (b.voice a.2).opp

def letterNote (a : b.Letter) : Note :=
  (s.frame.lab (b.letterFreq a)).note (b.letterVoice a)

structure Nonres : Prop where
  gap (m : Ink b.Wave) (i : Beat) :
    m.card ≤ s.storeCap → b.Local s m → (b.charge m.word).2 ≠ 0 →
    s.Allows s.gapWidth i →
    let f := b.charge m.word + (s.sound i, 0)
    s.Gap (s.frame.lab f) s.rawGap ∨
    ∃ a : b.Letter, ∃ j : Beat, j.1 = 0 ∧ s.Allows s.gapWidth j ∧
      f = b.letterFreq a + (s.sound j, 0)
  gap_pair (a a' : b.Letter) :
    (b.bond a.2 ≠ a'.2 ∨ a.1 = a'.1) → Price 0 (b.pitch s a.2 - b.pitch s a'.2) →
    let f := b.letterFreq a + b.letterFreq a'
    f.2 ≠ 0 → s.Gap (s.frame.lab f) s.pairGap

structure Valid : Prop
    extends b.Structural s, b.Geography s, b.Balance s, b.Nonres s

/-! ## Slot selection -/

def Hits (f : Freq) (a : b.Letter) (i : Beat) : Prop :=
  i.1 = 0 ∧ (s.slow = 0 → i.2 = 0) ∧ i ∈ s.beats.set ∧
  f = b.letterFreq a + (s.sound i, 0)

open Classical in
def slot (f : Freq) : Option (b.Letter × Beat) :=
  if h : ∃ p : b.Letter × Beat, b.Hits s f p.1 p.2 then some h.choose else none

end Book

/-! ## Nominal amplitudes -/

namespace Album

variable (a : Album) (s : Stage)

structure Priced : Prop where
  lifts_amp : Lifts a.amp
  amp_pos (i) : 0 < a.amp i
  amp_price (i) : a.weight i ≠ .tanPort →
    ExactPrice (s.amplitude (a.weight i)) (a.amp i)
  port_price (i) : a.weight i = .tanPort →
    Price (s.tCost - s.ny 10) (a.amp i)
  port_low (i) : a.weight i = .tanPort →
    Low (s.tCost + s.ny 10) (a.amp i)
  probe_price (p i) : i ∈ (a.probe p).support →
    ExactPrice (s.leaf (a.layer p)) (a.amp i / s.scale)

structure Valid : Prop extends a.toBook.Valid s, a.Priced s

end Album

/-! ## Projections and restricted swap response -/

namespace Book

variable (b : Book) (s : Stage)

def block : b.Index → Team :=
  Sum.elim b.lockTeam (fun _ => .tanner)

/-- Coefficients for swapping along bonds are real, of one sign
on the Tanner team. -/
structure Mass (m : b.Wave → K) : Prop where
  lifts : Lifts m
  symm (i) : m (b.bond i) = m i
  price (i) : Price (-s.pole (b.weight i) - s.ny (s.v 230.47)) (m i)
  low (i) : Low (-s.pole (b.weight i) + s.ny (s.v 230.47)) (m i)
  sign (i j) : b.team i = .tanner → b.team j = .tanner →
    0 < m i * m j

namespace Net

variable {b} (k : b.Net)

def rootDet : K :=
  let t := s.frame.lab (b.charge k.time)
  let z := s.frame.lab (b.charge k.space)
  t.b * z.q - t.q * z.b

def proj (i j : b.Wave) : K :=
  ∫ᶻ u, (k.basis u).vec i * k.dual u j ∂tabZ b.Index

/-- Basis duals compatible with teams. -/
structure FrameOK : Prop where
  lifts_dual : Lifts (Function.uncurry k.dual)
  lifts_dummy : Lifts k.dummy
  root_low : Low (s.fy 100) (rootDet s k)
  price_dual (u i) : Price (-s.ny (s.v 230.30)) (k.dual u i)
  team_dual (u i) : b.block u ≠ b.team i → k.dual u i = 0
  team_basis (u i) : i ∈ (k.basis u).support → b.team i = b.block u

  diag (u) : (k.basis u).dot (k.dual u) = 1
  off (u v) : u ≠ v → (k.basis u).dot (k.dual v) = 0

  /-- The (oblique) projection fixes the probe vectors. -/
  resolve (p i) : (b.probe p).dot (k.proj i) = (b.probe p).vec i

  team_dummy (p i) : i ∈ (k.dummy p).support → b.weight i = .tanPort

/-- The restricted inverse, also giving the response along ports. -/
structure Resolvent (m : b.Wave → K) (g : b.Wave → b.Wave → K) : Prop where
  lifts : Lifts (Function.uncurry g)
  symm (i j) : g i j = g j i
  team (i j) : b.team i ≠ b.team j → g i j = 0
  span_eq (i j) : (∫ᶻ h, k.proj i h * g h j ∂tabZ b.Wave) = g i j
  left (u i) : (k.basis u).dot (fun j => g i (b.bond j) * m j) = (k.basis u).vec i
  price (i j) : Price (s.pole .tanPort - s.ny (s.v 230.475)) (g i j)
  cross_low (p) : Low (-s.pole .tanPort + s.ny (s.v 230.47)) (k.cross m p)
  echo (p i j) : i ∈ (b.probe p).support →
    Price (s.pole .tanNode - s.ny (s.v 230.475))
      (g i j - (b.probe p).vec i * (k.dummy p).vec j / k.cross m p)

structure Valid : Prop extends FrameOK s k where
  inverse (m) : b.Mass s m → ∃ g, Resolvent s k m g

end Net

/-- The probe phases can be set independently modulo four, keeping
the locks fixed. -/
def Quarters : Prop :=
  ∀ f : b.Probe → Fin 4, Lifts f →
    ∃ g : b.Wave → Fin 4,
      Lifts g ∧ (∀ h, (b.lock h).dot g = 0) ∧ (∀ p, (b.probe p).dot g = f p)

end Book

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
