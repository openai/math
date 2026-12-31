module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysInserts

/-!
# Working with a valid junction catalog

ADS (belt, anchor, fabrication). This is the bookkeeping contract used by the
junction proofs. In particular:

* The combinatorics of clear words. Short codes are unique. A probe in a
  code forces a large population of expensive Tanner letters; we quantify
  how many of the literal probe letters can be lost.
* Geography of primaries, sectors under sums, soundness of slots (including
  after the slow shifts).
* Sparse markers, to allow internal summation when the ambient catalog is
  large.
* Assembly across teams, restriction of operations, and projection
  algebra for the phase system.

Access through `hb.laws hs` for `hb : b.Valid s` (`hs : s.Valid`). Some
parts available under weaker hypotheses as well:
`hb.decoding` (`Structural`), `hb.atlas hs` (`Geography`).
See also the direct lemmas in the imports.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped ZoomCalc.Tablet

namespace Book

variable [Zoom] (b : Book)

/-- Lock-only return (including balanced words). -/
def Pure (m : Ink b.Wave) : Prop :=
  b.Clear m ∧ ∀ p, b.narrator m (.inr p) = 0

def dir (h : b.Lock) (u : ℤˣ) : Ink b.Wave :=
  Word.ink ((u : ℤ) • b.lock h)

def path (p : b.Probe) (u : ℤˣ) : Ink b.Wave :=
  Word.ink ((u : ℤ) • b.probe p)

def amount (m : Ink b.Wave) (w : Weight) : ℕ :=
  m.countP fun a => b.weight a.2 = w

variable [Request] [Design] [Forecast] (s : Stage)

/-! ## Decoding -/

structure Decoding : Prop where
  reserve_len {h} : b.lockTeam h = .reserve → (b.lock h).len = s.L + 4
  tanner_len {h} : b.lockTeam h = .tanner →
    (b.lock h).len = s.H ∨ (b.lock h).len = s.H + 1
  lock_len (h) : 0 < (b.lock h).len ∧ (b.lock h).len ≤ s.m.v 230.11
  probe_len_bounds (p) :
    s.m.v 231.49 < (b.probe p).len ∧ (b.probe p).len ≤ s.m.v 241
  team_witness (h) : ∃ i, b.team i = b.lockTeam h
  tanner_witness (p : b.Probe) : ∃ i, b.team i = .tanner

  eq_narrator {m z} : m.card ≤ s.storeCap → b.ClearVia m z → b.narrator m = z
  lifts_narrator : LiftsOn b.narrator {m | m.card ≤ s.storeCap}
  narrator_add {m n} : m.card + n.card ≤ s.storeCap → b.Clear m → b.Clear n →
    b.narrator (m+n) = b.narrator m + b.narrator n
  narrator_flip {m} : m.card ≤ s.storeCap → b.narrator m.flip = -b.narrator m

  pure_dir (h u) : b.Pure (b.dir h u)
  clear_path (p u) : b.Clear (b.path p u)
  narrator_dir (h u) : b.narrator (b.dir h u) = .single (.inl h) u
  narrator_path (p u) : b.narrator (b.path p u) = .single (.inr p) u
  dir_inj {h k u v} : b.dir h u = b.dir k v → h = k ∧ u = v

  path_inj {p q u v} : b.path p u = b.path q v → p = q ∧ u = v

  lifts_dir : Lifts (Function.uncurry b.dir)
  lifts_path : Lifts (Function.uncurry b.path)
  lifts_pure : LiftsOn b.Pure {m | m.card ≤ s.storeCap}
  pure_of_word_zero {m} : m.card ≤ s.storeCap → m.word = 0 → b.Pure m
  pure_add {m n} : m.card + n.card ≤ s.storeCap → b.Pure m → b.Pure n → b.Pure (m+n)
  pure_flip {m} : m.card ≤ s.storeCap → (b.Pure m.flip ↔ b.Pure m)

  read_res {m h} : m.card ≤ s.storeCap → b.narrator m (.inl h) ≠ 0 →
    b.lockTeam h = .reserve → ∃ u, b.dir h u ≤ m
  read_tan {m h} : m.card ≤ s.storeCap → b.narrator m (.inl h) ≠ 0 →
    b.lockTeam h = .tanner → s.H ≤ b.amount m .tanNode
  /-- A newly read probe provides an intact subpayload, with erased letters
  compensated by Tanner node letters. -/
  read_probe {m p} : m.card ≤ s.storeCap → b.narrator m (.inr p) ≠ 0 →
    ∃ u i e t, b.path p u = i + e ∧ m = i + t ∧ 10*e.card ≤ b.amount t .tanNode
  intact_probe {m p} : m.card ≤ s.storeCap → b.narrator m (.inr p) ≠ 0 →
    (∀ h, b.lockTeam h = .tanner → b.narrator m (.inl h) = 0) →
    ∃ u, b.path p u ≤ m

  probe_cost {m p} : m.card ≤ s.storeCap → b.narrator m (.inr p) ≠ 0 →
    (b.probe p).len ≤ m.card

  pure_res {m} : m.card ≤ s.storeCap → b.Pure m → m.word ≠ 0 →
    (∀ i ∈ m, b.side i.2 = -1) →
    ∃ h u, b.lockTeam h = .reserve ∧ b.dir h u ≤ m ∧
      (b.dir h u = m ∨ s.L + 6 ≤ m.card)
  pure_tan {m} : m.card ≤ s.storeCap → b.Pure m → m.word ≠ 0 →
    (∀ i ∈ m, b.side i.2 = 1) →
    s.H ≤ b.amount m .tanNode ∧
    ((∃ h u, b.lockTeam h = .tanner ∧ b.dir h u = m) ∨ s.H + 2 ≤ m.card)
  no_clear' {m} : m.card ≤ s.storeCap → b.Clear m →
    (m.word.ink.countP fun i => (b.weight i.2).high) ≤ 4 → m.word = 0
  no_clear {m} : m.card ≤ s.storeCap → b.Clear m →
    (m.countP fun i => (b.weight i.2).high) ≤ 4 → m.word = 0

  cue_pure {m} : b.Pure m → b.cue m = 0
  cue_cost {m} : b.cue m ≠ 0 → s.m.v 231.49 < m.card

/-! ## Geography -/

structure Atlas : Prop where
  exact_pitch (i) : ExactPrice (-s.belt) (b.pitch s i)
  price_b (i) : Price (-s.belt - s.bandN) (b.lab s i).b
  price_q (i) : Price (-s.bandN) (b.lab s i).q
  low_q (i) : Low 0 (b.lab s i).q
  freq_axial (i) : (b.freq i).2 ≠ 0
  team_eq {i j} :
    High (-s.belt) (b.pitch s i - b.pitch s j) → b.team i = b.team j

  charge_mesh (w) : s.OnMesh (b.charge w)
  charge_sound_mesh (w i) : s.OnMesh (b.charge w + (s.sound i,0))
  price_freq (i) : Price (s.fy (-2)) (b.freq i)
  price_charge (w) : Price (s.fy (-2)) (b.charge w)
  price_charge_b (w) : Price (-s.belt - s.bandN) (s.frame.lab (b.charge w)).b
  price_charge_q (w) : Price (-s.bandN) (s.frame.lab (b.charge w)).q

  lifts_lab : Lifts (b.lab s)
  lifts_pitch : Lifts (b.pitch s)
  lifts_note : Lifts (b.note s)
  lifts_reed : Lifts (b.reed s)
  lifts_letterFreq : Lifts b.letterFreq
  lifts_letterVoice : Lifts b.letterVoice
  lifts_letterNote : Lifts (b.letterNote s)

  valid_letterVoice (a) : Voice.Valid (s.frame.lab (b.letterFreq a)) (b.letterVoice a)
  tuned_letterNote (a) : s.Tuned (b.letterNote s a)
  pitch_letter (a) : (s.frame.lab (b.letterFreq a)).pitch = b.pitch s a.2
  axial_letter (a) : (b.letterFreq a).2 ≠ 0

  tuned_shift (a) {δ} : Price (s.fy 0.2) δ →
    let n := s.frame.slide δ (b.letterNote s a)
    let l := s.frame.lab (b.letterFreq a + (δ,0))
    s.Tuned n ∧ Voice.Valid l n.2 ∧ n = l.note n.2

/-! ## Hard sectors -/

def hub (m : Ink b.Wave) : K :=
  (s.frame.lab (b.charge m.word)).pitch

structure Origin (m : Ink b.Wave) (i : b.Letter) : Prop where
  mem : i ∈ m
  near : Price 0 (b.hub s m - b.pitch s i.2)
  tanner : b.team i.2 = .tanner →
    ExactPrice (-s.bandN) (s.frame.lab (b.charge m.word)).q

structure Regions : Prop where
  band {m} : m.card ≤ s.storeCap → b.Sector s m → (b.charge m.word).2 ≠ 0 →
    qBand s (s.frame.lab (b.charge m.word)).q
  origin {m} : m.card ≤ s.storeCap → b.Sector s m → (b.charge m.word).2 ≠ 0 →
    ∃ i, b.Origin s m i
  exact_hub {m} : m.card ≤ s.storeCap → b.Sector s m → (b.charge m.word).2 ≠ 0 →
    ExactPrice (-s.belt) (b.hub s m)

  audible {m} : m.card ≤ s.storeCap → b.Sector s m → (b.charge m.word).2 ≠ 0 →
    s.Audible (s.frame.lab (b.charge m.word))

  shift {m δ} :
    m.card ≤ s.storeCap → b.Sector s m → (b.charge m.word).2 ≠ 0 →
    Price (s.fy (-0.1)) δ →
    let l := s.frame.lab (b.charge m.word + (δ,0))
    s.Audible l ∧ Price (s.fy 0.2) (l.pitch - b.hub s m)

  combine {m n} : m.card ≤ s.storeCap → n.card ≤ s.storeCap →
    b.Sector s m → b.Sector s n →
    ((b.charge m.word).2 ≠ 0 → (b.charge n.word).2 ≠ 0 →
      Price 0 (b.hub s m - b.hub s n)) →
    b.Sector s (m+n)

  clash {m n} :
    m.card + n.card ≤ s.storeCap → b.Sector s m → b.Sector s n →
    (b.charge m.word).2 = (b.charge n.word).2 →
    Price (s.fy (-0.1)) ((b.charge m.word).1 - (b.charge n.word).1) →
    b.Clear (m + n.flip)

/-! ## Slots -/

def twin (a : b.Letter) : b.Letter := (-a.1, a.2)

structure Slots : Prop where
  slot_eq_some {f a i} : b.slot s f = some (a,i) ↔ b.Hits s f a i

  slot_neg (f) :
    b.slot s (-f) = (b.slot s f).map fun p => (b.twin p.1, -p.2)
  lifts_slot : LiftsOn (b.slot s) {f | s.OnMesh f}
  slot_letter (a) :
    b.slot s (b.letterFreq a) = some (a,0)
  slot_axial {f} : f.2 = 0 → b.slot s f = none

  slot_tuned {f a j} :
    b.slot s f = some (a,j) → ∀ {δ}, Price (s.fy 0.2) δ →
    let n := s.frame.slide (δ + s.sound j) (b.letterNote s a)
    let l := s.frame.lab (f + (δ,0))
    s.Tuned n ∧ Voice.Valid l n.2 ∧ n = l.note n.2

  slot_cue {m i a j} :
    m.card < s.storeCap → b.Sector s m → s.Allows s.fullWidth i →
    b.slot s (b.charge m.word + (s.sound i,0)) = some (a,j) →
    b.Clear (m + {b.twin a}) ∧ j = i + b.cue (m + {b.twin a}) ∧
      Price 0 (b.hub s m - b.pitch s a.2)

  slot_slow {m i j} :
    m.card < s.storeCap → b.Sector s m →
    s.Allows s.fullWidth i → s.Allows s.fullWidth j → i.1 = j.1 →
    b.slot s (b.charge m.word + (s.sound j,0)) =
    (b.slot s (b.charge m.word + (s.sound i,0))).map fun p => (p.1, p.2 + (j-i))

  gap {m i} :
    m.card < s.storeCap → b.Sector s m → s.Allows s.fullWidth i →
    (b.charge m.word).2 ≠ 0 →
    b.slot s (b.charge m.word + (s.sound i,0)) = none →
    ∀ {δ}, Price (s.fy 0.2) δ →
    s.Gap (s.frame.lab (b.charge m.word + (δ + s.sound i,0))) s.rawGap

  gap_slide {m} {g : ℝ} :
    m.card < s.storeCap → b.Sector s m → (b.charge m.word).2 ≠ 0 →
    g ≤ s.fy 0.1 → s.Gap (s.frame.lab (b.charge m.word)) g →
    ∀ {δ}, Price (s.fy 0.2) δ →
    s.Gap (s.frame.lab (b.charge m.word + (δ,0))) g

  pair_gap {a a'} :
    (b.bond a.2 ≠ a'.2 ∨ a.1 = a'.1) → Price 0 (b.pitch s a.2 - b.pitch s a'.2) →
    let f := b.letterFreq a + b.letterFreq a'
    f.2 ≠ 0 →
    ∀ {δ}, Price (s.fy 0.2) δ →
    s.Gap (s.frame.lab (f + (δ,0))) s.pairGap

/-! ## Sparse marker sets -/

structure Marks (k : ℕ) (S : Set (Ink b.Wave)) : Prop where
  lifts : Lifts (· ∈ S)
  card : ∃ r, TabBound S r ∧ Price (-s.fy 10) r
  zero : 0 ∈ S
  flip {m} : m ∈ S → m.flip ∈ S
  size {m} : m ∈ S → m.card ≤ k
  axial {m} : m ∈ S → (b.charge m.word).2 = 0 → m = 0

  unique {m n} :
    m ∈ S → n ∈ S →
    (b.charge m.word).2 = (b.charge n.word).2 →
    Price (-s.fy (50*s.b')) ((b.charge m.word).1 - (b.charge n.word).1) →
    m = n

  cover {m} :
    m.card ≤ k → b.Local s m →
    ∃ n ∈ S, b.Local s n ∧ b.Clear (m + n.flip)

/-! ## Net algebra -/

namespace Net

variable {b} (k : b.Net)

open Classical in
def N (i j : b.Wave) : K := (if i = j then 1 else 0) - k.proj i j

structure Algebra : Prop where
  lifts_basis : Lifts k.basis
  lifts_proj : Lifts (Function.uncurry k.proj)
  lifts_N : Lifts (Function.uncurry k.N)
  lifts_coeff : Lifts (Function.uncurry k.coeff)
  lifts_link : Lifts (Function.uncurry k.link)

  price_proj (i j) : Price (-s.ny (s.v 230.301)) (k.proj i j)
  price_N (i j) : Price (-s.ny (s.v 230.301)) (k.N i j)
  price_coeff (p u) : Price (-s.ny (s.v 230.30)) (k.coeff p u)

  team_proj {i j} : b.team i ≠ b.team j → k.proj i j = 0
  team_N {i j} : b.team i ≠ b.team j → k.N i j = 0
  team_coeff (p u) : b.block u ≠ .tanner → k.coeff p u = 0

  fix (i u) : (k.basis u).dot (k.proj i) = (k.basis u).vec i
  dot_N (i u) : (k.basis u).dot (k.N i) = 0
  clear_N (i) {m} : b.Clear m → m.word.dot (k.N i) = 0
  idem_proj (i j) :
    (∫ᶻ a, k.proj i a * k.proj a j ∂tabZ b.Wave) = k.proj i j
  idem_N (i j) :
    (∫ᶻ a, k.N i a * k.N a j ∂tabZ b.Wave) = k.N i j

  expand (p i) :
    (∫ᶻ u, k.coeff p u * (k.basis u).vec i ∂tabZ b.Index) = (b.probe p).vec i
  expand_dot (p) {f : b.Wave → K} : Lifts f →
    (∫ᶻ u, k.coeff p u * (k.basis u).dot f ∂tabZ b.Index) = (b.probe p).dot f
  clear_dot {f : b.Wave → K} : Lifts f →
    (∀ u, (k.basis u).dot f = 0) → ∀ {m}, b.Clear m → m.word.dot f = 0

end Net

/-! ## Extension and restriction -/

def Apart (a b : Book) : Prop := ∀ i j, a.team i ≠ b.team j

/-- Working with a valid book. -/
structure Laws : Prop extends b.Decoding s, b.Atlas s, b.Regions s, b.Slots s where
  markers (k) : k ≤ s.shelves → ∃ S, b.Marks s k S
  net {k : b.Net} : Net.FrameOK s k → Net.Algebra s k

variable {b} {a : Book}

/-- Restriction of a catalog to a collection of whole teams. -/
structure Restriction (e : InBook a b) : Prop where
  clear {m} : b.Clear (m.push e.wave) ↔ a.Clear m
  narrator {m} : m.card ≤ s.storeCap →
    b.narrator (m.push e.wave) = (a.narrator m).push e.key
  pure {m} : m.card ≤ s.storeCap → (b.Pure (m.push e.wave) ↔ a.Pure m)
  cue (m) : b.cue (m.push e.wave) = a.cue m
  sector {m} : b.Sector s (m.push e.wave) ↔ a.Sector s m
  slot {m i} :
    m.card < s.storeCap → a.Sector s m → s.Allows s.fullWidth i →
    let f := a.charge m.word + (s.sound i,0)
    b.slot s f = (a.slot s f).map fun p => (e.letter p.1, p.2)

end Book

/-- The junction catalog contract. -/
class BookTheory : Prop where
  decoding [Zoom] [Request] [Design] [Forecast] {s : Stage} {b : Book} :
    b.Structural s → b.Decoding s
  atlas [Zoom] [Request] [Design] [Forecast] {s : Stage} {b : Book} :
    b.Geography s → s.Valid → b.Atlas s
  laws [Zoom] [Request] [Design] [Forecast] {s : Stage} {b : Book} :
    b.Valid s → s.Valid → b.Laws s

  append [Zoom] [Request] [Design] [Forecast] {s : Stage} {a b : Book} :
    a.Valid s → b.Valid s → a.Apart b → s.Valid → (a.append b).Valid s
  appendAlbum [Zoom] [Request] [Design] [Forecast] {s : Stage} {a b : Album} :
    a.Valid s → b.Valid s → a.Apart b.toBook → s.Valid → (a.append b).Valid s
  full_inl [Zoom] [Request] [Design] [Forecast] {s : Stage} {a b : Book} {t : Team} :
    b.Structural s → (∀ i, b.team i ≠ t) → (InBook.inl a b).Full t
  full_inr [Zoom] [Request] [Design] [Forecast] {s : Stage} {a b : Book} {t : Team} :
    a.Structural s → (∀ i, a.team i ≠ t) → (InBook.inr a b).Full t

  restrict [Zoom] [Request] [Design] [Forecast] {s : Stage} {a b : Book} {e : InBook a b} :
    e.Respects → e.Whole → a.Valid s → b.Valid s → s.Valid → Book.Restriction s e

-- Shortcuts for dot notation.

namespace Book.Structural
export BookTheory (decoding)
end Book.Structural

namespace Book.Geography
export BookTheory (atlas)
end Book.Geography

namespace Book.Valid
export BookTheory (laws append)
end Book.Valid

namespace Album.Valid
export BookTheory (appendAlbum)
end Album.Valid

namespace InBook.Respects
export BookTheory (restrict)
end InBook.Respects

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
