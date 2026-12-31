module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Day.CubicLaurentCrest
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.CubicLaurentOrder
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Laurent.Source
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.FringeSpool

/-!
# Dilation packets

Setup for the meromorphic analysis of a cubic interaction.

Index of definitions:

* `Packet` specifies the day (`Ready`), interactions (`Index`), and
  split response at all dilation samples (`Book`).
* `Word` indexes a field of the split response (`reply`).
* `Sings` means having an order after factoring off an oscillation.
  `Grade` uses a zoom about a fixed point; see also file `Pitch`.

Working on a packet p:
* `j ∈ p.S.set` dilation samples
* default meshes `p.ice`, `p.yard`, `p.reel` at the packet's rate
* `p.reply w j` a `Probe.Reply`; equations and support as in that file,
  e.g. `p.rows`, `p.dark_ice`.
* `p.legPhase i s` tilted phase of the leaf i, on leg s
* `p.phase w` sum of tilted phases (0 at soft);
  `p.fold` uses phase folding; `p.original` as in the Probe (also folded).
* `p.Twins q`: labels agree except possibly the wave-number; no other
  constraint (`χ` and replies can differ).

Also:
* Asymptotic operations with oscillations (`Sings` API, such as
  `retune`, `real_smul`, `diff`, etc.)
* Working apertures (geometry of meshes `yard`, `ice`; paste with coat;
  some regularity of background and replies)
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Laurent

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped FastAdd
section

open ZoomCalc

variable [Zoom]

/-! ## Sings and wall grade -/

section
variable {X X₀ A A₀ : Type} [Reps X X₀] [Reps A A₀]
  [Prices A] [Arcs A] [SMul K A] [SMul KC A]

/-- Amplitude with respect to a given phase. -/
def amp (φ : K → X → K) (f : K → X → A) (j : K) (x : X) :=
  KC.wave (-φ j x) • f j x

/-- Order after factoring off an oscillation. -/
def Sings (S : Samples) (P : Pad X) (m : ℤ) (φ : K → X → K) (f : K → X → A) : Prop :=
  Order S P m (amp φ f)

def zoom (S : Samples) (x : KV 4) (j : K) (ξ : KV 4) : KV 4 :=
  x + (S.a j)^2 • ξ

abbrev lensMesh : Mesh (KV 4) :=
  .disc (1/100) (disc (1/100) 0)

/-- Zoomed field rebased by the phase at the central point. -/
def rebase (S : Samples) (x : KV 4) (φ : K → KV 4 → K)
    (f : K → KV 4 → A) (j : K) (ξ : KV 4) :=
  KC.wave (-φ j x) • f j (zoom S x j ξ)

/-- Wall grade condition, at a point. -/
abbrev Grade (S : Samples) (x : KV 4) (m : ℤ) (φ : K → KV 4 → K)
    (f : K → KV 4 → A) :=
  Order S lensMesh.pad m (rebase S x φ f)

end

/-! ## Packet data -/

structure Ready (d : Day) : Prop where
  sound : d.Sound
  big : 10^200 ≤ d.k

/-- Data of one cubic interaction across the sampled dilations. -/
structure Packet (d : Day) where
  ready : Ready d
  χ : KV 4 → K
  coat : Coat d χ
  m : WSlot K
  clocks : K × K × K
  eligible : Eligible d (m, clocks)
  r : K → Probe.Triad
  book : Book d χ (m, clocks) r

variable {d : Day}

def Ready.samples (h : Ready d) : Samples :=
  ⟨d.now, h.sound.now, _, h.sound.sharp⟩

namespace Packet

variable (p : Packet d)

abbrev S := p.ready.samples

def J : Fin 3 → K := Laurent.clocks p.clocks
def idx : Index := (p.m,p.clocks)

def rate := pace (p.m.index + 1)

abbrev yard := Mesh.wall p.rate Yard
abbrev ice := Mesh.wall p.rate (d.booth.Ice d.ret)
abbrev reel := Mesh.disc p.rate (d.booth.Reel d.ret)

abbrev lab (i : Fin 3) (j : K) := label p.idx j i

def pot (i : Fin 3) (j : K) := d.chordRaw (p.lab i j) 0

def tilt := Tilt.snap p.m.ell

def pen := d.fleet.pen p.tilt

include p in
theorem sound : d.Sound := p.ready.sound

end Packet

theorem Ready.kit [Catalyst.Theory] (h : Ready d) : d.now.Kit d.booth.beats 1 := by
  apply Catalyst.Theory.kit h.sound.now zero_lt_one
  · exact (h.sound.ground.frugal.data.apply 8).mono (by norm_num)
  · have h' := h.sound.ground.ticks.beats_int
    simpa only [add_halves] using h'.add h'

namespace Packet

variable (p : Packet d)

section
variable [Catalyst.Theory]

theorem slot : d.now.SlotFacts d.booth.beats 1 p.m :=
  p.ready.kit.slot p.eligible.slot

theorem rate_bounds : p.rate ∈ Set.Icc σG (2 * σG) := pace_bounds p.slot.index_lt

end

theorem pitch_lt : pitchRate p.m.index < p.rate := pitchRate_lt _

end Packet

/-! ## Words: single/double/triple, with leg information -/

inductive Word
  | leg (i : Fin 3) (s : Bool)
  | pair (i : Fin 3) (s t : Bool)
  | mixed (i : Fin 3) (s : Bool)
  | soft

namespace Word

open Probe (Reply Triad Feed)

variable (w : Word)

def len : ℕ :=
  match w with
  | .leg .. => 1
  | .pair .. => 2
  | _ => 3

def legs : Set Bool :=
  match w with
  | .leg _ s => {s}
  | .pair _ s t => {s,t}
  | .mixed .. => Set.univ
  | .soft => ∅

/-- The proper pure words (a single leaf or a pair on one leg). -/
def Pure : Prop :=
  match w with
  | .leg .. => True
  | .pair _ s t => s=t
  | _ => False

def reply (r : Triad) : Reply KC :=
  match w with
  | .leg i s => r.leg i s
  | .pair i s t => r.pair i s t
  | .mixed i s => r.mixed i s
  | .soft => r.soft

def feed (r : Triad) : Feed :=
  match w with
  | .leg .. => .none
  | .pair i s t => .bil (r.leg (i+1) s) (r.leg (i+2) t)
  | .mixed i s => r.mixedFeed i s
  | .soft => r.softFeed

variable {A : Type} [AddCommGroup A]

def fold (f : Fin 3 → Bool → A) : A :=
  match w with
  | .leg i s => f i s
  | .pair i s t => if s=t then -f i s else f (i+1) s + f (i+2) t
  | .mixed i s => f i s - f i (!s)
  | .soft => 0

def phase (f : Fin 3 → Bool → A) : A :=
  match w with
  | .leg i s => f i s
  | .pair i s t => f (i+1) s + f (i+2) t
  | .mixed i s => f i s + (f (i+1) (!s) + f (i+2) (!s))
  | .soft => 0

omit [Zoom] in
theorem cyc (f : Fin 3 → A) (i : Fin 3) :
    ∑ j, f j = f i + (f (i+1) + f (i+2)) := by
  rw [Fin.sum_univ_three]
  fin_cases i <;> simp only [Fin.reduceFinMk, Fin.reduceAdd] <;> abel

omit [Zoom] in
theorem phase_mixed (f : Fin 3 → Bool → A) (i : Fin 3) (s : Bool) :
    (mixed i s).phase f = ∑ j, f j (Probe.Triad.split i s j) := by
  rw [cyc _ i]
  have h : i+1 ≠ i := by fin_cases i <;> decide
  have k : i+2 ≠ i := by fin_cases i <;> decide
  simp only [phase, Probe.Triad.split, ↓reduceIte, h, k]

omit [Zoom] in
theorem phase_fold :
    (∀ f : Fin 3 → Bool → A, w.phase f = w.fold f) ∨
    ∃ s, ∀ f : Fin 3 → Bool → A, w.phase f = w.fold f + ∑ i, f i s := by
  cases w with
  | leg | soft => exact .inl fun _ => rfl
  | pair i s t =>
    by_cases h : s=t
    · subst t
      right; refine ⟨s,fun f => ?_⟩
      rw [phase, fold, ite_eq_left rfl, cyc _ i, neg_add_cancel_left]
    · exact .inl fun _ => (ite_eq_right h).symm
  | mixed i s =>
    right; refine ⟨!s,fun f => ?_⟩
    rw [cyc _ i, phase, fold, ← add_assoc (f i s - _), sub_add_cancel]

end Word

/-! ## Equations per word -/

namespace Packet

variable (p : Packet d)

def reply (w : Word) (j : K) : Probe.Reply KC := w.reply (p.r j)

def original (w : Word) (j : K) :=
  w.fold (fun i => d.currentPhase (p.lab i j))

def price (_p : Packet d) (w : Word) : ℝ :=
  match w with
  | .leg .. => -2 * d.tickCost
  | .pair .. => 2 * (-2 * d.tickCost)
  | _ => 3 * (-2 * d.tickCost)

def lit (w : Word) (x : KV 4) := Probe.Window d p.m.chord w.legs x

variable {j : K}

theorem hard (hj : j ∈ p.S.set) (w : Word) (hw : w ≠ .soft) :
    Probe.Hard d (Probe.nominal d) .solo p.m.chord (p.price w) w.legs
      (p.original w j) (p.reply w j) (w.feed (p.r j)) := by
  have b := p.book j hj
  cases w with
  | leg i s => exact (b.first i).hard s
  | pair i s t => exact b.pair i s t
  | mixed i s => exact b.mixed i s
  | soft => exact (hw rfl).elim

theorem decent (hj : j ∈ p.S.set) (w) :
    Probe.Decent d (p.price w) (p.reply w j) := by
  by_cases h : w = .soft
  · subst w; exact (p.book j hj).soft.decent
  · exact (p.hard hj w h).decent

theorem rows (hj : j ∈ p.S.set) (w) :
    Probe.Rows d (Probe.nominal d) (p.reply w j) (w.feed (p.r j)) := by
  by_cases h : w = .soft
  · subst w; exact (p.book j hj).soft.rows
  · exact (p.hard hj w h).rows

theorem single (hj : j ∈ p.S.set) (w : Word) (hw : w.Pure) :
    Probe.Single d p.χ (p.reply w j) := by
  cases w with
  | leg i s => exact ((p.book j hj).first i).single s
  | pair i s t =>
    change s=t at hw
    subst t; exact (p.book j hj).pure i s
  | mixed | soft => exact False.elim hw

theorem hard_of_dark {w : Word} {x} (hn : ¬ p.lit w x) : w ≠ .soft := by
  rintro rfl
  exact hn (fun _ h => False.elim h)

theorem dark_wall (hj : j ∈ p.S.set) {w : Word} {x} (hx : x ∈ Yard) (hn : ¬ p.lit w x) :
    (p.reply w j).1 x = 0 :=
  (p.hard hj w (p.hard_of_dark hn)).wall x hx hn

theorem dark_ice (hj : j ∈ p.S.set) {w : Word} {x} (hx : x ∈ p.ice.s) (hn : ¬ p.lit w x) :
    (p.reply w j).2.1 x = 0 :=
  (p.hard hj w (p.hard_of_dark hn)).ice x hx hn

theorem dark_reel (hj : j ∈ p.S.set) {w : Word} {x} (hx : x ∈ p.reel.s)
    (hn : ¬ p.lit w (d.booth.seat x)) :
    (p.reply w j).2.2 x = 0 :=
  (p.hard hj w (p.hard_of_dark hn)).reel x hx hn

private theorem strip_zero (u : Probe.Reply KC) : Probe.strip d 0 u = u := by
  simp only [Probe.strip, Pi.zero_apply, neg_zero, KC.wave_zero, one_smul]

theorem strip_original (hj : j ∈ p.S.set) (w) :
    Probe.Rolls d .solo (p.price w) (Probe.strip d (p.original w j) (p.reply w j)) := by
  by_cases h : w = .soft
  · subst w
    change Probe.Rolls _ _ _ (Probe.strip d 0 _)
    rw [strip_zero]
    exact (p.book j hj).soft.regular
  · exact (p.hard hj w h).stripped

end Packet

/-! ## Phases

Throughout we'll work with the *tilted* phases over the working fleet,
rather than the original phases for the slot labels; and use a convenient
writing into three terms by order in a.

For hard words we take both
* the sum of the relevant leaf phases (`phase`), and
* the folded version (`fold`), where two phases on one leg are replaced
  by minus the third.

For the soft word we just use phase zero.
-/

namespace Packet

open scoped Matrix

variable (p : Packet d)

def U (s : Bool) (x) := d.booth.u (p.pen.q s x)

def κ := p.m.wavenumber 1

def launch (s : Bool) (x) := p.m.launchPhase 1 (p.U s x) (p.pen.y s x)

def W (s : Bool) (x) :=
  p.m.tilt ⬝ᵥ (Bell.lens d.g p.pen s x *ᵥ p.m.tilt)

def A (i : Fin 3) (s : Bool) (x) := lambda i * p.U s x

def B (i : Fin 3) (s : Bool) (x) :=
  slope i * (K.sqrt p.κ * (p.m.tilt ⬝ᵥ p.pen.y s x))

def C (i : Fin 3) (s : Bool) (x) :=
  (if i = 0 then p.launch s x else 0)
    + p.J i * (clockHz 1 false * p.U s x)
    + ((slope i)^2 / lambda i) * (p.κ * p.W s x)

def total (s : Bool) (x) := p.launch s x + p.κ * p.W s x

def note (i : Fin 3) (s : Bool) (a : K) (x) :=
  p.A i s x / a^2 + p.B i s x / a + p.C i s x

-- Above we have mirrored the formulas for crest in packet notation,
-- to make pieces (e.g. W) accessible by unfolding.

theorem note_eq (i s a) : p.note i s a = d.crest p.m i (p.J i) s a := rfl

def legPhase (i : Fin 3) (s : Bool) (j : K) :=
  p.note i s (p.S.a j)

def phase (w : Word) (j : K) (x) := w.phase (fun i s => p.legPhase i s j x)

def fold (w : Word) (j : K) (x) := w.fold (fun i s => p.legPhase i s j x)

def principal (w : Word) (x) := w.phase (fun i s => p.A i s x)

variable [Catalyst.Theory]

theorem sum_A (s x) : ∑ i, p.A i s x = 0 := by
  simp only [A, ← Finset.sum_mul, Catalyst.Theory.triad.lambda_sum, zero_mul]

theorem sum_B (s x) : ∑ i, p.B i s x = 0 := by
  simp only [B, ← Finset.sum_mul, Catalyst.Theory.triad.slope_sum, zero_mul]

theorem sum_C (s x) : ∑ i, p.C i s x = p.total s x := by
  have e : ∑ i, p.J i = 0 := p.eligible.sum
  simp only [C, Finset.sum_add_distrib, ← Finset.sum_mul, e,
    Catalyst.Theory.triad.variance, zero_mul, one_mul, add_zero]
  simp [total]

theorem sum_note (s a x) : ∑ i, p.note i s a x = p.total s x := by
  simp only [note, Finset.sum_add_distrib, ← Finset.sum_div, p.sum_A, p.sum_B, p.sum_C,
    zero_div, zero_add]

theorem sum_legPhase (s j x) : ∑ i, p.legPhase i s j x = p.total s x :=
  p.sum_note _ _ _

theorem phase_fold (w) :
    p.phase w = p.fold w ∨
      ∃ s, p.phase w = fun j x => p.fold w j x + p.total s x := by
  rcases w.phase_fold (A := K) with e|⟨s,e⟩
  · left; funext j x; exact e _
  · right
    refine ⟨s, ?_⟩
    funext j x
    rw [← p.sum_legPhase s j x]
    exact e _

end Packet

/-! ## Comparing packets -/

namespace Packet

abbrev Twins (p q : Packet d) := Like p.idx q.idx

namespace Twins

variable {p q : Packet d}

theorem chord (h : p.Twins q) : p.m.chord = q.m.chord :=
  congrArg (fun v => v.2.1) h.head

theorem taste (h : p.Twins q) : p.m.taste = q.m.taste :=
  congrArg (fun v => v.2.2) h.head

theorem tilt (h : p.Twins q) : p.tilt = q.tilt :=
  congrArg (fun v : Taste K => Tilt.snap v.1) h.taste

theorem pen (h : p.Twins q) : p.pen = q.pen := congrArg d.fleet.pen h.tilt

theorem U (h : p.Twins q) : p.U = q.U := by
  funext s x; unfold Packet.U; rw [h.pen]

theorem A (h : p.Twins q) : p.A = q.A := by
  funext i s x; unfold Packet.A; rw [h.U]

theorem principal (h : p.Twins q) : p.principal = q.principal := by
  funext w x; unfold Packet.principal; rw [h.A]

theorem index (h : p.Twins q) : p.m.index = q.m.index := by
  have e : p.m.group = q.m.group := congrArg Prod.fst h.head
  unfold WSlot.index
  rw [e]

theorem rate (h : p.Twins q) : p.rate = q.rate := by
  unfold Packet.rate; rw [h.index]

theorem launch_eq (h : p.Twins q) : p.launch = q.launch := by
  have e : p.m.bandlet.2 = q.m.bandlet.2 := h.launch
  funext s x
  unfold Packet.launch WSlot.launchPhase
  rw [h.pen, h.U, h.index, e]

theorem silk (h : p.Twins q) : d.booth.silk p.m = d.booth.silk q.m := by
  unfold Booth.silk WSlot.pol
  rw [h.chord, h.taste]

end Twins
end Packet

end

/-!
# Asymptotic operations with oscillations

Basic order calculus after factoring off a phase.
-/

section

open ZoomCalc

variable [Zoom]

variable {X X₀ Y Y₀ A A₀ : Type}

theorem wave_amp [MulAction KC A] (φ : K → X → K) (f : K → X → A) (j x) :
    KC.wave (φ j x) • amp φ f j x = f j x := by
  rw [amp, smul_smul, ← KC.wave_add, add_neg_cancel, KC.wave_zero, one_smul]

variable [Reps X X₀] [Reps Y Y₀] [Reps A A₀] [Prices A] [Arcs A]
variable {S : Samples} {P P' : Pad X} {Q : Pad Y} {m n : ℤ}
variable {φ ψ : K → X → K} {f f' : K → X → A}

namespace Sings

section
variable [SMul K A] [SMul KC A]

theorem order (h : Sings S P m φ f) : Order S P m (amp φ f) := h

theorem congr (h : Sings S P m φ f)
    (e : ∀ j ∈ S.set, ∀ x ∈ P.s, f j x = f' j x) :
    Sings S P m φ f' :=
  h.order.congr fun _ hj _ hx => congrArg _ (e _ hj _ hx)

theorem phase (h : Sings S P m φ f)
    (e : ∀ j ∈ S.set, ∀ x ∈ P.s, φ j x = ψ j x) :
    Sings S P m ψ f :=
  h.order.congr fun _ hj _ hx => by rw [amp, amp, e _ hj _ hx]

theorem restrict (h : Sings S P m φ f) (e : P' ≤ P) : Sings S P' m φ f :=
  h.order.restrict e

theorem comp (h : Sings S P m φ f) {k} (e : Q.Map P k) :
    Sings S Q m (fun j y => φ j (k y)) (fun j y => f j (k y)) :=
  h.order.comp e

theorem move (h : Sings S P m φ f) {k} (e : (disk.prod Q).Map P k) :
    Sings S Q m (fun j y => φ j (k (S.t j, y))) (fun j y => f j (k (S.t j, y))) :=
  h.order.move e

end

section
variable [SMul K A] [MulAction KC A]

theorem zero_phase : Sings S P m (fun _ _ => 0) f ↔ Order S P m f := by
  have h : amp (fun _ _ => 0) f = f := by
    funext j x
    rw [amp, neg_zero, KC.wave_zero, one_smul]
  rw [Sings, h]

theorem modulate (h : Order S P m f) (φ) :
    Sings S P m φ (fun j x => KC.wave (φ j x) • f j x) := by
  refine h.congr fun _ _ _ _ => ?_
  simp only [amp, smul_smul, ← KC.wave_add, neg_add_cancel, KC.wave_zero, one_smul]

theorem wave (φ : K → X → K) : Sings S P 0 φ (fun j x => KC.wave (φ j x)) :=
  (modulate (Order.const (1:KC)) φ).congr fun _ _ _ _ => mul_one _

end

section
variable [AddCommGroup A] [Module K A] [Cart A] [Module KC A]

theorem zero : Sings S P m φ (fun _ _ => (0:A)) :=
  Order.zero.congr fun _ _ _ _ => (smul_zero _).symm

variable [AddCommGroup A₀] [Module ℝ A₀] [RepsCart A A₀]

theorem mono (h : Sings S P m φ f) (e : n ≤ m) : Sings S P n φ f := h.order.mono e

theorem add (h : Sings S P m φ f) (k : Sings S P m φ f') :
    Sings S P m φ (fun j x => f j x + f' j x) :=
  (h.order.add k.order).congr fun _ _ _ _ => (smul_add _ _ _).symm

theorem neg (h : Sings S P m φ f) : Sings S P m φ (fun j x => -f j x) :=
  h.order.neg.congr fun _ _ _ _ => (smul_neg _ _).symm

theorem sub (h : Sings S P m φ f) (k : Sings S P m φ f') :
    Sings S P m φ (fun j x => f j x - f' j x) :=
  (h.order.sub k.order).congr fun _ _ _ _ => (smul_sub _ _ _).symm

theorem sum {ι : Type*} {s : Finset ι} {v : K → X → ι → A}
    (h : ∀ i ∈ s, Sings S P m φ (fun j x => v j x i)) :
    Sings S P m φ (fun j x => ∑ i ∈ s, v j x i) :=
  (Order.sum (G := fun j x i => KC.wave (-φ j x) • v j x i) (fun i hi => (h i hi).order)).congr
    fun _ _ _ _ => (Finset.smul_sum ..).symm

variable [SMulCommClass K KC A]

theorem real_smul {b : K → X → K}
    (h : Sings S P n φ f) (k : Order S P m b) :
    Sings S P (m+n) φ (fun j x => b j x • f j x) :=
  (k.smul h.order).congr fun _ _ _ _ => smul_comm _ _ _

variable [IsScalarTower K KC A] [PriceSMul KC A]
variable {v : K → X → KC}

theorem smul (h : Sings S P m φ v) (k : Sings S P n ψ f) :
    Sings S P (m+n) (fun j x => φ j x + ψ j x) (fun j x => v j x • f j x) := by
  refine (h.order.smul k.order).congr fun _ _ _ _ => ?_
  simp only [amp, smul_eq_mul, neg_add, KC.wave_add, smul_smul]
  rw [mul_right_comm]

theorem smul_order (h : Sings S P n φ f) (k : Order S P m v) :
    Sings S P (m+n) φ (fun j x => v j x • f j x) :=
  ((zero_phase.mpr k).smul h).phase fun _ _ _ _ => zero_add _

theorem retune (h : Sings S P m φ f) (k : Order S P 0 (fun j x => KC.wave (φ j x - ψ j x))) :
    Sings S P m ψ f := by
  refine ((k.smul h.order).mono (le_of_eq (zero_add m).symm)).congr fun _ _ _ _ => ?_
  rw [amp, amp, smul_smul, ← KC.wave_add, sub_eq_add_neg, add_right_comm,
    add_neg_cancel, zero_add]

end

/-! ## Components -/

section
variable [SMul K A] [SMul KC A] {ι κ : Type}
variable {v : K → X → ι → A} {w : K → X → Matrix ι κ A}

theorem apply (h : Sings S P m φ v) (i) : Sings S P m φ (fun j x => v j x i) :=
  h.order.apply i

theorem pi [Finite ι] (h : ∀ i, Sings S P m φ (fun j x => v j x i)) :
    Sings S P m φ v :=
  Order.pi fun i => h i

theorem entry (h : Sings S P m φ w) (i k) : Sings S P m φ (fun j x => w j x i k) :=
  h.order.entry i k

theorem matrix [Finite ι] [Finite κ] (h : ∀ i k, Sings S P m φ (fun j x => w j x i k)) :
    Sings S P m φ w :=
  Order.matrix fun i k => h i k

variable {B B₀ : Type} [Reps B B₀] [Prices B] [Arcs B] [SMul K B] [SMul KC B]
variable {g : K → X → B} {p : K → X → A × B}

theorem fst (h : Sings S P m φ p) : Sings S P m φ (fun j x => (p j x).1) := h.order.fst

theorem snd (h : Sings S P m φ p) : Sings S P m φ (fun j x => (p j x).2) := h.order.snd

theorem pair (h : Sings S P m φ f) (k : Sings S P m φ g) :
    Sings S P m φ (fun j x => (f j x, g j x)) :=
  h.order.pair k.order

end

section
variable {B B₀ : Type} [Reps B B₀] [Prices B] [Arcs B]
variable [AddCommGroup A] [Module K A] [Cart A] [Module KC A] [IsScalarTower K KC A]
variable [AddCommGroup B] [Module K B] [Cart B] [Module KC B] [IsScalarTower K KC B]
variable [AddCommGroup A₀] [Module ℝ A₀] [RepsCart A A₀]
variable [AddCommGroup B₀] [Module ℝ B₀] [RepsCart B B₀]

theorem linear (h : Sings S P m φ f) (L : A →ₗ[KC] B) :
    Sings S P m φ (fun j x => L (f j x)) :=
  (h.order.linear (L.restrictScalars K)).congr fun _ _ _ _ => map_smul L _ _

end

end Sings

/-! ## Derivatives of oscillating fields -/

variable [AddCommGroup A] [Module K A] [Cart A] [Module KC A]
variable [IsScalarTower K KC A] [SMulCommClass K KC A]
variable [AddCommGroup A₀] [Module ℝ A₀] [RepsCart A A₀]

section
variable [ArcTheory] [ElemTheory] {M : Mesh X}
variable [Prices X] [Arcs X] [AddCommGroup X] [Module K X] [Cart X]

theorem Sings.holAt (h : Sings S M.pad m φ f) (c : M.Cozy)
    (k : Order S M.pad n φ) {j} (hj : j ∈ S.set) {x} (hx : x ∈ M.s) :
    HolAt (f j) x := by
  rw [show f j = _ from (funext (wave_amp φ f j)).symm]
  have hw : HolAt KC.wave (φ j x) := ⟨_,hol_wave _⟩
  exact (hw.comp (k.holAt c hj hx)).smul' (h.order.holAt c hj hx)

variable [PriceSMul KC A]

theorem Sings.diff_eq (h : Sings S M.pad m φ f) (c : M.Cozy)
    (k : Order S M.pad n φ) {j} (hj : j ∈ S.set) {x} (hx : x ∈ M.s) (v : X) :
    KC.wave (-φ j x) • difZ (f j) x v =
      (KC.I * (2 * K.pi : KC) * difZ (φ j) x v) • amp φ f j x +
        difZ (amp φ f j) x v := by
  rw [show f j = _ from (funext (wave_amp φ f j)).symm]
  rw [(((k.holAt c hj hx).hasDifZ v).wave.smul' ((h.order.holAt c hj hx).hasDifZ v)).difZ]
  simp only [smul_add, smul_smul, ← mul_assoc, ← KC.wave_add, neg_add_cancel,
    KC.wave_zero, one_mul, one_smul]

variable [AddCommGroup X₀] [Module ℝ X₀] [RepsCart X X₀]

/-- At top order a derivative acts as its symbol. -/
theorem Shows.amp_diff {g : X → A} {θ : X → K}
    (h : Shows S M.pad m (amp φ f) g) (c : M.Cozy)
    (k : Shows S M.pad (-2) φ θ) (v : X) :
    Shows S M.pad (m-2) (amp φ (fun j x => difZ (f j) x v))
      (fun x => (KC.I * (2 * K.pi : KC) * difZ θ x v) • g x) := by
  have b := ((Shows.const (KC.I * (2 * K.pi : KC))).mul (k.diff c v).ofK).smul h
  rw [show (0 : ℤ) + -2 + m = m-2 by omega] at b
  refine (b.add ((h.order.diff c v).lower (by omega))).congr
    (fun _ hj _ hx => (Sings.diff_eq h.order c k.order hj hx v).symm)
    (fun _ _ => add_zero _)

theorem Sings.diff (h : Sings S M.pad m φ f) (c : M.Cozy)
    (k : Order S M.pad (-2) φ) (v : X) :
    Sings S M.pad (m-2) φ (fun j x => difZ (f j) x v) :=
  let ⟨_,u⟩ := h
  let ⟨_,k⟩ := k
  (u.amp_diff c k v).order

end

/-! ## Further operations -/

omit [IsScalarTower K KC A] in
theorem Sings.paste {χ : X → K} {p : ℝ} {T : Set X}
    (h : Sings S (P.cut T) m φ f) (k : Hem P T p χ) (s : P.Still T) :
    Sings S P m φ (fun j x => χ x • f j x) :=
  (h.order.paste k s).congr fun _ _ _ _ => smul_comm _ _ _

section
variable {B B₀ : Type} [Reps B B₀] [Prices B] [Arcs B] [AddCommGroup B] [Module K B]
  [Cart B] [AddCommGroup B₀] [Module ℝ B₀] [RepsCart B B₀]
variable [Tint A B] [Tint.Plus A B] [Tint.Via K A B] [Tint.Turns A B]

omit [IsScalarTower K KC A] [SMulCommClass K KC A]
include B₀

theorem Sings.bar (h : Sings S P m φ f) :
    Sings S P m (fun j x => -φ j x) (fun j x => Tint.bar (f j x)) := by
  refine h.order.bar.congr fun j _ x _ => ?_
  rw [amp, amp, neg_neg, ← KC.conj_wave]
  apply Tint.ext <;>
    simp only [Tint.re_cmul, Tint.im_cmul, Tint.re_bar, Tint.im_bar, KC.conj_re, KC.conj_im,
      neg_smul, smul_neg]
  abel

end

theorem Sings.mul {u v : K → X → KC}
    (h : Sings S P m φ u) (k : Sings S P n ψ v) :
    Sings S P (m+n) (fun j x => φ j x + ψ j x) (fun j x => u j x * v j x) :=
  h.smul k

omit [IsScalarTower K KC A] in
theorem Sings.scale (h : Sings S P m φ f) (n : ℤ) :
    Sings S P (n+m) φ (fun j x => S.a j ^ n • f j x) :=
  h.real_smul (.monomial n)

section
variable {ι κ ν : Type}
open scoped Matrix

variable [Fintype κ]
variable {u : K → X → Matrix ι κ KC} {w : K → X → Matrix κ ν KC}
variable {v z : K → X → κ → KC}

theorem Sings.dot (h : Sings S P m φ v) (k : Sings S P n ψ z) :
    Sings S P (m+n) (fun j x => φ j x + ψ j x) (fun j x => v j x ⬝ᵥ z j x) :=
  .sum fun i _ => (h.apply i).mul (k.apply i)

variable [Finite ι]

theorem Sings.mulVec (h : Sings S P m φ u) (k : Sings S P n ψ v) :
    Sings S P (m+n) (fun j x => φ j x + ψ j x) (fun j x => u j x *ᵥ v j x) :=
  .pi fun _ => .sum fun _ _ => (h.entry _ _).mul (k.apply _)

variable [Finite ν]

theorem Sings.matMul (h : Sings S P m φ u) (k : Sings S P n ψ w) :
    Sings S P (m+n) (fun j x => φ j x + ψ j x) (fun j x => u j x * w j x) :=
  .matrix fun _ _ => .sum fun _ _ => (h.entry _ _).mul (k.entry _ _)

end

end

/-!
# Working apertures

Some common facts about the setting (geometry, analytic widths,
and the support of the coat).
-/

open scoped RealArith

open ZoomCalc

variable [Zoom]

open Set

namespace Packet

variable {d : Day} (p : Packet d)

theorem yard_le : p.yard ≤ p.ice := by
  exact ⟨yard_subset_ice, fun _ _ => .rfl⟩

include p in
theorem ret_mem : d.ret ∈ Icc (-1) 1 :=
  ⟨(neg_nonpos.mpr zero_le_one).trans p.sound.ground.mem.1,p.sound.ground.mem.2⟩

include p in
theorem ice_belt [SpoolTheory] {r} (hr : r ∈ Icc 0 wallFee) :
    Belt r wallFee (d.booth.Ice d.ret) :=
  belt_ice p.sound.ground.ticks p.sound.ground.frugal hr p.ret_mem

omit [Zoom] in
theorem solo_mem : Probe.Band.solo.rate ∈ Icc 0 wallFee := by
  rw [Probe.Band.rate, wallFee]
  constructor <;> rarith

variable [Catalyst.Theory]

theorem rate_solo : p.rate ≤ Probe.Band.solo.rate :=
  p.rate_bounds.2.trans (by rw [Probe.Band.rate]; rarith)

theorem rate_pos : 0 < p.rate :=
  lt_of_lt_of_le (by rarith) p.rate_bounds.1

theorem rate_mem : p.rate ∈ Icc 0 wallFee :=
  ⟨p.rate_pos.le, p.rate_solo.trans solo_mem.2⟩

theorem solo_yard_le : Probe.Band.solo.space Yard ≤ p.yard :=
  Mesh.cord_mono p.rate_solo le_rfl .rfl

theorem solo_ice_le : Probe.Band.solo.space (d.booth.Ice d.ret) ≤ p.ice :=
  Mesh.cord_mono p.rate_solo le_rfl .rfl

theorem solo_reel_le : Mesh.disc Probe.Band.solo.rate (d.booth.Reel d.ret) ≤ p.reel :=
  Mesh.disc_mono p.rate_solo .rfl

theorem beltYard [SpoolTheory] : Belt p.rate wallFee Yard :=
  belt_yard wallFee_pos p.rate_mem

theorem beltIce [SpoolTheory] : Belt p.rate wallFee (d.booth.Ice d.ret) :=
  p.ice_belt p.rate_mem

theorem map_wall [SpoolTheory] : p.yard.pad.Map p.yard.pad atWall :=
  map_atWall wallFee_pos p.rate_mem

private theorem rate_stored : σG/100 ≤ p.rate :=
  le_trans (by rarith) p.rate_bounds.1

theorem fringe_y : Fringe p.ice.pad 0 d.y := p.sound.stored.fringe_cord p.rate_stored

theorem fringe_g : Fringe p.ice.pad 0 d.g :=
  p.sound.ground.stored.fringe_cord p.rate_stored

theorem fringe_T : Fringe p.ice.pad 0 d.booth.T :=
  p.sound.ground.T.fringe_cord p.rate_stored

theorem hem_coat : Hem p.ice.pad Yard 0 p.χ :=
  ⟨p.coat.fringe.restrict (Mesh.pad_mono (Mesh.cord_mono p.rate_bounds.1 le_rfl .rfl)),
   fun hx => p.coat.zero _ hx⟩

end Packet

variable {d : Day} {p : Packet d}

section
variable [Catalyst.Theory] [SpoolTheory]
variable {A A₀ : Type} [Reps A A₀] [Prices A] [Arcs A] [AddCommGroup A] [Module K A]
  [Cart A] [AddCommGroup A₀] [Module ℝ A₀] [RepsCart A A₀]
variable {f : K → KV 4 → A} {g : KV 4 → A} {m : ℤ}

theorem Packet.paste {r : ℝ} (p : Packet d) (h : Fringe p.yard.pad r g) :
    Fringe p.ice.pad r (fun x => p.χ x • g x) := by
  have le : p.ice.pad.cut Yard ≤ p.yard.pad :=
    fun _ hx => ⟨hx.plot, fun _ ht => (hx.maps ht).2⟩
  simpa only [zero_add] using
    (p.hem_coat.smul_cut (h.restrict le) sat_yard.still).toFringe

theorem Shows.coat (h : Shows p.S p.yard.pad m f g) :
    Shows p.S p.ice.pad m (fun j x => p.χ x • f j x) (fun x => p.χ x • g x) :=
  have le : p.ice.pad.cut Yard ≤ p.yard.pad :=
    fun _ hx => ⟨hx.plot, fun _ ht => (hx.maps ht).2⟩
  (h.restrict le).paste p.hem_coat sat_yard.still

theorem Order.coat (h : Order p.S p.yard.pad m f) :
    Order p.S p.ice.pad m (fun j x => p.χ x • f j x) :=
  let ⟨_, h⟩ := h
  h.coat.order

theorem Sings.coat [Module KC A] [SMulCommClass K KC A]
    {φ} (h : Sings p.S p.yard.pad m φ f) :
    Sings p.S p.ice.pad m φ (fun j x => p.χ x • f j x) :=
  h.order.coat.congr fun _ _ _ _ => smul_comm _ _ _

end

/-! ## Wall aperture facts. -/

variable {x : KV 4}

theorem yard_wall (h : z x = 0) : x ∈ Yard :=
  mem_yard (by rw [h, abs_zero]; exact mul_nonneg (by norm_num) (mon_pos _).le)

theorem foam_wall (h : z x = 0) : x ∈ Foam (1/4) :=
  mem_foam (by rw [h]; exact mul_nonneg (by norm_num) wallUnit_pos.le)

theorem yard_hall : Yard ⊆ Day.hall :=
  fun _ hx => ((price_z_yard hx).high (by rw [wallFee]; rarith)).abs_lt_mon.le

theorem wall_fixed (h : z x = 0) : atWall x = x := by
  change setZ 0 x = x
  rw [setZ,h,sub_zero,zero_smul,add_zero]

theorem wall_land [SpoolTheory] (hx : x ∈ Yard) : z (atWall x) = 0 :=
  (belt_yard wallFee_pos ⟨le_rfl,wallFee_pos.le⟩).z_set hx (anchor_zero wallFee_pos)

/-! ## Raw regularity -/

theorem raw_disc {r : ℝ} {S : Set (KV 4)} (h : Belt r wallFee S) :
    (Probe.Band.raw.space S).Cozy := by
  refine Mesh.cozy_disc fun x hx y hy => h.cozy.sub hx (h.cozy.disc hx ?_)
  have e : (Mesh.cord r wallFee S).cost ≤ Probe.Band.raw.rate := by
    change wallFee ≤ _
    rw [Probe.Band.rate, wallFee]
    rarith
  exact (mem_disc.mp hy).mono e

variable [SpoolTheory]

theorem raw_yard : (Probe.Band.raw.space Yard).Cozy :=
  raw_disc (belt_yard wallFee_pos Packet.solo_mem)

theorem Packet.raw_ice (p : Packet d) : (Probe.Band.raw.space p.ice.s).Cozy :=
  raw_disc (p.ice_belt Packet.solo_mem)

namespace Packet

variable (p : Packet d) {j : K}

theorem hol_y (hj : j ∈ p.S.set) (w) (hx : x ∈ Yard) :
    HolAt (p.reply w j).y x :=
  (p.decent hj w).raw.wall.fst.holAt raw_yard hx

theorem hol_m (hj : j ∈ p.S.set) (w) (hx : x ∈ Yard) :
    HolAt (p.reply w j).m x :=
  (p.decent hj w).raw.wall.snd.holAt raw_yard hx

theorem hol_g (hj : j ∈ p.S.set) (w) (hx : x ∈ p.ice.s) :
    HolAt (p.reply w j).g x :=
  (p.decent hj w).raw.ice.fst.holAt p.raw_ice hx

theorem hol_E (hj : j ∈ p.S.set) (w) (hx : x ∈ p.ice.s) :
    HolAt (p.reply w j).E x :=
  (p.decent hj w).raw.ice.snd.fst.holAt p.raw_ice hx

theorem hol_ξ (hj : j ∈ p.S.set) (w) (hx : x ∈ p.ice.s) :
    HolAt (p.reply w j).ξ x :=
  (p.decent hj w).raw.ice.snd.snd.holAt p.raw_ice hx

end Packet

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Laurent
