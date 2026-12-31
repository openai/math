module

public import OAI.Analysis.AsymptoticField.Hyperfinite.ExcursionAddresses
public import OAI.Analysis.AsymptoticField.Hyperfinite.ScheduleSignatures
import OAI.Analysis.AsymptoticField.Hyperfinite.Basic

/-!
# The excursion syntax for paper I (tail)

* words of traversal events,
* cyclic symmetry at selected chunk levels of the winding tree,
* constructor for the opened comparison schedule.

We work flat (fully unrolled words). Instead of parsing these into blocks
at all levels simultaneously, we express the symmetry just one level at a time,
by a partition into cyclic blocks at that level and residual events at shallower levels.

Also includes the gap syntax: the word after muting a gap of levels is described
by repetition counts. For fixed repetition count it has a template independent
of the gap length, and vice versa.

Finally introduce depth parameters (`Drum`), and state exactly what
we can say about a muted family (`GapLaws`).
-/

open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section

namespace Hyperfinite.Excursion
open AsymptoticField

/-- Basic weave: wrapping rule to place a loop into a rotating chunk excursion.
One chunk consists of `d` Single steps. -/
structure Weft where
  /-- Single winding degree. -/
  m : ℕ
  /-- Chunk length in Singles. -/
  d : ℕ
  scheme : Scheme
  deriving Inhabited

namespace Word

variable (w : Word Spot)

def twist (δ : ℕ → Ang) (w : Word Spot) : Word Spot := w.recolor (·.twist δ)

def prepend (a : List Ang) (w : Word Spot) : Word Spot := w.recolor (·.prepend a)

def Depth (p : ℕ → Prop) (U : Word Spot) : Prop := ∀ e ∈ U, p e.atom.depth

def Lower (h : ℕ) : Prop := Depth (h ≤ ·) w

def Upper (h : ℕ) : Prop := Depth (· < h) w

/-- Trace compatibility of a positive-direction word from address `a` to `b`. -/
inductive Trace : List Ang → Word Spot → List Ang → Prop
  | nil (a) : Trace a [] a
  | cons (e : Evt Spot) {w b} (h : Trace e.atom.dst w b) :
      Trace e.atom.src (e :: w) b

end Word
namespace Weft

variable (w : Weft)

def Valid : Prop := 1 < w.m ∧ 0 < w.d ∧ 0 < w.scheme.n

def M := w.m ^ w.d

def clock (l : ℕ) : ℝ := ((w.M : ℝ) ^ 4)⁻¹ ^ l

/-- Twist a single chunk by angle θ. -/
def shift (a : ℕ) (θ : Ang) (i : ℕ) : Ang :=
  if w.d * a ≤ i ∧ i < w.d * a + w.d then (w.m ^ (i - w.d * a)) • θ else 0

def inch : Ang := ((w.scheme.n : ℝ)⁻¹ : ℝ)

/-- One rotation block at chunk level `a`, specified by descent `X` and return `Y`
at the first rotation. -/
def ring (a : ℕ) (X Y : Word Spot) (opened : Bool := false) : Word Spot :=
  w.scheme.word opened (fun i => X.twist (w.shift a (i • w.inch)))
    (fun i => Y.twist (w.shift a (i • w.inch)))

/-- Allowed blocks at level a: residual shallower events, and full rotation blocks.
The latter have all events at or deeper than the level in question. -/
def Block (a : ℕ) (U : Word Spot) : Prop :=
  U.Upper (w.d * a) ∨ ∃ X Y, Word.Lower X (w.d * a) ∧ Word.Lower Y (w.d * a) ∧
    (U = w.ring a X Y false ∨ U = (w.ring a X Y false).back)

/-- Cyclically symmetric at the chosen chunk level: decomposable into blocks.
The key consequence: angle shift by one grid step, through this chunk,
will not change the action. -/
def Cyclic (a : ℕ) (U : Word Spot) : Prop :=
  ∃ parts, U = List.flatten parts ∧ ∀ p ∈ parts, w.Block a p

def Sym (U : Word Spot) : Prop := ∀ a, w.Cyclic a U

/-! ## Sample excursions -/

/-- Unrotated chunk descent. -/
def down (h : ℝ) : Word Spot :=
  (List.range w.d).map fun i => ⟨⟨List.replicate i 0, 0, true⟩, h⟩

def up (h : ℝ) : Word Spot :=
  (List.range w.d).reverse.map fun i => ⟨⟨List.replicate i 0, 0, false⟩, h⟩

def ret (h : ℝ) (child : Word Spot) : Word Spot :=
  child.prepend (List.replicate w.d 0) ++ w.up h

def wrap (h : ℝ) (child : Word Spot) (opened : Bool) : Word Spot :=
  w.ring 0 (w.down h) (w.ret h child) opened

def tower (h : ℝ) (child : Word Spot) : ℕ → Word Spot
  | 0 => child
  | l + 1 => w.wrap h (tower h child l) false

/-- Wrapped traversal adding `l` layers to a child schedule. -/
def sky (child : Word Spot) (l : ℕ) : Word Spot :=
  w.tower (w.clock l) child l

/-- Signed sample word at variable depth and various short shifts. -/
def series (child : Word Spot) (P : Word ℕ) (l : ℕ) : Word Spot :=
  P.subst (fun s => w.sky child (l + s))

/-- Remainder after opening first descent and taking off child. -/
def flap (h : ℝ) (child : Word Spot) : Word Spot :=
  (w.wrap h child true).drop child.length

/-- Remainder after opening all the way to a child and taking it off. -/
def train (h : ℝ) (child : Word Spot) : ℕ → Word Spot
  | 0 => []
  | l + 1 =>
      (train h child l).prepend (List.replicate w.d 0) ++ w.flap h (w.tower h child l)

/-- Opened sample, now starting at depth `w.d * l`. -/
def opened (child : Word Spot) (l : ℕ) : Word Spot :=
  child.prepend (List.replicate (w.d * l) 0) ++ w.train (w.clock l) child l

end Weft

/-! ## Suppressing an interval of depths -/

namespace Gap

/-- Retain an event outside the muted depth interval `[lo, hi)`. -/
def keep (lo hi i : ℕ) : Bool :=
  i < lo || hi ≤ i

def angle (lo hi i : ℕ) (θ : Ang) : Ang :=
  if keep lo hi i then θ else 0

/-- Insert width `n` at depth `lo` in pre-gap addressing. -/
def insert (lo n : ℕ) (s : Spot) : Spot :=
  if lo ≤ s.depth then
    { s with anc := s.anc.take lo ++ List.replicate n 0 ++ s.anc.drop lo }
  else s

def stamp (A : Spot → Spot) (t : ℝ) (e : Evt (Spot × Bool)) : Evt Spot :=
  ⟨A e.atom.1, if e.atom.2 then t * e.dur else e.dur⟩

/-- Recover a muted event from its pre-gap tagged address. Tag indicates event duration
scales under opening the gap. -/
def grow (lo n : ℕ) (h : ℝ) := stamp (insert lo n) h

/-- Play some rows repeatedly. -/
def play {α : Type} (L : List (Word α × Bool)) (k : ℕ) : Word α :=
  L.flatMap fun p => if p.2 then p.1.repeatN k else p.1

end Gap

def Word.mute (U : Word Spot) (lo hi : ℕ) : Word Spot :=
  Word.recolor (U.filter (Gap.keep lo hi <| ·.atom.depth)) (·.alter (Gap.angle lo hi))

namespace Weft

variable (w : Weft)

/-- Compressed excursion: ancestors in gap constant, repeat deep excursion directly. -/
def skyGap (child : Word Spot) (l f k g : ℕ) : Word Spot :=
  let h := w.clock (l + g)
  let deep := (w.tower h child (l - f)).repeatN k
  w.tower h (deep.prepend (List.replicate (w.d * g) 0)) f

def seriesGap (child : Word Spot) (P : Word ℕ) (l f k g : ℕ) : Word Spot :=
  P.subst (fun s => w.skyGap child (l + s) f k g)

end Weft

abbrev HSpot := Hyper Spot
abbrev HWeft := Hyper Weft

end Hyperfinite.Excursion

namespace Hyperfinite.Hyper
open Excursion

/-! ## Lifted -/

def anc (s : HSpot) : Hyper (List Ang) := ⌜(↧s).anc⌝

def angle (s : HSpot) : Hyper Ang := ⌜(↧s).angle⌝

def down (s : HSpot) : Hyper Bool := ⌜(↧s).down⌝

def src (s : HSpot) : Hyper (List Ang) := ⌜(↧s).src⌝
def dst (s : HSpot) : Hyper (List Ang) := ⌜(↧s).dst⌝

def prepend (s : HSpot) (l : Hyper (List Ang)) : HSpot :=
  ⌜(↧s).prepend ↧l⌝

def depth (s : HSpot) : Hyper ℕ := ⌜(↧s).depth⌝

def twist (s : HSpot) (δ : Hyper (ℕ → Ang)) : HSpot :=
  ⌜(↧s).twist ↧δ⌝

def twistAll (U : Schedule Spot) (δ : Hyper (ℕ → Ang)) : Schedule Spot :=
  ⌜(↧U).twist ↧δ⌝

def prependAll (U : Schedule Spot) (a : Hyper (List Ang)) : Schedule Spot :=
  ⌜(↧U).prepend ↧a⌝

def UpperDepth (U : Schedule Spot) (h : Hyper ℕ) : Prop :=
  ⌜(↧U).Upper ↧h⌝.truth

def Trace (U : Schedule Spot) (a b : Hyper (List Ang)) : Prop :=
  ⌜Word.Trace ↧a ↧U ↧b⌝.truth

def mute (U : Schedule Spot) (lo hi : Hyper ℕ) : Schedule Spot :=
  ⌜(↧U).mute ↧lo ↧hi⌝

def play {α : Type} (L : Hyper (List (Word α × Bool))) (k : Hyper ℕ) : Schedule α :=
  ⌜Gap.play ↧L ↧k⌝

variable (w : HWeft)

def ValidWeft : Prop := ⌜(↧w).Valid⌝.truth

def m : Hyper ℕ := ⌜(↧w).m⌝

def d : Hyper ℕ := ⌜(↧w).d⌝

def scheme : HScheme := ⌜(↧w).scheme⌝

def M : Hyper ℕ := ⌜(↧w).M⌝

def clock (l : Hyper ℕ) : Hyper ℝ := ⌜(↧w).clock ↧l⌝

def shift (a : Hyper ℕ) (θ : Hyper Ang) : Hyper (ℕ → Ang) :=
  ⌜(↧w).shift ↧a ↧θ⌝

def inch : Hyper Ang := ⌜(↧w).inch⌝

def Cyclic (a : Hyper ℕ) (U : Schedule Spot) : Prop :=
  ⌜(↧w).Cyclic ↧a ↧U⌝.truth

def Sym (U : Schedule Spot) : Prop :=
  ⌜(↧w).Sym ↧U⌝.truth

def sky (child : Schedule Spot) (l : Hyper ℕ) : Schedule Spot :=
  ⌜(↧w).sky ↧child ↧l⌝

def series (child : Schedule Spot) (P : Schedule ℕ) (l : Hyper ℕ) : Schedule Spot :=
  ⌜(↧w).series ↧child ↧P ↧l⌝

def opened (child : Schedule Spot) (l : Hyper ℕ) : Schedule Spot :=
  ⌜(↧w).opened ↧child ↧l⌝

def seriesGap (child : Schedule Spot) (P : Schedule ℕ) (l f k g : Hyper ℕ) :
    Schedule Spot :=
  ⌜(↧w).seriesGap ↧child ↧P ↧l ↧f ↧k ↧g⌝

end Hyperfinite.Hyper

namespace Hyperfinite.Excursion
open AsymptoticField

open Classical in
/-- Play the pulse forward or backwards according to orientation. -/
def Screen.time [Scale] (s : HSpot) (t : 𝓡) : 𝓡 :=
  if s.down = Hyper.std true then t else 1 - t

end Hyperfinite.Excursion

/-! ## The trace of an excursion -/

namespace Hyperfinite.Excursion.Word

open AsymptoticField

variable {a b c : List Ang} {w v : Word Spot}

lemma Trace.eq (h : Trace a [] b) : a = b := by cases h; rfl

lemma Trace.append (h : Trace a w b) (k : Trace b v c) : Trace a (w ++ v) c := by
  induction h with
  | nil => exact k
  | cons e _ ih => exact .cons _ (ih k)

lemma Trace.flatten {parts : List (Word Spot)} (h : ∀ w ∈ parts, Trace a w a) :
    Trace a parts.flatten a := by
  induction parts with
  | nil => exact .nil _
  | cons w _ ih => exact (h w (.head _)).append (ih (fun _ h' => h _ (.tail _ h')))

lemma Trace.map (h : Trace a w b) (f : Evt Spot → Evt Spot) (g : List Ang → List Ang)
    (hs : ∀ e, (f e).atom.src = g e.atom.src)
    (hd : ∀ e, (f e).atom.dst = g e.atom.dst) :
    Trace (g a) (w.map f) (g b) := by
  induction h with
  | nil => exact .nil _
  | cons e _ ih =>
    rw [← hs]
    exact .cons _ (by rw [hd]; exact ih)

lemma Trace.dil (h : Trace a w b) (d) : Trace a (w.dil d) b :=
  h.map _ id (fun _ => rfl) (fun _ => rfl)

lemma Trace.prepend (h : Trace a w b) (l) : Trace (l ++ a) (w.prepend l) (l ++ b) :=
  h.map _ (l ++ ·) (fun e => e.atom.src_prepend l) (fun e => e.atom.dst_prepend l)

set_option backward.isDefEq.respectTransparency false in
lemma Trace.twist (h : Trace a w b) (δ) :
    Trace (a.mapIdx (fun i x => δ i + x)) (w.twist δ)
      (b.mapIdx (fun i x => δ i + x)) := by
  refine h.map _ (fun l => l.mapIdx _) ?_ ?_
  · intro e; simp [Evt.recolor, Spot.src]; split <;> simp [List.mapIdx_append]
  · intro e; simp [Evt.recolor, Spot.dst]; split <;> simp [List.mapIdx_append]

lemma Trace.src (h : Trace a w b) (hn : 0 < w.length) :
    (w.getD 0 default).atom.src = a := by
  cases h with
  | nil => simp at hn
  | cons => rfl

lemma Trace.dst (h : Trace a w b) {i} (hi : i + 1 = w.length) :
    (w.getD i default).atom.dst = b := by
  induction h generalizing i with
  | nil => simp at hi
  | @cons e w' b' tail ih =>
    cases i with
    | zero =>
      have : w' = [] := by simpa using hi.symm
      subst w'
      exact tail.eq
    | succ i => exact ih (Nat.succ.inj hi)

lemma Trace.step (h : Trace a w b) {i} (hi : i + 1 < w.length) :
    (w.getD i default).atom.dst = (w.getD (i + 1) default).atom.src := by
  induction h generalizing i with
  | nil => simp at hi
  | cons e tail ih =>
    cases i with
    | zero => exact (tail.src (Nat.lt_of_succ_lt_succ hi)).symm
    | succ i => exact ih (Nat.lt_of_succ_lt_succ hi)

lemma Depth.prepend {p q} (h : Depth p w) (l)
    (hp : ∀ i, p i → q (l.length + i)) : Depth q (w.prepend l) := by
  intro e he
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
  simpa [Evt.recolor] using hp _ (h x hx)

end Hyperfinite.Excursion.Word

namespace Hyperfinite.Hyper

open Excursion

variable {a b c : Hyper (List Ang)} {U V : Schedule Spot} {k : Hyper ℕ}

lemma Trace.append (h : U.Trace a b) (h' : V.Trace b c) : (U ++ V).Trace a c := by
  transfer i [h, h']; exact h.append h'

lemma Trace.prependAll (h : U.Trace a b) (l) :
    (U.prependAll l).Trace (l ++ a) (l ++ b) := by
  transfer i [h]; exact h.prepend _

lemma UpperDepth.prependAll (h : U.UpperDepth k) (l) :
    (U.prependAll l).UpperDepth (l.length + k) := by
  transfer i [h]
  exact h.prepend _ (fun _ he => Nat.add_lt_add_left he _)

lemma upperDepth_iff : U.UpperDepth k ↔ ∀ e ∈ U, e.atom.depth < k := by
  transfer i; exact Iff.rfl

lemma UpperDepth.mono {j} (h : U.UpperDepth j) (le : j ≤ k) : U.UpperDepth k :=
  upperDepth_iff.mpr fun e he => (upperDepth_iff.mp h e he).trans_le le

end Hyperfinite.Hyper

/-! ## Depth parameters

All depths in Single steps unless counting chunks (indicated).
-/

namespace Hyperfinite.Excursion
open AsymptoticField

/-- Parameters for one depth comparison (and its variable-length siblings). -/
structure Drum where
  w : HWeft
  /-- Near sample length, in chunks. -/
  j : Hyper ℕ
  /-- Full traversal length, in chunks. -/
  N : Hyper ℕ

/-- Roots are Laurent monomials in the alphabet.
Per chunk: A = normalized horizontal contraction, S = dilation of workspace,
B = multiplicity of child in the traversal.
Negative rate means strictly positive power of A; A is small relative
to any monomial of S and B. -/
structure Alphabet where
  A : Hyper ℝ
  S : Hyper ℝ
  B : Hyper ℝ

namespace Alphabet

variable (r : Alphabet)

def mono (i j k : ℤ) : Hyper ℝ :=
  r.A.ipow (.std i) * r.S.ipow (.std j) * r.B.ipow (.std k)

def neg : Set (Hyper ℝ) := {x | ∃ i j k, 0 < i ∧ x = r.mono i j k}

def nonneg : Set (Hyper ℝ) := {x | ∃ i j k, i ≤ 0 ∧ x = r.mono i j k}

end Alphabet

namespace Drum

variable (d : Drum)

/-- Spot depth cap (exclusive). -/
def cap := d.w.d * (3 * d.N)

def allowed (s : HSpot) : Prop := s.depth < d.cap

def alphabet (α σ : Hyper ℝ) : Alphabet :=
  ⟨α.ipow d.w.d, σ.ipow d.w.d, d.w.scheme.count.up⟩

variable [Scale]

/-- Validity in one depth comparison: all basic number costs are slow;
one near sample reaches genuine positive-power stretch, but even a full
traversal only has moderate stretch. -/
structure Valid : Prop where
  w : d.w.ValidWeft
  q_big : d.w.scheme.q.Big
  q_small : d.w.scheme.q.Small
  chunks_small : d.N.Small
  steps_small : d.w.d.Small
  winding_small : d.w.M.Small
  trips : (d.w.scheme.count.ipow d.N).Small
  j_big : d.j.Big
  j_le : d.j ≤ d.N
  poly : (d.w.M.ipow d.N).Poly
  stretch : 1 < ‖(d.w.M.ipow d.j).colNat‖

/-! ## Schedule properties for the depth rates argument -/

abbrev Fits := ScheduleFits d.allowed

/-- Permitted child: shallow enough to leave room for a full comparison. -/
structure Child (W : Schedule Spot) : Prop where
  fits : ScheduleFits (fun s : HSpot => s.depth < d.w.d * d.N) W
  sym : d.w.Sym W

structure GapLaws (C : Schedule Spot) (P : Schedule ℕ) (s l f : Hyper ℕ) : Prop where
  mute (g : Hyper ℕ) :
    (d.w.series C P (l + g)).mute (d.w.d * f) (d.w.d * (f + g)) =
      d.w.seriesGap C P l f (d.w.scheme.count.ipow g) g
  adapted (k : Hyper ℕ) : ∃ W : Schedule (Spot × Bool),
    (∀ e ∈ W, e.atom.fst.depth < d.w.d * f → e.atom.snd = Hyper.std true) ∧
    ∀ g, d.w.seriesGap C P l f k g =
      W.imap ⌜Gap.grow ↧(d.w.d * f) ↧(d.w.d * g) ↧(d.w.clock g)⌝
  echo (g) : ∃ L : Hyper (List (Word Spot × Bool)),
    ∀ k, d.w.seriesGap C P l f k g = L.play k
  cyclic (k g a) (ha : a < f ∨ f + g ≤ a) :
    d.w.Cyclic a (d.w.seriesGap C P l f k g)
  fits (k g : Hyper ℕ) (hk : k.Small) (hg : l + g + s ≤ d.N + d.j) :
    d.Fits (d.w.seriesGap C P l f k g)

/-! ## Count bounds -/

namespace Valid

variable {d} (v : d.Valid)
include v

lemma d_pos : 0 < d.w.d := by
  have h := v.w
  transfer i [h]; exact h.2.1

lemma n_pos : 0 < d.w.scheme.n := by
  have h := v.w
  transfer i [h]; exact h.2.2

lemma count_pos : 0 < d.w.scheme.count := by
  have h := v.n_pos
  transfer i [h]; unfold Scheme.count; positivity

lemma trips_small {l} (hl : l ≤ d.N + d.j) : (d.w.scheme.count.ipow l).Small := by
  have hp := v.count_pos
  have hj := v.j_le
  apply (v.trips.mul v.trips).mono
  transfer i [hl, hj, hp]
  rw [← pow_add]
  exact Nat.pow_le_pow_right hp (hl.trans (by omega))

lemma N_pos : 0 < d.N := v.j_big.pos.trans_le v.j_le

lemma M_one : 1 ≤ d.w.M := by
  have h := v.w
  transfer i [h]; exact one_le_pow₀ h.1.le

lemma total_small : (d.N + d.j).Small := v.chunks_small.add (v.chunks_small.mono v.j_le)

lemma clk_pos (l) : 0 < d.w.clock l := by
  have h := v.M_one
  transfer i [h]; unfold Weft.clock; positivity

lemma clk_le (l) : d.w.clock l ≤ 1 := by
  have h := v.M_one
  transfer i [h]
  exact pow_le_one₀ (by positivity)
    (inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast h)))

lemma clk_slow (l) : (d.w.clock l).Slow := Hyper.slow_one.of_le (v.clk_pos l).le (v.clk_le l)

end Valid
end Drum
end Hyperfinite.Excursion

end

end OAI.Analysis.AsymptoticField
