module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Tactic.DeriveFintype

/-!
# Pens: the basic palette

As part of the ADS construction used in smooth branching. See bchirp in that
reference, in particular the phase prescriptions for one family and the
physical and optical dictionaries. A *pen* will write an ordinary packet:
two wings of ruling geometry (see `Stave`), and a set of waves with
programmable phases or intensities.

Here are some common data -- the "design for manufacturing". Total definitions:
no guarantees about the hypothetical geometry or prices here. The data can use
different scalar fields for working in the zoom and for real rendering.
Separating colors in frequency is handled externally; this file is for **one**
pen at one instant.

* `Staff`: the discrete pattern. The waves belong to lanes, separated using a
  mask clock. A lane can be used on either wing. Either a transaction (24
  species) or a solo (one); conjugates too. Lanes are grouped into batches,
  to be used for programming by a common dictionary. E.g. a transaction
  stencil can occupy several lanes in a batch.
* `Coin`: a stamp for charging a wave or a program insertion. These will
  help with bookkeeping of dependence on inputs. Importantly, identical
  stamps may be used for different lanes or wings, so that we needn't use
  many polynomial coefficients to discuss a stencil.
* `Ink`: the actual programs.
* `Drum`: amplitude factors on wave inputs, typically static. No need to
  rescale the variables in the grading.
* `Label` and `Voice`: the hard label (one of the frequencies that will be
  eliminated) and leaf counts representing it. Although the stamps are
  closely tied to charges, the label should be considered a separate grading.
* `Mill`: the material. Includes the fixed settings, wave velocities, etc.
* `Glass`: angular data for optical operators.
* `Key`: hierarchy of width and price budgets.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen

set_option autoImplicit false
set_option genSizeOf false

@[expose] public section

noncomputable section

/-- The discrete pattern of lanes. Batches of two types:
transaction (`false`) and solo (`true`). -/
structure Staff where
  size : ℕ
  lanes : ℕ
  batch : Fin lanes → Bool × Fin size

abbrev Staff.Lane (s : Staff) := Fin s.lanes

/-- A stamp for a wave or program insertion. The sign `false` is positive;
the signs are intended to be conjugate but we can also treat them as
independent. -/
inductive Coin (size : ℕ) where
  /-- Transaction wave, species `i`. -/
  | wave (batch : Fin size) (i : Fin 24) (neg : Bool)
  /-- Transaction program insertion. -/
  | mark (batch : Fin size) (neg : Bool)
  /-- Solo wave. -/
  | solo (batch : Fin size) (neg : Bool)
  /-- Solo program insertion. -/
  | drive (batch : Fin size) (neg : Bool)
  deriving DecidableEq, Fintype

namespace Coin

variable {n : ℕ}

/-- `true` for wave as opposed to program. -/
def Wave : Coin n → Bool
  | .wave .. | .solo .. => true
  | .mark .. | .drive .. => false

def batch : Coin n → Bool × Fin n
  | .wave b .. | .mark b .. => (false, b)
  | .solo b .. | .drive b .. => (true, b)

def neg : Coin n → Bool
  | .wave _ _ s | .mark _ s | .solo _ s | .drive _ s => s

/-- Wave key, ignoring species in a solo batch. -/
def leaf : Bool × Fin n → Fin 24 → Bool → Coin n
  | (false, b) => wave b
  | (true, b) => fun _ => solo b

/-- Program key. -/
def marker : Bool × Fin n → Bool → Coin n
  | (false, b) => mark b
  | (true, b) => drive b

/-- Conjugate key. -/
def flip : Coin n → Coin n
  | .wave b i s => .wave b i (!s)
  | .mark b s => .mark b (!s)
  | .solo b s => .solo b (!s)
  | .drive b s => .drive b (!s)

theorem flip_flip (c : Coin n) : c.flip.flip = c := by cases c <;> simp [flip]

end Coin

namespace Staff

/-- Solo lane? -/
def solo (s : Staff) (l : s.Lane) : Bool := (s.batch l).1

/-- Allowed species. -/
def Active (s : Staff) (l : s.Lane) (i : Fin 24) : Prop := s.solo l = true → i = 0

end Staff

/-- Suppress the base waveform (still allow a drive) for a solo in
the last batch. Useful for auxiliary lanes. -/
def muted {n : ℕ} (b : Bool × Fin n) : Bool :=
  b.1 && b.2.val + 1 == n

def Staff.muted (s : Staff) (l : s.Lane) : Bool :=
  Pen.muted (s.batch l)

/-- Programs on the lanes.

Arguments: lane, wing, sign of program insertion, then
(offset, spacetime point) where the point is the **central-chart** point
(i.e., using zero offset in the *position*) for a sampled coordinate.

We take lane arguments here and in `Drum` as plain naturals, but the
intention is to use them only in range. -/
abbrev Ink (A C : Type) := ℕ → Bool → Bool → A × (Fin 4 → A) → C

/-- Amplitude factors on the waves. Arguments: lane, wing, species, sign.
For solo use species zero only. -/
abbrev Drum (C : Type) := ℕ → Bool → Fin 24 → Bool → C

/-! ## Hard labels -/

/-- Signed counts for 24 species. -/
abbrev Voice := Fin 24 → ℤ

/-- Counts modulo a common count. -/
abbrev Label := Fin 23 → ℤ

namespace Voice

def label (c : Voice) : Label :=
  fun j => c j.castSucc - c (Fin.last 23)

theorem label_add (c d : Voice) : (c + d).label = c.label + d.label :=
  funext fun _ => add_sub_add_comm ..

theorem label_zero : label 0 = 0 := rfl

def projection : Voice →+ Label where
  toFun := label
  map_zero' := label_zero
  map_add' := label_add

theorem label_neg (c : Voice) : (-c).label = - c.label := map_neg projection c

theorem label_sub (c d : Voice) : (c - d).label = c.label - d.label :=
  map_sub projection c d

/-- Counts for a single species. -/
def single (i : Fin 24) (n : ℤ) : Voice :=
  fun j => if j = i then n else 0

theorem single_self (i : Fin 24) (n : ℤ) : single i n i = n :=
  ite_eq_left rfl

theorem single_ne {i j : Fin 24} (h : j ≠ i) (n : ℤ) : single i n j = 0 :=
  ite_eq_right h

/-- Common count on the first half. -/
def half (n : ℤ) : Voice := fun i => if i.val < 12 then n else 0

end Voice

namespace Label

/-- Representative with zero final count. -/
def base (h : Label) : Voice := Fin.snoc h 0

theorem base_castSucc (h : Label) (j : Fin 23) : h.base j.castSucc = h j :=
  Fin.snoc_castSucc ..

theorem base_last (h : Label) : h.base (Fin.last 23) = 0 :=
  Fin.snoc_last ..

/-- Representative with zero count at `i`. -/
def miss (i : Fin 24) (h : Label) : Voice := fun j => h.base j - h.base i

theorem miss_self (i : Fin 24) (h : Label) : h.miss i i = 0 :=
  sub_self _

theorem label_miss (i : Fin 24) (h : Label) : (h.miss i).label = h := by
  funext j
  simp only [Voice.label, miss, base_castSucc, base_last, sub_sub_sub_cancel_right, sub_zero]

theorem miss_label (c : Voice) (i : Fin 24) : c.label.miss i = fun j => c j - c i := by
  have he (j : Fin 24) : c.label.base j = c j - c (Fin.last 23) := by
    cases j using Fin.lastCases with
    | last => rw [base_last, sub_self]
    | cast j => exact base_castSucc _ _
  funext j
  simp [miss, he]

theorem miss_eq (i : Fin 24) (h : Label) (c : Voice) (hc : c.label = h) (hi : c i = 0) :
    h.miss i = c := by
  rw [← hc, miss_label]
  simp [hi]

theorem miss_zero (i : Fin 24) : miss i 0 = 0 :=
  miss_eq i _ _ Voice.label_zero rfl

theorem miss_add (i : Fin 24) (h k : Label) :
    (h + k).miss i = h.miss i + k.miss i := by
  apply miss_eq
  · rw [Voice.label_add, label_miss, label_miss]
  · rw [Pi.add_apply, miss_self, miss_self, add_zero]

/-- Additive representative missing `i`. -/
def leave (i : Fin 24) : Label →+ Voice where
  toFun := miss i
  map_zero' := miss_zero _
  map_add' := miss_add _

theorem miss_neg (i : Fin 24) (h : Label) : (-h).miss i = -h.miss i :=
  map_neg (leave i) h

/-- Canonical representative for hard phases.
We compare coordinates 0 and 12 in order to get the natural lift on
**all** vertex labels (and the special half). -/
def canon (h : Label) : Voice :=
  h.miss (if h 0 = h 12 then 0 else Fin.last 23)

theorem label_canon (h : Label) : h.canon.label = h :=
  label_miss ..

theorem canon_zero : canon 0 = 0 :=
  miss_zero _

theorem canon_neg (h : Label) : (-h).canon = -h.canon := by
  simp only [canon, Pi.neg_apply, neg_inj, miss_neg]

/-- Charge produced by combining two canonical representatives. -/
def carry (h k : Label) : ℤ :=
  h.canon 0 + k.canon 0 - (h+k).canon 0

theorem carry_eq (h k : Label) (i : Fin 24) :
    h.carry k = h.canon i + k.canon i - (h+k).canon i := by
  let c := h.canon + k.canon - (h + k).canon
  have hx : c.label = 0 := by
    rw [Voice.label_sub, Voice.label_add, label_canon, label_canon, label_canon, sub_self]
  have h' := congrFun (miss_label c i) 0
  rw [hx, miss_zero] at h'
  exact sub_eq_zero.mp h'.symm

/-- Label of a single (signed) count. -/
def single (i : Fin 24) (n : ℤ) : Label := (Voice.single i n).label

theorem canon_single (i : Fin 24) (n : ℤ) :
    (single i n).canon = Voice.single i n := by
  let c := Voice.single i n
  apply miss_eq _ _ _ rfl
  change c (if c.label 0 = c.label 12 then 0 else Fin.last 23) = 0
  change c (if c 0 - _ = c 12 - _ then 0 else Fin.last 23) = 0
  split
  · rename_i h
    by_cases hi : 0 = i
    · rw [sub_left_inj.mp h]
      exact Voice.single_ne (by rw [← hi]; decide) _
    · exact Voice.single_ne hi _
  · rename_i h
    apply Voice.single_ne
    rintro rfl
    simp [c, Voice.single] at h

theorem single_zero (i : Fin 24) : single i 0 = 0 := by
  funext j
  simp [single, Voice.label, Voice.single]

theorem single_neg (i : Fin 24) (n : ℤ) :
    single i (-n) = -single i n := by
  have e : Voice.single i (-n) = -(Voice.single i n) := by
    funext j
    by_cases h : j = i <;> simp [Voice.single, h]
  rw [single, e, Voice.label_neg]
  rfl

theorem single_add (i : Fin 24) (n m : ℤ) :
    single i (n + m) = single i n + single i m := by
  have e : Voice.single i (n + m) = Voice.single i n + Voice.single i m := by
    funext j
    by_cases h : j = i <;> simp [Voice.single, h]
  rw [single, e, Voice.label_add]
  rfl

theorem single_eq_zero {i : Fin 24} {n : ℤ} : single i n = 0 ↔ n = 0 := by
  constructor
  · intro h
    simpa only [canon_single, Voice.single_self, canon_zero, Pi.zero_apply] using
      (congrArg (fun t => t.canon i) h)
  · rintro rfl; exact single_zero _

theorem single_inj {i j : Fin 24} {n m : ℤ} (hn : n ≠ 0) (h : single i n = single j m) :
    i = j ∧ n = m := by
  have hc := congrArg canon h
  rw [canon_single, canon_single] at hc
  by_cases hij : i = j
  · subst j
    exact ⟨rfl, by simpa only [Voice.single_self] using congrFun hc i⟩
  · exact (hn (by simpa only [Voice.single_self, Voice.single_ne hij] using congrFun hc i)).elim

/-- Nonzero vertex. -/
def Vertex (h : Label) : Prop :=
  ∃ i n, n ≠ 0 ∧ h = single i n

/-- Half label of a given multiplicity. -/
def half (n : ℤ) : Label := (Voice.half n).label

/-- Nonzero half. -/
def Half (h : Label) : Prop :=
  ∃ n, n ≠ 0 ∧ h = half n

theorem canon_half (n : ℤ) : (half n).canon = Voice.half n := by
  apply miss_eq _ _ _ rfl
  split
  · rename_i h
    simpa [half, Voice.label, Voice.half] using h
  · rfl

theorem half_neg (n : ℤ) : half (-n) = -half n := by
  have e : Voice.half (-n) = -Voice.half n := by
    funext i
    by_cases h : i.val < 12 <;> simp [Voice.half, h]
  rw [half, e, Voice.label_neg]
  rfl

theorem Vertex.ne_zero {h : Label} (hv : h.Vertex) : h ≠ 0 := by
  rcases hv with ⟨_, _, hn, rfl⟩
  exact mt single_eq_zero.mp hn

theorem Vertex.neg {h : Label} (hv : h.Vertex) : (-h).Vertex := by
  rcases hv with ⟨i, n, hn, rfl⟩
  exact ⟨i, -n, neg_ne_zero.mpr hn, (single_neg _ _).symm⟩

theorem Half.ne_zero {h : Label} (hv : h.Half) : h ≠ 0 := by
  rcases hv with ⟨n, hn, rfl⟩
  intro he
  have hc := congrArg canon he
  rw [canon_half, canon_zero] at hc
  exact hn (congrFun hc 0)

theorem Half.neg {h : Label} (hv : h.Half) : (-h).Half := by
  rcases hv with ⟨n, hn, rfl⟩
  exact ⟨-n, neg_ne_zero.mpr hn, (half_neg _).symm⟩

theorem Half.not_vertex {h : Label} (hv : h.Half) : ¬h.Vertex := by
  rcases hv with ⟨n, hn, rfl⟩
  rintro ⟨i, m, _, he⟩
  have hc := congrArg canon he
  rw [canon_half, canon_single] at hc
  by_cases hi : 0 = i
  · have ht := congrFun hc 1
    rw [Voice.single_ne (by rw [← hi]; decide)] at ht
    exact hn ht
  · have ht := congrFun hc 0
    rw [Voice.single_ne hi] at ht
    exact hn ht

/-- Label within resonance test range. -/
def Small (tests : ℕ) (h : Label) : Prop := ∀ j, (h j).natAbs ≤ tests

theorem Small.neg {tests : ℕ} {h : Label} (hs : h.Small tests) :
    (-h).Small tests :=
  fun j => by simpa using hs j

end Label

/-! ### Which labels can occur?

Working with graded expansions we'll often want to make a hard phase
choice based on the allowance of species available at a degree. We
define the relation first for abstract species allowances. -/

/-- The label admits a representative within allowances. -/
def Audible (a : Fin 24 → ℕ) (h : Label) : Prop :=
  ∃ c : Voice, c.label = h ∧ ∀ i, (c i).natAbs ≤ a i

namespace Audible

variable {a b : Fin 24 → ℕ} {h k : Label}

theorem mono (ah : Audible a h) (hab : a ≤ b) : Audible b h := by
  rcases ah with ⟨c, e, f⟩
  exact ⟨c, e, fun i => (f i).trans (hab i)⟩

theorem zero (a : Fin 24 → ℕ) : Audible a 0 :=
  ⟨0, Voice.label_zero, fun _ => Nat.zero_le _⟩

theorem add (ah : Audible a h) (bk : Audible b k) : Audible (a+b) (h+k) := by
  rcases ah with ⟨c, rfl, f⟩
  rcases bk with ⟨d, rfl, g⟩
  exact ⟨c+d, Voice.label_add .., fun i =>
    (Int.natAbs_add_le _ _).trans (Nat.add_le_add (f i) (g i))⟩

theorem neg (ah : Audible a h) : Audible a (-h) := by
  rcases ah with ⟨c, rfl, f⟩
  exact ⟨-c, Voice.label_neg c, fun i => by simpa using f i⟩

theorem single {i : Fin 24} {n : ℤ} (hn : n.natAbs ≤ a i) :
    Audible a (Label.single i n) := by
  refine ⟨Voice.single i n, rfl, fun j => ?_⟩
  by_cases e : j = i
  · rw [e, Voice.single_self]; exact hn
  rw [Voice.single_ne e]
  exact Nat.zero_le _

theorem solo (ah : Audible a h) (ha : ∀ i ≠ 0, a i = 0) :
    ∃ n, h = Label.single 0 n := by
  rcases ah with ⟨c, rfl, f⟩
  refine ⟨c 0, congrArg Voice.label ?_⟩
  funext i
  by_cases hi : i = 0
  · rw [hi, Voice.single_self]
  have ht := f i
  rw [ha i hi] at ht
  rw [Voice.single_ne hi]
  omega

/-- If a species has no allowance, use the representative missing it. -/
theorem miss (ah : Audible a h) {i : Fin 24} (hi : a i = 0) :
    ∀ j, (h.miss i j).natAbs ≤ a j := by
  rcases ah with ⟨c, rfl, f⟩
  have ht := f i
  rw [Label.miss_eq i _ _ rfl (by omega)]
  exact f

theorem miss_vertex (ah : Audible a h) (hv : h.Vertex) {i j : Fin 24} (hij : i ≠ j)
    (hi : a i = 0) (hj : a j = 0) :
    h.miss i = h.canon := by
  refine Label.miss_eq i _ _ h.label_canon ?_
  have he : h.miss i j = h.canon j - h.canon i := by
    have ht := congrFun (Label.miss_label h.canon i) j
    rwa [Label.label_canon] at ht
  rcases hv with ⟨k, n, _, rfl⟩
  rw [Label.canon_single]
  by_cases hik : i = k
  · subst k
    rw [Label.canon_single, Voice.single_ne hij.symm] at he
    have := ah.miss hi j
    omega
  · exact Voice.single_ne hik _

theorem small (ah : Audible a h) {tests : ℕ}
    (ha : ∀ i j, i ≠ j → a i + a j ≤ tests) :
    h.Small tests := by
  rcases ah with ⟨c, rfl, f⟩
  intro i
  exact (Int.natAbs_sub_le ..).trans
    ((Nat.add_le_add (f _) (f _)).trans (ha _ _ i.castSucc_ne_last))

end Audible

/-- Species allowances from a degree in the stamps, for the given batch. -/
def allowance {n : ℕ} (b : Bool × Fin n) (d : Coin n → ℕ) (i : Fin 24) : ℕ :=
  if b.1 && i != 0 then 0 else d (.leaf b i false) + d (.leaf b i true)

/-! ## Material -/

/-- Settings. For dimensional quantities:

* `B`, `n` in **radians** (as in bchirp).
* `hc` in turns (as for the mask clock).
* Also tile pitch and micro-frequencies in turns.

The opening `ζ` and optical displacement scale `q` are used more for
design than for playback. The `clip` floor is e.g. for divisions in
partially illuminated charts, in rendering. -/
structure Dials (A : Type) where
  ζ : A
  B : A
  τ : A
  ψ : A
  off : Fin 3 → A
  slot : A
  hc : A
  q : A
  n : A
  α : A
  clip : A

/-- Palette for a lane. Species zero is special. `wt` includes any
optical displacement; `solve` is used for the final correction.

Solo lanes use the same format; only species zero is used, and
there is no final correction (`solve` there is zero).
-/
structure Paint (A : Type) where
  /-- Velocity covector. -/
  t : Fin 24 → Fin 2 → A
  /-- Conserving weight (or weight for the solo wave). -/
  wt : Fin 24 → A
  /-- Matrix for payment solve; use full entrywise contraction. -/
  solve : Fin 24 → Matrix (Fin 2) (Fin 2) A
  /-- Offset (radian convention). -/
  D : Matrix (Fin 2) (Fin 2) A
  /-- Optical (uses exceptional half). -/
  optic : Bool
  /-- Polarization selectors. -/
  pol : Fin 24 → Fin 2

/-- Immutable manufacturing data for a staff. -/
structure Mill (s : Staff) (A : Type) extends Dials A where
  paint : s.Lane → Paint A
  /-- Resonance test limit. -/
  tests : ℕ

/-- Mask frequency factor, matching `Stave.Gear.ratio`. -/
def Dials.ratio {A : Type} [Field A] (p : Dials A) : A :=
  p.hc / p.α ^ 2

/-- Angular factors, arguments spacetime and momentum.
`χH` for hard/mask, `χT` for tile; also inverse factors. -/
structure Glass (A : Type) where
  χH : (Fin 4 → A) × (Fin 4 → A) → A
  χT : (Fin 4 → A) × (Fin 4 → A) → A
  ih : Bool → (Fin 4 → A) × (Fin 4 → A) → A
  it : (Fin 4 → A) × (Fin 4 → A) → A

/-! ## Width hierarchy -/

/-- The hierarchy for one pen, separated from the issuing calendar.

Some principal slots (positive price of a small scale, e.g. a width when
used as a cost of analyticity). Here and in the design calibration we
use many spacers.

```
slot           use
-----------------------------------------
0              entering width, geometry allowance
100            opening ζ
150            D offset
300            attachment
1000           B chirp
20000          tile pitch
45000          mesh
50000          ψ frequency
60000–80000    micro-offset frequencies (high to low by component)
100000         slot frequency
110000         local oscillator fees
120000         mask hc
160000         q optical displacement
200000         n hard phase
400000         Penrose α
500000         phases (crude)
600000         clip
999000         exiting width
```
-/
structure Key where
  w : ℕ → ℝ
  pos (i) : 0 < w i
  mono : Monotone w
  gap (i j) (h : i < j) (hi : i < 1048575) : 10 ^ 100 * w i ≤ w j

/-! ## Families

The velocities and conserving weights used in transaction lanes are
based on families over the reals, where one can arrange generic
properties before inserting any large or small scales. For each leaf
consider the column

`(1, u, f, u², u*f, f²)`.

`wt` are the conserving weights (the corresponding six moments vanish).
In the optical case we will want a special longitudinal degeneracy on
the first half. The shim, still conserving, is for varying the weights
so as to lift this degeneracy. Finally `solve` is to allow changes of
the three quadratic moments while leaving total momentum in the other
three rows unchanged.

The two components `u,f` have different roles: for certain action tests
we'll just use the one-dimensional velocities `u`.
-/

/-- The real data of a 24-leaf family, used for transactions. -/
structure Family where
  u : Fin 24 → ℝ
  f : Fin 24 → ℝ
  wt : Fin 24 → ℝ
  shim : Fin 24 → ℝ
  solve : Fin 24 → Matrix (Fin 2) (Fin 2) ℝ

/-! ### Some moment notation -/

abbrev Mat (A : Type) := Matrix (Fin 2) (Fin 2) A
abbrev Velocity (A : Type) := Fin 24 → Fin 2 → A
abbrev Weights (A : Type) := Fin 24 → A

section
variable {A : Type} [CommRing A]

def contract (G M : Mat A) : A :=
  ∑ i, ∑ j, G i j * M i j

def momentA (w : Weights A) : A :=
  ∑ i, w i

def momentT (t : Velocity A) (w : Weights A) : Fin 2 → A :=
  fun a => ∑ i, w i * t i a

def momentL (t : Velocity A) (w : Weights A) : Mat A :=
  Matrix.of fun a b => ∑ i, w i * (t i a * t i b)

/-- Weights with multiplicities. -/
def counts (w : Weights A) (c : Voice) : Weights A :=
  fun i => (c i : A) * w i

/-- Sum of weights in the first half. -/
def momentH (w : Weights A) : A := momentA (counts w (.half 1))

/-- Solver response on input `M`. -/
def repair (solve : Fin 24 → Mat A) (M : Mat A) : Weights A :=
  fun i => contract (solve i) M

/-- Balance with mismatch `M`. -/
structure Balance (t : Velocity A) (w : Weights A) (M : Mat A) : Prop where
  scalar : momentA w = 0
  vector : momentT t w = 0
  matrix : momentL t w = M

/-- Right inverse into weights. In the optical case ask that it never
perturb the half sum. -/
structure Repairs (t : Velocity A) (solve : Fin 24 → Mat A) (optic : Bool) : Prop where
  balance (M : Mat A) (h : M.transpose = M) : Balance t (repair solve M) M
  half (M : Mat A) (h : M.transpose = M) (ho : optic = true) :
    momentH (repair solve M) = 0

/-- Divisor at a plane momentum. -/
def divisor (t : Velocity A) (w : Weights A) (G : Mat A) : A :=
  momentA w * contract G (momentL t w) -
    dotProduct (momentT t w) (G.mulVec (momentT t w))

end

namespace Family

def velocity (p : Family) : Velocity ℝ :=
  fun i j => if j = 0 then p.u i else p.f i

/-- Divisor just using first coordinate. -/
def discriminant (p : Family) (w : Weights ℝ) : ℝ :=
  momentA w * momentL p.velocity w 0 0 - (momentT p.velocity w 0)^2

/-- Moment and resonance conditions. Phase labels are quantified
through representatives. -/
structure Proper (p : Family) (optic : Bool) : Prop where
  wt : Balance p.velocity p.wt 0
  shim : Balance p.velocity p.shim 0
  solve : Repairs p.velocity p.solve optic
  half_wt : optic = true → momentH p.wt = 0
  half_shim : optic = true → momentH p.shim = 1
  long {c : Voice} : c.label ≠ 0 → (optic = true → ¬c.label.Half) →
    momentA (counts p.wt c) ≠ 0
  nonvertex {c : Voice} : c.label ≠ 0 → ¬c.label.Vertex →
    p.discriminant (counts p.wt c) ≠ 0

/-! ### Obtaining palette data from families -/

variable {A : Type} [Field A] [Algebra ℝ A]

/-- Change screen-covector coordinates by `T`. -/
def velocities (p : Family) (T : Mat A) : Velocity A :=
  fun i => T.mulVec (fun j => algebraMap ℝ A (p.velocity i j))

/-- Change weights by the shim. -/
def weights (p : Family) (d : A) : Weights A :=
  fun i => algebraMap ℝ A (p.wt i) + d * algebraMap ℝ A (p.shim i)

/-- Transformed solver. Supply `S`, the inverse of `T`. -/
def solver (p : Family) (S : Mat A) : Fin 24 → Mat A :=
  fun i => S.transpose * ((p.solve i).map (algebraMap ℝ A)) * S

end Family

/-- A pair of families (the second is optical). -/
class Press where
  family : Bool → Family
  proper (optic) : (family optic).Proper optic

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen
