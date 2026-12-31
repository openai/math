module

public import OAI.Analysis.AsymptoticField.PlanarIsometry.Basic
public import OAI.Analysis.AsymptoticField.StepCount
import OAI.Analysis.AsymptoticField.Saturation

/-!
# Word towers

This is the combinatorial core of endpoint symmetrization (compare Paper II A5).

We construct words in the Col field: at stage j there is a word of
symmetry order j, and every one of these words tiles the same final
word. The tower is built by saturation from finite-word constructions.
Of course the actual symmetry of the endpoint under playing the word
belongs to the dynamical part (see Iterate); here it is just tilings,
with bounds on length etc. Target: `exists_tower`.
-/

open OAI.Analysis.AsymptoticField.PlanarIsometry
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

noncomputable section

namespace Signature.Sig

open scoped FastCol
open Set

@[expose] public section
variable [Scale]

/-- Atom label (orthogonal motion and spare bit). -/
abbrev Label := O2 × Bool

def join (k l : Label) : Label := (k.1 * l.1, xor k.2 l.2)

theorem join_assoc (k l r : Label) : join (join k l) r = join k (join l r) := by
  simp only [join, mul_assoc, Bool.xor_assoc]

theorem ni_join {Z} {Z₀ : ℕ → Type} [Model Z Z₀] {k l : Z → Label} {D}
    (hk : NearlyInternalOn k D) (hl : NearlyInternalOn l D) :
      NearlyInternalOn (fun z => join (k z) (l z)) D :=
  (NearlyInternalOn.mul_o2 hk.fst hl.fst).prod (hk.snd.xor hl.snd)

def rot (t : 𝓡) : Label := (O2.proper t, false)

def flags (a b : Bool) : Label := (⟨0, a⟩, b)

theorem join_rot_zero (k : Label) : join (rot 0) k = k := by
  change (1 * k.1, xor false k.2) = _
  simp

/-- A list of atoms, specifying labels and time weights. -/
structure Word extends StepCount where
  k : 𝓡 → Label
  w : 𝓡 → 𝓡
  nk : NearlyInternalOn k toStepCount.idx
  nw : NearlyInternalOn w toStepCount.idx
  bound : ∀ i ∈ toStepCount.idx, ‖w i‖ ≤ 1

/-- Only needed for final schedule. -/
structure Word.Last (u : Word) : Prop where
  k : u.k (u.n - 1) = (1, false)
  w : u.w (u.n - 1) = 0
  one : ∀ i ∈ u.idx, i ≠ u.n - 1 → 1 ≤ u.w i

/-- `u` formed by playing `v` once per letter of `w`, with a twist of
the label and an additive shift of the time parameter. -/
structure Tile (u w v : Word) : Prop where
  len : u.n = w.n * v.n
  cell : ∀ i ∈ w.idx, ∀ j ∈ v.idx,
    u.k (i * v.n + j) = join (w.k i) (v.k j) ∧ u.w (i * v.n + j) = w.w i + v.w j

def phase (n i : 𝓡) := (i + 1 - n) / n

/-- Equally spaced grid of rotations with both flips and spare bits.
We compose the rotation *on the right* of the flags. -/
structure Grid (w : Word) (m : StepCount) : Prop where
  fine : 1 < ‖m.n‖
  len : w.n = 4 * m.n
  cells : ∀ i ∈ m.idx,
    w.k (0 * m.n + i) = join (flags true true) (rot (phase m.n i)) ∧
    w.k (1 * m.n + i) = join (flags true false) (rot (phase m.n i)) ∧
    w.k (2 * m.n + i) = join (flags false true) (rot (phase m.n i)) ∧
    w.k (3 * m.n + i) = join (flags false false) (rot (phase m.n i))

/-- Words symmetric to increasing orders; the final word decomposes
into blocks from any order. -/
structure Tower where
  stage : ℕ → Word
  final : Word
  next (j : ℕ) : ∃ g m, Tile (stage (j + 1)) g (stage j) ∧ Grid g m
  tail (j : ℕ) : ∃ w, Tile final w (stage j)
  last : final.Last

namespace Tile

variable {u w v : Word} (h : Tile u w v)
include h

theorem point {i j} (hi : i ∈ w.idx) (hj : j ∈ v.idx) : i * v.n + j ∈ u.idx := by
  unfold StepCount.idx
  rw [h.len]
  exact mem_irange_mul_add v.int hi hj

theorem start {i} (hi : i ∈ w.times) : i * v.n ∈ u.times := by
  unfold StepCount.times
  rw [h.len]
  exact ⟨mul_mem hi.1 v.int, mul_nonneg hi.2.1 v.pos.le,
    mul_le_mul_of_nonneg_right hi.2.2 v.pos.le⟩

theorem time {i j} (hi : i ∈ w.idx) (hj : j ∈ v.times) : i * v.n + j ∈ u.times := by
  have a := h.start (w.sub hi)
  have b := h.start (w.succ hi)
  rw [add_one_mul] at b
  exact irange_mono a.2.1 b.2.2 (shift_irange a.1 hj)

theorem le : ‖v.n‖ ≤ ‖u.n‖ := by
  rw [h.len, norm_mul]
  exact le_mul_of_one_le_left (norm_nonneg _) w.cost

end Tile

theorem Tower.stage_le (T : Tower) (j) : ‖(T.stage j).n‖ ≤ ‖T.final.n‖ := by
  obtain ⟨_, t⟩ := T.tail j
  exact t.le

theorem Tower.large (T : Tower) : 1 < ‖T.final.n‖ := by
  obtain ⟨g, m, t, a⟩ := T.next 0
  refine a.fine.trans_le (le_trans ?_ (T.stage_le (0 + 1)))
  rw [t.len, a.len, norm_mul, norm_mul, norm_ofNat_col, one_mul]
  exact le_mul_of_one_le_right (norm_nonneg _) (T.stage 0).cost

end

namespace Raw

/-!
## Finite words

On ordinary finite words the key operation is a tensor product, playing
one word once per letter of the other word, joining tags and adding weights.
This will help build one hyperfinite word with infinitely many decompositions.
-/

section

abbrev Tag := (ℝ × Bool) × Bool

def sgn (a : Bool) : ℝ := if a then -1 else 1

def flags (a b : Bool) : Tag := ((0, a), b)
def idTag := flags false false
def rot (x : ℝ) : Tag := ((x, false), false)
def join (k l : Tag) : Tag :=
  ((k.1.1 + sgn k.1.2 * l.1.1, xor k.1.2 l.1.2), xor k.2 l.2)

theorem sgn_xor (a b) : sgn (xor a b) = sgn a * sgn b := by
  cases a <;> cases b <;> simp [sgn]

theorem sgn_abs (a) : |sgn a| = 1 := by cases a <;> simp [sgn]

theorem assoc (k l m : Tag) : join (join k l) m = join k (join l m) := by
  simp only [join, sgn_xor, mul_assoc, mul_add, add_assoc, Bool.xor_assoc]

theorem left (k : Tag) : join idTag k = k := by simp [idTag, flags, join, sgn]

theorem bound_join (k l : Tag) : |(join k l).1.1| ≤ |k.1.1| + |l.1.1| :=
  (abs_add_le ..).trans_eq (by rw [abs_mul, sgn_abs, one_mul])

/-- A positive length, last tag identity, only the last weight zero.
Convenience: we keep entries for all integer indices, with bounds
and weight ≥ 1 required everywhere (except last). The actual word uses `[0,n)`. -/
structure Piece where
  n : ℤ
  pos : 0 < n
  k : ℤ → Tag
  w : ℤ → ℝ
  cap : ℝ
  bound : ∀ i, |(k i).1.1| ≤ cap ∧ |w i| ≤ cap
  tag : k (n - 1) = idTag
  last : w (n - 1) = 0
  one : ∀ i, i ≠ n - 1 → 1 ≤ w i

theorem Piece.cap_nonneg (u : Piece) : 0 ≤ u.cap :=
  (abs_nonneg _).trans (u.bound 0).1

theorem Piece.nonneg (u : Piece) (i) : 0 ≤ u.w i := by
  rcases eq_or_ne i (u.n - 1) with rfl | h
  · rw [u.last]
  exact zero_le_one.trans (u.one i h)

variable {i j n : ℤ}

theorem parts (i) (hj : j ∈ Ico 0 n) :
    (i * n + j) / n = i ∧ (i * n + j) % n = j :=
  (Int.ediv_emod_unique (hj.1.trans_lt hj.2)).mpr
    ⟨by rw [mul_comm, add_comm], hj⟩

theorem last_eq (m n : ℤ) : (m - 1) * n + (n - 1) = m * n - 1 := by
  rw [sub_one_mul, sub_add_sub_cancel]

theorem parts_last (m) (hn : 0 < n) :
    (m * n - 1) / n = m - 1 ∧ (m * n - 1) % n = n - 1 := by
  rw [← last_eq]
  exact parts _ ⟨by omega, by omega⟩

/-- Play `v` once per letter of `w`, using `w` for shifts. -/
def tensor (w v : Piece) : Piece where
  n := w.n * v.n
  pos := mul_pos w.pos v.pos
  k i := join (w.k (i / v.n)) (v.k (i % v.n))
  w i := w.w (i / v.n) + v.w (i % v.n)
  cap := w.cap + v.cap
  bound i :=
    ⟨(bound_join ..).trans (add_le_add (w.bound _).1 (v.bound _).1),
     (abs_add_le ..).trans (add_le_add (w.bound _).2 (v.bound _).2)⟩
  tag := by
    obtain ⟨a, b⟩ := parts_last w.n v.pos
    rw [a, b, w.tag, v.tag, left]
  last := by
    obtain ⟨a, b⟩ := parts_last w.n v.pos
    rw [a, b, w.last, v.last, zero_add]
  one i h := by
    by_cases q : i / v.n = w.n - 1
    · rw [q, w.last, zero_add]
      refine v.one _ fun r => h ?_
      rw [← last_eq, ← q, ← r, Int.ediv_mul_add_emod]
    exact (w.one _ q).trans (le_add_of_nonneg_right (v.nonneg _))

theorem tensor_cell (w v : Piece) (i j) (hj : j ∈ Ico 0 v.n) :
    (tensor w v).k (i * v.n + j) = join (w.k i) (v.k j) ∧
      (tensor w v).w (i * v.n + j) = w.w i + v.w j := by
  obtain ⟨a, b⟩ := parts i hj
  simp [tensor, a, b]

theorem tensor_assoc (r s t) :
    tensor r (tensor s t) = tensor (tensor r s) t := by
  have outer i : i / (s.n * t.n) = i / t.n / s.n := by
    rw [Int.ediv_ediv_of_nonneg t.pos.le, mul_comm]
  have middle i : i % (s.n * t.n) / t.n = i / t.n % s.n := by
    rw [Int.emod_def, Int.emod_def, mul_right_comm, Int.sub_mul_ediv_right _ _ t.pos.ne', outer]
  have inner i := Int.emod_emod_of_dvd i (dvd_mul_left t.n s.n)
  simp only [tensor, outer, middle, inner, assoc, add_assoc, mul_assoc]

def stage (g : ℕ → Piece) : ℕ → Piece
  | 0 => g 0
  | j + 1 => tensor (g (j + 1)) (stage g j)

theorem tail (g : ℕ → Piece) {j k} (h : j + 1 ≤ k) :
    ∃ w, stage g k = tensor w (stage g j) := by
  induction k, h using Nat.le_induction with
  | base => exact ⟨_, rfl⟩
  | succ k _ ih =>
    obtain ⟨w, t⟩ := ih
    rw [stage, t]
    exact ⟨_, tensor_assoc ..⟩

def quadrant (i : ℤ) : Tag := flags (decide (i < 2)) (decide (i = 0 ∨ i = 2))

def phase (n i : ℤ) : ℝ := (i + 1 - (n : ℝ)) / (n : ℝ)

theorem phase_bound (h : i ∈ Ico 0 n) : |phase n i| ≤ 1 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast h.1.trans_lt h.2
  rw [phase, abs_div, abs_of_pos hn, div_le_one hn, abs_le]
  norm_cast
  obtain ⟨_, _⟩ := h
  omega

def grid (n : ℤ) (hn : 0 < n) : Piece where
  n := 4 * n
  pos := by positivity
  k i := join (quadrant (i / n)) (rot (phase n (i % n)))
  w i := if i = 4 * n - 1 then 0 else 1
  cap := 1
  bound i := by
    constructor
    · refine (bound_join ..).trans ?_
      have h : i % n ∈ Ico 0 n := ⟨Int.emod_nonneg i hn.ne', Int.emod_lt_of_pos i hn⟩
      simpa [quadrant, flags, rot] using phase_bound h
    · split <;> simp
  tag := by
    obtain ⟨a, b⟩ := parts_last 4 hn
    have e : phase n (n - 1) = 0 := by simp [phase]
    rw [a, b, e]
    exact left idTag
  last := by simp
  one _ h := by rw [ite_eq_right h]

theorem grid_tag (hn : 0 < n) (i) (hj : j ∈ Ico 0 n) :
    (grid n hn).k (i * n + j) = join (quadrant i) (rot (phase n j)) := by
  obtain ⟨a, b⟩ := parts i hj
  simp [grid, a, b]

end

/-! ## Taking shadows

Start in an ultrapower of the combinatorial universe, with genuine
sequences of finite words; take shadows in the Col field so that we
can play in boxes with analytic operations. Polynomial length ensures
that indices are represented unambiguously. Tilings survive.
-/

variable [Scale]

section

/-- Length within exponent budget; angles and weights of subpower cost. -/
structure Small (a : ℝ) (U : RepresentativeSequence Piece) : Prop where
  len : (fun i => ((U i).n : ℝ)) ≼ scalePower a
  cap : (fun i => (U i).cap) ≼ scalePower 0

/-- The length passes to the shadow and so do the entries. Writing
this with *any* integer representative makes transfer mechanical,
including the block-index calculation in `Shadow.tile`. -/
structure Shadow (U : RepresentativeSequence Piece) (u : Word) : Prop where
  len : RepInt (fun i => (U i).n) u.n
  cell : ∀ ⦃j J⦄, RepInt J j →
    Represents (fun i => (U i).k (J i)) (u.k j) ∧ Represents (fun i => (U i).w (J i)) (u.w j)

variable {U V Z : RepresentativeSequence Piece} {u v z : Word} {a : ℝ}

theorem Small.outer (h : Small a U) (t : Ev i, U i = tensor (Z i) (V i)) : Small a Z where
  len := h.len.mono (by
    internal i
    rw [t]
    apply abs_le_abs_of_nonneg (by exact_mod_cast (Z i).pos.le)
    norm_cast
    exact le_mul_of_one_le_right (Z i).pos.le (Int.add_one_le_iff.mpr (V i).pos))
  cap := h.cap.mono (by
    internal i
    rw [t]
    exact abs_le_abs_of_nonneg (Z i).cap_nonneg (le_add_of_nonneg_right (V i).cap_nonneg))

theorem germ : Model.Germ Label := Model.Germ.prod Model.Germ.o2 .bool

theorem index {m : StepCount} {N : RepresentativeSequence ℤ} (n : RepInt N m.n)
    {j} (hj : j ∈ m.idx) {J} (r : RepInt J j) :
    Ev i, J i ∈ Ico 0 (N i) := by
  have l := (RepInt.zero.le_iff r).mp hj.2.1
  have u := (r.lt_iff n).mp (m.lt hj)
  internal i
  exact ⟨l, u⟩

theorem count {N : RepresentativeSequence ℤ} (h : (fun i => (N i : ℝ)) ≼ scalePower a)
    (pos : ∀ i, 0 < N i) : ∃ m : StepCount, RepInt N m.n := by
  let n : 𝓡 := DCol.of _ h.polyGrowth
  have r : RepInt N n := DCol.represents_of _
  refine ⟨⟨n, r.mem, (RepInt.one.le_iff r).mpr ?_⟩, r⟩
  internal i
  exact Int.add_one_le_iff.mpr (pos i)

theorem entry (h : Small a U) (j) (hj : j ∈ cInt) :
    ∃ k : Label, ∃ w : 𝓡, ‖w‖ ≤ 1 ∧ ∀ ⦃J⦄, RepInt J j →
      Represents (fun i => (U i).k (J i)) k ∧ Represents (fun i => (U i).w (J i)) w := by
  obtain ⟨J, r⟩ := mem_cInt_iff.mp hj
  let K i := (U i).k (J i)
  let wt i := (U i).w (J i)
  have t : (fun i => (K i).1.1) ≼ scalePower 0 := h.cap.mono (by
    internal i
    exact ((U i).bound _).1.trans (le_abs_self _))
  have s : wt ≼ scalePower 0 := h.cap.mono (by
    internal i
    exact ((U i).bound _).2.trans (le_abs_self _))
  have bit (P : RepresentativeSequence Bool) : ∃ b : Bool, Represents P b := holds_eq_fin P
  obtain ⟨a, ha⟩ := bit (fun i => (K i).1.2)
  obtain ⟨b, hb⟩ := bit (fun i => (K i).2)
  let k : Label := (⟨DCol.of _ t.polyGrowth, a⟩, b)
  have hk : Represents K k :=
    (represents_o2_iff.mpr ((DCol.represents_of t.polyGrowth).prod ha)).prod hb
  have hw := DCol.represents_of s.polyGrowth
  refine ⟨k, DCol.of _ s.polyGrowth, ?_, fun I r' => ?_⟩
  · simpa only [Real.exp_zero] using hw.dc_norm.mpr s
  · have eq := (r.eq_iff r').mp rfl
    exact ⟨germ hk (by internal i; unfold K; rw [eq]),
      hw.dc_congr (by internal i; unfold wt; rw [eq])⟩

theorem Small.shadow (h : Small a U) : ∃ u, Shadow U u := by
  obtain ⟨m, n⟩ := count h.len (fun i => (U i).pos)
  have : Nonempty Label := ⟨Sig.rot 0⟩
  choose! k w q using entry h
  refine ⟨⟨m, k, w, ?_, ?_, fun j hj => (q j hj.1).1⟩, n, fun _ _ r => (q _ r.mem).2 r⟩
  · exact niOn_irange_iff.mpr ⟨_, fun _ hj _ r => ((q _ hj.1).2 r).1⟩
  · exact niOn_irange_iff.mpr ⟨_, fun _ hj _ r => ((q _ hj.1).2 r).2⟩

omit [Scale] in
theorem represents_bool (b : Bool) : Represents (fun _ => b) b :=
  represents_bool_iff.mpr (by internal i; rfl)

theorem represents_flags (a b) : Represents (fun _ => flags a b) (Sig.flags a b) :=
  (represents_o2_iff.mpr (Represents.zero.prod (represents_bool a))).prod (represents_bool b)

theorem Shadow.last (h : Shadow U u) : u.Last := by
  have r := h.len.sub RepInt.one
  obtain ⟨k, w⟩ := h.cell r
  constructor
  · exact k.eq (germ (represents_flags false false) (by internal i; exact (U i).tag.symm))
  · exact w.eq (Represents.dc_zero.dc_congr (by internal i; exact (U i).last.symm))
  · intro j hj ne
    obtain ⟨J, r'⟩ := mem_cInt_iff.mp hj.1
    have n := holds_not.mpr (mt (r'.eq_iff r).mpr ne)
    apply Represents.one.le (h.cell r').2
    internal i
    exact (U i).one _ n

omit [Scale] in
theorem represents_xor {A B : RepresentativeSequence Bool}
    {a b : Bool} (ha : Represents A a) (hb : Represents B b) :
    Represents (fun i => xor (A i) (B i)) (xor a b) := by
  rw [represents_bool_iff] at *
  internal i
  rw [ha, hb]

theorem represents_join {k l : Label} {K L} (hk : Represents K k) (hl : Represents L l) :
    Represents (fun i => join (K i) (L i)) (Sig.join k l) := by
  have x := represents_o2_iff.mp hk.fst
  have y := represents_o2_iff.mp hl.fst
  have s : Represents (fun i => sgn (K i).1.2) k.1.sign := by
    have c := represents_bool_iff.mp x.snd
    change Ev i, (K i).1.2 = k.1.flip at c
    have u : Represents (fun _ => sgn k.1.flip) k.1.sign := by
      simp only [O2.sign, sgn]
      split
      · exact Represents.one.dc_neg
      · exact Represents.one
    exact u.dc_congr (by internal i; rw [c])
  exact (represents_o2_iff.mpr ((x.fst.add (s.mul y.fst)).prod (represents_xor x.snd y.snd))).prod
    (represents_xor hk.snd hl.snd)

theorem Shadow.tile (h : Shadow U u) (b : Shadow Z z) (c : Shadow V v)
    (t : Ev i, U i = tensor (Z i) (V i)) : Tile u z v := by
  have len : u.n = z.n * v.n := by
    apply (h.len.eq_iff (b.len.mul c.len)).mpr
    internal i
    rw [t]; rfl
  refine ⟨len, ?_⟩
  intro j hj k hk
  obtain ⟨J, r⟩ := mem_cInt_iff.mp hj.1
  obtain ⟨K, s⟩ := mem_cInt_iff.mp hk.1
  have k' := index c.len hk s
  obtain ⟨b₁, b₂⟩ := b.cell r
  obtain ⟨c₁, c₂⟩ := c.cell s
  obtain ⟨d₁, d₂⟩ := h.cell ((r.mul c.len).add s)
  constructor
  · refine d₁.eq (germ (represents_join b₁ c₁) ?_)
    internal i
    rw [t]
    exact (tensor_cell _ _ _ _ k').1.symm
  · refine d₂.eq ((b₂.add c₂).dc_congr ?_)
    internal i
    rw [t]
    exact (tensor_cell _ _ _ _ k').2.symm

theorem represents_rot {m : StepCount} {j} {N J}
    (r : RepInt N m.n) (s : RepInt J j) :
    Represents (fun i => rot (phase (N i) (J i))) (Sig.rot (Sig.phase m.n j)) := by
  have x : Represents (fun i => phase (N i) (J i)) (Sig.phase m.n j) :=
    (Represents.sub (Represents.add s Represents.one) r).div r m.pos.ne'
  exact (represents_o2_iff.mpr (x.prod (represents_bool false))).prod (represents_bool false)

theorem shadow_grid {m : StepCount} {N : RepresentativeSequence ℤ}
    (p : ∀ i, 0 < N i) (r : RepInt N m.n)
    (fine : 1 < ‖m.n‖)
    (h : Shadow (fun i => grid (N i) (p i)) u) : Grid u m := by
  have cast (k : ℤ) : RepInt (fun _ => k) k := Represents.intCast k
  have four := cast 4
  rw [Int.cast_ofNat] at four
  have len : u.n = 4 * m.n := h.len.eq (four.mul r)
  refine ⟨fine, len, fun j hj => ?_⟩
  obtain ⟨J, s⟩ := mem_cInt_iff.mp hj.1
  have e := index r hj s
  have cell (k : ℤ) :
      u.k (k * m.n + j) = Sig.join (Sig.flags (decide (k < 2)) (decide (k = 0 ∨ k = 2)))
        (Sig.rot (Sig.phase m.n j)) := by
    refine (h.cell (((cast k).mul r).add s)).1.eq
      (germ (represents_join (represents_flags _ _) (represents_rot r s)) ?_)
    internal i
    exact (grid_tag (p i) k e).symm
  have a := cell 0
  have b := cell 1
  have c := cell 2
  have d := cell 3
  push_cast at a b c d
  exact ⟨a, b, c, d⟩

end

/-!
## Building the tower

Choose grids with summable exponents. Every finite-stage word has
length within budget and subpower cap, so by overspill we get the
same at a stage tending to infinity. Now take shadows, preserving
all the tilings.

Compare Paper II A5: for each requested order, symmetrize successively
to that order using a finite number of levels.
-/

variable {U V : RepresentativeSequence Piece} {a b : ℝ}

theorem Small.raise (h : Small a U) (le : a ≤ b) : Small b U :=
  ⟨h.len.mono_scalePower le, h.cap⟩

theorem Small.tensor' (h : Small a U) (g : Small b V) :
    Small (a + b) (fun i => tensor (U i) (V i)) where
  cap := h.cap.add g.cap
  len := (h.len.mul_scalePower g.len).congr (by
    internal i
    exact (Int.cast_mul ..).symm)

theorem closed (f : ℕ → ℕ → Piece) (a : ℝ) :
    NClosed (fun K : RepresentativeSequence ℕ => Small a (fun i => f i (K i))) :=
  (((LocalSeq.of (fun i k => ((f i k).n : ℝ))).closed_growth
      (LocalSeq.of (fun i _ => scalePower a i))).and
    ((LocalSeq.of (fun i k => (f i k).cap)).closed_growth
      (LocalSeq.of (fun i _ => scalePower 0 i)))).congr
    fun _ => ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

theorem choose_grid (ha : 0 < a) :
    ∃ U, Small a U ∧ ∃ u m, Shadow U u ∧ Grid u m := by
  have hi := Real.one_lt_exp_iff.mpr ha
  obtain ⟨n, hn, pos, size⟩ := exists_int_norm _ hi.le
  let m : StepCount := ⟨n, hn, one_le_int hn pos⟩
  obtain ⟨L, hL⟩ := mem_cInt_iff.mp hn
  let N i := max 1 (L i)
  have p i : 0 < N i := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  have r : RepInt N m.n := hL.dc_congr <| by
    have h := (RepInt.one.le_iff hL).mp m.one
    internal i
    rw [Int.cast_inj]
    exact (max_eq_right h).symm
  let U i := grid _ (p i)
  have s : Small a U := by
    have four : RepInt (fun _ => 4) (4 : 𝓡) := by simpa using! (Represents.intCast 4)
    constructor
    · apply (four.mul r).dc_norm.mp
      rw [norm_mul, norm_ofNat_col, one_mul]
      exact size.le
    · rw [scalePower_zero]
      exact Growth.const 1
  obtain ⟨u, q⟩ := s.shadow
  exact ⟨U, s, u, m, q, shadow_grid p r (hi.trans_eq size.symm) q⟩

def rest (a : ℝ) (j : ℕ) := a * (2⁻¹) ^ j

omit [Scale] in
theorem rest_pos (ha : 0 < a) (j) : 0 < rest a j := by unfold rest; positivity

theorem small_stage (ha : 0 < a) {g : ℕ → ℕ → Piece}
    (h : ∀ j, Small (rest a (j + 1)) (fun i => g i j))
    (j) : Small a (fun i => stage (g i) j) := by
  refine Small.raise ?_ (sub_le_self _ (rest_pos ha (j + 1)).le)
  have e j : a - rest a (j + 1) = rest a (j + 1) + (a - rest a j) := by
    unfold rest
    ring
  induction j with
  | zero =>
    rw [e, show rest a 0 = a by simp [rest], sub_self, add_zero]
    exact h 0
  | succ j ih =>
    rw [e]
    exact (h _).tensor' ih

theorem tiled (g : ℕ → ℕ → Piece)
    {K : RepresentativeSequence ℕ} (s : Small a (fun i => stage (g i) (K i)))
    {j} (h : Ev i, j + 1 ≤ K i) {u v}
    (e : Shadow (fun i => stage (g i) (K i)) u)
    (q : Shadow (fun i => stage (g i) j) v) :
    ∃ z, Tile u z v := by
  have t : Ev i, ∃ z, stage (g i) (K i) = tensor z (stage (g i) j) := by
    internal i
    exact tail _ h
  obtain ⟨Z, t⟩ := holds_exists.mp t
  obtain ⟨z, b⟩ := (s.outer t).shadow
  exact ⟨z, e.tile b q t⟩

theorem tower (ha : 0 < a) : ∃ T : Tower, ‖T.final.n‖ ≤ Real.exp a := by
  choose G h using (fun j => choose_grid (rest_pos ha (j + 1)))
  let g i j := G j i
  have stages := small_stage ha (g := g) (fun j => (h j).1)
  obtain ⟨K, k, s⟩ := overspill (closed (fun i => stage (g i)) a) stages
  obtain ⟨u, e⟩ := s.shadow
  choose v q using (fun j => (stages j).shadow)
  refine ⟨⟨v, u, ?_, fun j => tiled g s (k (j + 1)) e (q j), e.last⟩,
    e.len.dc_norm.mpr s.len⟩
  intro j
  obtain ⟨w, m, r, grid⟩ := (h (j + 1)).2
  exact ⟨w, m, (q _).tile r (q j) (by internal i; rfl), grid⟩

end Raw

/-- A tower with final count within budget. -/
public theorem exists_tower [Scale] {R : ℝ} (h : 1 < R) :
    ∃ T : Tower, ‖T.final.n‖ ≤ R := by
  simpa only [Real.exp_log (zero_lt_one.trans h)] using Raw.tower (Real.log_pos h)

end Signature.Sig

end

end OAI.Analysis.AsymptoticField
