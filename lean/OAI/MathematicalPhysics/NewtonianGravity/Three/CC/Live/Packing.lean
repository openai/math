module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Interpolation
public import OAI.MathematicalPhysics.NewtonianGravity.Three.ProgramNC
import OAI.MathematicalPhysics.NewtonianGravity.Three.KnobTac

/-!
# Packing live packet data

We cut the packet into chunks of K segments (plus a chunk for
the program pointer). One chunk fits comfortably in header memory.

A rail specifies which chunks are carried on one axis and in which order.
We realize this with the CD stack encoding, with gaps between chunks.
An erasure deleting some segments amounts to an analytic continuation
with tiny parameters, by bit additivity of the encoding. Even allowing
these interpolation variables a bounded range, the gaps ensure the top
chunk, if protected from erasure, is accessible.

Ultimately the packet sits on one rail; as the machine runs we can
change the layout. This file covers a single rail with arbitrary
arrangement.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CC.Live
open Filter CD Mask NC Two

/-! ## Chunk digits -/

variable (k : Knobs) (n : ℕ)

/-- Number of chunks. -/
abbrev count := k.K + 1

abbrev Idx := Fin (count k)

/-- Bits per chunk. -/
def span := k.K * k.segWidth n

/-- Memory capacity. -/
def capacity := k.segments * k.segWidth n

theorem capacity_eq : capacity k n = k.K * span k n := by
  rw [capacity, span, Knobs.segments, sq, Nat.mul_assoc]

/-- The chunk data, truncating invalid inputs. -/
def chunk (x : State) : Idx k → ℕ :=
  Fin.cases (x.1 % 2 ^ span k n)
    (fun i => (x.2 >>> (i.val * span k n)) % 2 ^ span k n)

private theorem range_lt {N S j : ℕ} (i : Fin N) (hj : j < S) :
    i.val * S + j < N * S := by
  apply (Nat.add_lt_add_left hj _).trans_le
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ i.isLt

/-- Segment at offset within a data chunk. -/
def segment (i j : Fin k.K) : Seg k :=
  ⟨i.val * k.K + j.val, by rw [Knobs.segments, sq]; exact range_lt i j.isLt⟩

def protects : Idx k → Finset (Seg k) :=
  Fin.cases ∅ (fun i => Finset.univ.image (segment k i))

theorem protects_card (i : Idx k) : (protects k i).card ≤ k.K := by
  cases i using Fin.cases
  · exact Nat.zero_le _
  · rw [protects, Fin.cases_succ]
    exact Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin])

variable {k n}
variable {j : ℕ}

theorem in_cap (i : Fin k.K) (hj : j < span k n) :
    i.val * span k n + j < capacity k n := by
  rw [capacity_eq]
  exact range_lt i hj

theorem incl (i : Fin k.K) (hj : j < span k n) :
    seg (in_cap i hj) ∈ protects k i.succ := by
  have mpos : 0 < k.segWidth n := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hj)
  rw [protects, Fin.cases_succ, Finset.mem_image]
  refine ⟨⟨j / k.segWidth n, (Nat.div_lt_iff_lt_mul mpos).mpr hj⟩,
    Finset.mem_univ _, Fin.ext ?_⟩
  change i.val * k.K + j / _ = (_ + j) / _
  rw [span, ← Nat.mul_assoc, Nat.mul_comm _ (k.segWidth n), Nat.mul_add_div mpos]

theorem size_chunk (k n) (x : State) (i : Idx k) :
    (chunk k n x i).size ≤ span k n := by
  rw [chunk, Nat.size_le]
  cases i using Fin.cases
  · rw [Fin.cases_zero]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  · rw [Fin.cases_succ]; exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem chunk_zero {x : State} (hx : x.1.size ≤ span k n) :
    chunk k n x 0 = x.1 :=
  Nat.mod_eq_of_lt (Nat.size_le.mp hx)

theorem testBit_chunk (x : State) (i : Fin k.K) (hj : j < span k n) :
    (chunk k n x i.succ).testBit j = x.2.testBit (i.val * span k n + j) := by
  rw [chunk, Fin.cases_succ, Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and,
    Nat.testBit_shiftRight]

theorem chunk_stable (n : ℕ) (x : State) {i : Idx k} {s}
    (h : Disjoint (protects k i) s) :
    chunk k n (deletion k n s x) i = chunk k n x i := by
  cases i using Fin.cases
  · rfl
  · rename_i i
    refine Nat.eq_of_testBit_eq fun j => ?_
    rcases lt_or_ge j (span k n) with hj | hj
    · rw [testBit_chunk _ _ hj, testBit_chunk _ _ hj, deletion]
      exact agrees_retain _ _ _ (in_cap i hj)
        (Finset.mem_compl.mpr (Finset.disjoint_left.mp h (incl i hj)))
    · rw [testBit_of_size_le ((size_chunk ..).trans hj), testBit_of_size_le ((size_chunk ..).trans hj)]

/-! ## Rectangles

Four packet states form a rectangle if pointers agree vertically and
each data bit agrees either vertically or horizontally. Then either
horizontal edge gives the same displacement difference.
-/

private theorem center_add (n x y : ℕ) :
    center n x + center n y = center n (x ||| y) + center n (x &&& y) := by
  let z := y ^^^ (x &&& y)
  have e : x &&& z = 0 ∧ x ||| z = x ||| y ∧ z &&& (x &&& y) = 0 ∧ z ||| (x &&& y) = y := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals
      refine Nat.eq_of_testBit_eq fun i => ?_
      simp only [z, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
      cases x.testBit i <;> cases y.testBit i <;> rfl
  rw [← e.2.1, center_or _ e.1, add_assoc, ← center_or _ e.2.2.1, e.2.2.2]

def Corners (x y x' y' : Bool) : Prop :=
  (x = x' ∧ y = y') ∨ (x = y ∧ x' = y')

private theorem center_rect (n x y x' y' : ℕ)
    (h : ∀ j, Corners (x.testBit j) (y.testBit j) (x'.testBit j) (y'.testBit j)) :
    center n x - center n y = center n x' - center n y' := by
  rw [sub_eq_sub_iff_add_eq_add, center_add, center_add n x']
  congr 2
  · refine Nat.eq_of_testBit_eq fun j => ?_
    rw [Nat.testBit_or, Nat.testBit_or]
    rcases h j with a | a <;> simp [a, Bool.or_comm]
  · refine Nat.eq_of_testBit_eq fun j => ?_
    rw [Nat.testBit_and, Nat.testBit_and]
    rcases h j with a | a <;> simp [a, Bool.and_comm]

structure Rect (k : Knobs) (n : ℕ) (x y x' y' : State) : Prop where
  left : x.1 = x'.1
  right : y.1 = y'.1
  bits (j : ℕ) : j < capacity k n →
    Corners (x.2.testBit j) (y.2.testBit j) (x'.2.testBit j) (y'.2.testBit j)

variable {x y x' y' : State}

theorem Rect.center (h : Rect k n x y x' y') (i : Idx k) (m : ℕ) :
    CD.center m (chunk k n x i) - CD.center m (chunk k n y i) =
      CD.center m (chunk k n x' i) - CD.center m (chunk k n y' i) := by
  cases i using Fin.cases
  · simp only [chunk, Fin.cases_zero, h.left, h.right]
  · rename_i i
    apply center_rect
    intro j
    rcases lt_or_ge j (span k n) with hj | hj
    · simp only [testBit_chunk _ _ hj]
      exact h.bits _ (in_cap i hj)
    · have zero (z) := testBit_of_size_le ((size_chunk _ _ z i.succ).trans hj)
      simp only [zero]
      exact .inl ⟨rfl, rfl⟩

theorem testBit_deletion (x : State) (s : Finset (Seg k)) (hj : j < capacity k n) :
    (deletion k n s x).2.testBit j = if seg hj ∈ s then false else x.2.testBit j := by
  rw [deletion]
  simp only [testBit_retain hj, Finset.mem_compl, ite_not]

private theorem insertion (n : ℕ) (x : State) {a : Seg k} {s : Finset (Seg k)} (ha : a ∉ s) :
    Rect k n (deletion k n (insert a s) x) (deletion k n s x)
      (deletion k n {a} x) x := by
  refine ⟨rfl, rfl, fun j hj => ?_⟩
  simp only [testBit_deletion _ _ hj, Finset.mem_insert, Finset.mem_singleton]
  by_cases h : seg hj = a
  · rw [h, ite_eq_right ha, ite_eq_left (Or.inl rfl), ite_eq_left rfl]; exact .inl ⟨rfl, rfl⟩
  · rw [ite_eq_right h]
    by_cases hs : seg hj ∈ s
    · rw [ite_eq_left (Or.inr hs), ite_eq_left hs]; exact .inr ⟨rfl, rfl⟩
    · rw [ite_eq_right (not_or.mpr ⟨h, hs⟩), ite_eq_right hs]; exact .inl ⟨rfl, rfl⟩

/-! ## Spacing -/

variable (k n)

def slope := k.lo 14500 / k.K

def start := k.liveBits n / CD.k + 1

/-- Stack heights of the slots, in digit units. -/
def height (i : Idx k) :=
  start k n + span k n + i.val * (span k n + span k n)

def depth (i : Idx k) := height k n i + span k n

def unit (i : Idx k) : ℝ := k.tablet n / radix ^ height k n i

theorem slope_pos : 0 < slope k := by unfold slope; positivity

theorem δ_pos : 0 < δ k n := Real.rpow_pos_of_pos (pow_pos zero_lt_two _) _

theorem span_lower : slope k * n ≤ (span k n : ℝ) := by
  have h := Nat.le_ceil (k.lo 14500 * n / k.segments)
  rw [span, Nat.cast_mul, Knobs.segWidth]
  rw [show slope k * n = k.K * (k.lo 14500 * n / k.segments) from by
    rw [slope, Knobs.segments, Nat.cast_pow]
    est [show 0 < (k.K : ℝ) from by positivity]]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

theorem rate_span : RateBound atTop id (slope k) (span k) := by
  have : 0 ≤ k.lo 14500 / k.segments := by positivity
  rw [show slope k = k.K * (k.lo 14500 / k.segments) from by
    rw [slope, Knobs.segments, Nat.cast_pow]; est [show 0 < (k.K : ℝ) from by positivity]]
  rw [show span k = (fun n : ℕ => k.K * ⌈(k.lo 14500 / k.segments) * n⌉₊) from by
    funext n; rw [span, Knobs.segWidth, div_mul_eq_mul_div]]
  exact (RateBound.ceil_mul this).nsmul _

theorem lower_start : k.liveBits n ≤ CD.k * start k n := by
  rw [start, Nat.mul_comm, Nat.add_mul, Nat.one_mul]
  exact (Nat.lt_div_mul_add CD.k_pos).le

theorem below_eventually : ∀ᶠ n in atTop, CK.depth k n ≤ start k n := by
  have h : 0.79 * k.A < 0.906 * k.A := by est [show 0 < k.A from by positivity]
  filter_upwards [(Static.upper_depth k).eventually_lt_mul tendsto_id h] with n hn
  exact Nat.le_of_mul_le_mul_left ((Nat.cast_le.mp (hn.le.trans (Nat.le_ceil _))).trans
    (lower_start ..)) CD.k_pos

theorem rate_start :
    RateBound atTop id (0.906 * k.A) (fun n => CD.k * start k n) := by
  have h : RateBound atTop id (0.906 * k.A) k.liveBits := RateBound.ceil_mul (by positivity)
  refine (h.add_zero (RateBound.const CD.k)).mono (.of_forall fun _ => ?_)
  rw [start, Nat.mul_comm, Nat.succ_mul]
  exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _

theorem rate_span_small :
    ∀ᶠ k in hierarchy, slope k < k.ν / 1000 := by
  unfold slope; knobs

def Gap : Prop :=
  CD.k * (4 * k.lo 14500 : ℝ) ≤ 0.0005 * k.A

theorem eventually_gap : ∀ᶠ k in hierarchy, Gap k := by
  unfold Gap; knobs

private theorem budget_eventually (hg : Gap k) (i : Idx k) :
    ∀ᶠ n in atTop,
      ((4 + k.tabBits n + CD.k * depth k n i : ℕ) : ℝ) < 0.909 * k.A * n := by
  have tab : RateBound atTop id (0.00001 * k.A) k.tabBits := RateBound.ceil_mul (by positivity)
  have b := rate_span k
  let f n := span k n + i.val * (span k n + span k n) + span k n
  have sp : RateBound atTop id (4 * k.lo 14500) f :=
    ((b.add ((b.add b).nsmul i.val)).add b).of_le (by
      unfold slope
      have : (i.val : ℝ) ≤ k.K := Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)
      have one : (1 : ℝ) ≤ k.K := Nat.one_le_cast.mpr (show 0 < k.K by positivity)
      est [this, one, k.lo_pos 14500])
  have rt := ((RateBound.const 4).add tab).add ((rate_start k).add (sp.nsmul CD.k))
  unfold Gap at hg
  filter_upwards [rt.eventually_lt_mul (s := 0.909 * k.A) tendsto_id
    (by est [hg, show 0 < k.A from by positivity])] with n h
  rw [show depth k n i = start k n + f n from by simp only [depth, height, f, Nat.add_assoc],
    Nat.mul_add]
  exact h

private theorem gap_eventually (C : ℝ) :
    ∀ᶠ n in atTop, C / (δ k n) ^ 2 ≤ (radix : ℝ) ^ span k n := by
  obtain ⟨c, hc⟩ := pow_unbounded_of_one_lt C (show (1 : ℝ) < 2 from one_lt_two)
  filter_upwards [eventually_ge_atTop ⌈c / slope k⌉₊] with n hn
  refine (div_le_div_of_nonneg_right hc.le (sq_nonneg _)).trans ?_
  change 2 ^ c / (scaleL n ^ (-slope k)) ^ 2 ≤ _
  rw [sq, ← Real.rpow_natCast_mul zero_le_two, ← Real.rpow_add zero_lt_two,
    ← Real.rpow_natCast, ← Real.rpow_sub zero_lt_two, radix_cast, ← pow_mul,
    ← Real.rpow_natCast, Nat.cast_mul]
  apply Real.rpow_le_rpow_of_exponent_le one_le_two
  rw [CD.k_val, Nat.cast_ofNat]
  est [slope_pos k, Nat.ceil_le.mp hn, span_lower k n]

/-- Clearances for all the packing constructions. -/
structure Storage : Prop where
  below (i) : CK.depth k n ≤ height k n i
  length (i) : k.tabBits n + CD.k * depth k n i ≤ n
  half (i) : tip k n ≤ room k n (depth k n i) / 2
  gap : 16 * (count k : ℝ) * ((k.segments : ℝ) + 1) / (δ k n) ^ 2 ≤ (radix : ℝ) ^ span k n

theorem eventually_storage (hg : Gap k) :
    ∀ᶠ n in atTop, Storage k n := by
  filter_upwards [below_eventually k, eventually_all.mpr (budget_eventually k hg),
    gap_eventually k (16 * count k * ((k.segments : ℝ) + 1))] with n hb h hg
  refine ⟨fun i => hb.trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..)),
    fun i => ?_, fun i => ?_, hg⟩
  · apply (Nat.add_le_add_right (Nat.le_add_left _ 4) _).trans
    exact Nat.cast_le.mp ((h i).le.trans (by est [show k.A ≤ 1 from k.lo_le_one _]))
  · let B := k.tabBits n
    let L := CD.k * depth k n i
    have e : tip k n ≤ (2 ^ (4 + B + L))⁻¹ := by
      rw [tip, ← Real.rpow_natCast_mul zero_le_two, ← Real.rpow_natCast, ← Real.rpow_neg zero_le_two]
      apply Real.rpow_le_rpow_of_exponent_le one_le_two
      rw [neg_mul, mul_neg, mul_comm (n : ℝ)]
      exact neg_le_neg (h i).le
    refine e.trans_eq ?_
    rw [room, radix_cast, ← pow_mul, Knobs.tablet, pow_add, pow_add]
    change _ = (2 ^ B)⁻¹ / (8 * 2 ^ L) / 2
    est [pow_pos (show (0 : ℝ) < 2 from zero_lt_two) B,
      pow_pos (show (0 : ℝ) < 2 from zero_lt_two) L]

theorem unit_pos (i : Idx k) : 0 < unit k n i :=
  div_pos (k.tablet_pos n) (pow_pos radix_cast_pos _)

private theorem unit_drop (i : Idx k) {r} (h : r + span k n ≤ height k n i) :
    unit k n i * (radix : ℝ) ^ span k n ≤ k.tablet n / radix ^ r := by
  rw [unit, div_mul_eq_mul_div, div_le_div_iff₀ (pow_pos radix_cast_pos _) (pow_pos radix_cast_pos _),
    mul_assoc, ← pow_add, Nat.add_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_radix h) (k.tablet_pos n).le

theorem unit_live (i : Idx k) :
    unit k n i * (radix : ℝ) ^ span k n ≤ k.live n := by
  apply (unit_drop k n i (r := start k n) (Nat.le_add_right ..)).trans
  rw [Knobs.live_def, ← one_div, radix_cast, ← pow_mul]
  exact div_le_div₀ zero_le_one (k.tablet_le_one n)
    (pow_pos zero_lt_two _) (pow_le_pow_right₀ one_le_two (lower_start k n))

theorem unit_room {i j : Idx k} (h : i < j) :
    unit k n j * (radix : ℝ) ^ span k n ≤ 8 * room k n (depth k n i) := by
  have ht : depth k n i + span k n ≤ height k n j := by
    rw [depth, height, height, Nat.add_assoc _ (span k n) (span k n),
      Nat.add_assoc, ← Nat.succ_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _
  refine (unit_drop k n j ht).trans_eq ?_
  rw [room]
  est [pow_pos radix_cast_pos (depth k n i)]

variable {k n}

theorem Storage.depth_le (h : Storage k n) (i : Idx k) : depth k n i ≤ n :=
  (Nat.le_mul_of_pos_left _ CD.k_pos).trans ((Nat.le_add_left ..).trans (h.length i))

/-! ## Slots -/

variable (k n)

/-- Displacement for placing a chunk value `c` at slot `j`. -/
def move (j : Idx k) (c : ℕ) :=
  unit k n j * center (span k n) c

theorem move_bounds (j : Idx k) (c : ℕ) :
    move k n j c ∈ Set.Icc 0 (unit k n j / 64) :=
  ⟨mul_nonneg (unit_pos ..).le (center_nonneg ..), by
    unfold move
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (center_le ..) (unit_pos ..).le⟩

variable {k n}

theorem Storage.dyad_move (h : Storage k n) (j : Idx k) (c : ℕ) :
    DyadAt (10 * n) (move k n j c) := by
  rw [move, center_eq, unit, Knobs.tablet, radix_cast, ← pow_mul, ← pow_mul,
    div_eq_mul_inv, div_eq_mul_inv]
  refine (((DyadAt.inv_two_pow _).mul (DyadAt.inv_two_pow _)).mul
    ((DyadAt.natCast (k := 0) _).mul (DyadAt.inv_two_pow _))).mono ?_
  rw [Nat.zero_add, Nat.add_assoc, ← Nat.mul_add]
  exact (h.length j).trans (Nat.le_mul_of_pos_left _ (by decide))

def slot (k : Knobs) (n : ℕ) (j : Idx k) (x : State) : Option (Idx k) → ℝ
  | none => 0
  | some i => move k n j (chunk k n x i)

theorem Rect.slot_diff (h : Rect k n x y x' y') (j : Idx k) (b : Option (Idx k)) :
    slot k n j x b - slot k n j y b =
      slot k n j x' b - slot k n j y' b := by
  cases b
  · rfl
  · simp only [slot, move, ← mul_sub, h.center]

variable (k n)

/-- Extend a slot value analytically, freezing the segments in `t`. -/
def jet (j : Idx k) (x : State) (b : Option (Idx k))
    (t : Finset (Seg k)) (r : Seg k → ℂ) : ℂ :=
  slot k n j x b + ∑ a ∈ tᶜ,
    ((slot k n j (deletion k n {a} x) b - slot k n j x b : ℝ) : ℂ)
      * (r a / ((δ k n ^ 2 : ℝ) : ℂ))

section Jet

variable (j : Idx k) (x : State) (b : Option (Idx k)) (t : Finset (Seg k))

theorem diff_jet : Differentiable ℂ (jet k n j x b t) := by
  unfold jet
  simp only [div_eq_mul_inv]
  exact (differentiable_const _).add
    (Differentiable.fun_sum (fun _ _ =>
      ((differentiable_apply _).mul_const _).const_mul _))

theorem jet_zero : jet k n j x b t 0 = slot k n j x b := by
  simp [jet]

theorem jet_none (r) : jet k n j x none t r = 0 := by
  simp [jet, slot]

theorem jet_fixed (i : Idx k) (h : protects k i ⊆ t) (r) :
    jet k n j x (some i) t r = move k n j (chunk k n x i) := by
  rw [jet, Finset.sum_eq_zero, add_zero, slot]
  intro a ha
  have hd : Disjoint (protects k i) {a} :=
    Finset.disjoint_singleton_right.mpr (fun e => Finset.mem_compl.mp ha (h e))
  rw [slot, slot, chunk_stable _ _ hd, sub_self, Complex.ofReal_zero, zero_mul]

private theorem slot_delete (s : Finset (Seg k)) :
    slot k n j (deletion k n s x) b =
      slot k n j x b + ∑ a ∈ s,
        (slot k n j (deletion k n {a} x) b - slot k n j x b) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, add_zero]
    cases b
    · rfl
    · rw [slot, slot, chunk_stable _ _ (Finset.disjoint_empty_right _)]
  | @insert a s h ih =>
    rw [Finset.sum_insert h, ← (insertion n x h).slot_diff j b, add_left_comm, ← ih, sub_add_cancel]

theorem jet_mask {s} (h : Disjoint t s) :
    jet k n j x b t (mask k n s) = slot k n j (deletion k n s x) b := by
  have sub : s ⊆ tᶜ := fun _ hs => Finset.mem_compl.mpr (Finset.disjoint_right.mp h hs)
  rw [jet, slot_delete, Complex.ofReal_add, Complex.ofReal_sum]
  congr 1
  symm
  refine Finset.sum_subset_zero_on_sdiff sub ?_ ?_
  · intro a ha
    have h : a ∉ (s : Set (Seg k)) := (Finset.mem_sdiff.mp ha).2
    rw [mask, Mask.mute, Set.indicator_of_notMem h, Complex.ofReal_zero, zero_div, mul_zero]
  · intro a ha
    have h : a ∈ (s : Set (Seg k)) := ha
    rw [mask, Mask.mute, Set.indicator_of_mem h,
      div_self (Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (δ_pos ..).ne')), mul_one]

private theorem slot_bound : ‖slot k n j x b‖ ≤ unit k n j / 64 := by
  cases b with
  | none => rw [slot, norm_zero]; exact div_nonneg (unit_pos ..).le (by positivity)
  | some i =>
    have h := move_bounds k n j (chunk k n x i)
    rw [slot, Real.norm_of_nonneg h.1]
    exact h.2

theorem count_pos (k) : 0 < (count k : ℝ) := by unfold count; positivity

theorem δ_le : δ k n ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ one_le_two)
    (neg_nonpos.mpr (slope_pos k).le)

theorem jet_bound (h : Storage k n) {r} (hr : ‖r‖ ≤ 2) :
    ‖jet k n j x b t r‖ ≤ unit k n j * radix ^ span k n / (16 * count k) := by
  have hp := unit_pos k n j
  have dp := δ_pos k n
  have sb (x) := slot_bound k n j x b
  refine (norm_add_le ..).trans ((add_le_add ((Complex.norm_real _).trans_le (sb x))
    (norm_sum_le_of_le _ (n := fun _ => unit k n j / δ k n ^ 2) ?_)).trans ?_)
  · intro a _
    rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real]
    rw [Real.norm_of_nonneg (sq_nonneg (δ k n)), ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    apply (mul_le_mul ((norm_sub_le ..).trans (add_le_add (sb _) (sb x)))
      ((norm_le_pi_norm r a).trans hr) (norm_nonneg _) (by positivity)).trans
    est [hp]
  · rw [Finset.sum_const, nsmul_eq_mul]
    have card : (tᶜ.card : ℝ) ≤ k.segments :=
      Nat.cast_le.mpr ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _))
    calc
      _ ≤ unit k n j / δ k n ^ 2 + k.segments * (unit k n j / δ k n ^ 2) :=
        add_le_add (by est [hp, dp, δ_le k n])
          (mul_le_mul_of_nonneg_right card (by positivity))
      _ = unit k n j * (((k.segments : ℝ) + 1)/ δ k n ^ 2) := by est
      _ ≤ _ := by
        rw [mul_div_assoc]
        apply mul_le_mul_of_nonneg_left _ hp.le
        rw [le_div_iff₀ (mul_pos (by positivity) (count_pos k)), mul_comm, ← mul_div_assoc]
        exact h.gap

theorem jet_live (h : Storage k n) {r} (hr : ‖r‖ ≤ 2) :
    ‖jet k n j x b t r‖ ≤ k.live n / count k := by
  apply (jet_bound _ _ _ _ _ _ h hr).trans
  est [unit_live k n j, count_pos k, show 0 < k.live n from grain_pos ..]

theorem jet_room (h : Storage k n) {r} (hr : ‖r‖ ≤ 2) {i} (hi : i < j) :
    ‖jet k n j x b t r‖ ≤ (room k n (depth k n i) / 2) / count k := by
  apply (jet_bound _ _ _ _ _ _ h hr).trans
  est [unit_room k n hi, count_pos k]

end Jet

/-! ## Rails -/

/-- Which chunk, if any, to store at each slot on this axis. -/
abbrev Rail := Idx k → Option (Idx k)

def full : Rail k := some

def empty : Rail k := fun _ => none

/-- Net displacement on the axis. -/
def amount (R : Rail k) (x : State) : ℝ :=
  ∑ j, slot k n j x (R j)

/-- Continued displacement. -/
def swing (R : Rail k) (x : State) (t : Finset (Seg k)) (r : Seg k → ℂ) : ℂ :=
  ∑ j, jet k n j x (R j) t r

theorem amount_empty (x : State) :
    amount k n (empty k) x = 0 := Finset.sum_eq_zero (fun _ _ => rfl)

variable {k n}

structure Top (R : Rail k) (i j : Idx k) : Prop where
  early (l : Idx k) : l < j → R l = none
  here : R j = some i

theorem amount_insert (n : ℕ) (x : State) {R S : Rail k} {j i}
    (hx : R j = some i) (hy : S j = none) (e : ∀ l, l ≠ j → R l = S l) :
    amount k n R x - amount k n S x = move k n j (chunk k n x i) := by
  rw [amount, amount, ← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [hx, hy, slot, slot, sub_zero]
  · intro l _ h
    rw [e l h, sub_self]

theorem Rect.amount_diff (h : Rect k n x y x' y') (R : Rail k) :
    amount k n R x - amount k n R y = amount k n R x' - amount k n R y' := by
  simp only [amount, ← Finset.sum_sub_distrib, h.slot_diff]

private theorem sum_bound {f : Idx k → ℂ} {c : ℝ} (h : ∀ i, ‖f i‖ ≤ c / count k) :
    ‖∑ i, f i‖ ≤ c := by
  refine (norm_sum_le_of_le _ (fun i _ => h i)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel₀ _ (count_pos _).ne']

section

variable (R : Rail k) (x : State) (t : Finset (Seg k))

theorem swing_zero (n : ℕ) :
    swing k n R x t 0 = amount k n R x := by simp [swing, jet_zero, amount]

theorem swing_mask (n : ℕ) {s} (h : Disjoint t s) :
    swing k n R x t (mask k n s) = amount k n R (deletion k n s x) := by
  simp only [swing, jet_mask _ _ _ _ _ _ h, amount, Complex.ofReal_sum]

theorem diff_swing (n : ℕ) :
    Differentiable ℂ (swing k n R x t) :=
  Differentiable.fun_sum (fun _ _ => diff_jet _ _ _ _ _ _)

theorem Storage.swing_le (h : Storage k n) {r} (hr : ‖r‖ ≤ 2) :
    ‖swing k n R x t r‖ ≤ k.live n :=
  sum_bound fun _ => jet_live _ _ _ _ _ _ h hr

theorem Storage.amount_le (h : Storage k n) :
    |amount k n R x| ≤ k.live n := by
  simpa only [swing_zero, Complex.norm_real, Real.norm_eq_abs] using
    h.swing_le R x ∅ (r := 0) (by rw [norm_zero]; exact zero_le_two)

theorem Storage.dyad (h : Storage k n) : DyadAt (10 * n) (amount k n R x) := by
  apply DyadAt.sum
  intro j _
  cases R j
  · exact .zero
  · exact h.dyad_move ..

variable {R t}

theorem Storage.residual (h : Storage k n) {r} (hr : ‖r‖ ≤ 2)
    {i j} (top : Top R i j) (sub : protects k i ⊆ t) :
    ‖swing k n R x t r - move k n j (chunk k n x i)‖ ≤ room k n (depth k n j) / 2 := by
  let a : ℂ := move k n j (chunk k n x i)
  have e : a = ∑ l : Idx k, if l = j then a else 0 := by simp
  have pos : 0 ≤ room k n (depth k n j) / 2 / count k :=
    div_nonneg (half_pos (room_pos ..)).le (count_pos _).le
  change ‖_ - a‖ ≤ _
  rw [e, swing, ← Finset.sum_sub_distrib]
  apply sum_bound
  intro l
  rcases lt_trichotomy l j with h' | rfl | h'
  · rw [top.early _ h', jet_none, ite_eq_right h'.ne, sub_zero, norm_zero]
    exact pos
  · rw [top.here, jet_fixed _ _ _ _ _ _ sub, ite_eq_left rfl, sub_self, norm_zero]
    exact pos
  · rw [ite_eq_right h'.ne', sub_zero]
    exact jet_room _ _ _ _ _ _ h hr h'

end

/-! ## Computing -/

section Runs
variable (k)
variable {α : Type} {m : NC.Mode} {C : Ctx α} {l : Filter α} {u n c : α → ℕ} {x : α → State}
variable (j : Idx k)

@[nc] theorem runs_span (hn : Runs m C n) :
    Runs m C (fun a => span k (n a)) := by
  unfold span
  nc

@[nc] theorem poly_span (pn : NC.IsPoly l u n) :
    NC.IsPoly l u (fun a => span k (n a)) := by
  unfold span
  nc

@[nc] theorem runs_start (hn : Runs m C n) :
    Runs m C (fun a => start k (n a)) := by
  unfold start Knobs.liveBits
  nc

@[nc] theorem poly_start (pn : NC.IsPoly l u n) :
    NC.IsPoly l u (fun a => start k (n a)) := by
  unfold start Knobs.liveBits
  exact (NC.IsPoly.div (by nc) _).add (.const _)

@[nc] theorem runs_height (hn : Runs m C n) :
    Runs m C (fun a => height k (n a) j) := by
  unfold height
  nc

@[nc] theorem poly_height (pn : NC.IsPoly l u n) :
    NC.IsPoly l u (fun a => height k (n a) j) := by
  unfold height
  nc

@[nc] theorem runs_depth (hn : Runs m C n) :
    Runs m C (fun a => depth k (n a) j) := by
  unfold depth
  nc

@[nc] theorem poly_depth (pn : NC.IsPoly l u n) :
    NC.IsPoly l u (fun a => depth k (n a) j) := by
  unfold depth
  nc

@[nc] theorem runs_chunk (hn : Runs m C n) (hx : Runs m C x) :
    Runs m C (fun a => chunk k (n a) (x a) j) := by
  cases j using Fin.cases
  · simp only [chunk, Fin.cases_zero]
    nc
  · simp only [chunk, Fin.cases_succ]
    nc

@[nc] theorem runs_move (hn : Runs m C n) (pn : C.Poly n) (hc : Runs m C c) :
    RunsQ m C (fun a => move k (n a) j (c a)) := by
  unfold move unit
  nc

@[nc] theorem runs_amount (R : Rail k) (hn : Runs m C n) (pn : C.Poly n) (hx : Runs m C x) :
    RunsQ m C (fun a => amount k (n a) R (x a)) := by
  apply RunsQ.sum
  intro i _
  cases R i
  · exact .zero
  · exact runs_move _ _ hn pn (runs_chunk _ _ hn hx)

end Runs

/-! ## The packet -/

def packet (k : Knobs) : Packet where
  value n x := amount k n (full k) x / k.live n
  num n x := dint (10 * n) (amount k n (full k) x)

theorem disp (k n) (x : State) :
    (packet k).disp k n x = amount k n (full k) x :=
  mul_div_cancel₀ _ (grain_pos ..).ne'

theorem good (hg : Gap k) : (packet k).Good k where
  runs_value hn pn hx := ((runs_amount _ _ hn pn hx).div (by unfold Knobs.live grain; nc)).runsR
  runs_num hn pn hx := by unfold packet; dsimp only; nc
  dyadic := (eventually_storage k hg).mono fun n h x =>
    (disp k n x).trans (eq_dint_div (h.dyad ..))
  bound := (eventually_storage k hg).mono fun n h x => by
    have hp : 0 < k.live n := grain_pos ..
    dsimp only [packet]
    rw [abs_div, abs_of_pos hp, div_le_one hp]
    exact h.amount_le ..
  erasable := (eventually_storage k hg).mono fun n h x => by
    let a : CModel (Seg k → ℝ) (Seg k → ℂ) := CModel.pi fun _ => CModel.scalar
    have hp : 0 < k.live n := grain_pos ..
    refine ⟨_, CModel.aBound_re a CModel.scalar
      ((diff_swing (full k) x ∅ n).mul_const (k.live n : ℂ)⁻¹)
      (fun z hz => ?_), ?_⟩
    · rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hp.le,
        ← div_eq_mul_inv, div_le_one hp]
      exact h.swing_le _ _ _ (hz.le.trans one_le_two)
    · intro s
      change _ = CModel.scalar.re (swing k n (full k) x ∅ (mask k n s) * _)
      rw [swing_mask _ _ _ _ (Finset.disjoint_empty_left _), ← div_eq_mul_inv, ← Complex.ofReal_div]
      exact (CModel.scalar.re_inc _).symm

end OAI.MathematicalPhysics.NewtonianGravity.Three.CC.Live
