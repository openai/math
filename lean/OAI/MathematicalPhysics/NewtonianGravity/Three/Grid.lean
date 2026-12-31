module

public import OAI.MathematicalPhysics.NewtonianGravity.Rev.Circuit
public import Mathlib.MeasureTheory.Function.Floor
public import OAI.MathematicalPhysics.NewtonianGravity.Setting

/-!
# Grid geometry (§T.1, §CJ)

We index cells in the processor section by their signed coordinates (two's complement).
The box boundaries and cells are left closed, right open.
Cell offsets are centered, in the half-open cube of side `mesh` at zero.

* `Grid`: centered boxes, meshes, indices, offsets, packing/unpacking.
* `Grid.perm`: circuit-induced permutation of indices.
* `Knobs.board`: the encounter's grid. For `sidePow = 0` this is definitionally
  `Grid.unit d (k.gridDepth n)`, using uniform widths.
* `Bus`: binning observations and packing as bits.

We use little-endian bit ordering (least significant first).
-/

@[expose] public section
noncomputable section

open Set

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

/- Discrete finite space instances for the cell index bits. -/
scoped instance {w : ℕ} : Fintype (BitVec w) :=
  Fintype.ofEquiv (Fin (2 ^ w)) ⟨BitVec.ofFin, BitVec.toFin, fun _ => rfl, fun _ => rfl⟩

scoped instance {w : ℕ} : MeasurableSpace (BitVec w) := ⊤

scoped instance {w : ℕ} : MeasurableSingletonClass (BitVec w) := ⟨fun _ => trivial⟩

/-- Mesh `2 ^ (-depth)`; the signed cell indices use the indicated bit widths. -/
@[ext] structure Grid (d : ℕ) where
  depth : ℕ
  width : Axis d → ℕ

namespace Grid

/-- All indices of the given width. -/
@[simps] def uniform (d depth width : ℕ) : Grid d := ⟨depth, fun _ => width⟩

/-- Mesh grid in the unit box (for positive depth). -/
def unit (d depth : ℕ) := uniform d depth depth

variable {d : ℕ} (g : Grid d)

/-- Cell indices, in two's complement. -/
abbrev Idx := (a : Axis d) → BitVec (g.width a)

/-- A valid grid has a sign bit on every axis. -/
def Valid : Prop := ∀ a, 0 < g.width a

def mesh : ℝ := 1 / 2 ^ g.depth

lemma mesh_pos : 0 < g.mesh :=
  one_div_pos.mpr (pow_pos (by norm_num) _)

def side (a : Axis d) : ℝ := 2 ^ g.width a * g.mesh

lemma side_pos (a) : 0 < g.side a :=
  mul_pos (pow_pos (by norm_num) _) g.mesh_pos

def box : Set (Pairs d ℝ) :=
  {z | ∀ a, z a ∈ Ico (-(g.side a / 2)) (g.side a / 2)}

def center (i : g.Idx) : Pairs d ℝ :=
  fun a => ((i a).toInt + (1 : ℝ) / 2) * g.mesh

def offsets : Set (Pairs d ℝ) :=
  {ξ | ∀ a, ξ a ∈ Ico (-(g.mesh / 2)) (g.mesh / 2)}

def cell (i : g.Idx) : Set (Pairs d ℝ) :=
  {z | z - g.center i ∈ g.offsets}

def index (z : Pairs d ℝ) : g.Idx :=
  fun a => BitVec.ofInt _ ⌊z a / g.mesh⌋

def offset (z : Pairs d ℝ) : Pairs d ℝ :=
  z - g.center (g.index z)

lemma measurableSet_box : MeasurableSet g.box := by
  rw [box, ofPred_forall]
  exact .iInter fun a => measurableSet_Ico.preimage (measurable_pi_apply a)

lemma measurableSet_offsets : MeasurableSet g.offsets := by
  rw [offsets, ofPred_forall]
  exact .iInter fun a => measurableSet_Ico.preimage (measurable_pi_apply a)

lemma measurableSet_cell (i) : MeasurableSet (g.cell i) :=
  g.measurableSet_offsets.preimage (measurable_id.sub_const _)

lemma measurable_index : Measurable g.index :=
  Measurable.of_eval fun a =>
    (measurable_of_countable _).comp ((measurable_pi_apply a).div_const _).floor

lemma measurable_center : Measurable g.center := measurable_of_countable _

lemma measurable_offset : Measurable g.offset :=
  measurable_id.sub (g.measurable_center.comp g.measurable_index)

private lemma centered_iff {δ : ℝ} (hδ : 0 < δ) {x : ℝ} {j : ℤ} :
    x - ((j : ℝ) + 1 / 2) * δ ∈ Ico (-(δ / 2)) (δ / 2) ↔ ⌊x / δ⌋ = j := by
  rw [Int.floor_eq_iff, le_div_iff₀ hδ, div_lt_iff₀ hδ, mem_Ico, le_sub_iff_add_le,
    sub_lt_iff_lt_add]
  -- endpoints
  rw [add_mul, one_div_mul_eq_div]
  rw [add_comm ((j : ℝ) * δ), neg_add_cancel_left, ← add_assoc, add_halves, add_mul, one_mul,
    add_comm]

lemma mem_cell_iff {z} {i} :
    z ∈ g.cell i ↔ ∀ a, ⌊z a / g.mesh⌋ = (i a).toInt :=
  forall_congr' fun _ => centered_iff g.mesh_pos

lemma index_eq_of_mem_cell {z} {i} (hz : z ∈ g.cell i) : g.index z = i := by
  funext a
  unfold index
  rw [g.mem_cell_iff.mp hz a, BitVec.ofInt_toInt]

lemma side_div_two (a) (ha : 0 < g.width a) :
    g.side a / 2 = 2 ^ (g.width a - 1) * g.mesh := by
  rw [side, mul_div_right_comm]
  have := Nat.sub_add_cancel (show 1 ≤ _ from ha)
  rw [← mul_div_cancel_right₀ (2 ^ (g.width a - 1) : ℝ) (two_ne_zero), ← pow_succ, this]

lemma mem_box_iff (hg : g.Valid) {z} :
    z ∈ g.box ↔ ∀ a, ⌊z a / g.mesh⌋ ∈ Ico (-2 ^ (g.width a - 1)) (2 ^ (g.width a - 1)) := by
  refine forall_congr' fun a => ?_
  rw [mem_Ico, mem_Ico, Int.le_floor, Int.floor_lt, Int.cast_neg, Int.cast_pow, Int.cast_ofNat,
    g.side_div_two a (hg a), le_div_iff₀ g.mesh_pos, div_lt_iff₀ g.mesh_pos, neg_mul]

lemma cell_subset_box (hg : g.Valid) (i) : g.cell i ⊆ g.box := by
  intro z hz
  refine (g.mem_box_iff hg).mpr fun a => ?_
  rw [g.mem_cell_iff.mp hz a]
  exact ⟨BitVec.le_toInt _, BitVec.toInt_lt⟩

lemma mem_cell_index (hg : g.Valid) {z} (hz : z ∈ g.box) : z ∈ g.cell (g.index z) := by
  refine g.mem_cell_iff.mpr fun a => ?_
  have := (g.mem_box_iff hg).mp hz a
  exact (BitVec.toInt_ofInt_eq_self (hg a) this.1 this.2).symm

lemma offset_mem (hg : g.Valid) {z} (hz : z ∈ g.box) : g.offset z ∈ g.offsets :=
  g.mem_cell_index hg hz

@[simp] lemma center_add_mem_cell (i) {ξ} : g.center i + ξ ∈ g.cell i ↔ ξ ∈ g.offsets := by
  rw [cell, mem_ofPred]
  rw [add_sub_cancel_left]

lemma center_add_mem_box (hg : g.Valid) (i) {ξ} (hξ : ξ ∈ g.offsets) :
    g.center i + ξ ∈ g.box :=
  g.cell_subset_box hg i ((g.center_add_mem_cell i).mpr hξ)

lemma index_center_add (i) {ξ} (hξ : ξ ∈ g.offsets) : g.index (g.center i + ξ) = i :=
  g.index_eq_of_mem_cell ((g.center_add_mem_cell i).mpr hξ)

lemma offset_center_add (i) {ξ} (hξ : ξ ∈ g.offsets) : g.offset (g.center i + ξ) = ξ := by
  rw [offset, g.index_center_add i hξ, add_sub_cancel_left]

lemma center_index_add_offset (z) : g.center (g.index z) + g.offset z = z :=
  add_sub_cancel _ _

lemma zero_mem_offsets : 0 ∈ g.offsets :=
  fun _ => ⟨neg_nonpos.mpr (half_pos g.mesh_pos).le, half_pos g.mesh_pos⟩

lemma center_mem_cell (i) : g.center i ∈ g.cell i := by
  rw [cell, mem_ofPred]
  rw [sub_self]
  exact g.zero_mem_offsets

lemma center_mem_box (hg : g.Valid) (i) : g.center i ∈ g.box :=
  g.cell_subset_box hg i (g.center_mem_cell _)

@[simp] lemma index_center (i) : g.index (g.center i) = i :=
  g.index_eq_of_mem_cell (g.center_mem_cell _)

@[simp] lemma offset_center (i) : g.offset (g.center i) = 0 := by
  rw [offset, index_center, sub_self]

lemma pairwiseDisjoint_cell : Pairwise (Function.onFun Disjoint g.cell) :=
  fun _ _ h => Set.disjoint_left.mpr fun _ ha hb =>
    h ((g.index_eq_of_mem_cell ha).symm.trans (g.index_eq_of_mem_cell hb))

lemma box_eq_iUnion (hg : g.Valid) : g.box = ⋃ i, g.cell i :=
  (iUnion_subset (g.cell_subset_box hg)).antisymm'
    fun _ hz => mem_iUnion.mpr ⟨_, g.mem_cell_index hg hz⟩

lemma norm_le_of_mem_box {z} (hz : z ∈ g.box) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ a, g.side a / 2 ≤ M) : ‖z‖ ≤ M :=
  (pi_norm_le_iff_of_nonneg hM).mpr fun a =>
    le_trans (abs_le.mpr ⟨(hz a).1, (hz a).2.le⟩) (h a)

lemma norm_le_of_mem_offsets {ξ} (hξ : ξ ∈ g.offsets) : ‖ξ‖ ≤ g.mesh / 2 :=
  (pi_norm_le_iff_of_nonneg (half_pos g.mesh_pos).le).mpr fun a =>
    abs_le.mpr ⟨(hξ a).1, (hξ a).2.le⟩

lemma mem_offsets_of_norm_lt {ξ : Pairs d ℝ} (h : ‖ξ‖ < g.mesh / 2) : ξ ∈ g.offsets :=
  fun a =>
    have := abs_lt.mp ((norm_le_pi_norm ξ a).trans_lt h)
    ⟨this.1.le, this.2⟩

/-! ## Wire addresses -/

/-- Bit count up to axis `k` (excluded), all q before all p. -/
def before : ℕ → ℕ
  | 0 => 0
  | k + 1 => before k + if h : k < d + d then g.width (finSumFinEquiv.symm ⟨k, h⟩) else 0

def start (a : Axis d) := g.before (finSumFinEquiv a)

def bits := g.before (d + d)

lemma before_mono : Monotone g.before :=
  monotone_nat_of_le_succ fun k => by
    rw [before]
    exact Nat.le_add_right _ _

lemma before_succ (a : Axis d) :
    g.before ((finSumFinEquiv a).val + 1) = g.start a + g.width a := by
  rw [before, dite_eq_left (finSumFinEquiv a).isLt, Fin.eta, Equiv.symm_apply_apply]
  rfl

lemma start_add_width_le (a) : g.start a + g.width a ≤ g.bits := by
  rw [← before_succ]
  exact g.before_mono (finSumFinEquiv a).isLt

lemma addr_lt {a} {b} (h : b < g.width a) : g.start a + b < g.bits :=
  (Nat.add_lt_add_left h _).trans_le (g.start_add_width_le a)

lemma addr_inj {a b a' b'} (h : b < g.width a) (h' : b' < g.width a')
    (e : g.start a + b = g.start a' + b') : a = a' ∧ b = b' := by
  rcases lt_trichotomy (finSumFinEquiv a) (finSumFinEquiv a') with hlt | he | hgt
  · have : g.start a + g.width a ≤ g.start a' := g.before_succ a ▸ g.before_mono hlt
    omega
  · cases finSumFinEquiv.injective he; exact ⟨rfl, Nat.add_left_cancel e⟩
  · have : g.start a' + g.width a' ≤ g.start a := g.before_succ a' ▸ g.before_mono hgt
    omega

lemma exists_addr {j} (hj : j < g.bits) :
    ∃ a b, b < g.width a ∧ g.start a + b = j := by
  suffices ∀ k ≤ d + d, j < g.before k → _ from this _ le_rfl hj
  intro k hk h
  induction k with
  | zero => exact (Nat.not_lt_zero _ (by rwa [before] at h)).elim
  | succ k ih =>
    rcases lt_or_ge j (g.before k) with h' | h'
    · exact ih (Nat.le_of_succ_le hk) h'
    let a : Axis d := finSumFinEquiv.symm ⟨k, hk⟩
    have hs : g.start a = g.before k := by rw [start, Equiv.apply_symm_apply]
    rw [before, dite_eq_left (show k < d + d from hk)] at h
    exact ⟨a, j - g.before k, (Nat.sub_lt_iff_lt_add h').mpr (by rwa [Nat.add_comm]),
      by rw [hs]; exact Nat.add_sub_of_le h'⟩

lemma before_uniform (depth width k) (hk : k ≤ d + d) :
    (uniform d depth width).before k = k * width := by
  induction k with
  | zero => rw [before, Nat.zero_mul]
  | succ k ih =>
    rw [before, dite_eq_left (show k < d + d from hk), ih (Nat.le_of_succ_le hk), Nat.succ_mul]; rfl

lemma start_uniform (depth width) (a : Axis d) :
    (uniform d depth width).start a = (finSumFinEquiv a).val * width :=
  before_uniform _ _ _ (finSumFinEquiv a).isLt.le

lemma bits_uniform (depth width) :
    (uniform d depth width).bits = (d + d) * width :=
  before_uniform _ _ _ le_rfl

/-! ## Packing as bits -/

open Classical in
def code (i : g.Idx) : ℕ :=
  NC.bits g.bits fun j =>
    decide (∃ a b, b < g.width a ∧ g.start a + b = j ∧ (i a).getLsbD b = true)

/-- Cell bits followed by further bits (read-only inputs of the permutation). -/
def pack (i : g.Idx) (more : ℕ) : ℕ :=
  g.code i + 2 ^ g.bits * more

/-- Unpack the first `g.bits` bits as a cell index. -/
def unpack (x : ℕ) : g.Idx :=
  fun a => BitVec.ofNat _ (x / 2 ^ g.start a)

lemma size_code (i) : (g.code i).size ≤ g.bits :=
  NC.size_bits _ _

lemma code_lt (i) : g.code i < 2 ^ g.bits :=
  Nat.size_le.mp (g.size_code _)

lemma testBit_code (i) {a b} (h : b < g.width a) :
    (g.code i).testBit (g.start a + b) = (i a).getLsbD b := by
  rw [code, NC.testBit_bits, ite_eq_left (g.addr_lt h), Bool.eq_iff_iff, decide_eq_true_eq]
  refine ⟨?_, fun hbit => ⟨a, b, h, rfl, hbit⟩⟩
  rintro ⟨a', b', h', e, hbit⟩
  obtain ⟨rfl, rfl⟩ := g.addr_inj h' h e
  exact hbit

@[simp] lemma pack_zero (i) : g.pack i 0 = g.code i := by
  rw [pack, Nat.mul_zero, Nat.add_zero]

lemma testBit_pack (i more j) :
    (g.pack i more).testBit j =
      if j < g.bits then (g.code i).testBit j else more.testBit (j - g.bits) := by
  rw [pack, Nat.add_comm, Nat.testBit_two_pow_mul_add more (g.code_lt i)]

lemma testBit_pack_addr (i more) {a b} (h : b < g.width a) :
    (g.pack i more).testBit (g.start a + b) = (i a).getLsbD b := by
  rw [testBit_pack, ite_eq_left (g.addr_lt h), g.testBit_code i h]

lemma testBit_pack_more (i more j) :
    (g.pack i more).testBit (g.bits + j) = more.testBit j := by
  rw [testBit_pack, ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)), Nat.add_sub_cancel_left]

lemma pack_tail (i more) : g.pack i more / 2 ^ g.bits = more := by
  rw [pack, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt (g.code_lt i),
    Nat.zero_add]

lemma getLsbD_unpack (x) {a b} (h : b < g.width a) :
    (g.unpack x a).getLsbD b = x.testBit (g.start a + b) := by
  rw [unpack, BitVec.getLsbD_ofNat, decide_eq_true h, Bool.true_and, Nat.testBit_div_two_pow,
    Nat.add_comm]

@[simp] lemma unpack_pack (i more) : g.unpack (g.pack i more) = i := by
  funext a
  refine BitVec.eq_of_getLsbD_eq fun b h => ?_
  rw [g.getLsbD_unpack _ h, g.testBit_pack_addr _ _ h]

@[simp] lemma unpack_code (i) : g.unpack (g.code i) = i := by
  rw [← pack_zero, unpack_pack]

lemma code_unpack (x) : g.code (g.unpack x) = x % 2 ^ g.bits := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [Nat.testBit_mod_two_pow]
  rcases lt_or_ge j g.bits with hj | hj
  · obtain ⟨a, b, h, rfl⟩ := g.exists_addr hj
    rw [decide_eq_true hj, Bool.true_and, g.testBit_code _ h, g.getLsbD_unpack x h]
  · rw [decide_eq_false hj.not_gt, Bool.false_and]
    exact NC.testBit_of_size_le ((g.size_code _).trans hj)

lemma pack_unpack (x) : g.pack (g.unpack x) (x / 2 ^ g.bits) = x := by
  rw [pack, code_unpack, Nat.mod_add_div]

/-- Number of cells. -/
lemma card_idx : Fintype.card g.Idx = 2 ^ g.bits := by
  rw [← Fintype.card_fin (2 ^ g.bits)]
  exact Fintype.card_congr
    { toFun := fun i => ⟨g.code i, g.code_lt i⟩
      invFun := fun x => g.unpack x
      left_inv := g.unpack_code
      right_inv := fun x => Fin.ext ((g.code_unpack x).trans (Nat.mod_eq_of_lt x.isLt)) }

/-! ## Circuit semantics

A gate targeting beyond the end of the grid bits is a no-op. Reads are allowed anywhere.
Consequently *every* circuit determines a total permutation, for any read-only data.
-/

open OAI.MathematicalPhysics.NewtonianGravity.Rev

def clamp (c : Circuit) : Circuit :=
  c.filter (fun t => decide (t.target < g.bits))

@[simp] lemma clamp_append (c c') :
    g.clamp (c ++ c') = g.clamp c ++ g.clamp c' :=
  List.filter_append _ _

lemma clamp_reverse (c : Circuit) : g.clamp c.reverse = (g.clamp c).reverse :=
  List.filter_reverse

lemma clamp_eq_self {c} (hc : ∀ t ∈ c, Gate.target t < g.bits) : g.clamp c = c :=
  List.filter_eq_self.mpr fun t ht => decide_eq_true (hc t ht)

lemma gate_tail {t : Gate} (ht : t.target < g.bits) (x) :
    t.act x / 2 ^ g.bits = x / 2 ^ g.bits := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  have : i + g.bits ≠ t.target := (ht.trans_le (Nat.le_add_left _ _)).ne'
  rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, Gate.act, testBit_toggle,
    decide_eq_false this, Bool.and_false, Bool.xor_false]

lemma clamp_tail (c x) : (g.clamp c).run x / 2 ^ g.bits = x / 2 ^ g.bits := by
  induction c generalizing x with
  | nil => rfl
  | cons t c ih =>
    rw [clamp, List.filter_cons]
    split
    · rw [Circuit.run_cons]
      exact (ih _).trans (g.gate_tail (of_decide_eq_true ‹_›) _)
    · exact ih _

private lemma pack_act (c more i) :
    g.pack (g.unpack ((g.clamp c).run (g.pack i more))) more =
      (g.clamp c).run (g.pack i more) := by
  have h := g.pack_unpack ((g.clamp c).run (g.pack i more))
  rwa [clamp_tail, pack_tail] at h

/-- Permutation determined by a reversible circuit. Read-only data is after all cell bits. -/
def perm (c : Circuit) (more : ℕ) : Equiv.Perm g.Idx where
  toFun i := g.unpack ((g.clamp c).run (g.pack i more))
  invFun i := g.unpack ((g.clamp c.reverse).run (g.pack i more))
  left_inv i := by
    dsimp only
    rw [pack_act, clamp_reverse, Circuit.run_reverse_run, unpack_pack]
  right_inv i := by
    dsimp only
    rw [pack_act, clamp_reverse]
    have h := Circuit.run_reverse_run (g.clamp c).reverse (g.pack i more)
    rw [List.reverse_reverse] at h
    rw [h, unpack_pack]

lemma perm_apply (c more i) :
    g.perm c more i = g.unpack ((g.clamp c).run (g.pack i more)) :=
  rfl

lemma pack_perm (c more i) :
    g.pack (g.perm c more i) more = (g.clamp c).run (g.pack i more) :=
  pack_act ..

lemma pack_perm_of_on {c src} (hc : Circuit.On c (Iio g.bits) src) (more i) :
    g.pack (g.perm c more i) more = c.run (g.pack i more) := by
  rw [pack_perm, g.clamp_eq_self fun t ht => (hc t ht).1]

@[simp] lemma perm_nil_apply (more i) : g.perm [] more i = i :=
  g.unpack_pack ..

lemma perm_append_apply (c c' more i) :
    g.perm (c ++ c') more i = g.perm c' more (g.perm c more i) := by
  rw [perm_apply, clamp_append, Circuit.run_append, perm_apply, pack_perm]

lemma perm_reverse (c : Circuit) (more) :
    g.perm c.reverse more = (g.perm c more).symm :=
  Equiv.ext fun _ => rfl

@[simp] lemma perm_skip_apply (more i) : g.perm [Gate.skip] more i = i := by
  rw [perm_apply, clamp, List.filter_cons]
  split <;> exact g.unpack_pack ..

lemma perm_pad (c n more) :
    g.perm (c ++ List.replicate n Gate.skip) more = g.perm c more := by
  refine Equiv.ext fun i => ?_
  rw [perm_append_apply]
  induction n with
  | zero => exact g.perm_nil_apply ..
  | succ n ih =>
    rw [List.replicate_succ, ← List.singleton_append, perm_append_apply, perm_skip_apply, ih]

/-! ## Box presets -/

def ofSides (depth : ℕ) (s : Axis d → ℤ) : Grid d :=
  ⟨depth, fun a => ((depth : ℤ) + s a).toNat⟩

lemma ofSides_zero (depth) : ofSides (d := d) depth 0 = unit d depth :=
  rfl

lemma side_ofSides {depth} {s : Axis d → ℤ} (h : (ofSides depth s).Valid) (a) :
    (ofSides depth s).side a = (2 : ℝ) ^ (s a) := by
  have : 0 < (depth : ℤ) + s a := by
    have : 0 < ((depth : ℤ) + s a).toNat := h a
    omega
  change (2 : ℝ) ^ ((depth : ℤ) + s a).toNat * (1 / 2 ^ depth) = _
  rw [← zpow_natCast, Int.toNat_of_nonneg this.le, zpow_add₀ two_ne_zero, zpow_natCast,
    mul_one_div, mul_div_cancel_left₀ _ (pow_ne_zero _ two_ne_zero)]

lemma valid_unit {depth} (h : 0 < depth) : (unit d depth).Valid := fun _ => h

lemma side_unit (depth) (a) : (unit d depth).side a = 1 := by
  rw [side, mesh, mul_one_div]; exact div_self (pow_ne_zero _ two_ne_zero)

end Grid

/-! ## Scale bounds -/

theorem ceil_mul_le {a : ℝ} {c : ℕ} (h : a ≤ c) (n : ℕ) :
    ⌈a * n⌉₊ ≤ c * n := by
  rw [Nat.ceil_le, Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right h n.cast_nonneg

open Filter in
theorem ceil_mul_small (d : ℕ) (a : ℝ) (s : ℕ) :
    ∀ᶠ n : ℕ in atTop, d * (⌈a * n⌉₊ + s) ≤ n ^ 2 := by
  obtain ⟨c, hc⟩ := exists_nat_gt a
  filter_upwards [eventually_ge_atTop (d * (c + 1)), eventually_ge_atTop s] with n hn hp
  have h := ceil_mul_le hc.le n
  rw [pow_two]
  calc
    _ ≤ d * (c * n + n) := Nat.mul_le_mul_left _ (Nat.add_le_add h hp)
    _ = d * (c + 1) * n := by rw [mul_assoc d, add_mul, one_mul]
    _ ≤ n * n := Nat.mul_le_mul_right _ hn

namespace Knobs

variable {d : ℕ} (k : Knobs)

def gridDepth (n : ℕ) : ℕ := ⌈k.grid * n⌉₊

def board (sidePow : Axis d → ℤ) (n : ℕ) : Grid d :=
  Grid.ofSides (k.gridDepth n) sidePow

def binDepth (n : ℕ) : ℕ := ⌈k.bin * n⌉₊

lemma le_gridDepth (n) : n ≤ k.gridDepth n :=
  Nat.cast_le (α := ℝ) |>.mp <| (le_mul_of_one_le_left (Nat.cast_nonneg n)
    (k.one_le_hi _)).trans (Nat.le_ceil _)

open Filter

lemma eventually_valid_board (s : Axis d → ℤ) : ∀ᶠ n in atTop, (k.board s n).Valid := by
  unfold Grid.Valid
  rw [eventually_all]
  intro a
  filter_upwards [eventually_gt_atTop (-s a).toNat] with n hn
  change 0 < ((k.gridDepth n : ℤ) + s a).toNat
  have := k.le_gridDepth n
  omega

lemma board_zero (n) : k.board (d := d) 0 n = Grid.unit d (k.gridDepth n) :=
  Grid.ofSides_zero _

lemma mesh_le (s : Axis d → ℤ) (n : ℕ) :
    (k.board s n).mesh ≤ ((2 : ℝ) ^ n) ^ (-k.grid) := by
  rw [Grid.mesh, one_div]
  exact grain_le ..

end Knobs

/-! ## Bus

The Borel array of readings. Each reading has fixed-point binary format (one sign bit,
`depth` fractional bits); readings are rounded down (wrap modulo two).
-/
namespace Bus

variable (depth : ℕ)

def bin (x : ℝ) : BitVec (depth + 1) := BitVec.ofInt _ ⌊x * 2 ^ depth⌋

def concat {count} (words : Fin count → BitVec (depth + 1)) : ℕ :=
  NC.bits (count * (depth + 1)) fun j =>
    if h : j / (depth + 1) < count then
      (words ⟨_, h⟩).getLsbD (j % (depth + 1))
    else false

def encode {count} : (Fin count → ℝ) → ℕ :=
  concat depth ∘ (fun g i => bin depth (g i))

def word (bus i : ℕ) : BitVec (depth + 1) :=
  BitVec.ofNat _ (bus / 2 ^ (i * (depth + 1)))

lemma size_encode {count} (g : Fin count → ℝ) :
    (encode depth g).size ≤ count * (depth + 1) := by
  rw [encode, Function.comp_apply, concat]; exact NC.size_bits _ _

lemma testBit_encode {count} (g : Fin count → ℝ) (j) :
    (encode depth g).testBit j =
      if h : j / (depth + 1) < count then
        (bin depth (g ⟨_, h⟩)).getLsbD (j % (depth + 1))
      else false := by
  rw [encode, Function.comp_apply, concat, NC.testBit_bits]
  split
  · rfl
  · rw [dite_eq_right (mt (Nat.div_lt_iff_lt_mul (Nat.succ_pos depth)).mp ‹_›)]

lemma word_encode {count} (g : Fin count → ℝ) (i : Fin count) :
    word depth (encode depth g) i = bin depth (g i) := by
  refine BitVec.eq_of_getLsbD_eq fun j hj => ?_
  rw [word, BitVec.getLsbD_ofNat, decide_eq_true hj, Bool.true_and, Nat.testBit_div_two_pow,
    testBit_encode]
  simp only [Nat.add_mul_div_right _ _ (Nat.succ_pos depth), Nat.div_eq_of_lt hj,
    Nat.zero_add, dite_eq_left i.isLt, Fin.eta, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

lemma toInt_bin {x} (hx : x ∈ Ico (-1 : ℝ) 1) :
    (bin depth x).toInt = ⌊x * 2 ^ depth⌋ := by
  have hp : (0 : ℝ) < 2 ^ depth := pow_pos (by norm_num) _
  refine BitVec.toInt_ofInt_eq_self (Nat.succ_pos _) ?_ ?_
  · rw [Int.le_floor, Nat.succ_sub_one, Int.cast_neg, Int.cast_pow, Int.cast_ofNat,
      ← neg_one_mul]
    exact mul_le_mul_of_nonneg_right hx.1 hp.le
  · rw [Int.floor_lt, Nat.succ_sub_one, Int.cast_pow, Int.cast_ofNat]
    exact mul_lt_of_lt_one_left hp hx.2

lemma error_word_encode {count} (g : Fin count → ℝ) (i : Fin count) (hi : g i ∈ Ico (-1) 1) :
    |g i - ((word depth (encode depth g) i).toInt : ℝ) / 2 ^ depth| < 1 / 2 ^ depth := by
  have hp : (0 : ℝ) < 2 ^ depth := pow_pos (by norm_num) _
  rw [word_encode, toInt_bin _ hi, abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hp).mpr
    (Int.floor_le _))), lt_div_iff₀ hp, sub_mul, div_mul_cancel₀ _ hp.ne', sub_lt_iff_lt_add,
    add_comm]
  exact Int.lt_floor_add_one _

lemma measurable_bin : Measurable (bin depth) :=
  (measurable_of_countable _).comp (measurable_id.mul_const _).floor

lemma measurable_encode (count) : Measurable (encode depth (count := count)) := by
  have h : Measurable (fun (g : Fin count → ℝ) i => bin depth (g i)) :=
    Measurable.of_eval fun i => (measurable_bin depth).comp (measurable_pi_apply i)
  unfold encode
  exact (measurable_of_countable (concat depth)).comp h

end Bus

end OAI.MathematicalPhysics.NewtonianGravity.Three
