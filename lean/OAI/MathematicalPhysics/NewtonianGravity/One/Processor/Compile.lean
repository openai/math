module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Processor.Device
public import OAI.MathematicalPhysics.NewtonianGravity.Rev.Circuit
public import OAI.MathematicalPhysics.NewtonianGravity.NC.Machine
import OAI.MathematicalPhysics.NewtonianGravity.NC.CommonArith
import OAI.MathematicalPhysics.NewtonianGravity.Three.CLSpec
import OAI.MathematicalPhysics.NewtonianGravity.CircuitNC

/-!
# Compiling processor programs

Proves `CompileTheorem` from computation-model results. See `compile`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Processor

open Rev
open NC (Machine weave)

/-- Tape, then scratch, in the grid cell bits. The read-only bus follows.
Settings are hardwired. -/
structure Memory where
  /-- Tape width -/
  width : ℕ
  /-- Tape plus scratch -/
  bits : ℕ

namespace Memory

variable (m : Memory)

/-- State with scratch clear (when `t` fits on tape). -/
def state (bus t : ℕ) : ℕ := t + 2 ^ m.bits * bus

lemma state_bit {t : ℕ} (hle : m.width ≤ m.bits) (ht : t.size ≤ m.width) (bus j) :
    (m.state bus t).testBit j =
      if j < m.bits then t.testBit j else bus.testBit (j - m.bits) := by
  rw [state, Nat.add_comm, Nat.testBit_two_pow_mul_add _ (Nat.size_le.mp (ht.trans hle))]

/-- Bits at and above `i` are already final. -/
def splice (t u i : ℕ) :=
  NC.bits m.width fun j => if j < i then t.testBit j else u.testBit j

lemma splice_size (t u i) : (m.splice t u i).size ≤ m.width := NC.size_bits ..

lemma splice_zero {u} (hu : u.size ≤ m.width) (t) : m.splice t u 0 = u := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [splice, NC.testBit_bits, ite_eq_right (Nat.not_lt_zero j)]
  split
  · rfl
  · exact (NC.testBit_of_size_le (hu.trans (by omega))).symm

lemma splice_width {t} (ht : t.size ≤ m.width) (u) : m.splice t u m.width = t := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [splice, NC.testBit_bits]
  split
  · rfl
  · exact (NC.testBit_of_size_le (ht.trans (by omega))).symm

lemma toggle_splice (hle : m.width ≤ m.bits) (bus t u) {i} (hi : i < m.width) :
    toggle (m.state bus (m.splice t u (i + 1))) i (t.testBit i ^^ u.testBit i) =
      m.state bus (m.splice t u i) := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [testBit_toggle, m.state_bit hle (m.splice_size ..), m.state_bit hle (m.splice_size ..)]
  by_cases hij : j = i
  · subst j
    rw [ite_eq_left (hi.trans_le hle), ite_eq_left (hi.trans_le hle)]
    simp only [splice, NC.testBit_bits, ite_eq_left hi, ite_eq_left (Nat.lt_succ_self i),
      ite_eq_right (lt_irrefl i), decide_true, Bool.and_true, ← Bool.xor_assoc, Bool.xor_self,
      Bool.false_xor]
  · simp only [decide_eq_false hij, Bool.and_false, Bool.xor_false, splice, NC.testBit_bits,
      show (j < i + 1) = (j < i) by simp only [eq_iff_iff]; omega]

/-- The view used in the prediction query. -/
def view (t u i : ℕ) :=
  NC.bits m.width fun j => if j = i then false else if j < i then t.testBit j else u.testBit j

lemma view_size (t u i) : (m.view t u i).size ≤ m.width := NC.size_bits ..

lemma view_bit (t u) {i j} (hj : j < m.width) :
    (m.view t u i).testBit j =
      if j = i then false else (m.splice t u (i + 1)).testBit j := by
  simp only [view, NC.testBit_bits, ite_eq_left hj, splice]
  split
  · rfl
  · simp only [show j < i + 1 ↔ j < i by omega]

lemma xor_view (f : Slot) (t b v) {i} (hi : i < m.width) :
    let u := f.shift t b v
    let x := m.view t u i
    (t.testBit i ^^ u.testBit i) = (x.testBit i ^^ (f.shift x b v).testBit i) := by
  apply f.xor_shift
  intro j hj
  rw [view, NC.testBit_bits, ite_eq_left (hj.trans hi), ite_eq_right hj.ne, ite_eq_left hj]

lemma hide_view {t} (ht : t.size ≤ m.width) (f : Slot) (b v) {i} (hi : i ∈ f.range) :
    f.put (m.view t (f.shift t b v) i) 0 = f.put t 0 := by
  refine f.put_congr (fun j hj => ?_) _
  rw [view, NC.testBit_bits, ite_eq_right (show j ≠ i from fun e => hj (e ▸ hi)),
    Slot.shift, f.testBit_put_out _ _ hj, ite_self]
  split
  · rfl
  · exact (NC.testBit_of_size_le (ht.trans (by omega))).symm

/-! ### One sweep -/

/-- Oracle wiring. Interleaved operands:
`(((setting, bus), target), view)`. -/
def wire (setting target k : ℕ) : Wire :=
  if k % 2 = 0 then
    let k := k / 2
    if k % 2 = 0 then
      let k := k / 2
      if k % 2 = 0 then Wire.const (setting.testBit (k / 2))
      else Wire.bit (m.bits + k / 2)
    else Wire.const (target.testBit (k / 2))
  else
    let j := k / 2
    if j < m.width ∧ j ≠ target then Wire.bit j else Wire.const false

def oracle (setting bus t u i : ℕ) :=
  weave (weave (weave setting bus) i) (m.view t u i)

lemma wire_on (s i k : ℕ) {src : Set ℕ} (ht : ∀ j < m.width, j ≠ i → j ∈ src)
    (hb : ∀ j ≤ k, m.bits + j ∈ src) :
    (m.wire s i k).On src := by
  dsimp only [wire]
  split
  · split
    · split
      · trivial
      · exact hb _ (by omega)
    · trivial
  · split
    · rename_i h; exact ht _ h.1 h.2
    · trivial

lemma read_wire (hle : m.width ≤ m.bits) (s bus t u i k) :
    (m.wire s i k).read (m.state bus (m.splice t u (i + 1))) =
      (m.oracle s bus t u i).testBit k := by
  simp only [wire, oracle, NC.testBit_weave]
  split
  · split
    · split
      · rfl
      · rw [Wire.read, m.state_bit hle (m.splice_size ..), ite_eq_right (by omega),
          Nat.add_sub_cancel_left]
    · rfl
  · split
    · rename_i h
      rw [m.view_bit _ _ h.1, ite_eq_right h.2, Wire.read, m.state_bit hle (m.splice_size ..),
        ite_eq_left (h.1.trans_le hle)]
    · by_cases h : k / 2 < m.width
      · rw [m.view_bit _ _ h, ite_eq_left (by omega)]; rfl
      · rw [view, NC.testBit_bits, ite_eq_right h]; rfl

variable {M : Machine} (C : Compiler M)

def query (s n q p i : ℕ) : Circuit :=
  C.compile q n 0 p i (m.width + ·) (m.wire s i)

lemma query_run {q} (hfit : m.width + C.K * (q + 1) ≤ m.bits)
    (s bus t u n p) {i} (hi : i < m.width) {uses}
    (halts : M.Halts (m.oracle s bus t u i).testBit q uses (M.init n 0 p)
      (t.testBit i ^^ u.testBit i)) :
    (m.query C s n q p i).run (m.state bus (m.splice t u (i + 1))) =
      m.state bus (m.splice t u i) := by
  have hle : m.width ≤ m.bits := by omega
  unfold query
  rw [C.correct halts, m.toggle_splice hle _ _ _ hi]
  · exact fun a _ b _ h => Nat.add_left_cancel h
  · intro k _; omega
  · intro k hk
    rw [m.state_bit hle (m.splice_size ..), ite_eq_left (by omega)]
    exact NC.testBit_of_size_le ((m.splice_size ..).trans (Nat.le_add_right ..))
  · intro k _
    apply m.wire_on
    · rintro j hj hj' (h | ⟨a, _, rfl⟩)
      · contradiction
      · exact (Nat.le_add_right ..).not_gt hj
    · rintro j _ (h | ⟨a, ha, e⟩)
      · omega
      · change a < _ at ha
        change m.width + a = _ at e
        omega
  · exact fun k _ => m.read_wire hle ..

def sweep (s n q p : ℕ) : Circuit :=
  (List.range m.width).reverse.flatMap (m.query C s n q p)

lemma sweep_length (s n q p) :
    (m.sweep C s n q p).length = m.width * 2 ^ (C.K * (q + 1)) := by
  unfold sweep
  rw [NC.UniformBlocks.length, List.length_reverse, List.length_range]
  exact fun i _ => C.length ..

lemma sweep_on {q cap} (hfit : m.width + C.K * (q + 1) ≤ m.bits)
    (hcap : m.bits + 2 ^ q ≤ cap) (s n p) :
    (m.sweep C s n q p).On (Set.Iio m.bits) (Set.Iio cap) := by
  have hbits : m.bits ≤ cap := (Nat.le_add_right ..).trans hcap
  apply Circuit.On.flatMap
  intro i hi
  have hi := List.mem_range.mp (List.mem_reverse.mp hi)
  refine C.on _ _ _ _ _ _ _ ?_ ?_ ?_
  · exact Set.mem_Iio.mpr (by omega)
  · intro k hk; exact ⟨Set.mem_Iio.mpr (by omega), Set.mem_Iio.mpr (by omega)⟩
  · intro k hk
    exact m.wire_on _ _ _ (fun j hj _ => Set.mem_Iio.mpr (by omega))
      (fun j hj => Set.mem_Iio.mpr (by omega))

lemma sweep_run {q} (hfit : m.width + C.K * (q + 1) ≤ m.bits)
    (s bus n p) {t u} (ht : t.size ≤ m.width) (hu : u.size ≤ m.width)
    (halts : ∀ i < m.width, ∃ uses, M.Halts (m.oracle s bus t u i).testBit q uses
      (M.init n 0 p) (t.testBit i ^^ u.testBit i)) :
    (m.sweep C s n q p).run (m.state bus t) = m.state bus u := by
  have aux (i : ℕ) (hi : i ≤ m.width) :
      Circuit.run ((List.range i).reverse.flatMap (m.query C s n q p))
        (m.state bus (m.splice t u i)) = m.state bus u := by
    induction i with
    | zero =>
      rw [m.splice_zero hu, List.range_zero, List.reverse_nil, List.flatMap_nil, Circuit.run_nil]
    | succ i ih =>
      obtain ⟨_, h⟩ := halts i hi
      rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.flatMap_cons, Circuit.run_append, m.query_run C hfit _ _ _ _ _ _ hi h,
        ih (Nat.le_of_succ_le hi)]
  simpa only [sweep, m.splice_width ht] using aux m.width le_rfl

/-! ### Preparing scratch -/

/-- XOR the sign (at the top of the tape) into all scratch bits. -/
def clear : Circuit :=
  (List.range (m.bits - m.width)).map fun i => Gate.xor (m.width + i) (m.width - 1)

lemma clear_length : m.clear.length = m.bits - m.width := by
  rw [clear, List.length_map, List.length_range]

lemma clear_on {cap} (hcap : m.bits ≤ cap) :
    m.clear.On (Set.Iio m.bits) (Set.Iio cap) := by
  intro g hg
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
  have h := List.mem_range.mp hi
  exact ⟨show m.width + i < m.bits by omega, show m.width - 1 < cap by omega, trivial⟩

lemma clear_run (hw : 0 < m.width) (s j) :
    (m.clear.run s).testBit j =
      if m.width ≤ j ∧ j < m.bits then s.testBit j ^^ s.testBit (m.width - 1)
      else s.testBit j := by
  have aux (n : ℕ) :
      (Circuit.run ((List.range n).map fun i => Gate.xor (m.width + i) (m.width - 1)) s).testBit j =
        if m.width ≤ j ∧ j < m.width + n then s.testBit j ^^ s.testBit (m.width - 1)
        else s.testBit j := by
    induction n generalizing j with
    | zero => rw [ite_eq_right (by omega)]; rfl
    | succ n ih =>
      rw [List.range_succ, List.map_append, Circuit.run_append, List.map_singleton,
        Circuit.run_cons, Circuit.run_nil, Gate.act_xor (by omega), testBit_toggle, ih, ih]
      have hs : m.width - 1 < m.width := by omega
      rw [ite_eq_right (show ¬(m.width ≤ m.width - 1 ∧ _) from fun h => hs.not_ge h.1)]
      by_cases h : j = m.width + n
      · rw [ite_eq_right (by omega), ite_eq_left (by omega), decide_eq_true h, Bool.and_true]
      · rw [decide_eq_false h, Bool.and_false, Bool.xor_false]
        split
        · rw [ite_eq_left (by omega)]
        · rw [ite_eq_right (by omega)]
  rw [clear, aux]
  split
  · rw [ite_eq_left (by omega)]
  · rw [ite_eq_right (by omega)]

lemma clear_clear (hw : 0 < m.width) (s) : m.clear.run (m.clear.run s) = s := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [m.clear_run hw]
  split
  · rw [m.clear_run hw, ite_eq_left ‹_›, m.clear_run hw, ite_eq_right (by omega),
      Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  · rw [m.clear_run hw, ite_eq_right ‹_›]

end Memory

namespace Task

open Three Filter
open NC (Late)

variable {κ α : Type} {D : Dim} {S : Late κ α} (T : Task D S)

/-! ### Sign copies at the top of the tape -/

def memory (x : α) : Memory := ⟨T.width x, (T.board x).bits⟩

private lemma sign_extend {w b : ℕ} (y : BitVec b) (h : Fits w y.toInt) {j} (hj : j < b) :
    y.getLsbD j = if j < w then (BitVec.ofInt w y.toInt).getLsbD j
                  else decide (y.toInt < 0) := by
  rw [← h.bit hj, BitVec.ofInt_toInt]

def strip (i : T.Cells) (x : α) : ℕ :=
  (T.board x).code (i x) % 2 ^ T.width x

lemma strip_size (i x) : (T.strip i x).size ≤ T.width x :=
  Nat.size_le.mpr (Nat.mod_lt _ (Nat.two_pow_pos _))

lemma strip_reads {i : T.Cells} (hi : T.Narrow i) : T.Reads (T.strip i) i := by
  refine hi.mono fun x hx u => ((T.slot x u).read_eq_iff _ (hx u)).mpr ?_
  intro j hj
  have hw : (T.slot x u).start + j < T.width x :=
    (Nat.add_lt_add_left hj _).trans_le (T.stop_le_width ..)
  have hj' : j < (T.board x).width u := hj.trans_le (T.slot_len_le ..)
  rw [strip, Nat.testBit_mod_two_pow, decide_eq_true hw, Bool.true_and,
    show (T.slot x u).start = (T.board x).start u from rfl, Grid.testBit_code _ _ hj',
    sign_extend _ (hx u) hj', ite_eq_left hj]

lemma exists_reads (t) : ∃ i, T.Reads t i := by
  refine ⟨fun x u => BitVec.ofInt _ ((T.slot x u).read (t x)), Eventually.of_forall fun x u => ?_⟩
  exact (((T.slot x u).fits_read _).mono (T.slot_len_le x u)).toInt.symm

/-- Undo scratch preparation on a state matching the cell. -/
lemma clear_reads {x} (hx : T.scratch x < (T.board x).depth)
    {t : ℕ} (ht : t.size ≤ T.width x)
    {i : (T.board x).Idx} (hr : ∀ u, (T.slot x u).read t = (i u).toInt) :
    (T.memory x).clear.run ((T.memory x).state (T.bus x) t) =
      (T.board x).pack i (T.bus x) := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  have hw := T.width_pos hx
  have hp := T.width_le_bits x
  have hs : T.width x - 1 < (T.board x).bits :=
    (Nat.sub_lt hw Nat.zero_lt_one).trans_le hp
  rw [(T.memory x).clear_run hw, (T.memory x).state_bit hp ht, (T.memory x).state_bit hp ht,
    Grid.testBit_pack]
  dsimp only [memory]
  rw [ite_eq_left hs]
  by_cases hj : j < (T.board x).bits
  swap
  · rw [ite_eq_right hj, ite_eq_right (fun h => hj h.2), ite_eq_right hj]
  rw [ite_eq_left hj, ite_eq_left hj]
  obtain ⟨u, b, hb, rfl⟩ := (T.board x).exists_addr hj
  have hf : Fits (T.slot x u).len (i u).toInt := hr u ▸ (T.slot x u).fits_read t
  rw [Grid.testBit_code _ _ hb, sign_extend _ hf hb]
  by_cases hb' : b < (T.slot x u).len
  · have hl : (T.board x).start u + b < T.width x :=
      (Nat.add_lt_add_left hb' _).trans_le (T.stop_le_width ..)
    rw [ite_eq_right (fun h => hl.not_ge h.1), ite_eq_left hb']
    exact ((T.slot x u).read_eq_iff _ hf).mp (hr u) _ hb'
  · have e : u = Codec.last D := by
      by_contra h
      apply hb'
      dsimp [slot]
      rw [ite_eq_right h]
      exact hb
    subst u
    have hl : T.width x ≤ (T.board x).start (Codec.last D) + b :=
      (T.slot_last_stop x).symm.le.trans (Nat.add_le_add_left (le_of_not_gt hb') _)
    rw [ite_eq_left ⟨hl, hj⟩, ite_eq_right hb', NC.testBit_of_size_le (ht.trans hl), Bool.false_xor,
      ← hr, ← T.slot_last_stop x]
    apply Slot.sign_bit
    rw [slot_last_len]; exact Nat.sub_pos_of_lt hx

end Task

end OAI.MathematicalPhysics.NewtonianGravity.One.Processor

/-!
## Budgeting compiled sweeps

Resource estimates for the reversible sweep argument of §O. Here we
measure cost using a rate bound on the **bit length of circuit length**.
In particular the budget is closed under any finite number of
concatenations. We show a generic criterion: from `Free` bit
queries to correctness of a compiled sweep. Gate generation cost
will be treated separately.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Processor.Task

open Three Filter Rev
open NC (Late Free RateBound Machine)

variable {κ α : Type} {D : Dim} {S : Late κ α}
variable (T : Task D S)

/-- Match the virtual program wire bound. -/
def cap (S : Late κ α) (x : α) : ℕ := 2 ^ (S.n x ^ 2)

structure Budget (i : κ) (c : α → Circuit) : Prop where
  length : RateBound (S.fiber i) S.n (S.rate i / 2) (fun x => (c x).length.size)
  on : ∀ᶠ x in S.fiber i, (c x).On (Set.Iio (T.board x).bits) (Set.Iio (cap S x))

lemma Budget.append {T : Task D S} {i} {c d} (h : T.Budget i c) (h' : T.Budget i d) :
    T.Budget i (fun x => c x ++ d x) := by
  constructor
  · simp only [List.length_append]
    exact h.length.size_add h'.length
  · exact (h.on.and h'.on).mono fun _ h => h.1.append h.2

private lemma rate_le_scratch {β : Type} {p : β → α} {l : Filter β} {i}
    (hp : Tendsto p l (S.fiber i))
    {f} (hf : RateBound l (fun x => S.n (p x)) (S.rate i / 2) f) :
    ∀ᶠ x in l, f x ≤ T.scratch (p x) := by
  have h := hf.eventually_lt_mul ((S.big i).comp hp) (half_lt_self (S.rate_pos i))
  filter_upwards [h, hp.eventually (S.proj_ok i)] with x hx hi
  rw [scratch, hi, show (T.knobs i).prog = S.rate i by rw [T.rate],
    ← Nat.cast_le (α := ℝ)]
  exact hx.le.trans (Nat.le_ceil _)

private lemma size_rate_zero (i) {f : α → ℕ}
    (h : ∀ᶠ x in S.fiber i, f x ≤ S.n x ^ 2) :
    RateBound (S.fiber i) S.n 0 (fun x => (f x).size) :=
  ((NC.IsPoly.self.pow 2).mono h).size_polylog.rate

lemma bits_le_cap (i) : ∀ᶠ x in S.fiber i, (T.board x).bits ≤ cap S x :=
  (T.bits_upper i).mono fun _ h => h.trans (Nat.lt_two_pow_self.le)

lemma Budget.fits {T : Task D S} {i} {c} (h : T.Budget i c) :
    ∀ᶠ x in S.fiber i, (c x).Fits (cap S x) :=
  (h.on.and (T.bits_le_cap i)).mono fun _ ⟨ho, hb⟩ g hg =>
    ⟨lt_of_lt_of_le (ho g hg).1 hb, (ho g hg).2⟩

lemma Budget.length_le {T : Task D S} {i} {c} (h : T.Budget i c) :
    ∀ᶠ x in S.fiber i, (c x).length ≤ (T.knobs i).virtualLen (S.n x) := by
  filter_upwards [T.rate_le_scratch tendsto_id h.length, S.proj_ok i] with x hx hi
  have e := (Nat.size_le.mp hx).le
  rwa [id_eq, scratch, hi] at e

lemma clear_budget (i) : T.Budget i (fun x => (T.memory x).clear) := by
  constructor
  · apply RateBound.of_le _ (half_pos (S.rate_pos i)).le
    apply size_rate_zero
    refine (T.bits_upper i).mono fun x hx => ?_
    rw [Memory.clear_length]
    exact (Nat.sub_le ..).trans hx
  · exact (T.bits_le_cap i).mono fun _ h => Memory.clear_on _ h

/-! ### Expanded sweeps -/

/-- Machine workspace allocated in compiling one bit query. -/
def space (K : ℕ) (x : α) : ℕ := T.scratch x / (2 * K)

private lemma expansion_rate (K i) :
    RateBound (S.fiber i) S.n (S.rate i / 2) (fun x => K * (T.space K x + 1)) := by
  simp only [Nat.mul_add, Nat.mul_one]
  refine RateBound.add_zero ?_ (RateBound.const _)
  refine (RateBound.ceil_mul (half_pos (S.rate_pos i)).le).mono ?_
  refine (S.proj_ok i).mono fun x hi => Nat.le_of_mul_le_mul_left ?_ (by decide : 0 < 2)
  rw [← Nat.mul_assoc]
  apply (Nat.mul_div_le (T.scratch x) _).trans
  rw [scratch, hi, show (T.knobs i).prog = S.rate i by rw [T.rate],
    Nat.ceil_le, Nat.cast_mul, Nat.cast_ofNat, ← div_le_iff₀' zero_lt_two,
    ← div_mul_eq_mul_div]
  exact Nat.le_ceil _

private lemma room (K i) :
    ∀ᶠ x in S.fiber i, T.width x + K * (T.space K x + 1) ≤ (T.board x).bits :=
  (T.rate_le_scratch tendsto_id (T.expansion_rate K i)).mono fun x h =>
    (Nat.add_le_add_left h _).trans (T.width_add_scratch x).le

private lemma wiring_room {K} (hK : 0 < K) (i) :
    ∀ᶠ x in S.fiber i, (T.board x).bits + 2 ^ (T.space K x) ≤ cap S x := by
  have h1 := size_rate_zero _ (T.bits_upper i)
  have h2 : RateBound (S.fiber i) S.n (S.rate i / 2) (fun x => (2 ^ (T.space K x) : ℕ).size) :=
    (T.expansion_rate K i).mono (Eventually.of_forall fun _ =>
      Nat.size_pow.le.trans (Nat.le_mul_of_pos_left _ hK))
  have h3 := (h1.of_le (half_pos (S.rate_pos i)).le).size_add h2
  refine (T.rate_le_scratch tendsto_id h3).mono fun x h => (Nat.size_le.mp ?_).le
  exact (h.trans (T.scratch_le x)).trans (Nat.le_self_pow (by decide) _)

variable {U : Machine} (C : Compiler U)

/-- Expanded sweep. -/
def sweep (p : ℕ) (x : α) : Circuit :=
  (T.memory x).sweep C (NC.code (T.settings x)) (S.n x) (T.space C.K x) p

lemma sweep_budget (i p) : T.Budget i (T.sweep C p) := by
  constructor
  · simp only [sweep, Memory.sweep_length]
    have h2 : RateBound (S.fiber i) S.n 0 (fun x => (T.width x).size) :=
      size_rate_zero _ ((T.bits_upper i).mono fun x h => (T.width_le_bits x).trans h)
    simpa only [zero_add] using! h2.size_mul (T.expansion_rate C.K i).size_two_pow
  · exact ((T.room C.K i).and (T.wiring_room C.pos i)).mono fun x ⟨hf, hc⟩ =>
      (T.memory x).sweep_on C hf hc _ _ _

/-! ### Compiling a free query -/

private lemma for_bool {T : Task D S} {H} (univ : U.Universal H) {β : Type} {p : β → α}
    {i : κ} {l : Filter β} (hp : Tendsto p l (S.fiber i)) {input : β → ℕ} {small} {f : β → Bool}
    {ε : ℝ} (hε : 0 < ε) (smallRate : ((2 * C.K : ℕ) : ℝ) * H * ε ≤ 1/2)
    (h : NC.Runs (.rate (ε * S.rate i))
      ⟨fun x => S.n (p x), l, input, small⟩ f) :
    ∃ program : ℕ, ∀ᶠ x in l, ∃ uses, U.Halts (input x).testBit (T.space C.K (p x)) uses
      (U.init (S.n (p x)) 0 program) (f x) := by
  obtain ⟨pg, k, j, w, hw, he⟩ := h.universal univ
  have hr := (S.rate_pos i).le
  rw [max_eq_right (mul_nonneg hε.le hr)] at hw
  have bound : ((2 * C.K : ℕ) : ℝ) * (H * (ε * S.rate i)) ≤ S.rate i / 2 := by
    rw [← mul_assoc, ← mul_assoc]
    simpa only [div_mul_eq_mul_div, one_mul] using mul_le_mul_of_nonneg_right smallRate hr
  have fit := T.rate_le_scratch hp ((hw.nsmul (2 * C.K)).of_le bound)
  refine ⟨pg, (he.and fit).mono fun x ⟨he, hf⟩ => ?_⟩
  have hy := he.2 0 (Nat.pow_pos (Nat.succ_pos _))
  rw [show (NC.code (f x)).testBit 0 = f x by cases f x <;> rfl] at hy
  have hw : w x ≤ T.space C.K (p x) :=
    (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide : 0 < 2) C.pos)).mpr
      ((Nat.mul_comm ..).trans_le hf)
  exact ⟨_, hy.mono hw Set.Subset.rfl⟩

def view (t u : α → ℕ) (z : α × ℕ) : ℕ :=
  (T.memory z.1).view (t z.1) (u z.1) z.2

def queryCtx (t u : α → ℕ) : Late κ (α × ℕ) :=
  tell (S.index T.width) (T.view t u)

/-- What enables a sweep. The computation context gets a target bit index
and the view of the tape at that step, with the target masked. -/
def CanSweep (t u : α → ℕ) : Prop :=
  Free (T.queryCtx t u) (fun z => (t z.1).testBit z.2 ^^ (u z.1).testBit z.2)

-- Function-level rewrite to avoid unfolding `weave` in defeq.
private lemma more_inp (S : Late κ α) (z : α → ℕ) (h) :
    (S.more z h).inp = fun x => NC.weave (S.inp x) (z x) := rfl

private lemma input_eq {x j} (hw : T.width x ≤ S.n x ^ 2)
    (hi : S.inp x = NC.code (T.settings x, T.bus x)) (hj : j < T.width x) (t u) :
    (T.queryCtx t u).inp (x, j) =
      (T.memory x).oracle (NC.code (T.settings x)) (T.bus x) (t x) (u x) j := by
  have hj' : j ≤ 2 ^ (S.n x ^ 2) :=
    (hj.le.trans hw).trans Nat.lt_two_pow_self.le
  have hv : T.view t u (x, j) ≤ 2 ^ (S.n x ^ 2) :=
    (Nat.size_le.mp (((T.memory x).view_size ..).trans hw)).le
  rw [queryCtx, tell, more_inp, NC.Late.index]
  dsimp only
  rw [more_inp]
  change NC.weave (NC.weave (S.inp x) (min j (2 ^ (S.n x ^ 2))))
    (min (T.view t u (x, j)) (2 ^ (S.n x ^ 2))) = _
  rw [hi, min_eq_left hj', min_eq_left hv]
  rfl

def state (t : α → ℕ) (x : α) := (T.memory x).state (T.bus x) (t x)

lemma sweep_correct {H} (univ : U.Universal H) {t u : α → ℕ}
    (ht : ∀ᶠ x in S.l, (t x).size ≤ T.width x)
    (hu : ∀ᶠ x in S.l, (u x).size ≤ T.width x)
    (h : T.CanSweep t u) :
    ∀ᶠ i in S.outer, ∃ p,
      ∀ᶠ x in S.fiber i, (T.sweep C p x).run (T.state t x) = T.state u x := by
  -- Request a low enough rate for universal overhead H, compiler
  -- expansion C.K, and slack in the scratch and length bounds.
  let d : ℝ := ((2 * C.K : ℕ) : ℝ) * H
  have hd : 0 < d + 1 := by unfold d; positivity
  have hr : 0 < 1/2 / (d + 1) := by positivity
  have fit : d * (1/2 / (d + 1)) ≤ 1/2 := by
    apply (mul_le_mul_of_nonneg_right (lt_add_one d).le hr.le).trans
    rw [mul_div_cancel₀ _ hd.ne']
  have run := h _ hr
  change ∀ᶠ i in S.outer, _ at run
  filter_upwards [run, S.eventually_l.mp (ht.and hu),
    S.eventually_l.mp (T.width_upper.and T.operand)] with i hi htu hok
  let Q := T.queryCtx t u
  have hp : Tendsto Prod.fst (Q.fiber i) (S.fiber i) :=
    tendsto_comap.mono_left inf_le_left
  obtain ⟨p, hquery⟩ := for_bool (T := T) (input := Q.inp) C univ hp hr fit hi
  have hwide := eventually_comap.mp (eventually_inf_principal.mp hquery)
  refine ⟨p, ?_⟩
  filter_upwards [hwide, htu, hok, T.room C.K i] with x hall htu hok hfit
  unfold sweep state
  apply Memory.sweep_run _ _ hfit _ _ _ _ htu.1 htu.2
  intro j hj
  rw [← input_eq T hok.1 hok.2 hj]
  exact hall (x, j) rfl hj

end OAI.MathematicalPhysics.NewtonianGravity.One.Processor.Task

/-!
## Compilation theorem for signed field commands

Here we prove the gate-generation complexity of our reversible circuits
and assemble the `Device`.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Processor
open Three NC Filter Rev

/-! ### Circuit indexing -/

namespace Memory

variable {α : Type} {X : Ctx α} {m : α → Memory}

lemma clear_index (hw : Runs .nc X (fun x => (m x).width))
    (hb : Runs .nc X (fun x => (m x).bits)) :
    Index .nc X (fun x => (m x).clear) := by
  unfold clear
  nc

lemma sweep_index {U : Machine} (C : Compiler U)
    (hw : Runs .nc X (fun x => (m x).width)) (hb : Runs .nc X (fun x => (m x).bits))
    {s n q : α → ℕ} (hs : Runs .nc X s) (hn : Runs .nc X n) (hq : Runs .nc X q)
    (hq' : X.Poly q) (p : ℕ) :
    Index .nc X (fun x => (m x).sweep C (s x) (n x) (q x) p) := by
  have hk : Runs .nc X (fun x => 2 ^ (C.K * (q x + 1))) := by nc
  refine (Index.range (m := .nc) hw).reverse.flatMap hk
    (Eventually.of_forall fun _ _ _ => C.length ..) ?_
  intro _ _ _ _ _ _ _
  unfold query wire
  apply C.index <;> nc

end Memory

variable {κ α : Type} {D : Dim} {S : Late κ α}

namespace Task

variable (T : Task D S)

structure Codable (i : κ) (c : α → Rev.Circuit) : Prop extends T.Budget i c where
  index {X : Ctx α} (hn : Runs .nc X S.n) (hp : X.Poly S.n)
      (hs : Runs .nc X (fun x => code (T.settings x))) (hi : ∀ᶠ x in X.l, S.proj x = i) :
    Index .nc X c

lemma Codable.append {T : Task D S} {i} {c c'} (hc : T.Codable i c) (hc' : T.Codable i c') :
    T.Codable i (fun x => c x ++ c' x) :=
  ⟨hc.toBudget.append hc'.toBudget, fun hn hp hs hi =>
    (hc.index hn hp hs hi).append (hc'.index hn hp hs hi)⟩

lemma clear_codable (i) : T.Codable i (fun x => (T.memory x).clear) :=
  ⟨T.clear_budget i, fun hn _ _ hi => Memory.clear_index (T.runs_width hn hi) (T.runs_bits hn hi)⟩

lemma sweep_codable {U} (C : Compiler U) (i p) : T.Codable i (T.sweep C p) := by
  refine ⟨T.sweep_budget C i p, ?_⟩
  intro X hn hp hs hi
  apply Memory.sweep_index C (T.runs_width hn hi) (T.runs_bits hn hi) hs hn
  · unfold space
    nc [T.runs_scratch hn hi]
  · exact hp.mono (Eventually.of_forall fun x => (Nat.div_le_self ..).trans (T.scratch_le x))

/-! ### Reachability -/

/-- Can map one state family to another by a codable circuit. -/
def Reaches (a b : α → ℕ) : Prop :=
  ∀ᶠ i in S.outer, ∃ c, T.Codable i c ∧ ∀ᶠ x in S.fiber i, (c x).run (a x) = b x

lemma Reaches.trans {T : Task D S} {a b c} (h : T.Reaches a b) (h' : T.Reaches b c) :
    T.Reaches a c := by
  filter_upwards [h, h'] with i h h'
  obtain ⟨_, hc, he⟩ := h
  obtain ⟨_, hc', he'⟩ := h'
  exact ⟨_, hc.append hc', (he.and he').mono fun _ ⟨e, e'⟩ => by
    rw [Rev.Circuit.run_append, e, e']⟩

def packed (j : T.Cells) (x : α) : ℕ := (T.board x).pack (j x) (T.bus x)

lemma reads_reaches {t j} (ht : ∀ᶠ x in S.l, (t x).size ≤ T.width x) (hr : T.Reads t j) :
    T.Reaches (T.packed j) (T.state t) ∧ T.Reaches (T.state t) (T.packed j) := by
  rw [Reaches, Reaches, ← eventually_and]
  filter_upwards [S.eventually_l.mp ((T.eventually_deep.and ht).and hr)] with i hi
  refine ⟨⟨_, T.clear_codable i, ?_⟩, ⟨_, T.clear_codable i, ?_⟩⟩
  all_goals
    refine hi.mono fun x ⟨⟨hd, ht⟩, hr⟩ => ?_
    have h := lt_of_le_of_lt (Nat.le_add_right ..) hd
    rw [state, packed, ← T.clear_reads h ht hr]
  exact Memory.clear_clear _ (T.width_pos h) _

lemma settings_small : ∀ᶠ i in S.outer, (S.ctx i).Small T.settings := by
  filter_upwards [S.eventually_l.mp T.operand] with i hi
  have h := (Runs.inp (C := S.ctx i) (m := .nc)).congr hi
  change Runs .nc _ (fun x => (T.settings x, T.bus x)) at h
  exact h.fst.small

lemma realizes {j j' : T.Cells} (h : T.Reaches (T.packed j) (T.packed j')) : T.Realizes j j' := by
  let works (i : κ) (p : ℕ) := ∀ᶠ x in S.fiber i,
    (T.settings x).head.prog = p → T.perm x (j x) = j' x
  have possible : ∀ᶠ i in S.outer, ∃ p, works i p := by
    filter_upwards [T.settings_small, h, T.universal] with i small h hv
    obtain ⟨c, hc, he⟩ := h
    let X : Ctx α := ⟨S.n, S.fiber i, fun x => code (T.settings x), small⟩
    have hi := hc.index (X := X) Runs.n IsPoly.self Runs.inp (S.proj_ok i)
    obtain ⟨p, hp⟩ := hv.specialize (C := X) (S.big i) (fun _ => rfl) hc.toBudget.length_le
      hc.toBudget.fits (fun e _ hi' _ => ((hi.lift e).gate hi').up)
    refine ⟨p, ?_⟩
    filter_upwards [hp, he, hc.on, S.proj_ok i] with x hpad he hon hi hprog
    obtain ⟨_, e⟩ := hpad hprog
    rw [perm, hi, e, Grid.perm_pad]
    rw [packed, packed, ← Grid.pack_perm_of_on _ hon] at he
    simpa only [Grid.unpack_pack] using congrArg (T.board x).unpack he
  let p i := Classical.epsilon (works i)
  refine ⟨p, S.eventually_l.mpr (possible.mono fun i hi => ?_)⟩
  have : works i (p i) := Classical.epsilon_spec hi
  filter_upwards [this, S.proj_ok i] with x h hi
  rwa [hi]

/-! ### Assembling a device -/

lemma sweep_reaches {U} (C : Compiler U) {H} (hU : U.Universal H)
    {t u} (ht : ∀ᶠ x in S.l, (t x).size ≤ T.width x) (hu : ∀ᶠ x in S.l, (u x).size ≤ T.width x)
    (h : T.CanSweep t u) :
    T.Reaches (T.state t) (T.state u) :=
  (T.sweep_correct C hU ht hu h).mono fun i ⟨_, e⟩ => ⟨_, T.sweep_codable C i _, e⟩

/-- The signed field command qualifies for a sweep. The xor for any target
bit is free given the tape view at the instant when the sweep reaches
that bit. -/
lemma can_shift {t} (ht : ∀ᶠ x in S.l, (t x).size ≤ T.width x)
    {f} (hf : Slot.Valid S T.width f)
    {b : α → Bool} {v : α → ℤ}
    (hb : Free (tell S (fun x => (f x).put (t x) 0)) b)
    (hv : Free (tell S (fun x => (f x).put (t x) 0)) v) :
    T.CanSweep t (fun x => (f x).shift (t x) (b x) (v x)) := by
  let u x := (f x).shift (t x) (b x) (v x)
  let Q := T.queryCtx t u
  -- Query context. Read-only operands, target and view available.
  have ei : (S.index T.width).Ext Q (fun z => z) := ext_tell ..
  have e : S.Ext Q Prod.fst := (Late.Ext.index S T.width).trans ei
  have idx : Free Q Prod.snd :=
    (Free.idx (((Late.Poly.n.pow 2).mono T.width_upper).short.moderate)).lift ei
  have bound : ∀ᶠ z in Q.l, z.2 < T.width z.1 := Late.mem_index
  have view : Free Q (T.view t u) := by
    apply tell_free
    exact (S.eventually_index).mpr (T.width_upper.mono fun x hx _ _ =>
      ((T.memory x).view_size ..).trans hx)

  have field := (hf.priced T.width_upper).lift e
  let s := {z : α × ℕ | z.2 ∈ (f z.1).range}
  change Free Q (fun z => (t z.1).testBit z.2 ^^ (u z.1).testBit z.2)
  apply Free.split (field.mem idx)
  · -- On target within field, we can compute the sign and offset.
    have eg : (tell S (fun x => (f x).put (t x) 0)).Ext (Q.on s) Prod.fst := by
      have eo := e.trans (.on Q s)
      refine of_tell eo (((field.put view (.const 0)).on s).congr ?_)
      filter_upwards [Q.mem_on, eo.tendsto.eventually ht] with z hz ht
      exact (T.memory _).hide_view ht _ _ _ hz
    have eo := Late.Ext.on Q s
    have hx := (field.lift eo).shift (view.on s) (hb.lift eg) (hv.lift eg)
    refine (((view.testBit idx).on s).bool_xor (hx.testBit (idx.on s))).congr ?_
    exact (eo.tendsto.eventually bound).mono fun z h =>
      ((T.memory z.1).xor_view _ _ _ _ h).symm
  · -- Outside, xor is zero.
    refine (Free.const false).congr (Q.mem_on.mono fun z h => ?_)
    dsimp only [u, Slot.shift]
    rw [(f _).testBit_put_out _ _ h, Bool.xor_self]

def device {U} (C : Compiler U) {H} (hU : U.Universal H)
    (j : T.Cells) :
    Device S T.width where
  reaches t := (∀ᶠ x in S.l, (t x).size ≤ T.width x) ∧ T.Reaches (T.packed j) (T.state t)
  width := T.width_upper
  size ht := ht.1
  shift := by
    intro _ ht _ hf _ _ hb hv
    refine (fun hs => And.intro hs (ht.2.trans
      (T.sweep_reaches C hU ht.1 hs (T.can_shift ht.1 hf hb hv)))) ?_
    filter_upwards [ht.1, hf.fits] with x ht hf
    exact Slot.size_put _ ht hf _

end Task

/-- From the universal machine and bit-query compiler, attainability of
the signed field commands by virtual programs. -/
public theorem compile
    (univ : ∃ (U : Machine) (H : ℕ), U.Universal H)
    (compiler : CompilerTheorem) :
    CompileTheorem := by
  obtain ⟨U, _, hU⟩ := univ
  obtain ⟨C⟩ := compiler U
  intro _ _ _ S T j hj
  refine ⟨T.device C hU j, ?_, ?_⟩
  · have hr := T.strip_reads hj
    have hs := Eventually.of_forall (f := S.l) (T.strip_size j)
    exact ⟨_, ⟨hs, (T.reads_reaches hs hr).1⟩, hr⟩
  · intro t ht
    obtain ⟨_, hr⟩ := T.exists_reads t
    exact ⟨_, hr, T.realizes (ht.2.trans (T.reads_reaches ht.1 hr).2)⟩

end OAI.MathematicalPhysics.NewtonianGravity.One.Processor
