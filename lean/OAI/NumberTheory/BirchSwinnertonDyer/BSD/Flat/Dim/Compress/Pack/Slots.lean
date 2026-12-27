module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Pack.Stats

/-!
# Variable-depth groups and static slot budget

Adjacent bases may have different group sizes, but their depths (= log
group size) differ by at most one. Outside a controlled small set of
bases depth is maximal, so the number of base labels after splitting
stays controlled. At heavy bases depth is zero (no grouping).

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Pack

open Finset
open scoped Classical

namespace Spec
variable (p : Spec) (i : p.Input)

/-! ## Depth -/

abbrev Dir := Option (Bool × p.C)

/-- Undirected neighbor (including self). -/
def neighbor : p.Dir → Equiv.Perm p.B
  | none => Equiv.refl _
  | some (false,c) => i.g.base c
  | some (true,c) => (i.g.base c).symm

def bad : ℕ → p.B → Bool
  | 0 => p.heavy i
  | n+1 => fun b => decide (∃ d, bad n (p.neighbor i d b) = true)

lemma bad_succ (n : ℕ) (b : p.B) :
    p.bad i (n+1) b = true ↔ ∃ d, p.bad i n (p.neighbor i d b) = true := by
  rw [bad, decide_eq_true_eq]

lemma bad_self (n : ℕ) (b : p.B) (h : p.bad i n b = true) :
    p.bad i (n+1) b = true :=
  (p.bad_succ i n b).mpr ⟨none,h⟩

lemma heavy_bad (b : p.B) (h : p.heavy i b = true) (n : ℕ) : p.bad i n b = true := by
  induction n with
  | zero => rwa [bad]
  | succ n ih => exact p.bad_self i n b ih

/-- Distance to heavy set truncated at n. -/
def depth (n : ℕ) (b : p.B) := ∑ j ∈ range n, (!p.bad i j b).toNat

lemma depth_le (n : ℕ) (b : p.B) : p.depth i n b ≤ n := by
  calc
    _ ≤ ∑ _ ∈ range n, 1 := sum_le_sum fun j _ => Bool.toNat_le _
    _ = _ := by simp

@[simp] lemma depth_zero (b : p.B) : p.depth i 0 b = 0 := by simp [depth]

lemma depth_succ (n : ℕ) (b : p.B) :
    p.depth i (n+1) b = p.depth i n b + (!p.bad i n b).toNat := by
  simp [depth, sum_range_succ]

lemma depth_near (n : ℕ) (b : p.B) (d : p.Dir) :
    p.depth i n b ≤ p.depth i n (p.neighbor i d b) + 1 := by
  calc
    _ ≤ p.depth i (n+1) b := by rw [depth_succ]; exact Nat.le_add_right ..
    _ ≤ _ := by
      rw [depth, sum_range_succ']
      refine Nat.add_le_add (sum_le_sum fun j _ => ?_) (Bool.toNat_le _)
      cases h : p.bad i j (p.neighbor i d b)
      · exact Bool.toNat_le _
      · rw [(p.bad_succ i _ _).mpr ⟨d,h⟩]

lemma depth_far (n : ℕ) (b : p.B) (h : p.bad i n b = false) : p.depth i n b = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h' : p.bad i n b = false :=
      Bool.eq_false_iff.mpr fun h0 => Bool.eq_false_iff.mp h (p.bad_self i n b h0)
    rw [depth_succ, ih h', h']; rfl

/-- Final depth. -/
def k (b : p.B) := p.depth i p.r b

lemma k_le (b : p.B) : p.k i b ≤ p.r := p.depth_le i p.r b

lemma k_near (c : p.C) (b : p.B) :
    p.k i b ≤ p.k i (i.g.base c b) + 1 ∧ p.k i (i.g.base c b) ≤ p.k i b + 1 := by
  refine ⟨p.depth_near i p.r b (some (false,c)), ?_⟩
  simpa [neighbor, k] using p.depth_near i p.r (i.g.base c b) (some (true,c))

lemma k_heavy (b : p.B) (h : p.heavy i b = true) : p.k i b = 0 := by
  simp [k, depth, p.heavy_bad i b h]

lemma bad_count (n : ℕ) :
    ∑ b, (p.bad i n b).toNat ≤ (2 * p.S.d + 1)^n * ∑ b, (p.heavy i b).toNat := by
  induction n with
  | zero => simp [bad]
  | succ n ih =>
    calc
      _ ≤ ∑ b, ∑ d, (p.bad i n (p.neighbor i d b)).toNat := by
        apply sum_le_sum
        intro b _
        cases h : p.bad i (n+1) b
        · exact Nat.zero_le _
        · obtain ⟨d,hd⟩ := (p.bad_succ i n b).mp h
          rw [← hd]
          exact single_le_sum (f := fun d => (p.bad i n (p.neighbor i d b)).toNat)
            (fun _ _ => Nat.zero_le _) (mem_univ d)
      _ = ∑ _ : p.Dir, ∑ b, (p.bad i n b).toNat := by
        rw [sum_comm]
        exact sum_congr rfl fun d _ =>
          Equiv.sum_comp (p.neighbor i d) (fun b => (p.bad i n b).toNat)
      _ ≤ _ := by
        rw [sum_const, card_univ, smul_eq_mul, pow_succ', mul_assoc]
        exact Nat.mul_le_mul (by simp [Dir,C]) ih

lemma bad_final : p.R * ∑ b, (p.bad i p.r b).toNat ≤ p.N := by
  refine (Nat.mul_le_mul_left p.R (p.bad_count i p.r)).trans ?_
  rw [← mul_assoc, show p.R = 2 ^ p.r from Binary.card _]
  exact p.heavy_count i

end Spec

/-! ## Binary word cuts

A group of depth k is indexed within its base by a label that is a
consumed word with the first k bits erased (set to zero).
-/

variable {n : ℕ}

def cut (k : ℕ) (w : Binary n) : Binary n := fun j => if k ≤ j then w j else 0

@[simp] lemma cut_zero (w : Binary n) : cut 0 w = w := by
  funext j; simp [cut]

@[simp] lemma cut_max (w : Binary n) : cut n w = 0 := by
  funext j
  exact _root_.ite_eq_right (Nat.not_le.mpr j.isLt)

lemma cut_cut {k l : ℕ} (h : k ≤ l) (w : Binary n) : cut l (cut k w) = cut l w := by
  funext j
  by_cases hj : l ≤ j
  · simp [cut, hj, h.trans hj]
  · simp [cut, hj]

@[simp] lemma cut_idem (k : ℕ) (w : Binary n) : cut k (cut k w) = cut k w :=
  cut_cut le_rfl w

lemma cut_add (k : ℕ) (v w : Binary n) : cut k (v + w) = cut k v + cut k w := by
  funext j
  by_cases hj : k ≤ j <;> simp [cut, hj]

/-- The extra bit in a color: first bit just outside the erased prefix
of the smaller depth, zero if none. -/
def flag (k : ℕ) (w : Binary n) : ZMod 2 := if h : k < n then w ⟨k,h⟩ else 0

@[simp] lemma flag_cut (k : ℕ) (w : Binary n) : flag k (cut k w) = flag k w := by
  by_cases h : k < n <;> simp [flag, cut, h]

lemma recover_cut {k l : ℕ} (h : l ≤ k + 1) {v w : Binary n}
    (hc : cut l v = cut l w) (hf : flag k v = flag k w) :
    cut k v = cut k w := by
  funext j
  unfold cut
  split
  · rename_i hj
    rcases hj.eq_or_lt with rfl | hj'
    · simpa [flag, j.isLt] using hf
    · simpa [cut, h.trans hj'] using congrFun hc j
  · rfl

/-! ## Prefix compaction -/

namespace Spec
variable (p : Spec) (i : p.Input)

/-- Raw potential slots (base, label). -/
abbrev Label := p.B × p.T

def label (b : p.B) (w : p.T) : p.Label := (b, cut (p.k i b) w)

def valid (l : p.Label) : Bool := decide (cut (p.k i l.1) l.2 = l.2)

lemma valid_label (b : p.B) (w : p.T) : p.valid i (p.label i b w) = true := by
  simp [valid, label]

lemma valid_count : ∑ l, (p.valid i l).toNat ≤ 2 * p.N := by
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ b, (1 + p.R * (p.bad i p.r b).toNat) := by
      apply sum_le_sum
      intro b _
      cases h : p.bad i p.r b
      · have hk := p.depth_far i p.r b h
        simp [valid, k, hk, Bool.toNat, Bool.cond_eq_ite]
      · calc
          _ ≤ ∑ _ : p.T, 1 := sum_le_sum fun _ _ => Bool.toNat_le _
          _ ≤ _ := by
            rw [sum_const, card_univ, smul_eq_mul, Bool.toNat_true, mul_one]
            exact Nat.le_add_left ..
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one,
        ← mul_sum, two_mul p.N]
      exact Nat.add_le_add_left (p.bad_final i) _

abbrev Slot := Fin (2 * p.N)

abbrev Ix := Fin (Fintype.card p.Label)

def index : p.Label ≃ p.Ix := Fintype.equivFin _

def offset (n : ℕ) : ℕ :=
  ∑ j : p.Ix with j.val < n, (p.valid i (p.index.symm j)).toNat

lemma offset_le (n : ℕ) : p.offset i n ≤ 2 * p.N := by
  calc
    _ ≤ ∑ j : p.Ix, (p.valid i (p.index.symm j)).toNat :=
      sum_le_sum_of_subset (subset_univ _)
    _ = ∑ l, (p.valid i l).toNat :=
      Equiv.sum_comp p.index.symm (fun l => (p.valid i l).toNat)
    _ ≤ _ := p.valid_count i

lemma offset_strict (b : p.B) (w : p.T) {n : ℕ}
    (hn : (p.index (p.label i b w)).val < n) :
    p.offset i (p.index (p.label i b w)) < p.offset i n := by
  unfold offset
  apply sum_lt_sum_of_subset (i := p.index (p.label i b w))
  · intro j hj
    exact mem_filter.mpr ⟨mem_univ _, lt_trans (mem_filter.mp hj).2 hn⟩
  · exact mem_filter.mpr ⟨mem_univ _,hn⟩
  · simp
  · simp [valid_label]
  · exact fun _ _ _ => Nat.zero_le _

def slot (b : p.B) (w : p.T) : p.Slot :=
  ⟨p.offset i (p.index (p.label i b w)),
   (p.offset_strict i b w (Nat.lt_succ_self _)).trans_le (p.offset_le i _)⟩

lemma slot_eq_iff {b b' : p.B} {w w' : p.T} :
    p.slot i b w = p.slot i b' w' ↔
      b = b' ∧ cut (p.k i b) w = cut (p.k i b') w' := by
  rw [← Prod.mk.injEq]
  change _ ↔ p.label i b w = _
  constructor
  · intro h
    have hv := congrArg Fin.val h
    apply p.index.injective
    apply Fin.ext
    rcases lt_trichotomy (p.index (p.label i b w)).val (p.index (p.label i b' w')).val
        with hl | he | hg
    · exact ((p.offset_strict i b w hl).ne hv).elim
    · exact he
    · exact ((p.offset_strict i b' w' hg).ne hv.symm).elim
  · exact fun h => Fin.ext (congrArg (fun l => p.offset i (p.index l)) h)

/-! ## Arc slots

We will allocate a matching per new color.
A record is table and consumed word, i.e. all old arcs at
that table with that consumed word. It proposes both endpoint slots
for the matching. Besides color, the remaining routing information
will just be a displacement determined by table.

Two records proposing the same color and one same endpoint slot
must in fact have a common "canonical" record (erase word to the
lesser depth), and share both endpoint slots.
-/

abbrev Dye := Fin (2 * p.S.d)
abbrev Record := p.Table × p.T
abbrev Key := p.Dye × p.Slot

def dye : (ZMod 2 × p.C) ≃ p.Dye :=
  Fintype.equivOfCardEq (by simp [C, Dye])

def edgeDepth (t : p.Table) :=
  min (p.k i t.2) (p.k i (i.g.base t.1 t.2))

def color (z : p.Record) : p.Dye :=
  p.dye (flag (p.edgeDepth i z.1) z.2, z.1.1)

def canon (z : p.Record) : p.Record :=
  (z.1, cut (p.edgeDepth i z.1) z.2)

def src (z : p.Record) := p.slot i z.1.2 z.2

def tgt (z : p.Record) :=
  p.slot i (i.g.base z.1.1 z.1.2) (p.word (i.g.offset z.1.1 z.1.2) + z.2)

lemma tgt_ne_src (z : p.Record) : p.tgt i z ≠ p.src i z :=
  fun h => i.g.base_diff _ _ ((p.slot_eq_iff i).mp h).1

def endpoint : Bool → p.Record → p.Slot
  | false => p.src i
  | true => p.tgt i

def key (b : Bool) (z : p.Record) : p.Key :=
  (p.color i z, p.endpoint i b z)

lemma canon_idem (z : p.Record) : p.canon i (p.canon i z) = p.canon i z := by
  simp [canon]

lemma color_canon (z : p.Record) : p.color i (p.canon i z) = p.color i z := by
  simp [color, canon]

lemma endpoint_canon (b : Bool) (z : p.Record) :
    p.endpoint i b (p.canon i z) = p.endpoint i b z := by
  cases b
  · exact (p.slot_eq_iff i).mpr ⟨rfl, cut_cut (min_le_left ..) _⟩
  · simp only [endpoint, tgt, canon]
    refine (p.slot_eq_iff i).mpr ⟨rfl, ?_⟩
    rw [cut_add, cut_add, cut_cut (show p.edgeDepth i z.1 ≤ _ from min_le_right ..)]

lemma key_canon (b : Bool) (z : p.Record) :
    p.key i b (p.canon i z) = p.key i b z := by
  rw [key, color_canon, endpoint_canon]; rfl

lemma canon_eq {b : Bool} {z z' : p.Record} (h : p.key i b z = p.key i b z') :
    p.canon i z = p.canon i z' := by
  rcases z with ⟨⟨c,u⟩,w⟩
  rcases z' with ⟨⟨c',u'⟩,w'⟩
  simp only [key, color, Equiv.apply_eq_iff_eq, Prod.mk.injEq] at h
  rcases h with ⟨⟨hf, rfl⟩, he⟩
  obtain ⟨hu,hv⟩ := p.k_near i c u
  cases b
  · simp only [endpoint, src, p.slot_eq_iff] at he
    rcases he with ⟨rfl, hw⟩
    simpa [canon] using recover_cut (by simp only [edgeDepth]; omega) hw hf
  · simp only [endpoint, tgt, p.slot_eq_iff, Equiv.apply_eq_iff_eq] at he
    rcases he with ⟨rfl, hw⟩
    rw [cut_add, cut_add, add_right_inj] at hw
    simpa [canon] using recover_cut (by simp only [edgeDepth]; omega) hw hf

/-- Inverse index for endpoint keys; value is canonical representative. -/
def find (b : Bool) (k : p.Key) : Option p.Record :=
  if h : ∃ z, p.key i b z = k then some (p.canon i h.choose) else none

lemma find_key (b : Bool) (z : p.Record) :
    p.find i b (p.key i b z) = some (p.canon i z) := by
  unfold find
  split
  · rename_i h
    rw [p.canon_eq i h.choose_spec]
  · rename_i h
    exact (h ⟨z,rfl⟩).elim

lemma find_eq {b : Bool} {z : p.Record} {k : p.Key} :
    p.find i b k = some z ↔ p.canon i z = z ∧ p.key i b z = k := by
  constructor
  · unfold find
    split
    · rename_i h
      intro he
      rw [← Option.some.inj he]
      exact ⟨p.canon_idem i _, (p.key_canon i b _).trans h.choose_spec⟩
    · simp
  · rintro ⟨h,rfl⟩
    rw [find_key, h]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Pack.Spec
