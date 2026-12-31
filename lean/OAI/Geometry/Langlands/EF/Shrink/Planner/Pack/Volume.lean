module

public import OAI.Geometry.Langlands.EF.Shrink.Planner.Pack
import OAI.Geometry.Langlands.EF.DSLOps
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Descriptor coefficient trivalent volume

Pure mathematics.
-/

noncomputable section

namespace OAI.Geometry.Langlands.EF.Shrink.Planner.Pack

open Page Filter

/- Word facts abstracted here for modularity. -/

public class Arith : Prop where
  add {n : ℕ} : TC (20*n) (fun x : BitVec n × BitVec n => x.1 + x.2)
  ule {n : ℕ} : TC (20*n) (fun x : BitVec n × BitVec n => x.1.ule x.2)

variable {s : Scale} {p : ℕ} {u : Root s p}

@[expose] public section

def fieldCost (s : Scale) (slots : ℕ) :=
  20*s.h^2 + (slots * (20*s.h^2) + slots * (3*s.h^2))

def headWidth (s : Scale) :=
  pages s * (ports s + ports s * (1 + (1 + (s.h^2 + (1 + s.n^4)))))

def lenCost (s : Scale) :=
  2 * edges s + edges s * (20*s.h^2) + (20*s.h^2 + edges s * (20*s.h^2))

def cost (s : Scale) (slots : ℕ) :=
  10 + 4*s.h^2 + 4*headWidth s + pages s * (ports s * fieldCost s slots) + lenCost s

end

open scoped Classical
variable [Arith]

section
variable {ι : Type} [Fintype ι] {n : ℕ}

def total (x : ι → BitVec n) : BitVec n := .ofNat _ (∑ i, (x i).toNat)

attribute [local tv_rule] Arith.add Arith.ule

lemma total_tc : TC (Fintype.card ι * (20*n)) (@total ι _ n) := by
  let g (r : Finset ι) (x : ι → BitVec n) : BitVec n := .ofNat _ (∑ i ∈ r, (x i).toNat)
  have h (r : Finset ι) : TC (r.card * (20*n)) (g r) := by
    induction r using Finset.induction_on with
    | empty =>
      simp only [g, Finset.sum_empty, Finset.card_empty, zero_mul]
      exact .rewire (.const _)
    | @insert i r hi ih =>
      have h' : TC ((insert i r).card * (20*n)) (fun x => x i + g r x) := by
        tvolume [ih]
        rw [Finset.card_insert_of_notMem hi, add_mul]
        omega
      exact h'.congr (fun x => by simp [g, hi, BitVec.ofNat_add])
  exact h Finset.univ

end

attribute [local tv_rule] Arith.add Arith.ule total_tc

variable (A : Pack u)

omit [Arith] in
lemma total_pick (i : u.S) (flags : u.S → Bool) (h : ∀ j, flags j = true ↔ i = j) :
    total (fun j => bif flags j then (BitVec.ofNat (s.h^2) (A.offset j)) else 0) =
      BitVec.ofNat _ (A.offset i) := by
  unfold total
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · apply BitVec.eq_of_toNat_eq
    simp [(h i).mpr rfl]
  · intro j _ ne
    have hj : flags j = false := Bool.eq_false_iff.mpr (fun e => ne ((h j).mp e).symm)
    simp [hj]

/- Construct header from coarse information with trivalent cost bound.
Incoming tap address: add offset from slot given in one-hot format. -/

abbrev Raw (u : Root s p) := LinkCode s u.S × PinCode s u.P

def raw (n : Node s) : Seat u → Raw u → FieldCode s
  | .inl i => fun x =>
    let f := x.2 n i
    (f.1, false, f.2.1, false, f.2.2)
  | .inr (false, i) => fun _ => (true, true, .ofNat _ (A.edge (n, i)).val, false, 0)
  | .inr (true, i) => fun x =>
    let f := x.1 n i
    (true, true, f.1 + total (fun j => bif f.2.1 j then .ofNat _ (A.offset j) else 0),
     true, f.2.2)

lemma raw_tc (n i) : TC (fieldCost s (Fintype.card u.S)) (A.raw n i) := by
  rcases i with i | ⟨q, i⟩
  · dsimp [raw]
    tvolume
    simp
  cases q
  · exact (TC.rewire (.const _)).mono (Nat.zero_le _)
  dsimp [raw]
  tvolume
  simp [fieldCost, finsum_eq_sum_of_fintype]

def rawPort (n : Node s) (i : Port s) (x : Raw u) : FieldCode s :=
  Function.extend A.seat (fun j => A.raw n j x) (fun _ => blank s) i

lemma rawPort_tc (n i) : TC (fieldCost s (Fintype.card u.S)) (A.rawPort n i) := by
  by_cases mem : i ∈ Set.range A.seat
  · obtain ⟨j, rfl⟩ := mem
    exact (A.raw_tc n j).congr (fun _ => by rw [rawPort, A.seat.injective.extend_apply])
  · exact ((TC.rewire (.const (blank s))).mono (Nat.zero_le _)).congr
      (fun _ => by rw [rawPort, Function.extend_apply' _ _ _ mem])

omit [Arith] in
lemma raw_field (j₀ d n i) :
    A.raw n i (encodeLinks (u.links j₀ d), encodePins (u.pins j₀ d)) = A.field j₀ d n i := by
  rcases i with i | ⟨b, i⟩
  · rfl
  cases b
  · rfl
  dsimp only [raw, field, encodeLinks, edge]
  rw [BitVec.ofNat_add, A.total_pick ((u.links j₀ d).pull (n, i)).2]
  exact fun _ => decide_eq_true_iff

omit [Arith] in
lemma encode_tc : TC 0 A.encode := by
  refine .rewire (fun i => ?_)
  simp only [encode, Equiv.apply_symm_apply]
  by_cases mem : i ∈ Set.range A.key
  · obtain ⟨j, rfl⟩ := mem
    exact Or.inl ⟨j, funext fun _ => A.key.injective.extend_apply ..⟩
  · exact Or.inr ⟨false, funext fun _ => Function.extend_apply' _ _ _ mem⟩

abbrev Head (s : Scale) := Node s → Key s × (Port s → FieldCode s)

omit [Arith] in
lemma width_head : width (Head s) = headWidth s := by
  simp [Head, FieldCode, headWidth, Row, Face, Key]

def rawHead (x : (Node s → u.T) × Raw u) : Head s :=
  fun n => (A.encode (x.1 n), fun i => A.rawPort n i x.2)

lemma rawHead_tc :
    TC (pages s * (ports s * fieldCost s (Fintype.card u.S))) A.rawHead := by
  unfold rawHead
  tvolume [A.encode_tc, @rawPort_tc]
  simp [finsum_eq_sum_of_fintype]

omit [Arith] in
lemma head_eq (j₀ d) :
    A.rawHead (u.tag j₀ d, encodeLinks (u.links j₀ d), encodePins (u.pins j₀ d)) =
      A.header j₀ d := by
  funext n
  refine Prod.ext rfl (funext fun i => ?_)
  simp only [rawHead, rawPort, header, raw_field]

/- Remaining tests are equality and length budgets; allocated word width
suffices because each-edge test bounds even the aggregate length. -/

def each (x : Edge s → s.Cost) : Bool :=
  every (fun e => (x e).ule (.ofNat _ (A.limit e)))

def sumOK (u : Root s p) (x : Edge s → s.Cost) : Bool :=
  (total x).ule (.ofNat _ u.cap)

lemma each_tc : TC (2*edges s + edges s * (20*s.h^2)) A.each := by
  unfold each
  tvolume
  simp [finsum_eq_sum_of_fintype]

lemma sumOK_tc : TC (20*s.h^2 + edges s * (20*s.h^2)) (sumOK u) := by
  unfold sumOK
  tvolume
  simp

omit [Arith] in
lemma each_iff (g : Desc s) :
    A.each g.2 ↔ ∀ e, g.len e ≤ A.limit e := by
  rw [each, every_eq_true]
  refine forall_congr' (fun e => ?_)
  rw [BitVec.ule_eq_decide, decide_eq_true_eq, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ((A.limit_le e).trans_lt A.len)]
  rfl

variable (cap : u.cap < 2^(s.h^2))
  (bound : edges s * (s.P * s.b^80) < 2^(s.h^2))

include cap bound in
omit [Arith] in
lemma sumOK_iff (g : Desc s) (h : ∀ e, g.len e ≤ A.limit e) :
    sumOK u g.2 ↔ ∑ e, g.len e ≤ u.cap := by
  have lt : ∑ e, (g.2 e).toNat < 2^(s.h^2) := calc
    _ ≤ ∑ _ : Edge s, s.P * s.b^80 :=
      Finset.sum_le_sum fun e _ => (h e).trans (A.limit_le e)
    _ < _ := by simpa using bound
  rw [sumOK, total, BitVec.ule_eq_decide, decide_eq_true_eq,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt cap]
  rfl

abbrev Input (u : Root s p) := (s.Cost × s.Cost × Desc s) × u.D

def coarse (u : Root s p) (x : s.Cost × u.D) := u.coarse x

def indicator (x : Input u) : ℤ :=
  let y := coarse u (x.1.1, x.2)
  iv ((y.1 && (same y.2.1 x.1.2.1 &&
      (same x.1.2.2.1 (A.rawHead y.2.2) &&
      (A.each x.1.2.2.2 && sumOK u x.1.2.2.2)))) = true)

set_option backward.isDefEq.respectTransparency.types false in
include cap bound in
omit [Arith] in
lemma indicator_eq (j₀ j g d) :
    A.indicator ((j₀, j, g), d) = iv (A.allow j₀ d j g) := by
  simp only [indicator, coarse, Form.coarse, head_eq, Bool.and_eq_true, same_eq_true, each_iff, allow]
  by_cases h : ∀ e, g.len e ≤ A.limit e
  · rw [A.sumOK_iff cap bound g h]
  · simp [h]

-- Large product Bits instances.
set_option synthInstance.maxSize 512 in
lemma indicator_tv {n} (h : TC n (coarse u)) :
    TV (cost s (Fintype.card u.S) + n) A.indicator := by
  unfold indicator
  tvolume [h, A.rawHead_tc, A.each_tc, @sumOK_tc]
  rw [width_bool, width_bitVec, width_head]
  unfold cost lenCost
  omega

@[expose] public def maxCost (s : Scale) :=
  cost s (ports s) + (s.tiny 80 + s.t * (s.tiny 80 + 2)) + s.t * s.tiny 80

include cap bound in
public theorem output_tv {l low k : ℕ} (h : u.Good l low k) (hl : l ≤ s.t)
    (slot : Fintype.card u.S ≤ ports s) :
    TV (maxCost s) A.output.coeff := by
  obtain ⟨f, hf, ef⟩ := h.cheap
  have hc : TC (s.tiny 80 + l * (s.tiny 80 + 2)) (coarse u) :=
    hf.congr fun x => ef x
  refine ((A.indicator_tv hc).trace.congr ?_).mono ?_
  · rintro ⟨j₀, j, g⟩
    simp_rw [A.indicator_eq cap bound, finsum_eq_sum_of_fintype]
    rfl
  · have coin := h.coin.trans (Nat.mul_le_mul_right _ hl)
    unfold maxCost cost fieldCost
    gcongr

end OAI.Geometry.Langlands.EF.Shrink.Planner.Pack
