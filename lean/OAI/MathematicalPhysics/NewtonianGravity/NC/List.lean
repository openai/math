module

public import OAI.MathematicalPhysics.NewtonianGravity.NC.Int
public import Mathlib.Data.Fintype.EquivFin

/-!
# Lists

This file establishes that the compact coding of lists has the expected
computational properties, in either mode. In particular:

* Construct and access: `Runs.list`, `Runs.ofFn`, `Runs.getElem?_list`,
  `Runs.length`, `Runs.polyLength`.
* Higher order list operations.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.NC

open Filter

universe u
variable {α : Type u} {β γ : Type*} {m : Mode}

variable {C : Ctx α}

/-! ### Decoding by delimiter counts -/

/-- Number of set bits below `k`. -/
def rankBits (w k : ℕ) : ℕ := ∑ j ∈ Finset.range k, (w.testBit j).toNat

private theorem rank_low (x : ℕ) (xs : List ℕ) {k : ℕ} (hk : k ≤ x.size) :
    rankBits (marks (x::xs)) k = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  have h : j < x.size := (Finset.mem_range.mp hj).trans_le hk
  rw [testBit_marks_low xs h.le, decide_eq_false h.ne]
  rfl

private theorem rank_high (x : ℕ) (xs : List ℕ) (k : ℕ) :
    rankBits (marks (x::xs)) (x.size+1+k) = 1 + rankBits (marks xs) k := by
  rw [rankBits, Finset.sum_range_add]
  congr 1
  · rw [Finset.sum_range_succ, ← rankBits, rank_low x xs le_rfl,
      testBit_marks_low xs le_rfl, decide_eq_true rfl]
    rfl
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [marks, Nat.testBit_two_pow_mul_add _ (Nat.size_le.mp (le_of_eq Nat.size_pow)),
      ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right ..)), Nat.add_sub_cancel_left]

theorem rank_marks (xs : List ℕ) :
    rankBits (marks xs) (planeLen xs) = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [planeLen_cons, rank_high, ih, List.length_cons, add_comm]

theorem planeLen_take_le (xs : List ℕ) (i k : ℕ) :
    planeLen (xs.take i) ≤ k ↔ min i xs.length ≤ rankBits (marks xs) k := by
  induction xs generalizing i k with
  | nil => simp [planeLen_nil]
  | cons x xs ih =>
    cases i with
    | zero => simp [planeLen_nil]
    | succ i =>
      rw [List.take_succ_cons, planeLen_cons, List.length_cons]
      by_cases h : k ≤ x.size
      · rw [rank_low x xs h]
        omega
      · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show x.size+1 ≤ k by omega)
        rw [rank_high, Nat.add_le_add_iff_left, ih]
        omega

/-! ### Plane access -/

variable [Encode β]

def dataBits (xs : List β) : ℕ := payload (xs.map code)
def delimiters (xs : List β) : ℕ := marks (xs.map code)
def fieldWidth (xs : List β) : ℕ := planeLen (xs.map code)

theorem code_planes (xs : List β) : code xs = weave (dataBits xs) (delimiters xs) :=
  rfl

theorem size_delimiters (xs : List β) : (delimiters xs).size = fieldWidth xs :=
  size_marks _

theorem size_dataBits (xs : List β) : (dataBits xs).size ≤ fieldWidth xs :=
  size_payload _

theorem dataBits_singleton (x : β) : dataBits [x] = code x := by
  rw [dataBits, List.map_singleton, payload, payload, mul_zero, zero_add]

theorem delimiters_singleton (x : β) : delimiters [x] = 2 ^ (code x).size := by
  rw [delimiters, List.map_singleton, marks, marks, mul_zero, zero_add]

theorem fieldWidth_append (xs ys : List β) :
    fieldWidth (xs ++ ys) = fieldWidth xs + fieldWidth ys := by
  rw [fieldWidth, List.map_append]
  exact planeLen_append ..

theorem dataBits_append (xs ys : List β) :
    dataBits (xs ++ ys) = 2 ^ fieldWidth xs * dataBits ys + dataBits xs := by
  rw [dataBits, List.map_append]
  exact payload_append ..

theorem delimiters_append (xs ys : List β) :
    delimiters (xs ++ ys) = 2 ^ fieldWidth xs * delimiters ys + delimiters xs := by
  rw [delimiters, List.map_append]
  exact marks_append ..

theorem fieldWidth_le_size (xs : List β) : fieldWidth xs ≤ (code xs).size :=
  planeLen_le_size _

theorem fieldWidth_take_le (xs : List β) (i : ℕ) :
    fieldWidth (xs.take i) ≤ fieldWidth xs := by
  conv_rhs => rw [← List.take_append_drop i xs, fieldWidth_append]
  exact Nat.le_add_right ..

theorem fieldWidth_take_le_iff (xs : List β) (i k : ℕ) :
    fieldWidth (xs.take i) ≤ k ↔ min i xs.length ≤ rankBits (delimiters xs) k := by
  rw [fieldWidth, List.map_take, planeLen_take_le, List.length_map]
  rfl

theorem linearSize_append : LinearSize (fun x y : List β => x ++ y) := by
  refine ⟨4, fun x y => ?_⟩
  have h : (code (x ++ y)).size ≤ 2 * fieldWidth (x ++ y) := size_packList _
  rw [fieldWidth_append] at h
  have hx := fieldWidth_le_size x
  have hy := fieldWidth_le_size y
  dsimp only
  omega

/-- An operation available on list elements (in all extensions). -/
@[nc_pred 0 2 intro]
def OnList [Encode γ] (m : Mode) (C : Ctx α) (x : α → List β) (f : α → β → γ) : Prop :=
  ∀ ⦃δ : Type u⦄ ⦃D : Ctx δ⦄ ⦃p⦄, Ext C D p → ∀ ⦃v⦄,
    Runs m D v → (∀ᶠ a in D.l, v a ∈ x (p a)) →
    Runs m D (fun a => f (p a) (v a))

namespace Runs

variable {x y : α → List β} {i : α → ℕ}

theorem of_planes (h : Runs m C (fun a => dataBits (x a)))
    (k : Runs m C (fun a => delimiters (x a))) : Runs m C x :=
  of_encode (h.weave k)

@[nc] theorem data (h : Runs m C x) : Runs m C (fun a => dataBits (x a)) :=
  (of_weave (g := fun a => delimiters (x a)) h.encode).1

@[nc] theorem delims (h : Runs m C x) : Runs m C (fun a => delimiters (x a)) :=
  (of_weave (f := fun a => dataBits (x a)) h.encode).2

@[nc] theorem layoutWidth (h : Runs m C x) : Runs m C (fun a => fieldWidth (x a)) := by
  simp only [← size_delimiters]
  exact h.delims.size

theorem polyWidth (h : Runs m C x) : C.Poly (fun a => fieldWidth (x a)) :=
  h.small.mono (Eventually.of_forall fun _ => fieldWidth_le_size _)

@[nc] theorem append (hx : Runs m C x) (hy : Runs m C y) :
    Runs m C (fun a => x a ++ y a) := by
  apply of_planes
  · simp only [dataBits_append]
    exact (hx.layoutWidth.pow_mul hy.data hx.polyWidth).add hx.data
  · simp only [delimiters_append]
    exact (hx.layoutWidth.pow_mul hy.delims hx.polyWidth).add hx.delims

theorem singleton {b : α → β} (h : Runs m C b) : Runs m C (fun a => [b a]) := by
  apply of_planes
  · simp only [dataBits_singleton]
    exact h.encode
  · simp only [delimiters_singleton]
    exact h.encode.size.two_pow h.small

@[nc] theorem cons {b : α → β} (hb : Runs m C b) (hx : Runs m C x) :
    Runs m C (fun a => b a :: x a) :=
  hb.singleton.append hx

theorem rank {w : α → ℕ} (hw : Runs m C w) (hi : Runs m C i) (bi : C.Poly i) :
    Runs m C (fun a => rankBits (w a) (i a)) :=
  hi.sum_nat bi (fun e _ hj _ => ((hw.lift e).testBit hj.up).bool_toNat)

@[nc] theorem length (h : Runs m C x) : Runs m C (fun a => (x a).length) :=
  (h.delims.rank h.layoutWidth h.polyWidth).congr (Eventually.of_forall fun _ =>
    (rank_marks _).trans (List.length_map _))

theorem polyLength (h : Runs m C x) : C.Poly (fun a => (x a).length) :=
  h.small.mono (Eventually.of_forall fun _ => length_le_code_size _)

private theorem widthTake (hx : Runs m C x) (hi : Runs m C i) :
    Runs m C (fun a => fieldWidth ((x a).take (i a))) := by
  apply of_le (hx.polyWidth.mono (Eventually.of_forall fun _ => fieldWidth_take_le ..))
  intro δ D p e k hk bk
  simp only [fieldWidth_take_le_iff]
  exact ((hi.minNat hx.length).lift e).le ((hx.delims.lift e).rank hk.up bk)

theorem of_append (h : Runs m C (fun a => x a ++ y a))
    (hw : Runs m C (fun a => fieldWidth (x a))) :
    Runs m C x ∧ Runs m C y := by
  constructor
  · apply of_planes
    · refine (h.data.low hw).congr (Eventually.of_forall fun _ => ?_)
      rw [dataBits_append, Nat.mul_add_mod, Nat.mod_eq_of_lt
        (Nat.size_le.mp (size_dataBits _))]
    · refine (h.delims.low hw).congr (Eventually.of_forall fun _ => ?_)
      rw [delimiters_append, Nat.mul_add_mod, Nat.mod_eq_of_lt
        (Nat.size_le.mp (size_delimiters _).le)]
  · apply of_planes
    · refine (h.data.div_two_pow hw).congr (Eventually.of_forall fun _ => ?_)
      rw [dataBits_append, Nat.mul_add_div (Nat.two_pow_pos _),
        Nat.div_eq_of_lt (Nat.size_le.mp (size_dataBits _)), Nat.add_zero]
    · refine (h.delims.div_two_pow hw).congr (Eventually.of_forall fun _ => ?_)
      rw [delimiters_append, Nat.mul_add_div (Nat.two_pow_pos _),
        Nat.div_eq_of_lt (Nat.size_le.mp (size_delimiters _).le), Nat.add_zero]

private theorem take_drop (hx : Runs m C x) (hi : Runs m C i) :
    Runs m C (fun a => (x a).take (i a)) ∧ Runs m C (fun a => (x a).drop (i a)) :=
  of_append (hx.congr (Eventually.of_forall fun _ => (List.take_append_drop ..).symm))
    (hx.widthTake hi)

@[nc] theorem take (hx : Runs m C x) (hi : Runs m C i) :
    Runs m C (fun a => (x a).take (i a)) :=
  (hx.take_drop hi).1

@[nc] theorem drop (hx : Runs m C x) (hi : Runs m C i) :
    Runs m C (fun a => (x a).drop (i a)) :=
  (hx.take_drop hi).2

@[nc] theorem head? (hx : Runs m C x) :
    Runs m C (fun a => (x a).head?) := by
  apply of_encode
  refine ((hx.length.eq (const 0)).ite (const 0) (hx.take (const 1)).data.succ).congr
    (Eventually.of_forall fun a => ?_)
  cases x a with
  | nil => rfl
  | cons b l =>
    rw [List.length_cons, ite_eq_right (Nat.succ_ne_zero _), List.head?_cons, code_some]
    exact congrArg Nat.succ (dataBits_singleton b)

@[nc] theorem getElem?_list (hx : Runs m C x) (hi : Runs m C i) :
    Runs m C (fun a => (x a)[i a]?) :=
  (hx.drop hi).head?.congr (Eventually.of_forall fun _ => List.head?_drop)

@[nc] theorem getElem_list (hx : Runs m C x) (hi : Runs m C i)
    {hb : ∀ a, i a < (x a).length} :
    Runs m C (fun a => (x a)[i a]'(hb a)) :=
  (hx.getElem?_list hi).of_some (Eventually.of_forall fun _ => List.getElem?_eq_getElem _)

@[nc] theorem getElem!_list [Inhabited β] (hx : Runs m C x) (hi : Runs m C i) :
    Runs m C (fun a => (x a)[i a]!) := by
  simp only [List.getElem!_eq_getElem?_getD]
  exact (hx.getElem?_list hi).getD (const _)

@[nc] theorem list_getD (hx : Runs m C x) (hi : Runs m C i)
    {d : α → β} (hd : Runs m C d) :
    Runs m C (fun a => (x a).getD (i a) (d a)) := by
  simp only [List.getD_eq_getElem?_getD]
  exact (hx.getElem?_list hi).getD hd

@[nc] theorem list_get (hx : Runs m C x)
    {j : ∀ a, Fin (x a).length} (hj : Runs m C (fun a => (j a).val)) :
    Runs m C (fun a => (x a).get (j a)) := by
  simp only [List.get_eq_getElem]
  exact hx.getElem_list hj

@[nc] theorem getElem_fin_list (hx : Runs m C x)
    {n : α → ℕ} {j : ∀ a, Fin (n a)} (hj : Runs m C (fun a => (j a).val))
    {hb : ∀ a, (j a).val < (x a).length} :
    Runs m C (fun a => (x a)[j a]'(hb a)) :=
  hx.getElem_list hj (hb := hb)

@[nc] theorem getElem?_fin_list (hx : Runs m C x)
    {n : α → ℕ} {j : ∀ a, Fin (n a)} (hj : Runs m C (fun a => (j a).val)) :
    Runs m C (fun a => (x a)[j a]?) :=
  hx.getElem?_list hj

/-! ### List construction -/

@[nc] theorem option_toList {o : α → Option β} (h : Runs m C o) :
    Runs m C (fun a => (o a).toList) := by
  apply h.option_cases
  · exact (const []).congr (C.mem_on.mono fun a (ha : o a = none) => by rw [ha]; rfl)
  · exact fun _ _ hv he => hv.singleton.congr (he.mono fun _ e => by rw [e]; rfl)

variable {len : α → ℕ}

-- Higher priority than general flatMap rule.
@[nc 2000] theorem flatMap_range (hl : Runs m C len) (bl : C.Poly len)
    {f : α → ℕ → List β} (hf : Each m C len f) :
    Runs m C (fun a => (List.range (len a)).flatMap (f a)) := by
  simp only [List.flatMap_def]
  exact hl.fold bl hf _ (· ++ ·) (fun _ => List.flatten_singleton)
    (fun _ _ => List.flatten_append) append linearSize_append

/-- Assemble a polynomial-length list. -/
@[nc 2000] theorem list (hl : Runs m C len) (bl : C.Poly len)
    {f : α → ℕ → β} (hf : Each m C len f) :
    Runs m C (fun a => (List.range (len a)).map (f a)) :=
  (hl.flatMap_range bl (f := fun a j => [f a j])
    (fun e _ hi hil => (hf e hi hil).singleton)).congr (Eventually.of_forall fun _ =>
      (List.flatMap_map _ (fun z => [z]) _).symm.trans (List.flatMap_singleton' _))

omit [Encode β] in
private theorem repr_chunks (xs : List β) :
    (List.range xs.length).flatMap (fun j => xs[j]?.toList) = xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons,
      List.flatMap_map, List.getElem?_cons_zero]
    simp only [List.getElem?_cons_succ, ih]
    rfl

/-- Suffices to compute length and give indexed access. -/
theorem of_index (hl : Runs m C (fun a => (x a).length))
    (bl : C.Poly (fun a => (x a).length))
    (h : Each m C (fun a => (x a).length) (fun a j => (x a)[j]?)) :
    Runs m C x :=
  (hl.flatMap_range bl (f := fun a j => (x a)[j]?.toList)
    (fun e _ hi hil => (h e hi hil).option_toList)).congr
      (Eventually.of_forall fun _ => repr_chunks _)

theorem of_index_fin (hl : Runs m C (fun a => (x a).length))
    (bl : C.Poly (fun a => (x a).length))
    (h : ∀ {δ : Type u} {D : Ctx δ} {p}, Ext C D p →
      ∀ j : ∀ a, Fin (x (p a)).length,
      Runs .nc D (fun a => (j a).val) → Runs m D (fun a => (x (p a)).get (j a))) :
    Runs m C x := by
  apply of_index hl bl
  intro δ D p e i hi hil
  let s := {a | i a < (x (p a)).length}
  apply of_subtype (s := s) hil
  refine (h (e.trans (Ext.pull D Subtype.val)) (fun a : s => ⟨i a.val, a.property⟩)
    (hi.pull _)).mk_some.congr
    (Eventually.of_forall fun _ => ?_)
  exact (List.getElem?_eq_getElem _).symm

@[nc] theorem ofFn (hl : Runs m C len) (bl : C.Poly len)
    {f : ∀ a, Fin (len a) → β}
    (hf : ∀ {δ : Type u} {D : Ctx δ} {p}, Ext C D p →
      ∀ j : ∀ a, Fin (len (p a)),
      Runs .nc D (fun a => (j a).val) → Runs m D (fun a => f (p a) (j a))) :
    Runs m C (fun a => List.ofFn (f a)) := by
  apply of_index_fin
  · simp only [List.length_ofFn]; exact hl
  · simp only [List.length_ofFn]; exact bl
  intro δ D p e j hj
  simp only [List.get_eq_getElem, List.getElem_ofFn]
  exact hf e _ hj

@[nc 2000] theorem ofFn_fixed {k : ℕ} {f : α → Fin k → β}
    (hf : ∀ j, Runs m C (fun a => f a j)) :
    Runs m C (fun a => List.ofFn (f a)) := by
  apply ofFn (const k) (.const _)
  intro δ D p e j hj
  have hj' : Runs m D j := hj.up
  exact hj'.finite_bind (g := fun a => f (p a)) (fun i => (hf i).lift e)

@[nc] theorem range (hl : Runs m C len) (bl : C.Poly len) :
    Runs m C (fun a => List.range (len a)) := by
  simpa only [List.map_id] using hl.list bl (f := fun _ => id) (fun _ _ hi _ => hi.up)

/-- List form of `Runs.fold`. -/
theorem list_fold (hx : Runs m C x)
    (agg : List β → β) (op : β → β → β)
    (hsingle : ∀ b, agg [b] = b)
    (happend : ∀ l k, agg (l ++ k) = op (agg l) (agg k))
    (hop : ∀ {δ : Type u} {D : Ctx δ} {x y},
      Runs .nc D x → Runs .nc D y → Runs .nc D (fun a => op (x a) (y a)))
    (hb : LinearSize op) :
    Runs m C (fun a => agg (x a)) := by
  refine (hx.length.fold hx.polyLength (f := fun a j => (x a)[j]?.getD (agg []))
    (fun e _ hi _ => ((hx.lift e).getElem?_list hi.up).getD (const _))
    agg op hsingle happend hop hb).congr (Eventually.of_forall fun _ => ?_)
  refine congrArg agg (List.ext_getElem ?_ ?_)
  · rw [List.length_map, List.length_range]
  · intro i _ hi
    rw [List.getElem_map, List.getElem_range, List.getElem?_eq_getElem hi]
    rfl

@[nc] theorem flatten {x : α → List (List β)} (hx : Runs m C x) :
    Runs m C (fun a => (x a).flatten) :=
  hx.list_fold _ (· ++ ·) (fun _ => List.flatten_singleton)
    (fun _ _ => List.flatten_append) append linearSize_append

@[nc] theorem sum_list_nat {x : α → List ℕ} (hx : Runs m C x) :
    Runs m C (fun a => (x a).sum) :=
  hx.list_fold _ (· + ·) (fun _ => List.sum_singleton)
    (fun _ _ => List.sum_append) add linearSize_add_nat

@[nc] theorem prod_list_nat {x : α → List ℕ} (hx : Runs m C x) :
    Runs m C (fun a => (x a).prod) :=
  hx.list_fold _ (· * ·) (fun _ => List.prod_singleton)
    (fun _ _ => List.prod_append) mul linearSize_mul_nat

@[nc] theorem sum_list_int {x : α → List ℤ} (hx : Runs m C x) :
    Runs m C (fun a => (x a).sum) :=
  hx.list_fold _ (· + ·) (fun _ => List.sum_singleton)
    (fun _ _ => List.sum_append) intAdd linearSize_add_int

@[nc] theorem prod_list_int {x : α → List ℤ} (hx : Runs m C x) :
    Runs m C (fun a => (x a).prod) :=
  hx.list_fold _ (· * ·) (fun _ => List.prod_singleton)
    (fun _ _ => List.prod_append) intMul linearSize_mul_int

/-! ### Further list operations -/

variable [Encode γ]

@[nc] theorem map (hx : Runs m C x) {f : α → β → γ}
    (hf : OnList m C x f) :
    Runs m C (fun a => (x a).map (f a)) := by
  apply of_index_fin
  · simp only [List.length_map]; exact hx.length
  · simp only [List.length_map]; exact hx.polyLength
  intro δ D p e j hj
  simp only [List.get_eq_getElem, List.getElem_map]
  exact hf e ((hx.lift e).getElem_list hj.up)
    (Eventually.of_forall fun _ => List.getElem_mem _)

@[nc] theorem flatMap (hx : Runs m C x) {f : α → β → List γ}
    (hf : OnList m C x f) :
    Runs m C (fun a => (x a).flatMap (f a)) := by
  simp only [List.flatMap_def]
  exact (hx.map hf).flatten

@[nc] theorem filterMap (hx : Runs m C x) {f : α → β → Option γ}
    (hf : OnList m C x f) :
    Runs m C (fun a => (x a).filterMap (f a)) := by
  simp only [List.filterMap_eq_flatMap_toList]
  apply hx.flatMap
  intro _ _ _ e _ hv h
  exact (hf e hv h).option_toList

variable {f : α → β → Bool} {b : α → β}

@[nc] theorem filter (hx : Runs m C x) (hf : OnList m C x f) :
    Runs m C (fun a => (x a).filter (f a)) := by
  simp only [← List.filterMap_eq_filter]
  apply hx.filterMap
  intro _ _ _ e _ hv h
  exact ((hf e hv h).eq (const true)).ite hv.mk_some (const none)

@[nc] theorem countP (hx : Runs m C x) (hf : OnList m C x f) :
    Runs m C (fun a => (x a).countP (f a)) := by
  simp only [List.countP_eq_length_filter]
  exact (hx.filter hf).length

@[nc] theorem count [BEq β] [LawfulBEq β] (hx : Runs m C x) (hb : Runs m C b) :
    Runs m C (fun a => (x a).count (b a)) := by
  simp only [List.count_eq_countP]
  apply hx.countP
  intro _ _ _ e _ hv _
  exact hv.beq (hb.lift e)

@[nc] theorem forall_mem_list (hx : Runs m C x) {p : α → β → Prop}
    (hp : OnList m C x p) :
    Runs m C (fun a => ∀ b ∈ x a, p a b) := by
  classical
  have hf : OnList m C x (fun a b => Decidable.decide (p a b)) := by
    intro _ _ _ e _ hv h
    exact (hp e hv h).decide
  exact ((hx.filter hf).eq hx).iff_congr (Eventually.of_forall fun _ => by
    simp only [List.filter_eq_self, decide_eq_true_eq])

@[nc] theorem exists_mem_list (hx : Runs m C x) {p : α → β → Prop}
    (hp : OnList m C x p) :
    Runs m C (fun a => ∃ b ∈ x a, p a b) := by
  have hn : OnList m C x (fun a b => ¬ p a b) := by
    intro _ _ _ e _ hv h
    exact (hp e hv h).not
  exact (hx.forall_mem_list hn).not.iff_congr (Eventually.of_forall fun _ => by simp)

@[nc] theorem mem_list (hb : Runs m C b) (hx : Runs m C x) :
    Runs m C (fun a => b a ∈ x a) := by
  refine (hx.exists_mem_list (p := fun a v => v = b a) ?_).iff_congr
    (Eventually.of_forall fun _ => by simp)
  intro _ _ _ e _ hv _
  exact hv.eq (hb.lift e)

@[nc] theorem contains [BEq β] [LawfulBEq β] (hx : Runs m C x) (hb : Runs m C b) :
    Runs m C (fun a => (x a).contains (b a)) := by
  apply of_true
  simp only [List.contains_iff_mem]
  exact hb.mem_list hx

@[nc] theorem all (hx : Runs m C x) (hf : OnList m C x f) :
    Runs m C (fun a => (x a).all (f a)) := by
  apply of_true
  simp only [List.all_eq_true]
  apply hx.forall_mem_list
  intro _ _ _ e _ hv h
  exact (hf e hv h).eq (const true)

@[nc] theorem any (hx : Runs m C x) (hf : OnList m C x f) :
    Runs m C (fun a => (x a).any (f a)) := by
  apply of_true
  simp only [List.any_eq_true]
  apply hx.exists_mem_list
  intro _ _ _ e _ hv h
  exact (hf e hv h).eq (const true)

@[nc] theorem find? (hx : Runs m C x) (hf : OnList m C x f) :
    Runs m C (fun a => (x a).find? (f a)) := by
  simp only [← List.head?_filter]
  exact (hx.filter hf).head?

@[nc] theorem findSome? (hx : Runs m C x) {f : α → β → Option γ}
    (hf : OnList m C x f) :
    Runs m C (fun a => (x a).findSome? (f a)) := by
  simp only [← List.head?_filterMap]
  exact (hx.filterMap hf).head?

@[nc] theorem getLast? (hx : Runs m C x) : Runs m C (fun a => (x a).getLast?) := by
  simp only [List.getLast?_eq_getElem?]
  exact hx.getElem?_list (hx.length.sub (const _))

@[nc] theorem reverse (hx : Runs m C x) : Runs m C (fun a => (x a).reverse) := by
  apply of_index_fin
  · simp only [List.length_reverse]; exact hx.length
  · simp only [List.length_reverse]; exact hx.polyLength
  intro _ _ _ e _ hj
  simp only [List.get_eq_getElem, List.getElem_reverse]
  exact (hx.lift e).getElem_list (((hx.length.lift e).sub (const 1)).sub hj.up)

@[nc] theorem set (hx : Runs m C x) (hi : Runs m C i) (hb : Runs m C b) :
    Runs m C (fun a => (x a).set (i a) (b a)) := by
  apply of_index_fin
  · simp only [List.length_set]; exact hx.length
  · simp only [List.length_set]; exact hx.polyLength
  intro _ _ _ e _ hj
  simp only [List.get_eq_getElem, List.getElem_set]
  exact ((hi.lift e).eq hj.up).ite (hb.lift e) ((hx.lift e).getElem_list hj.up)

@[nc] theorem zip (hx : Runs m C x) {y : α → List γ} (hy : Runs m C y) :
    Runs m C (fun a => (x a).zip (y a)) := by
  apply of_index_fin
  · simp only [List.length_zip]
    exact hx.length.minNat hy.length
  · simp only [List.length_zip]
    exact hx.polyLength.mono (Eventually.of_forall fun _ => min_le_left ..)
  intro _ _ _ e _ hj
  simp only [List.get_eq_getElem, List.getElem_zip]
  exact ((hx.lift e).getElem_list hj.up).pair ((hy.lift e).getElem_list hj.up)

@[nc] theorem zipIdx (hx : Runs m C x) (hi : Runs m C i) :
    Runs m C (fun a => (x a).zipIdx (i a)) := by
  apply of_index_fin
  · simp only [List.length_zipIdx]; exact hx.length
  · simp only [List.length_zipIdx]; exact hx.polyLength
  intro _ _ _ e _ hj
  simp only [List.get_eq_getElem, List.getElem_zipIdx]
  exact ((hx.lift e).getElem_list hj.up).pair ((hi.lift e).add hj.up)

@[nc] theorem replicate (hl : Runs m C len) (bl : C.Poly len) (hb : Runs m C b) :
    Runs m C (fun a => List.replicate (len a) (b a)) := by
  apply of_index_fin
  · simp only [List.length_replicate]; exact hl
  · simp only [List.length_replicate]; exact bl
  intro _ _ _ e _ _
  simp only [List.get_eq_getElem, List.getElem_replicate]
  exact hb.lift e

@[nc] theorem tail (hx : Runs m C x) : Runs m C (fun a => (x a).tail) :=
  (hx.drop (const 1)).congr (Eventually.of_forall fun a => by cases x a <;> rfl)

@[nc] theorem dropLast (hx : Runs m C x) : Runs m C (fun a => (x a).dropLast) := by
  simp only [List.dropLast_eq_take]
  exact hx.take (hx.length.sub (const _))

omit [Encode β] in
private theorem findIdx_le (xs : List β) (f : β → Bool) (k : ℕ) :
    xs.findIdx f ≤ k ↔ xs.length ≤ k ∨ (xs.take (k+1)).any f := by
  rw [List.any_eq_true, ← List.findIdx_lt_length, List.findIdx_take, List.length_take]
  have h : xs.findIdx f ≤ xs.length := List.findIdx_le_length
  omega

@[nc] theorem findIdx (hx : Runs m C x) (hf : OnList m C x f) :
    Runs m C (fun a => (x a).findIdx (f a)) := by
  apply of_le (hx.polyLength.mono (Eventually.of_forall fun _ => List.findIdx_le_length))
  intro _ _ _ e _ hi _
  simp only [findIdx_le]
  refine ((hx.length.lift e).le hi.up).or
    ((((hx.lift e).take hi.succ.up).any ?_).eq (const true))
  intro _ _ _ e' _ hv h
  exact hf (e.trans e') hv (h.mono fun _ => List.mem_of_mem_take)

@[nc] theorem idxOf [BEq β] [LawfulBEq β] (hx : Runs m C x) (hb : Runs m C b) :
    Runs m C (fun a => (x a).idxOf (b a)) := by
  simp only [List.idxOf]
  apply hx.findIdx
  intro _ _ _ e _ hv _
  exact hv.beq (hb.lift e)

@[nc] theorem takeWhile (hx : Runs m C x) (hf : OnList m C x f) :
    Runs m C (fun a => (x a).takeWhile (f a)) := by
  simp only [List.takeWhile_eq_take_findIdx_not]
  refine hx.take (hx.findIdx ?_)
  intro _ _ _ e _ hv h
  exact (hf e hv h).bool_not

@[nc] theorem dropWhile (hx : Runs m C x) (hf : OnList m C x f) :
    Runs m C (fun a => (x a).dropWhile (f a)) := by
  simp only [List.dropWhile_eq_drop_findIdx_not]
  refine hx.drop (hx.findIdx ?_)
  intro _ _ _ e _ hv h
  exact (hf e hv h).bool_not

end Runs

theorem OnList.apply [Encode γ] {x : α → List β} {f : α → β → γ}
    (h : OnList m C x f) {v} (hv : Runs m C v) (hv' : ∀ᶠ a in C.l, v a ∈ x a) :
    Runs m C (fun a => f a (v a)) :=
  h (Ext.refl C) hv hv'

/-! ### More bit-length bounds -/

theorem fieldWidth_cons (x : β) (l : List β) :
    fieldWidth (x::l) = ((code x).size + 1) + fieldWidth l := by
  rw [fieldWidth, List.map_cons, planeLen_cons]
  rfl

theorem size_code_of_mem {x : β} {l : List β} (h : x ∈ l) :
    (code x).size < (code l).size := by
  apply lt_of_lt_of_le _ (fieldWidth_le_size _)
  induction l with
  | nil => contradiction
  | cons b l ih =>
    rw [fieldWidth_cons]
    rcases List.mem_cons.mp h with rfl|h
    · omega
    · exact (ih h).trans_le (Nat.le_add_left ..)

theorem size_code_list_le {l : List β} {w : ℕ} (h : ∀ x ∈ l, (code x).size ≤ w) :
    (code l).size ≤ 2 * (l.length * (w+1)) := by
  have le : (code l).size ≤ 2 * fieldWidth l := size_packList _
  apply le.trans
  clear le
  apply Nat.mul_le_mul_left
  induction l with
  | nil => exact Nat.zero_le _
  | cons b l ih =>
    rw [fieldWidth_cons, List.length_cons, Nat.succ_mul, add_comm (_ * _)]
    exact Nat.add_le_add (Nat.succ_le_succ (h b (.head _))) (ih fun x hx => h x (.tail _ hx))

theorem Ctx.small_list {x : α → List β} {w : α → ℕ} (bw : C.Poly w)
    (bl : C.Poly (fun a => (x a).length))
    (h : ∀ᶠ a in C.l, ∀ v ∈ x a, (code v).size ≤ w a) :
    C.Small x :=
  ((IsPoly.const _).mul (bl.mul bw.succ)).mono (h.mono fun _ => size_code_list_le)

end OAI.MathematicalPhysics.NewtonianGravity.NC
