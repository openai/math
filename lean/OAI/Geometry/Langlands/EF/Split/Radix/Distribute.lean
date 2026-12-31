module

public import OAI.Geometry.Langlands.EF.Split.Hole
import OAI.Geometry.Langlands.EF.FS.FastSum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Order.Interval.Finset.Fin

/-!
# Distributing packets after a radix split

Part of the Euclidean flats proof. Within a block, each digit gets a piece of length
`M`. Either we can distribute the active packets without collision into these pieces,
or we mark the block bad and distribute nothing. The latter happens only when some
digit has more than `M` active packets (assuming the block sorted by digit).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.Geometry.Langlands.EF.Split

namespace Radix

open Finset

variable {ι A : Type} [Fintype ι] {d m M u w : ℕ}

section Bucket

variable (t : BitVec d)

/-- Extract digit's share of bag. -/
def bucket : Multiset (BitVec d × A) →+ Multiset A where
  toFun s := (s.filter fun p => p.1 = t).map Prod.snd
  map_zero' := by simp
  map_add' := by simp

@[simp] theorem bucket_one (x : BitVec d × A) :
    bucket t {x} = if x.1 = t then {x.2} else 0 := by
  simp [bucket, Multiset.filter_singleton]
  split <;> simp

theorem count_bucket [DecidableEq A] (s : Multiset (BitVec d × A)) (a : A) :
    (bucket t s).count a = s.count (t, a) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons p s ih =>
    obtain ⟨t',a'⟩ := p
    rw [← Multiset.singleton_add, map_add, bucket_one, Multiset.count_add,
      Multiset.count_add, ih]
    by_cases h : t' = t <;> simp [h, Ne.symm, Multiset.count_singleton]

theorem bucket_ext {x y : Multiset (BitVec d × A)}
    (h : ∀ t, bucket t x = bucket t y) : x = y := by
  classical
  apply Multiset.ext.mpr
  rintro ⟨t,a⟩
  rw [← count_bucket, ← count_bucket, h]

/-- Has digit t and is active. -/
def present (p : Bool × BitVec d × A) : Bool :=
  p.1 && same p.2.1 t

@[simp] theorem present_true (p : Bool × BitVec d × A) :
    present t p = true ↔ p.1 = true ∧ p.2.1 = t := by
  simp [present]

theorem bucket_bag (x : Row ι (BitVec d × A)) :
    bucket t (bag x) = bag (fun i => (present t (x i), (x i).2.2)) := by
  rw [bag_sum, bag_sum, map_sum]
  refine sum_congr rfl fun i _ => ?_
  cases h : (x i).1 <;> simp [h]

theorem card_bucket_bag (x : Row ι (BitVec d × A)) :
    (bucket t (bag x)).card = #{i | present t (x i) = true} := by
  rw [bucket_bag, card_bag, Fintype.card_subtype]

@[tv_rule] theorem tc_present [Bits A] : TC (2 + 4 * d) (present t (A := A)) := by
  unfold present
  tvolume
  simp

end Bucket

section Stamp

variable {κ H : Type} [Fintype κ]

/-- Inactive payloads are constrained too. -/
def Clean (a : A) (y : Row κ A) : Prop :=
  ∀ j, (y j).1 = false → (y j).2 = a

def stamp (e : κ → H) (y : Row κ A) : Row κ (H × A) :=
  fun j => ((y j).1, e j, (y j).2)

theorem nodup_stamp {e : κ → H} (he : Function.Injective e) (y : Row κ A) :
    (bag (stamp e y)).Nodup :=
  (nodup_bag _).mpr fun _ _ _ _ eq => he (congrArg Prod.fst eq)

theorem stamp_unique {a : A} {e : κ → H} (he : Function.Injective e)
    {y z : Row κ A} (hy : Clean a y) (hz : Clean a z)
    (h : bag (stamp e y) = bag (stamp e z)) : y = z := by
  funext j
  have look (w : Row κ A) b :
      (e j, b) ∈ bag (stamp e w) ↔ (w j).1 = true ∧ (w j).2 = b := by
    simp [mem_bag, stamp, he.eq_iff]
  have hb b := look y b
  simp_rw [h, look] at hb
  cases hj : (y j).1 with
  | true =>
    obtain ⟨h1,h2⟩ := (hb _).mpr ⟨hj,rfl⟩
    exact Prod.ext (hj.trans h1.symm) h2.symm
  | false =>
    have hk : (z j).1 = false := by simpa [hj] using hb (z j).2
    exact Prod.ext (hj.trans hk.symm) ((hy j hj).trans (hz j hk).symm)

theorem stamp_exists (a : A) (e : κ → H) (x : Row ι (H × A)) (f : ι → κ)
    (hf : ∀ i, (x i).1 = true → (x i).2.1 = e (f i))
    (hin : ∀ i, (x i).1 = true → ∀ j, (x j).1 = true → f i = f j → i = j) :
    ∃ y, Clean a y ∧ bag (stamp e y) = bag x := by
  have h (k : κ) : ∃ z : Bool × A, (z.1 = false → z.2 = a) ∧
      (z.1 = true → ∃ i, (x i).1 = true ∧ f i = k) ∧
      ∀ i, (x i).1 = true → f i = k → z.1 = true ∧ (x i).2 = (e k, z.2) := by
    by_cases hk : ∃ i, (x i).1 = true ∧ f i = k
    · obtain ⟨i,hi,rfl⟩ := hk
      refine ⟨(true,(x i).2.2), by simp, fun _ => ⟨i,hi,rfl⟩, fun j hj e => ?_⟩
      obtain rfl := hin j hj i hi e
      exact ⟨rfl, Prod.ext (hf j hj) rfl⟩
    · exact ⟨(false,a), fun _ => rfl, by simp, fun i hi e => (hk ⟨i,hi,e⟩).elim⟩
  choose y hy hl hr using h
  refine ⟨y, hy, Eq.symm ((bag_eq_iff ..).mpr ?_)⟩
  let g (i : {i // (x i).1 = true}) : {k // (stamp e y k).1 = true} :=
    ⟨f i.val, (hr _ _ i.property rfl).1⟩
  refine ⟨Equiv.ofBijective g ?_, fun i => (hr _ _ i.property rfl).2⟩
  constructor
  · intro i j h
    exact Subtype.ext (hin _ i.property _ j.property (congrArg Subtype.val h))
  · intro k
    obtain ⟨i,hi,he⟩ := hl _ k.property
    exact ⟨⟨i,hi⟩, Subtype.ext he⟩

theorem tv_clean [Bits A] (a : A) :
    TV (Fintype.card κ * (4 * width A)) (fun y : Row κ A => iv (Clean a y)) := by
  have e (v : Bool) (t : A) : (v = false → t = a) ↔ (bif v then a else t) = a := by
    cases v <;> simp
  unfold Clean
  simp_rw [e, iv_forall]
  tvolume
  simp [FS.sum_const]
  exact le_of_eq (by ring)

end Stamp

abbrev Block (m d : ℕ) (A : Type) := Row (Fin m) (BitVec d × A)

/-- Interval property on the active digits. -/
def Grouped (x : Block m d A) : Prop :=
  ∀ t (i j k : Fin m), i ≤ j → j ≤ k →
    present t (x i) = true → present t (x k) = true → present t (x j) = true

/-- Digit overload test (on grouped blocks). -/
def bad (M : ℕ) (x : Block m d A) : Bool :=
  !every (fun i : {i : Fin m // i.val + M < m} =>
    let j : Fin m := ⟨_, i.property⟩
    !((x i.val).1 && (x j).1 && same (x j).2.1 (x i.val).2.1))

theorem bad_true (x : Block m d A) :
    bad M x = true ↔ ∃ (t : BitVec d) (i j : Fin m), i.val + M = j.val ∧
      present t (x i) = true ∧ present t (x j) = true := by
  rw [bad, Bool.not_eq_true', ← Bool.not_eq_true, every_eq_true, not_forall]
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true, Bool.not_eq_false,
    Bool.and_eq_true, same_eq_true, present_true]
  constructor
  · rintro ⟨i, ⟨hi,hj⟩, he⟩
    exact ⟨_, i.val, ⟨_,i.property⟩, rfl, ⟨hi,rfl⟩, hj, he⟩
  · rintro ⟨_, i, ⟨_,hj⟩, rfl, ⟨hi,rfl⟩, hj', he⟩
    exact ⟨⟨i,hj⟩, ⟨hi,hj'⟩, he⟩

theorem Grouped.overload {x : Block m d A} (h : Grouped x) (hb : bad M x = true) :
    ∃ t, M < (bucket t (bag x)).card := by
  obtain ⟨t, i, j, he, hi, hj⟩ := (bad_true x).mp hb
  refine ⟨t, ?_⟩
  rw [card_bucket_bag]
  refine lt_of_lt_of_le (show M < #(Icc i j) by rw [Fin.card_Icc]; omega) (card_le_card ?_)
  intro k hk
  obtain ⟨h1,h2⟩ := mem_Icc.mp hk
  exact mem_filter.mpr ⟨mem_univ _, h t i k j h1 h2 hi hj⟩

theorem Grouped.noCollision {x : Block m d A} (h : Grouped x) (hb : bad M x = false)
    {t : BitVec d} {i j : Fin m} (hi : present t (x i) = true) (hj : present t (x j) = true)
    (he : i.val % M = j.val % M) : i = j := by
  have hh (p q) (hp : present t (x p) = true) (hq : present t (x q) = true) :
      q.val < p.val + M := by
    by_contra! hn
    rw [← Bool.not_eq_true, bad_true] at hb
    let k : Fin m := ⟨p.val + M, hn.trans_lt q.isLt⟩
    exact hb ⟨t, p, k, rfl, hp, h t p k q (by simp [k, Fin.le_def]) hn hp hq⟩
  have := hh i j hi hj
  have := hh j i hj hi
  exact Fin.ext (Nat.ModEq.eq_of_abs_lt he (by rw [abs_lt]; omega))

theorem tc_bad [Bits A] (hm : 1 ≤ m) (hw : 1 + d ≤ w) (M : ℕ) :
    TC (10 * m * w) (bad M : Block m d A → Bool) := by
  unfold bad
  -- Eliminate the static let.
  dsimp only
  tvolume
  have hc : Fintype.card {i : Fin m // i.val + M < m} ≤ m :=
    (Fintype.card_subtype_le _).trans (by simp)
  simp [FS.sum_const]
  generalize Fintype.card {i : Fin m // i.val + M < m} = r at hc ⊢
  linear_combination (norm := (ring_nf; omega)) (8+4*d)*hc + 2*hm + 10*m*hw

section Route

variable [NeZero M] (e : Fin M ↪ BitVec u) (a : A)

abbrev Pieces (M d : ℕ) (A : Type) := Row (BitVec d × Fin M) A

def addr (j : BitVec d × Fin M) := (j.1, e j.2)

omit [NeZero M] in
theorem addr_inj : Function.Injective (addr (d := d) e) :=
  fun _ _ h => by simpa [addr, Prod.ext_iff] using h

def send (x : Block m d A) : Row (Fin m) ((BitVec d × BitVec u) × A) :=
  let b := !(bad M x)
  fun i => (b && (x i).1, ((x i).2.1, e (Fin.ofNat M i.val)), (x i).2.2)

/-- Predicate distributing good packets into their digit pieces. -/
def Route (x : Block m d A) (y : Pieces M d A) : Prop :=
  Clean a y ∧ bag (stamp (addr e) y) = bag (send e x)

theorem route_unique {x : Block m d A} {y z : Pieces M d A}
    (hy : Route e a x y) (hz : Route e a x z) : y = z :=
  stamp_unique (addr_inj e) hy.1 hz.1 (hy.2.trans hz.2.symm)

theorem route_exists {x : Block m d A} (h : Grouped x) :
    ∃ y, Route e a x y := by
  apply stamp_exists a (addr e) _ (fun i => ((x i).2.1, Fin.ofNat M i.val)) (fun _ _ => rfl)
  simp only [send, Bool.and_eq_true, Bool.not_eq_true', Prod.mk.injEq]
  rintro i ⟨hb,hi⟩ j ⟨_,hj⟩ ⟨he,he'⟩
  apply h.noCollision hb (t := (x j).2.1) (by simpa [hi]) (by simp [hj])
  exact congrArg Fin.val he'

omit [NeZero M] in
theorem bucket_labelled (t : BitVec d) (y : Row (BitVec d × ι) A) :
    bucket t (bag (fun p => ((y p).1, p.1, (y p).2))) = bag (fun i => y (t,i)) := by
  rw [bucket_bag, ← bag_slice_fst]
  congr 1
  funext p
  exact Prod.ext (Bool.eq_iff_iff.mpr (by simp [slice])) rfl

theorem piece_bag {x : Block m d A} {y : Pieces M d A}
    (hy : Route e a x y) (t : BitVec d) :
    bag (fun j => y (t,j)) = if bad M x then 0 else bucket t (bag x) := by
  rw [← bucket_labelled]
  let f (p : (BitVec d × BitVec u) × A) := (p.1.1, p.2)
  erw [bag_map (stamp (addr e) y) f, hy.2, ← bag_map]
  change bucket t (bag (fun i => (!(bad M x) && (x i).1, (x i).2))) = _
  cases bad M x
  · simp
  · simp [bag_sum]

end Route

/-- Lay out a row in longer space. -/
def layout (a : A) (m : ℕ) (x : Row ι A) :=
  resize a m (fun j => x ((Fintype.equivFin ι).symm j))

@[tv_rule]
theorem tc_layout [Bits A] (a : A) (m : ℕ) : TC 0 (layout (ι := ι) a m) := by
  unfold layout
  tvolume
  simp

theorem bag_layout (a : A) (hm : Fintype.card ι ≤ m) (x : Row ι A) :
    bag (layout a m x) = bag x := by
  rw [layout, bag_resize_of_le _ hm, bag_equiv]

variable [Bits A] [NeZero M] (e : Fin M ↪ BitVec u) (a : A)

/-- Route each block with one tag hole. -/
theorem can_route (C : Compactor)
    (hw : 1 + d + width A + 2 * u ≤ w)
    (hM : 2 ^ d * M ≤ 2 ^ u) :
    Can u w 1 ((4 * C.c + 25) * 2 ^ u * w)
      (fun z : Block (2^u) d A × Pieces M d A => Route e a z.1 z.2) := by
  have hm : 1 ≤ 2 ^ u := Nat.one_le_pow _ _ (by decide)
  have hw1 : 1 + d ≤ w := by omega
  have hw2 : width A ≤ w := by omega
  have hw0 : 1 ≤ w := by omega
  have hcard : Fintype.card (BitVec d × Fin M) ≤ 2 ^ u := by simpa [card_word]
  let X := Block (2^u) d A × Pieces M d A
  have tf : TC (14 * 2^u * w) (fun z : X =>
      (layout ((0,0),a) (2^u) (stamp (addr e) z.2), send e z.1)) := by
    unfold stamp send
    tvolume [tc_bad (A := A) hm hw1 M]
    simp [FS.sum_const]
    linear_combination 2*hm + 4*2^u*hw0
  have hcl : Can u w 0 (Fintype.card (BitVec d × Fin M) * (4 * width A))
      (fun z : X => Clean a z.2) :=
    .basic ((tv_clean a).rewire .snd)
  refine Can.monoV ((hcl.restrict.both ((Hole.active (w := w) C ?_).comp tf)).congrD ?_ ?_) ?_
  · simp; omega
  · intro z _
    rw [bag_layout _ hcard]
    exact nodup_stamp (addr_inj e) _
  · intro z _
    rw [bag_layout _ hcard]
    rfl
  · linear_combination (4*width A)*hcard + (4*2^u)*hw2

end Radix

end OAI.Geometry.Langlands.EF.Split
