module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Computation.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Computation.Orac

/-!
# Primitive recursiveness

Rules for the `primrec` (or `orac`) tactic. Includes integer and rational arithmetic.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Computation.Extensions

set_option autoImplicit false

public section
open scoped Orac

attribute [orac_bridge] Primrec.comp PrimrecPred.comp

attribute [orac_rule] Primrec.id Primrec.const Primrec.pair
  PrimrecPred.and PrimrecPred.or PrimrecPred.not PrimrecPred.decide
  Primrec.ite Primrec.cond

attribute [orac_atom] Primrec.fst Primrec.snd Primrec.encode Primrec.decode
  Primrec.eq Primrec.unpair Primrec₂.natPair
  Primrec.nat_add Primrec.nat_le

attribute [orac_atom]
  Primrec.succ Primrec.pred Primrec.nat_sub Primrec.nat_mul Primrec.nat_lt
  Primrec.nat_min Primrec.nat_max Primrec.nat_div Primrec.nat_mod Primrec.nat_div2
  Primrec.nat_dvd Primrec.nat_gcd Primrec.nat_coprime Primrec.int_natAbs
  Primrec.not Primrec.and Primrec.or
  Primrec.sumInl Primrec.sumInr
  Primrec.option_some Primrec.option_getD Primrec.option_isSome Primrec.optionToList
  Primrec.list_cons Primrec.list_append Primrec.list_reverse Primrec.list_head?
  Primrec.list_tail Primrec.list_length Primrec.list_getElem? Primrec.list_flatten
  Primrec.list_range Primrec.list_drop Primrec.list_take Primrec.list_set
  Primrec.fin_val Primrec.decode₂ Primrec.ofNat
attribute [orac_rule]
  Primrec.sumCasesOn Primrec.nat_casesOn Primrec.nat_iterate Primrec.nat_findGreatest
  Primrec.option_casesOn Primrec.option_bind Primrec.option_map
  Primrec.list_map Primrec.list_flatMap Primrec.listFilterMap Primrec.list_findIdx

variable {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]

namespace PrimrecPred
open Extensions
variable {p q : α → Prop}

@[orac_rule] theorem const (p : Prop) : PrimrecPred (fun _ : α => p) := by
  classical
  exact ⟨fun _ => inferInstance, .const (decide p)⟩

@[orac_rule] theorem imp (hp : PrimrecPred p) (hq : PrimrecPred q) :
    PrimrecPred (fun a => p a → q a) :=
  (hp.not.or hq).of_eq fun _ => imp_iff_not_or.symm

@[orac_rule] theorem iff (hp : PrimrecPred p) (hq : PrimrecPred q) :
    PrimrecPred (fun a => p a ↔ q a) :=
  ((hp.imp hq).and (hq.imp hp)).of_eq fun _ => iff_iff_implies_and_implies.symm

@[orac_rule] theorem exists_mem {l : α → List β} {r : α → β → Prop}
    (hl : Primrec l) (hr : PrimrecRel r) :
    PrimrecPred (fun a => ∃ b ∈ l a, r a b) :=
  hr.swap.exists_mem_list.comp hl .id

@[orac_rule] theorem exists_lt₂ {f : α → ℕ} {r : α → ℕ → Prop}
    (hf : Primrec f) (hr : PrimrecRel r) :
    PrimrecPred (fun a => ∃ n < f a, r a n) := by
  simpa using exists_mem (Primrec.list_range.comp hf) hr

@[orac_rule] theorem exists_le₂ {f : α → ℕ} {r : α → ℕ → Prop}
    (hf : Primrec f) (hr : PrimrecRel r) :
    PrimrecPred (fun a => ∃ n ≤ f a, r a n) := by
  simpa only [Nat.lt_succ_iff] using exists_lt₂ (Primrec.succ.comp hf) hr

@[orac_rule] theorem forall_mem {l : α → List β} {r : α → β → Prop}
    (hl : Primrec l) (hr : PrimrecRel r) :
    PrimrecPred (fun a => ∀ b ∈ l a, r a b) :=
  hr.swap.forall_mem_list.comp hl .id

@[orac_rule] theorem forall_lt₂ {f : α → ℕ} {r : α → ℕ → Prop}
    (hf : Primrec f) (hr : PrimrecRel r) :
    PrimrecPred (fun a => ∀ n < f a, r a n) := by
  simpa using forall_mem (Primrec.list_range.comp hf) hr

@[orac_rule] theorem forall_le₂ {f : α → ℕ} {r : α → ℕ → Prop}
    (hf : Primrec f) (hr : PrimrecRel r) :
    PrimrecPred (fun a => ∀ n ≤ f a, r a n) := by
  simpa only [Nat.lt_succ_iff] using forall_lt₂ (Primrec.succ.comp hf) hr

end PrimrecPred

namespace Primrec
open _root_.Primrec

@[orac_atom] theorem ne : PrimrecRel (@Ne α) := Primrec.eq.not

@[orac_atom] theorem list_mem : PrimrecRel fun (x : α) (l : List α) => x ∈ l := by
  refine PrimrecRel.of_eq (r := fun x l => ∃ y ∈ l, x = y) ?_ (by simp)
  primrec

@[orac_atom] theorem list_getD₃ :
    Primrec (fun x : List α × ℕ × α => x.1.getD x.2.1 x.2.2) := by
  simp only [List.getD_eq_getElem?_getD]
  primrec

@[orac_rule] theorem list_filter {l : α → List β} {p : α → β → Bool}
    (hl : Primrec l) (hp : Primrec₂ p) :
    Primrec fun x => (l x).filter (p x) := by
  simp only [← List.filterMap_eq_filter, Option.guard]
  primrec [hl, hp]

@[orac_rule] theorem list_foldl' {f : α → List β} {g : α → γ} {h : α → γ → β → γ}
    (hf : Primrec f) (hg : Primrec g) (hh : Primrec₂ fun a (p : γ × β) => h a p.1 p.2) :
    Primrec fun a => (f a).foldl (h a) (g a) :=
  list_foldl hf hg hh

@[orac_rule] theorem list_foldr' {f : α → List β} {g : α → γ} {h : α → β → γ → γ}
    (hf : Primrec f) (hg : Primrec g) (hh : Primrec₂ fun a (p : β × γ) => h a p.1 p.2) :
    Primrec fun a => (f a).foldr (h a) (g a) :=
  list_foldr hf hg hh

@[orac_rule] theorem nat_rec₂ {f : α → ℕ} {g : α → β} {h : α → ℕ → β → β}
    (hf : Primrec f) (hg : Primrec g) (hh : Primrec₂ fun a (p : ℕ × β) => h a p.1 p.2) :
    Primrec fun a => Nat.rec (motive := fun _ => β) (g a) (h a) (f a) :=
  nat_rec' hf hg hh

@[orac_atom] theorem nat_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.mp Nat.Primrec.pow

@[orac_rule] theorem prod_fst {f : α → β × γ} (hf : Primrec f) : Primrec (fun x => (f x).1) :=
  fst.comp hf

@[orac_rule] theorem prod_snd {f : α → β × γ} (hf : Primrec f) : Primrec (fun x => (f x).2) :=
  snd.comp hf

example (f : α → ℕ) (hf : Primrec f) :
    Primrec (fun x => (List.range (f x)).foldr (fun i j => j + i) 0) := by
  primrec [hf]

example (p : α → ℕ → ℕ → Prop) (hp : PrimrecRel (fun a (q : ℕ × ℕ) => p a q.1 q.2)) :
    PrimrecRel (fun a m => ∀ n ≤ m, ∃ k < n, p a m k) := by
  primrec [hp]

/-! ## Integers -/

open Encodable

@[orac_atom] theorem int_natCast : Primrec (fun n : ℕ => (n : ℤ)) := by
  rw [← encode_iff]
  change Primrec (fun n => 2 * n)
  primrec

@[orac_atom] theorem int_negSucc : Primrec Int.negSucc := by
  rw [← encode_iff]
  change Primrec (fun n => 2 * n + 1)
  primrec

@[orac_atom] theorem int_ofNat : Primrec Int.ofNat := int_natCast

private def zcases {δ : Type*} (z : ℤ) (p n : ℕ → δ) : δ := z.casesOn p n
private def ncases {δ : Type*} (k : ℕ) (z : δ) (s : ℕ → δ) : δ := k.casesOn z s

@[local orac_rule] private theorem zcases_rule {f : α → ℤ} {p n : α → ℕ → β}
    (hf : Primrec f) (hp : Primrec₂ p) (hn : Primrec₂ n) :
    Primrec fun x => zcases (f x) (p x) (n x) := by
  refine Primrec.of_eq (f := fun x =>
    if encode (f x) % 2 = 0 then p x (encode (f x) / 2) else n x (encode (f x) / 2))
    (by primrec [hf, hp, hn]) ?_
  intro x
  cases f x with
  | ofNat k =>
    change (if 2 * k % 2 = 0 then p x (2 * k / 2) else _) = p x k
    rw [ite_eq_left (by omega), show 2 * k / 2 = k by omega]
  | negSucc k =>
    change (if (2 * k + 1) % 2 = 0 then _ else n x ((2 * k + 1) / 2)) = n x k
    rw [ite_eq_right (by omega), show (2 * k + 1) / 2 = k by omega]

@[local orac_rule] private theorem ncases_rule {f : α → ℕ} {z : α → β} {s : α → ℕ → β}
    (hf : Primrec f) (hz : Primrec z) (hs : Primrec₂ s) :
    Primrec fun x => ncases (f x) (z x) (s x) :=
  nat_casesOn hf hz hs

@[orac_atom] theorem int_negOfNat : Primrec Int.negOfNat := by
  refine Primrec.of_eq (f := fun k => ncases k 0 Int.negSucc)
    (by primrec) ?_
  rintro (_ | _) <;> rfl

@[orac_atom] theorem int_neg : Primrec ((-·) : ℤ → ℤ) := by
  refine Primrec.of_eq (f := fun z => zcases z Int.negOfNat (fun n => Int.ofNat (n + 1)))
    (by primrec) ?_
  rintro (_ | _) <;> rfl

@[orac_atom] theorem int_toNat : Primrec Int.toNat := by
  refine Primrec.of_eq (f := fun z => zcases z id (fun _ => 0))
    (by primrec) ?_
  rintro (_ | _) <;> rfl

@[orac_atom] theorem int_subNatNat : Primrec₂ Int.subNatNat := by
  refine Primrec₂.of_eq (f := fun m n => ncases (n - m) (Int.ofNat (m - n)) Int.negSucc)
    (by primrec) ?_
  intro m n; rw [Int.subNatNat]; cases n - m <;> rfl

@[orac_atom] theorem int_add : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ) := by
  refine Primrec₂.of_eq (f := fun a b => zcases a
    (fun m => zcases b (fun n => Int.ofNat (m + n)) (fun n => Int.subNatNat m (n + 1)))
    (fun m => zcases b (fun n => Int.subNatNat n (m + 1)) (fun n => Int.negSucc (m + n + 1))))
    (by primrec) ?_
  rintro (_ | _) (_ | _) <;> rfl

@[orac_atom] theorem int_mul : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ) := by
  refine Primrec₂.of_eq (f := fun a b => zcases a
    (fun m => zcases b (fun n => Int.ofNat (m * n)) (fun n => Int.negOfNat (m * (n + 1))))
    (fun m => zcases b (fun n => Int.negOfNat ((m + 1) * n)) (fun n => Int.ofNat ((m + 1) * (n + 1)))))
    (by primrec) ?_
  rintro (_ | _) (_ | _) <;> rfl

@[orac_atom] theorem int_sub : Primrec₂ ((· - ·) : ℤ → ℤ → ℤ) := by
  simp only [sub_eq_add_neg]
  primrec

@[orac_atom] theorem int_div : Primrec₂ ((· / ·) : ℤ → ℤ → ℤ) := by
  refine Primrec₂.of_eq (f := fun a b => zcases a
    (fun m => zcases b (fun n => Int.ofNat (m / n)) (fun n => -(Int.ofNat (m / (n + 1)))))
    (fun m => zcases b
      (fun k => ncases k 0 (fun n => Int.negSucc (m / (n + 1))))
      (fun n => Int.ofNat (m / (n + 1) + 1))))
    (by primrec) ?_
  rintro (_ | _) ((_ | _) | _) <;> rfl

@[orac_atom] theorem int_mod : Primrec₂ ((· % ·) : ℤ → ℤ → ℤ) := by
  simp only [Int.emod_def]
  primrec

@[orac_atom] theorem int_le : PrimrecRel ((· ≤ ·) : ℤ → ℤ → Prop) := by
  refine PrimrecRel.of_eq (r := fun a b => (a - b).toNat = 0)
    (by primrec) ?_
  intro a b
  omega

@[orac_atom] theorem int_lt : PrimrecRel ((· < ·) : ℤ → ℤ → Prop) := by
  refine PrimrecRel.of_eq (r := fun a b => ¬ b ≤ a)
    (by primrec) ?_
  intro a b
  exact not_le

@[orac_atom] theorem int_abs : Primrec ((|·|) : ℤ → ℤ) := by
  refine Primrec.of_eq (f := fun z => if 0 ≤ z then z else -z)
    (by primrec) ?_
  intro z
  split
  · exact (abs_of_nonneg ‹_›).symm
  · exact (abs_of_neg (not_le.mp ‹_›)).symm

@[orac_atom] theorem int_pow : Primrec₂ ((· ^ ·) : ℤ → ℕ → ℤ) := by
  refine Primrec₂.of_eq
    (f := fun z n => Nat.rec (motive := fun _ => ℤ) 1 (fun _ v => v * z) n)
    (by primrec) ?_
  intro z n; induction n <;> simp [pow_succ, *]

@[orac_atom] theorem int_min : Primrec₂ (@min ℤ _) := by
  change Primrec₂ fun x y : ℤ => min x y
  simp only [min_def]
  primrec

@[orac_atom] theorem int_max : Primrec₂ (@max ℤ _) := by
  change Primrec₂ fun x y : ℤ => max x y
  simp only [max_def]
  primrec

/-! ## Rationals -/

attribute [orac_atom] Computation.Randomness.primrec_rat_num Computation.Randomness.primrec_rat_den

theorem rat_iff {f : α → ℚ} :
    Primrec f ↔ (Primrec fun x => (f x).num) ∧ (Primrec fun x => (f x).den) :=
  ⟨fun h => ⟨Computation.Randomness.primrec_rat_num.comp h, Computation.Randomness.primrec_rat_den.comp h⟩,
   fun h => encode_iff.mp <| Primrec₂.natPair.comp (Primrec.encode.comp h.1) h.2⟩

@[orac_atom] theorem rat_intCast : Primrec (fun z : ℤ => (z : ℚ)) :=
  rat_iff.mpr ⟨Primrec.id, .const 1⟩

@[orac_atom] theorem rat_natCast : Primrec (fun z : ℕ => (z : ℚ)) :=
  rat_iff.mpr ⟨int_natCast, .const 1⟩

@[orac_atom] theorem rat_mkRat : Primrec₂ mkRat := by
  apply Primrec₂.mk
  rw [rat_iff]
  simp only [Rat.num_mkRat, Rat.den_mkRat]
  constructor <;> primrec

@[orac_atom] theorem rat_divInt : Primrec₂ Rat.divInt := by
  refine Primrec₂.of_eq (f := fun a b => zcases b (mkRat a) (fun n => mkRat (-a) (n + 1)))
    (by primrec) ?_
  intro a b; cases b <;> rfl

@[orac_atom] theorem rat_add : Primrec₂ ((· + ·) : ℚ → ℚ → ℚ) := by
  simp only [Rat.add_def, Rat.normalize_eq_mkRat]
  primrec

@[orac_atom] theorem rat_mul : Primrec₂ ((· * ·) : ℚ → ℚ → ℚ) := by
  simp only [Rat.mul_def, Rat.normalize_eq_mkRat]
  primrec

@[orac_atom] theorem rat_neg : Primrec ((-·) : ℚ → ℚ) := by
  rw [rat_iff]
  simp only [Rat.neg_num, Rat.neg_den]
  constructor <;> primrec

@[orac_atom] theorem rat_sub : Primrec₂ ((· - ·) : ℚ → ℚ → ℚ) := by
  simp only [sub_eq_add_neg]
  primrec

@[orac_atom] theorem rat_inv : Primrec ((·⁻¹) : ℚ → ℚ) := by
  simp only [Rat.inv_def]
  primrec

@[orac_atom] theorem rat_div : Primrec₂ ((· / ·) : ℚ → ℚ → ℚ) := by
  simp only [Rat.div_def]
  primrec

@[orac_atom] theorem rat_le : PrimrecRel ((· ≤ ·) : ℚ → ℚ → Prop) := by
  simp only [Rat.le_iff]
  primrec

@[orac_atom] theorem rat_lt : PrimrecRel ((· < ·) : ℚ → ℚ → Prop) := by
  simp only [← not_le]
  primrec

@[orac_atom] theorem rat_min : Primrec₂ (@min ℚ _) := by
  change Primrec₂ fun x y : ℚ => min x y
  simp only [min_def]
  primrec

@[orac_atom] theorem rat_max : Primrec₂ (@max ℚ _) := by
  change Primrec₂ fun x y : ℚ => max x y
  simp only [max_def]
  primrec

@[orac_atom] theorem rat_abs : Primrec ((|·|) : ℚ → ℚ) := by
  simp only [abs_eq_max_neg]
  primrec

@[orac_atom] theorem rat_pow : Primrec₂ ((· ^ ·) : ℚ → ℕ → ℚ) := by
  refine Primrec₂.of_eq
    (f := fun q n => Nat.rec (motive := fun _ => ℚ) 1 (fun _ v => v * q) n)
    (by primrec) ?_
  intro q n; induction n <;> simp [pow_succ, *]

@[orac_atom] theorem rat_zpow : Primrec₂ ((· ^ ·) : ℚ → ℤ → ℚ) := by
  refine Primrec₂.of_eq
    (f := fun q z => zcases z (fun n => q ^ n) (fun n => (q ^ (n + 1))⁻¹))
    (by primrec) ?_
  rintro q (_ | _) <;> simp [zcases]

@[orac_atom] theorem rat_floor : Primrec Rat.floor := by
  change Primrec (fun q : ℚ => q.floor)
  simp only [Rat.floor_def]
  primrec

end Primrec

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Computation.Extensions
