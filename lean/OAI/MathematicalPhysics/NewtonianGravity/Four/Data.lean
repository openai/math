module

public import OAI.MathematicalPhysics.NewtonianGravity.Four.Discrete
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Rat.Floor

/-!
# Computability for common data types

This file develops the elementary theory for lists (including finite tables),
finite sets and integer and rational arithmetic. We give both the `Disc` instances
and a number of operations usable with the `effective` tactic.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Four
public noncomputable section

variable {α β γ : Type} [Rep α] [Rep β] [Rep γ] {o : Oracle}

/-!
## Lists

Our list representation works for arbitrary represented elements, via length
and optional element lookup. This makes individual accesses straightforward.
We can recurse thanks to `Comp.linear_rec`.

For discreteness of lists with discrete elements we use the standard encoding of lists of
naturals. We also give discreteness of finite tables (functions with finite discrete domain
and discrete codomain).
-/

namespace Comp

/-! ### Length and elementwise access -/

private theorem list_presents :
    Presents (fun l : List α => (l.length, fun i : ℕ => l[i]?)) :=
  Presents.via _

@[effective] theorem list_length : Comp o (@List.length α) :=
  list_presents.comp.lift.fst

@[effective] theorem list_getElem? : Comp o (getElem? : List α → ℕ → Option α) :=
  list_presents.comp.lift.snd

@[effective] theorem list_getElem {f : α → List β} {i : α → ℕ}
    {h : ∀ x, i x < (f x).length}
    (hf : Comp o f) (hi : Comp o i) :
    Comp o (fun x => (f x)[i x]'(h x)) := by
  apply via_some
  simp only [← List.getElem?_eq_getElem]
  effective

theorem list_of_length_getElem? {f : α → List β}
    (hl : Comp o (fun x => (f x).length)) (hg : Comp o (fun x (i : ℕ) => (f x)[i]?)) :
    Comp o f :=
  list_presents.pull (hl.pair' hg)

theorem list_of_length_get {f : α → List β}
    (hl : Comp o (fun x => (f x).length))
    (hg : Comp o (fun z : {z : α × ℕ // z.2 < (f z.1).length} => (f z.val.1)[z.val.2]'z.2)) :
    Comp o f := by
  let g := fun z : {z : α × ℕ // z.2 < (f z.1).length} => (f z.val.1)[z.val.2]'z.2
  have : Comp o g := hg
  refine list_of_length_getElem? hl ?_
  refine implement
    (fun x i => if h : i < (f x).length then some (g ⟨(x, i), h⟩) else none)
    (by effective) ?_
  funext x i
  split
  · rename_i h
    exact (List.getElem?_eq_getElem h).symm
  · rename_i h
    exact (List.getElem?_eq_none (Nat.le_of_not_gt h)).symm

@[effective] theorem list_nil : Comp o (@List.nil α) := by
  apply list_presents.value_iff.mpr
  simp only [List.length_nil, List.getElem?_nil]
  effective

@[effective] theorem list_cons : Comp o (@List.cons α) := by
  apply curry
  apply list_presents.pull
  simp only [List.length_cons, List.getElem?_cons]
  effective

@[effective] theorem list_tail : Comp o (@List.tail α) := by
  apply list_presents.pull
  simp only [List.length_tail, List.getElem?_tail]
  effective

@[effective] theorem list_head? : Comp o (@List.head? α) := by
  refine implement (fun l => l[(0 : ℕ)]?) (by effective) ?_
  exact funext fun _ => List.head?_eq_getElem?.symm

@[effective] theorem list_take : Comp o (@List.take α) := by
  apply curry
  apply list_presents.pull
  simp only [List.length_take, List.getElem?_take]
  effective

@[effective] theorem list_drop : Comp o (@List.drop α) := by
  apply curry
  apply list_presents.pull
  simp only [List.length_drop, List.getElem?_drop]
  effective

@[effective] theorem list_replicate : Comp o (@List.replicate α) := by
  apply curry
  apply list_presents.pull
  simp only [List.length_replicate, List.getElem?_replicate]
  effective

@[effective] theorem list_zip : Comp o (@List.zip α β) := by
  apply curry
  apply list_of_length_get
  · simp only [List.length_zip]
    effective
  · simp only [List.getElem_zip]
    effective

@[effective] theorem list_range : Comp o List.range := by
  apply list_of_length_get
  · simp only [List.length_range]
    effective
  · simp only [List.getElem_range]
    effective

/-! ### Recursion -/

@[effective] theorem list_rec : Comp o (@List.rec α (fun _ => β)) := by
  apply curry
  apply curry
  refine linear_rec (fun x => x.2.length = 0) (fun x => (x.1, x.2.tail))
    (fun x => x.2.length) (by effective) (by effective) ?_ ?_ ?_
  · rintro ⟨_, _ | _⟩ h
    · exact (h rfl).elim
    · exact Nat.lt_succ_self _
  · refine sub_val.fst.fst.congr ?_
    rintro ⟨⟨_, _ | _⟩, h⟩
    · rfl
    · cases h
  · refine implement
      (fun z =>
        let x := z.val.1
        x.2.head?.elim x.1.1 (fun a => x.1.2 a x.2.tail z.val.2))
      (by effective) ?_
    funext z
    rcases z with ⟨⟨⟨⟨b, f⟩, _ | ⟨a, l⟩⟩, y⟩, h, e⟩
    · exact (h rfl).elim
    · exact congrArg (f a l) e.symm

@[effective] theorem list_foldr : Comp o (@List.foldr α β) := by
  refine implement (fun f b l => List.rec b (fun a _ c => f a c) l) (by effective) ?_
  funext f b l
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (f a) ih

private theorem by_foldr {δ ε : Type} {s : δ → ε → ε} {b : ε} (f : List δ → ε)
    (h₀ : b = f []) (hs : ∀ x l, s x (f l) = f (x :: l)) (l) :
    l.foldr s b = f l := by
  induction l with
  | nil => exact h₀
  | cons _ _ ih => rw [List.foldr_cons, ih, hs]

@[effective] theorem list_map : Comp o (@List.map α β) := by
  refine implement (fun f l => l.foldr (fun a ys => f a :: ys) []) (by effective) ?_
  funext f l
  exact List.map_eq_foldr.symm

@[effective] theorem list_filter : Comp o (@List.filter α) := by
  refine implement (fun p l => l.foldr (fun a ys => if p a then a :: ys else ys) [])
    (by effective) ?_
  funext p l
  exact by_foldr (List.filter p) rfl (fun _ _ => List.filter_cons.symm) l

@[effective] theorem list_filterMap : Comp o (@List.filterMap α β) := by
  refine implement (fun f l => l.foldr (fun a ys => (f a).elim ys (fun b => b :: ys)) [])
    (by effective) ?_
  funext f l
  refine by_foldr (List.filterMap f) rfl (fun a l => ?_) l
  rw [List.filterMap_cons]
  cases f a <;> rfl

@[effective] theorem list_append : Comp o (HAppend.hAppend : List α → List α → List α) := by
  refine implement (fun l l' => l.foldr List.cons l') (by effective) ?_
  funext l l'
  exact by_foldr (fun l => l ++ l') rfl (fun _ _ => rfl) l

@[effective] theorem list_flatten : Comp o (@List.flatten α) := by
  refine implement (fun l => l.foldr (· ++ ·) []) (by effective) ?_
  funext l
  exact by_foldr List.flatten rfl (fun _ _ => rfl) l

@[effective] theorem list_flatMap : Comp o (@List.flatMap α β) := by
  refine implement (fun f l => (l.map f).flatten) (by effective) ?_
  funext f l
  exact List.flatMap_def.symm

@[effective] theorem list_reverse : Comp o (@List.reverse α) := by
  refine implement (fun l => l.foldr (fun a ys => ys ++ [a]) []) (by effective) ?_
  funext l
  exact by_foldr List.reverse rfl (fun _ _ => List.reverse_cons.symm) l

@[effective] theorem list_foldl : Comp o (@List.foldl α β) := by
  refine implement (fun f b l => l.reverse.foldr (fun y x => f x y) b)
    (by effective) ?_
  funext f b l
  exact List.foldr_reverse

@[effective] theorem list_any : Comp o (@List.any α) := by
  refine implement (fun l p => l.foldr (fun a b => p a || b) false) (by effective) ?_
  funext l p
  exact by_foldr (fun l => l.any p) rfl (fun _ _ => List.any_cons.symm) l

@[effective] theorem list_all : Comp o (@List.all α) := by
  refine implement (fun l p => l.foldr (fun a b => p a && b) true) (by effective) ?_
  funext l p
  exact by_foldr (fun l => l.all p) rfl (fun _ _ => List.all_cons.symm) l

/-! ### Quantifying over a list -/

@[effective] theorem list_forall {l : α → List β} {p : α → β → Prop}
    (hl : Comp o l) (hp : Comp o p) :
    Comp o (fun x => ∀ y ∈ l x, p x y) := by
  simp only [List.forall_mem_iff_getElem]
  effective

@[effective] theorem list_exists {l : α → List β} {p : α → β → Prop}
    (hl : Comp o l) (hp : Comp o p) :
    Comp o (fun x => ∃ y ∈ l x, p x y) := by
  simp only [List.exists_mem_iff_getElem]
  effective

@[effective] theorem list_ans_forall {l : α → List β} {p : α → β → Prop}
    (hl : Comp o l) (hp : Comp o (fun x y => ans (p x y))) :
    Comp o (fun x => ans (∀ y ∈ l x, p x y)) := by
  simp only [List.forall_mem_iff_getElem]
  effective

@[effective] theorem list_ans_exists {l : α → List β} {p : α → β → Prop}
    (hl : Comp o l) (hp : Comp o (fun x y => ans (p x y))) :
    Comp o (fun x => ans (∃ y ∈ l x, p x y)) := by
  apply ans_of_neg
  simp only [not_exists, not_and]
  effective

@[effective] theorem list_ans_mem [Disc β] {l : α → List β} {f : α → β}
    (hl : Comp o l) (hf : Comp o f) :
    Comp o (fun x => ans (f x ∈ l x)) := by
  refine implement (fun x => ans (∃ y ∈ l x, f x = y)) (by effective) ?_
  simp

/-! ### List coding -/

open Encodable Denumerable

theorem encode_list_nat : Comp o (encode : List ℕ → ℕ) := by
  refine implement (fun l => l.foldr (fun a b => Nat.pair a b + 1) 0)
    (by effective) ?_
  funext l
  exact by_foldr encode encode_list_nil.symm (fun a l => (encode_list_cons a l).symm) l

theorem decode_list_nat : Comp o (ofNat (List ℕ)) := by
  have h := Primrec.ofNat (List ℕ)
  have D : Comp o (fun n (i : ℕ) => ((ofNat (List ℕ) n)[i]?).getD 0) :=
    of_primrec₂ (Primrec.option_getD.comp
      (Primrec.list_getElem?.comp (h.comp .fst) .snd) (.const 0))
  refine list_of_length_get (of_primrec (Primrec.list_length.comp h)) ?_
  refine (D.uncurry.comp sub_val).congr (fun z => ?_)
  simp only [List.getElem?_eq_getElem z.2, Option.getD_some]

end Comp

instance [Disc α] : Disc (List α) := by
  have enc := Comp.encode_list_nat (o := 0)
  have := Comp.decode_list_nat (o := 0)
  refine Disc.ofEncoding (fun l => Encodable.encode (l.map Disc.encode))
    (fun n => some ((Denumerable.ofNat (List ℕ) n).filterMap Disc.decode))
    (by effective) (by effective) ?_
  have : Disc.decode ∘ Disc.encode = (some : α → Option α) :=
    funext Disc.decode_encode
  intro l
  simp only [Denumerable.ofNat_encode, List.filterMap_map, this, List.filterMap_some]

/-! ### Tables -/

@[effective] theorem Comp.ofFn_op {n : ℕ} : Comp o (@List.ofFn α n) := by
  apply list_of_length_get
  · simp only [List.length_ofFn]
    effective
  · simp only [List.getElem_ofFn]
    effective

instance [Disc α] [Finite α] [Disc β] : Disc (α → β) := by
  apply Classical.choice
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  have e₁ := Comp.of_finite (o := 0) e
  have e₂ := Comp.of_finite (o := 0) e.symm
  refine ⟨Disc.ofEncoding (fun f => List.ofFn (fun i => f (e.symm i)))
    (fun l => if h : l.length = n then
      some (fun x => l[(e x).val]'(by rw [h]; exact (e x).isLt)) else none)
    (by effective) (by effective) ?_⟩
  intro f
  rw [dite_eq_left List.length_ofFn]
  congr
  funext x
  simp

/-!
## Finite sets

The representation is intended for use with discrete elements, but does not depend on
any discreteness structure. A finite set is given via a test: does a given list spell out
this set? Under discreteness we can perform this test computably given any listing
of the set.
Conversely, using search we can then recover *some* listing computably. This also shows
that the finite set type is itself discrete.
-/

/-- Characteristic function of the set of representing lists.
Intended for discrete elements. -/
instance : Rep (Finset α) := Rep.via (fun s => fun l : List α => ans (∀ a, a ∈ s ↔ a ∈ l))

namespace Comp

private theorem presentation :
    Presents (fun s : Finset α => fun l : List α => ans (∀ a, a ∈ s ↔ a ∈ l)) :=
  Presents.via _

@[effective] theorem list_toFinset [Disc α] [DecidableEq α] :
    Comp o (@List.toFinset α _) := by
  apply presentation.pull
  refine implement (fun l l' =>
    ans ((∀ a ∈ l, a ∈ l') ∧ ∀ a ∈ l', a ∈ l)) (by effective) ?_
  simp only [List.mem_toFinset, iff_iff_implies_and_implies, forall_and]

private theorem nodup [Disc α] : Comp o (fun l : List α => ans l.Nodup) := by
  refine implement
    (fun l => List.rec true (fun a t b => ans (a ∉ t) && b) l)
    (by effective) ?_
  funext l
  induction l with
  | nil => simp
  | cons _ _ ih =>
    exact Bool.eq_iff_iff.mpr (by simp [ih])

/-- We can compute a duplicate-free list of the entries of a finite set. -/
theorem exists_list [Disc α] [DecidableEq α] :
    ∃ f : Finset α → List α, Comp 0 f ∧ ∀ s, (f s).toFinset = s ∧ (f s).Nodup := by
  apply search_decidable (r := fun s (l : List α) => l.toFinset = s ∧ l.Nodup)
  · have := (presentation (α := α)).comp
    have hn := nodup (α := α) (o := 0)
    refine implement
      (fun s l => ans ((∀ a, a ∈ s ↔ a ∈ l) ∧ l.Nodup)) (by effective) ?_
    simp only [eq_comm (a := List.toFinset _), Finset.ext_iff, List.mem_toFinset]
  · exact fun s => ⟨s.toList, s.toList_toFinset, s.nodup_toList⟩

end Comp

instance [Disc α] : Disc (Finset α) := by
  classical
  apply Classical.choice
  obtain ⟨f, hf, e⟩ := Comp.exists_list (α := α)
  exact ⟨Disc.ofEncoding f (fun l => some l.toFinset) hf (by effective)
    (fun s => congrArg some (e s).1)⟩

namespace Comp

section
variable [Disc α] [DecidableEq α]

private def entries : Finset α → List α := exists_list.choose

private theorem entries_comp : Comp 0 (entries (α := α)) :=
  exists_list.choose_spec.1

private theorem entries_ok (s : Finset α) :
    (entries s).toFinset = s ∧ (entries s).Nodup :=
  exists_list.choose_spec.2 s

private theorem entries_mem (a : α) (s : Finset α) : a ∈ entries s ↔ a ∈ s := by
  rw [← List.mem_toFinset, (entries_ok s).1]

end

attribute [local effective] entries_comp
attribute [local simp] entries_mem

/-! ### Basic operations -/

@[effective] theorem range : Comp o Finset.range := by
  refine implement (fun n => (List.range n).toFinset) (by effective) ?_
  funext n
  exact Finset.ext fun _ => by simp

@[effective] theorem finset_ans_mem [Disc β] {f : α → β} {s : α → Finset β}
    (hf : Comp o f) (hs : Comp o s) :
    Comp o (fun x => ans (f x ∈ s x)) := by
  classical
  refine implement (fun x => ans (f x ∈ entries (s x))) (by effective) ?_
  simp

section
variable [Disc α]

@[effective] theorem finset_card : Comp o (@Finset.card α) := by
  classical
  refine implement (fun s => (entries s).length) (by effective) ?_
  funext s
  exact (List.toFinset_card_of_nodup (entries_ok s).2).symm.trans
    (congrArg Finset.card (entries_ok s).1)

@[effective] theorem finset_singleton : Comp o (singleton : α → Finset α) := by
  classical
  refine implement (fun x => [x].toFinset) (by effective) ?_
  funext x
  simp

variable [DecidableEq α]

@[effective] theorem finset_insert : Comp o (insert : α → Finset α → Finset α) := by
  refine implement (fun x s => (x :: entries s).toFinset) (by effective) ?_
  funext x s
  rw [List.toFinset_cons, (entries_ok s).1]

@[effective] theorem finset_union : Comp o (Union.union : Finset α → Finset α → Finset α) := by
  refine implement (fun s t => (entries s ++ entries t).toFinset) (by effective) ?_
  funext s t
  rw [List.toFinset_append, (entries_ok s).1, (entries_ok t).1]

@[effective] theorem finset_inter : Comp o (Inter.inter : Finset α → Finset α → Finset α) := by
  refine implement (fun s t => ((entries s).filter (fun x => ans (x ∈ t))).toFinset)
    (by effective) ?_
  funext s t
  exact Finset.ext fun _ => by simp

end

@[effective] theorem finset_image [Disc α] [Disc β] [DecidableEq β] :
    Comp o (Finset.image : (α → β) → Finset α → Finset β) := by
  classical
  refine implement (fun f s => ((entries s).map f).toFinset) (by effective) ?_
  funext f s
  exact Finset.ext fun _ => by
    simp only [List.mem_toFinset, List.mem_map, entries_mem, Finset.mem_image]

@[effective] theorem finset_biUnion [Disc α] [Disc β] [DecidableEq β] :
    Comp o (Finset.biUnion : Finset α → (α → Finset β) → Finset β) := by
  classical
  refine implement (fun s f => ((entries s).flatMap (fun x => entries (f x))).toFinset)
    (by effective) ?_
  funext s f
  exact Finset.ext fun _ => by
    simp only [List.mem_toFinset, List.mem_flatMap, entries_mem, Finset.mem_biUnion]

@[effective] theorem finset_filter [Disc β] {s : α → Finset β} {p : α → β → Prop}
    {d : ∀ x, DecidablePred (p x)} (hs : Comp o s) (hp : Comp o (fun x y => ans (p x y))) :
    Comp o (fun x => @Finset.filter β (p x) (d x) (s x)) := by
  classical
  refine implement (fun x => ((entries (s x)).filter (fun y => ans (p x y))).toFinset)
    (by effective) ?_
  funext x
  exact Finset.ext fun _ => by simp

@[effective] theorem finset_forall [Disc β] {s : α → Finset β} {p : α → β → Prop}
    (hs : Comp o s) (hp : Comp o p) :
    Comp o (fun x => ∀ y ∈ s x, p x y) := by
  classical
  refine implement (fun x => ∀ y ∈ entries (s x), p x y) (by effective) ?_
  simp only [entries_mem]

@[effective] theorem finset_ans_forall [Disc β] {s : α → Finset β} {p : α → β → Prop}
    (hs : Comp o s) (hp : Comp o (fun x y => ans (p x y))) :
    Comp o (fun x => ans (∀ y ∈ s x, p x y)) := by
  classical
  refine implement (fun x => ans (∀ y ∈ entries (s x), p x y)) (by effective) ?_
  simp only [entries_mem]

@[effective] theorem finset_ans_exists [Disc β] {s : α → Finset β} {p : α → β → Prop}
    (hs : Comp o s) (hp : Comp o (fun x y => ans (p x y))) :
    Comp o (fun x => ans (∃ y ∈ s x, p x y)) := by
  classical
  refine implement (fun x => ans (∃ y ∈ entries (s x), p x y)) (by effective) ?_
  simp only [entries_mem]

/-! ### Sums and products -/

@[effective] theorem finset_sum [Disc α] [AddCommMonoid β]
    (hz : Comp o (0 : β)) (h : Comp o (HAdd.hAdd : β → β → β)) :
    Comp o (Finset.sum : Finset α → (α → β) → β) := by
  classical
  refine implement (fun s f => ((entries s).map f).foldr (· + ·) 0) (by effective) ?_
  funext s f
  rw [← List.sum_eq_foldr, ← List.sum_toFinset _ (entries_ok s).2, (entries_ok s).1]

@[effective] theorem finset_prod [Disc α] [CommMonoid β]
    (hz : Comp o (1 : β)) (h : Comp o (HMul.hMul : β → β → β)) :
    Comp o (Finset.prod : Finset α → (α → β) → β) := by
  classical
  refine implement (fun s f => ((entries s).map f).foldr (· * ·) 1) (by effective) ?_
  funext s f
  rw [← List.prod_eq_foldr, ← List.prod_toFinset _ (entries_ok s).2, (entries_ok s).1]

end Comp

/-!
## Integer and rational arithmetic

We use positive and negative parts for integers, and numerator and denominator for rationals.
In particular for rationals we can use existing formulas which handle normalization.
-/

namespace Comp

theorem pow_of_mul [Monoid α] (h : Comp o (HMul.hMul : α → α → α))
    (h₁ : Comp o (1 : α)) : Comp o (HPow.hPow : α → ℕ → α) := by
  refine implement (fun x n => Nat.rec 1 (fun _ y => y * x) n) (by effective) ?_
  funext x n
  induction n with
  | zero => exact (pow_zero _).symm
  | succ n ih =>
    rw [pow_succ]
    exact congrArg (· * x) ih

/-! ### Integers -/

private theorem intRep : Presents (fun z : ℤ => (z.toNat, (-z).toNat)) :=
  Presents.via _

@[effective] theorem int_toNat : Comp o Int.toNat :=
  intRep.comp.lift.fst

@[effective] theorem natCast_int : Comp o (Nat.cast : ℕ → ℤ) := by
  apply intRep.pull
  simp only [Int.toNat_natCast, Int.toNat_neg_natCast]
  effective

@[effective] theorem int_neg : Comp o (Neg.neg : ℤ → ℤ) := by
  apply intRep.pull
  simp only [neg_neg]
  exact intRep.comp.lift.snd.pair' int_toNat

private def diff (a b : ℕ) : ℤ := (a : ℤ) - b

@[effective] theorem int_add : Comp o (HAdd.hAdd : ℤ → ℤ → ℤ) := by
  have : Comp o diff := by
    unfold diff
    apply curry
    apply intRep.pull
    simp only [neg_sub, Int.toNat_sub]
    effective
  refine implement (fun x y => diff (x.toNat + y.toNat) ((-x).toNat + (-y).toNat))
    (by effective) ?_
  funext x y
  rw [diff, Int.natCast_add, Int.natCast_add, ← sub_add_sub_comm,
    Int.toNat_sub_toNat_neg, Int.toNat_sub_toNat_neg]

@[effective] theorem int_sub : Comp o (HSub.hSub : ℤ → ℤ → ℤ) :=
  of_eq₂ sub_eq_add_neg (by effective)

end Comp

instance : Disc ℤ :=
  Disc.ofEncoding (fun z => (z.toNat, (-z).toNat))
    (fun p => some ((p.1 : ℤ) - p.2))
    (by effective) (by effective)
    (fun z => congrArg some (Int.toNat_sub_toNat_neg z))

namespace Comp

@[effective] theorem int_ans_le {f g : α → ℤ} (hf : Comp o f) (hg : Comp o g) :
    Comp o (fun x => ans (f x ≤ g x)) := by
  simp only [← Int.toNat_sub_eq_zero_iff]
  effective

@[effective] theorem int_ans_lt {f g : α → ℤ} (hf : Comp o f) (hg : Comp o g) :
    Comp o (fun x => ans (f x < g x)) := by
  simp only [← not_le]
  effective

@[effective] theorem int_mul : Comp o (HMul.hMul : ℤ → ℤ → ℤ) := by
  have : Comp o (fun n : ℕ => fun z : ℤ => (n : ℤ) * z) := by
    refine implement (fun n z => Nat.rec 0 (fun _ y => y + z) n)
      (by effective) ?_
    funext n z
    induction n with
    | zero => exact (zero_mul _).symm
    | succ n ih =>
      rw [Int.natCast_succ, add_mul, one_mul]
      exact congrArg (· + z) ih
  refine implement (fun x y => (x.toNat : ℤ) * y - ((-x).toNat : ℤ) * y)
    (by effective) ?_
  funext x y
  rw [← sub_mul, Int.toNat_sub_toNat_neg]

@[effective] theorem int_pow : Comp o (HPow.hPow : ℤ → ℕ → ℤ) :=
  pow_of_mul int_mul (Disc.comp _)

@[effective] theorem int_min : Comp o (min : ℤ → ℤ → ℤ) :=
  of_eq₂ min_def (by effective)

@[effective] theorem int_max : Comp o (max : ℤ → ℤ → ℤ) :=
  of_eq₂ max_def (by effective)

@[effective] theorem int_abs : Comp o (abs : ℤ → ℤ) :=
  of_eq (fun _ => abs_eq_max_neg) (by effective)

@[effective] theorem int_natAbs : Comp o Int.natAbs :=
  of_eq (fun z => (Int.toNat_add_toNat_neg_eq_natAbs z).symm) (by effective)

@[effective] theorem int_div : Comp o (HDiv.hDiv : ℤ → ℤ → ℤ) := by
  apply curry
  apply of_graph
  refine implement
    (fun p y => if p.2 = 0 then 0 = y else y * p.2 ≤ p.1 ∧ p.1 < y * p.2 + |p.2|)
    (by effective) ?_
  funext p y
  rcases lt_trichotomy 0 p.2 with h | h | h
  · rw [ite_eq_right h.ne', abs_of_pos h, Int.ediv_eq_iff_of_pos h]
  · rw [← h, ite_eq_left rfl, Int.ediv_zero]
  · rw [ite_eq_right h.ne, abs_of_neg h, ← neg_inj (b := y), ← Int.ediv_neg,
      Int.ediv_eq_iff_of_pos (neg_pos.mpr h), neg_mul_neg]

@[effective] theorem int_mod : Comp o (HMod.hMod : ℤ → ℤ → ℤ) :=
  of_eq₂ Int.emod_def (by effective)

@[effective] theorem int_ans_dvd {f g : α → ℤ} (hf : Comp o f) (hg : Comp o g) :
    Comp o (fun x => ans (f x ∣ g x)) := by
  simp only [Int.dvd_iff_emod_eq_zero]
  effective

@[effective] theorem int_gcd : Comp o Int.gcd :=
  of_eq₂ Int.gcd_def (by effective)

@[effective] theorem int_sign : Comp o Int.sign := by
  refine implement (fun z => if 0 < z then 1 else if z < 0 then -1 else 0)
    (by effective) ?_
  funext z
  rcases lt_trichotomy 0 z with h | h | h
  · rw [ite_eq_left h, Int.sign_eq_one_of_pos h]
  · simp [← h]
  · rw [ite_eq_right h.not_gt, ite_eq_left h, Int.sign_eq_neg_one_of_neg h]

/-! ### Rationals -/

private theorem ratRep : Presents (fun q : ℚ => (q.num, q.den)) :=
  Presents.via _

@[effective] theorem rat_num : Comp o Rat.num :=
  ratRep.comp.lift.fst

@[effective] theorem rat_den : Comp o Rat.den :=
  ratRep.comp.lift.snd

@[effective] theorem rat_divInt : Comp o Rat.divInt := by
  apply curry
  apply ratRep.pull
  simp only [Rat.num_divInt, Rat.den_divInt]
  effective

@[effective] theorem rat_mkRat : Comp o mkRat :=
  of_eq₂ (fun a b => (Rat.divInt_ofNat a b).symm) (by effective)

@[effective] theorem intCast_rat : Comp o (Int.cast : ℤ → ℚ) := by
  apply ratRep.pull
  simp only [Rat.num_intCast, Rat.den_intCast]
  effective

@[effective] theorem natCast_rat : Comp o (Nat.cast : ℕ → ℚ) :=
  of_eq (fun n => (Int.cast_natCast n).symm) (by effective)

end Comp

instance : Disc ℚ :=
  Disc.ofEncoding (fun q => (q.num, q.den)) (fun p => some (mkRat p.1 p.2))
    (by effective) (by effective) (by simp)

namespace Comp

@[effective] theorem rat_ans_le {f g : α → ℚ} (hf : Comp o f) (hg : Comp o g) :
    Comp o (fun x => ans (f x ≤ g x)) := by
  simp only [Rat.le_iff]
  effective

@[effective] theorem rat_ans_lt {f g : α → ℚ} (hf : Comp o f) (hg : Comp o g) :
    Comp o (fun x => ans (f x < g x)) := by
  simp only [← not_le]
  effective

@[effective] theorem rat_add : Comp o (HAdd.hAdd : ℚ → ℚ → ℚ) :=
  of_eq₂ Rat.add_def' (by effective)

@[effective] theorem rat_sub : Comp o (HSub.hSub : ℚ → ℚ → ℚ) :=
  of_eq₂ Rat.sub_def' (by effective)

@[effective] theorem rat_mul : Comp o (HMul.hMul : ℚ → ℚ → ℚ) :=
  of_eq₂ Rat.mul_def' (by effective)

@[effective] theorem rat_neg : Comp o (Neg.neg : ℚ → ℚ) :=
  of_eq (fun q => (zero_sub q).symm) (by effective)

@[effective] theorem rat_inv : Comp o (Inv.inv : ℚ → ℚ) :=
  of_eq Rat.inv_def (by effective)

@[effective] theorem rat_div : Comp o (HDiv.hDiv : ℚ → ℚ → ℚ) :=
  of_eq₂ Rat.div_def (by effective)

@[effective] theorem rat_pow : Comp o (HPow.hPow : ℚ → ℕ → ℚ) :=
  pow_of_mul rat_mul (Disc.comp _)

@[effective] theorem rat_min : Comp o (min : ℚ → ℚ → ℚ) :=
  of_eq₂ min_def (by effective)

@[effective] theorem rat_max : Comp o (max : ℚ → ℚ → ℚ) :=
  of_eq₂ max_def (by effective)

@[effective] theorem rat_abs : Comp o (abs : ℚ → ℚ) :=
  of_eq (fun _ => abs_eq_max_neg) (by effective)

@[effective] theorem rat_floor : Comp o (Int.floor : ℚ → ℤ) :=
  of_eq (fun _ => Rat.floor_def') (by effective)

@[effective] theorem rat_ceil : Comp o (Int.ceil : ℚ → ℤ) := by
  refine implement (fun q => -⌊-q⌋) (by effective) ?_
  funext q
  rw [Int.floor_neg, neg_neg]

@[effective] theorem rat_natFloor : Comp o (Nat.floor : ℚ → ℕ) :=
  of_eq (fun q => (Int.floor_toNat q).symm) (by effective)

@[effective] theorem rat_natCeil : Comp o (Nat.ceil : ℚ → ℕ) :=
  of_eq (fun q => (Int.ceil_toNat q).symm) (by effective)

end Comp

end
end OAI.MathematicalPhysics.NewtonianGravity.Four
