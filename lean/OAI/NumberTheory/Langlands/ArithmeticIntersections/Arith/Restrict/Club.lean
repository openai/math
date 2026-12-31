module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Saturation.Index
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import Mathlib.SetTheory.Cardinal.Regular

/-!
# Skolem hulls closed under countable sequences

Club filter on sets of tokens and a small fragment for reflection.
-/

@[expose] public section

noncomputable section

open Set Function Filter Cardinal

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Restrict

open Saturation

variable {α β : Type} {κ : Cardinal.{0}}

structure Suitable (κ : Cardinal.{0}) : Prop where
  large : 𝔠 ≤ κ
  pow : κ ^ ℵ₀ = κ

theorem Suitable.inf (h : Suitable κ) : ℵ₀ ≤ κ := aleph0_lt_continuum.le.trans h.large

abbrev J := Idx (Order.succ ℵ₀)

theorem J.card : #J ≤ 𝔠 := (mk_idx _).le.trans (Order.succ_le_of_lt aleph0_lt_continuum)

theorem J.bound [Countable α] (f : α → J) : ∃ j, ∀ a, f a < j := by
  refine idx_bound ?_ f
  rw [(isRegular_succ le_rfl).cof_ord]
  exact (Order.lt_succ_of_le (mk_le_aleph0 ..))

instance : Nonempty J := ⟨(J.bound (α := Empty) Empty.elim).choose⟩


theorem Suitable.union (h : Suitable κ) {X Y : Set α} (x : #X ≤ κ) (y : #Y ≤ κ) :
    #(X ∪ Y : Set α) ≤ κ :=
  (mk_union_le ..).trans ((add_le_add x y).trans (add_eq_self h.inf).le)

theorem Suitable.iUnion (h : Suitable κ) {f : β → Set α} (b : #β ≤ κ)
    (s : ∀ i, #(f i) ≤ κ) : #(⋃ i, f i) ≤ κ :=
  (mk_iUnion_le _).trans ((mul_le_mul' b (ciSup_le' s)).trans (mul_eq_self h.inf).le)

def club (α : Type) : Filter (Set α) where
  sets := {p | ∃ op : Set α → Set α,
    (∀ ⦃κ⦄, Suitable κ → ∀ ⦃D : Set α⦄, #D ≤ κ → #(op D) ≤ κ) ∧
    ∀ x : J → Set α, Monotone x → (∀ᶠ j in atTop, op (x j) ⊆ ⋃ i, x i) → (⋃ i, x i) ∈ p}
  univ_sets := ⟨id, fun _ _ _ => id, fun _ _ _ => trivial⟩
  sets_of_superset := fun ⟨o, h, a⟩ s => ⟨o, h, fun x m e => s (a x m e)⟩
  inter_sets := fun ⟨o, h, a⟩ ⟨v, k, b⟩ => ⟨fun D => o D ∪ v D,
    fun _ c _ s => c.union (h c s) (k c s), fun x m e =>
      ⟨a x m (e.mono fun _ i => subset_union_left.trans i),
       b x m (e.mono fun _ i => subset_union_right.trans i)⟩⟩

theorem Suitable.hull (k : Suitable κ) {p : Set α → Prop} (h : ∀ᶠ D in club α, p D)
    {X : Set α} (hx : #X ≤ κ) : ∃ D : Set α, X ⊆ D ∧ #D ≤ κ ∧ p D := by
  obtain ⟨op, s, w⟩ := h
  let F (j : J) (f : ∀ i : J, i < j → Set α) :=
    X ∪ ⋃ i : Iio j, f i i.2 ∪ op (f i i.2)
  let x : J → Set α := wellFounded_lt.fix F
  have e (j) : x j = X ∪ ⋃ i : Iio j, x i ∪ op (x i) :=
    wellFounded_lt.fix_eq F j
  have sz (j) : #(x j) ≤ κ := by
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      rw [e]
      refine k.union hx (k.iUnion ((mk_set_le ..).trans (J.card.trans k.large)) fun i => ?_)
      exact k.union (ih _ i.2) (s k (ih _ i.2))
  have xt {i j} (h : i < j) : x i ⊆ x j ∧ op (x i) ⊆ x j := by
    rw [e j, ← union_subset_iff]
    exact (subset_iUnion (fun i : Iio j => x i ∪ op (x i)) ⟨i, h⟩).trans subset_union_right
  refine ⟨_, subset_iUnion_of_subset Classical.ofNonempty (by rw [e]; exact subset_union_left),
    k.iUnion (J.card.trans k.large) sz, w x (monotone_iff_forall_lt.2 fun _ _ h => (xt h).1)
      (Eventually.of_forall fun i => ?_)⟩
  obtain ⟨j, h⟩ := J.bound fun _ : Unit => i
  exact (xt (h ())).2.trans (subset_iUnion x _)

structure Ranges (p : Set α → β → Prop) : Prop where
  small {κ : Cardinal} : Suitable κ → ∀ ⦃D : Set α⦄, #D ≤ κ → #{b | p D b} ≤ κ
  conv (x : J → Set α) : Monotone x → ∀ b, p (⋃ i, x i) b → ∀ᶠ j in atTop, p (x j) b
  top {D b} : p D b → p univ b

theorem Ranges.token {t : β → α} (h : Injective t) : Ranges fun D b => t b ∈ D where
  small _ D d := (mk_le_of_injective (f := fun b : {b | t b ∈ D} => (⟨t b, b.2⟩ : D))
    (fun _ _ e => Subtype.ext (h (congrArg Subtype.val e)))).trans d
  conv x m b hb := by
    obtain ⟨i, h⟩ := mem_iUnion.mp hb
    exact (eventually_ge_atTop i).mono fun _ e => m e h
  top _ := trivial

theorem Ranges.diag {p q : Set α → β → Prop} (h : Ranges p)
    (e : ∀ b, ∀ᶠ D in club α, p D b → q D b) :
    ∀ᶠ D in club α, ∀ b, p D b → q D b := by
  choose op small w using e
  refine ⟨fun D => ⋃ b : {b | p D b}, op b D,
    fun _ k _ s => k.iUnion (h.small k s) fun b => small b k s, ?_⟩
  intro x m i b hb
  refine w b x m ?_ hb
  filter_upwards [i, h.conv x m b hb] with j hj bj
  exact (subset_iUnion (fun b : {b | p (x j) b} => op b (x j)) ⟨b, bj⟩).trans hj


theorem Ranges.triv (h : #β ≤ 𝔠) : Ranges fun (_ : Set α) (_ : β) => True where
  small k _ _ := (mk_set_le ..).trans (h.trans k.large)
  conv _ _ _ _ := eventually_true _
  top _ := trivial

theorem Ranges.seq {p : Set α → β → Prop} (h : Ranges p) :
    Ranges fun D (f : ℕ → β) => ∀ i, p D (f i) where
  top q _ := h.top (q _)
  conv x m f q := by
    choose j hj using fun i => eventually_atTop.mp (h.conv x m _ (q i))
    obtain ⟨k, hk⟩ := J.bound j
    exact (eventually_ge_atTop k).mono fun l hl i => hj i l ((hk i).le.trans hl)
  small k D d := by
    let f : {f : ℕ → β // ∀ i, p D (f i)} → (ℕ → {b // p D b}) :=
      fun g i => ⟨_, g.2 i⟩
    have hi : Injective f := fun _ _ e => Subtype.ext (funext fun i =>
      congrArg Subtype.val (congrFun e i))
    refine (mk_le_of_injective hi).trans ?_
    rw [← power_def, mk_nat]
    exact (power_le_power_right (h.small k d)).trans k.pow.le

def Reflects (p : Set α → Prop) : Prop :=
  p univ → ∀ᶠ D in club α, p D

namespace Reflects

theorem const {P : Prop} : Reflects fun (_ : Set α) => P :=
  fun h => Eventually.of_forall fun _ => h


theorem memorial {t : α} : Reflects fun D => t ∈ D := by
  intro _
  refine ⟨fun _ => {t}, ?_, fun _ _ e => e.exists.choose_spec rfl⟩
  intro _ k _ _
  exact (by simp : #({t} : Set α) ≤ ℵ₀).trans k.inf

theorem both {p q : Set α → Prop} (hp : Reflects p) (hq : Reflects q) :
    Reflects fun D => p D ∧ q D :=
  fun h => (hp h.1).and (hq h.2)

theorem guard {p q : Set α → β → Prop} (hp : Ranges p)
    (hq : ∀ b, Reflects fun D => q D b) :
    Reflects fun D => ∀ b, p D b → q D b := by
  intro h
  apply hp.diag
  intro b
  by_cases a : p univ b
  · exact (hq b (h b a)).mono fun _ hb _ => hb
  · exact Eventually.of_forall fun _ b => (a (hp.top b)).elim

theorem small {q : Set α → β → Prop} (hβ : #β ≤ 𝔠)
    (hq : ∀ b, Reflects fun D => q D b) :
    Reflects fun D => ∀ b, q D b := by
  simpa using guard (Ranges.triv hβ) hq

theorem premise {P : Prop} {q : Set α → Prop} (hq : P → Reflects q) :
    Reflects fun D => P → q D := by
  by_cases hp : P
  · simpa [hp] using hq hp
  · simpa [hp] using (const (α := α) (P := True))

theorem ex {q : Set α → β → Prop} (hq : ∀ b, Reflects fun D => q D b) :
    Reflects fun D => ∃ b, q D b := by
  rintro ⟨b, h⟩
  exact (hq b h).mono fun _ hb => ⟨b, hb⟩


theorem guard_iff {p q : Set α → β → Prop} (hp : Ranges p) (hq : Ranges q)
    (mp : ∀ b, Reflects fun D => p D b) (mq : ∀ b, Reflects fun D => q D b) :
    Reflects fun D => ∀ b, p D b ↔ q D b := by
  simp only [iff_iff_implies_and_implies, forall_and]
  exact both (guard hp mq) (guard hq mp)

end Reflects
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Restrict
