module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP.Arithmetic
public import Mathlib.Logic.Godel.GodelBetaFunction
public import Mathlib.Data.Nat.NthRoot.Defs
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-!
# FP toolbox

Bounded search, more list primitives, enumeration.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP

open scoped Classical
variable {α β : Type} [Code α] [Code β]

theorem F.of_graph {f : α → β} {s : α → List β} {p : α → β → Prop}
    (hs : F s) (hp : F (fun x : α × β => p x.1 x.2)) (hm : ∀ x, f x ∈ s x)
    (he : ∀ x b, p x b ↔ f x = b) : F f :=
  hs.of_test hp (fun x => ⟨_, hm x, (he ..).mpr rfl⟩)
    (fun _ _ _ h => ((he ..).mp h).symm)

theorem F.of_graph_nat {f m : α → ℕ} {p : α → ℕ → Prop}
    (hb : F m) (hp : F (fun x : α × ℕ => p x.1 x.2)) (hm : ∀ x, f x ≤ m x)
    (he : ∀ x b, p x b ↔ f x = b) : F f :=
  hb.succ.range.of_graph hp (by simpa [Nat.lt_succ_iff]) he

@[fun_prop] theorem F.findGreatest {p : α → ℕ → Prop} [d : ∀ x, DecidablePred (p x)]
    {n : α → ℕ} (hp : F (fun x : α × ℕ => p x.1 x.2)) (hn : F n) :
    F (fun x => @Nat.findGreatest (p x) (d x) (n x)) := by
  apply hn.of_graph_nat (p := fun x i => i ≤ n x ∧ Imp (i ≠ 0) (p x i) ∧
    AllLt (n x + 1) (fun j => Imp (i < j) (¬p x j)))
  · fun_prop
  · exact fun _ => Nat.findGreatest_le _
  · intro x b
    simp only [Nat.findGreatest_eq_iff, AllLt, Imp, Nat.lt_succ_iff]
    grind

theorem F.find {p : α → ℕ → Prop} [d : ∀ x, DecidablePred (p x)]
    (hp : F (fun x : α × ℕ => p x.1 x.2)) (hex : ∀ x, ∃ i, p x i)
    {m : α → ℕ} (hm : F m) (hb : ∀ x, Nat.find (hex x) ≤ m x) :
    F (fun x => @Nat.find (p x) (d x) (hex x)) :=
  hm.of_graph_nat (p := fun x i => p x i ∧ AllLt i (fun j => ¬p x j)) (by fun_prop)
    hb (fun _ _ => (Nat.find_eq_iff _).symm)

/-- Bounded minimization: least i < n or n if none. -/
def firstLt (n : ℕ) (p : ℕ → Prop) : ℕ :=
  Nat.find (show ∃ i, p i ∨ i = n from ⟨n, .inr rfl⟩)

theorem firstLt_le (n) (p) : firstLt n p ≤ n := Nat.find_le (.inr rfl)

theorem firstLt_min {p : ℕ → Prop} {i : ℕ} (n : ℕ) (h : p i) : firstLt n p ≤ i :=
  Nat.find_le (.inl h)

theorem firstLt_spec {p : ℕ → Prop} {n : ℕ} (h : firstLt n p < n) : p (firstLt n p) :=
  (Nat.find_spec (show ∃ i, p i ∨ i = n from ⟨n, .inr rfl⟩)).resolve_right (ne_of_lt h)

@[fun_prop] theorem F.firstLtF {p : α → ℕ → Prop} {n : α → ℕ}
    (hn : F n) (hp : F (fun x : α × ℕ => p x.1 x.2)) :
    F (fun x => firstLt (n x) (p x)) :=
  F.find (p := fun x i => p x i ∨ i = n x) (by fun_prop)
    (fun _ => ⟨_, .inr rfl⟩) hn (fun _ => firstLt_le _ _)

theorem F.of_le {f m : α → ℕ} {p : α → ℕ → Prop} (hb : F m)
    (hp : F (fun x : α × ℕ => p x.1 x.2)) (hm : ∀ x, f x ≤ m x)
    (hle : ∀ x i, p x i ↔ i ≤ f x) : F f :=
  hb.of_graph_nat (p := fun x i => p x i ∧ ¬p x (i+1)) (by fun_prop) hm
    (by intro x i; simp only [hle]; omega)

@[fun_prop] theorem F.sqrt {f : α → ℕ} (hf : F f) : F (fun x => (f x).sqrt) :=
  hf.of_le (p := fun x i => i*i ≤ f x) (by fun_prop)
    (fun _ => Nat.sqrt_le_self _) (fun _ _ => Nat.le_sqrt.symm)

@[fun_prop] theorem F.nthRoot {n m : α → ℕ} (hn : F n) (hm : F m) :
    F (fun x => Nat.nthRoot (n x) (m x)) := by
  apply hm.succ.of_le (p := fun x i =>
    if n x = 0 then i ≤ 1 else (i:ℤ)^(n x) ≤ (m x:ℤ))
  · fun_prop
  · intro x
    by_cases h : n x = 0
    · simp [h]
    exact le_trans (Nat.le_self_pow h _) (Nat.le_succ_of_le (Nat.pow_nthRoot_le (.inl h)))
  · intro x i; split
    · simp [‹n x = 0›]
    · rw [Nat.le_nthRoot_iff ‹_›]; norm_cast

@[fun_prop] theorem F.pair_nat {f g : α → ℕ} (hf : F f) (hg : F g) :
    F (fun x => Nat.pair (f x) (g x)) := by unfold Nat.pair; fun_prop

@[fun_prop] theorem F.unpair {f : α → ℕ} (hf : F f) : F (fun x => Nat.unpair (f x)) := by
  unfold Nat.unpair; fun_prop

@[fun_prop] theorem F.beta {f g : α → ℕ} (hf : F f) (hg : F g) :
    F (fun x => Nat.beta (f x) (g x)) := by unfold Nat.beta; fun_prop

/-- Binomial coefficient (binary output). -/
def chooseZ (n k : ℕ) : ℤ := n.choose k

@[fun_prop] theorem F.choose {n k : α → ℕ} (hn : F n) (hk : F k) :
    F (fun x => chooseZ (n x) (k x)) := by
  apply F.congr (f := fun x => if k x ≤ n x then
    facZ (n x) / (facZ (k x) * facZ (n x - k x)) else 0)
  · fun_prop
  · intro x
    unfold facZ chooseZ
    split
    · rw [Nat.choose_eq_factorial_div_factorial ‹_›, Int.natCast_ediv, Int.natCast_mul]
    · rw [Nat.choose_eq_zero_of_lt (by omega)]; rfl

section Lists
variable {s : α → List β} {n : α → ℕ}

theorem F.of_list {entry : α → ℕ → β}
    (hlen : F fun x => (s x).length)
    (hentry : F (fun x : α × ℕ => entry x.1 x.2))
    (he : ∀ x i (h : i < (s x).length), entry x i = (s x)[i]) : F s :=
  (hlen.tabulate hentry).congr fun x => by
    apply List.ext_getElem (by simp)
    intro i hi hi'
    simpa using he x i hi'

@[fun_prop] theorem F.take (hn : F n) (hs : F s) :
    F (fun x => (s x).take (n x)) := by
  apply F.of_list (entry := fun x i => (s x)[i]?.getD (defaultOf β))
  · simp only [List.length_take]; fun_prop
  · fun_prop
  · intro x i h
    have hi : i < (s x).length := by rw [List.length_take] at h; omega
    simp [hi]

@[fun_prop] theorem F.drop (hn : F n) (hs : F s) :
    F (fun x => (s x).drop (n x)) := by
  apply F.of_list (entry := fun x i => (s x)[n x+i]?.getD (defaultOf β))
  · simp only [List.length_drop]; fun_prop
  · fun_prop
  · intro x i h
    have hi : n x+i < (s x).length := by rw [List.length_drop] at h; omega
    simp [hi]

@[fun_prop] theorem F.reverse (hs : F s) : F (fun x => (s x).reverse) := by
  apply F.of_list (entry := fun x i => (s x)[(s x).length-1-i]?.getD (defaultOf β))
  · simpa using hs.length
  · fun_prop
  · intro x i h
    have hi : (s x).length-1-i < (s x).length := by rw [List.length_reverse] at h; omega
    simp [List.getElem_reverse, hi]

@[fun_prop] theorem F.set {f : α → β} (hs : F s) (hn : F n) (hf : F f) :
    F (fun x => (s x).set (n x) (f x)) := by
  apply F.of_list (entry := fun x i =>
    if n x = i then f x else (s x)[i]?.getD (defaultOf β))
  · simpa using hs.length
  · fun_prop
  · intro x i h
    have hi : i < (s x).length := by simpa using h
    simp [List.getElem_set, hi]

@[fun_prop] theorem F.findIdx {p : α → β → Bool}
    (hp : F (fun x : α × β => p x.1 x.2)) (hs : F s) :
    F (fun x => (s x).findIdx (p x)) := by
  apply hs.length.of_le (p := fun x i => i ≤ (s x).length ∧
    AllIn ((s x).take i) (fun b => p x b = false))
  · fun_prop
  · exact fun _ => List.findIdx_le_length
  · intro x i
    have : (s x).findIdx (p x) ≤ (s x).length := List.findIdx_le_length
    rw [AllIn, ← List.findIdx_eq_length, List.findIdx_take, List.length_take]
    omega

@[fun_prop] theorem F.beq [BEq β] [LawfulBEq β]
    {f g : α → β} (hf : F f) (hg : F g) :
    F (fun x => f x == g x) :=
  (hf.eq hg).decision.congr (by intro x; apply Bool.eq_iff_iff.mpr; simp)

@[fun_prop] theorem F.idxOf [BEq β] [LawfulBEq β] {f : α → β} (hf : F f) (hs : F s) :
    F (fun x => (s x).idxOf (f x)) := by
  unfold List.idxOf
  fun_prop

@[fun_prop] theorem F.bool_not {f : α → Bool} (hf : F f) : F (fun x => !(f x)) :=
  (hf.eq (.const false)).decision.congr (by intro; cases f _ <;> simp)

@[fun_prop] theorem F.bool_and {f g : α → Bool} (hf : F f) (hg : F g) :
    F (fun x => f x && g x) :=
  ((hf.eq (.const true)).ite hg (.const false)).congr (by intro; cases f _ <;> simp)

@[fun_prop] theorem F.bool_or {f g : α → Bool} (hf : F f) (hg : F g) :
    F (fun x => f x || g x) :=
  ((hf.eq (.const true)).ite (.const true) hg).congr (by intro; cases f _ <;> simp)

@[fun_prop] theorem F.cond' {p : α → Bool} {f g : α → β}
    (hp : F p) (hf : F f) (hg : F g) :
    F (fun x => bif p x then f x else g x) := by
  simp_rw [Bool.cond_eq_ite]
  fun_prop

end Lists

section Big
open Finset
variable {n m : α → ℕ} {f : α → ℕ → β}

@[fun_prop] theorem F.sup_range [LinearOrder β] [OrderBot β] [Compare β]
    (hn : F n) (hf : F (fun x : α × ℕ => f x.1 x.2)) :
    F (fun x => (Finset.range (n x)).sup (f x)) := by
  apply ((F.const ⊥).cons (hn.tabulate hf)).of_test
    (p := fun x b => AllLt (n x) (fun i => f x i ≤ b))
  · fun_prop
  · intro x
    refine ⟨(Finset.range (n x)).sup (f x), ?_, fun i hi => le_sup (mem_range.mpr hi)⟩
    rcases (Finset.range (n x)).eq_empty_or_nonempty with h|h
    · simp [h]
    · obtain ⟨i, hi, he⟩ := exists_mem_eq_sup _ h (f x)
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, by simpa using hi, he.symm⟩)
  · intro x b hb h
    apply le_antisymm _ (Finset.sup_le fun i hi => h i (mem_range.mp hi))
    simp only [List.mem_cons, List.mem_map, List.mem_range] at hb
    rcases hb with rfl|⟨i,hi,rfl⟩
    · exact bot_le
    · exact le_sup (mem_range.mpr hi)

theorem Icc_eq_filter (m n : ℕ) :
    Icc m n = (Finset.range (n+1)).filter (m ≤ ·) := by
  ext; simp [and_comm]

@[fun_prop] theorem F.sum_Icc [AddCommMonoid β] [Sums β]
    (hm : F m) (hn : F n) (hf : F (fun x : α × ℕ => f x.1 x.2)) :
    F (fun x => ∑ i ∈ Icc (m x) (n x), f x i) := by
  simp_rw [Icc_eq_filter, sum_filter]
  fun_prop

@[fun_prop] theorem F.prod_Icc [CommMonoid β] [Products β]
    (hm : F m) (hn : F n) (hf : F (fun x : α × ℕ => f x.1 x.2)) :
    F (fun x => ∏ i ∈ Icc (m x) (n x), f x i) := by
  simp_rw [Icc_eq_filter, prod_filter]
  fun_prop

end Big

/-! ### Universal enumeration -/

private theorem list_enum {f : ℕ → α} (hf : F f) (hs : Function.Surjective f) :
    ∃ g : ℕ → List α, F g ∧ Function.Surjective g := by
  refine ⟨fun x => (List.range x.unpair.1).map (fun i => f (x.unpair.2.beta i)), by fun_prop, ?_⟩
  intro l
  choose e he using hs
  refine ⟨Nat.pair l.length (Nat.unbeta (l.map e)), ?_⟩
  simp only [Nat.unpair_pair]
  apply List.ext_getElem (by simp)
  intro i hi hil
  have h : Nat.beta (Nat.unbeta (l.map e)) i = e l[i] := by
    simpa using Nat.beta_unbeta_coe (l.map e) ⟨i, by simpa⟩
  simp [h, he]

private theorem int_enum :
    ∃ f : ℕ → ℤ, F f ∧ Function.Surjective f := by
  refine ⟨fun x => (x.unpair.1 : ℤ) - x.unpair.2, by fun_prop, ?_⟩
  exact fun z => ⟨Nat.pair z.toNat (-z).toNat, by simp only [Nat.unpair_pair]; omega⟩

theorem exists_enum (δ : Type) [c : Code δ] :
    ∃ f : ℕ → δ, F f ∧ Function.Surjective f := by
  induction c with
  | nat => exact ⟨_, F.ident, fun n => ⟨n,rfl⟩⟩
  | int => exact int_enum
  | rat =>
    obtain ⟨g,hg,hs⟩ := int_enum
    refine ⟨fun n => (g n.unpair.1 : ℚ) / (n.unpair.2 : ℚ), by fun_prop, ?_⟩
    intro q
    obtain ⟨i,hi⟩ := hs q.num
    exact ⟨Nat.pair i q.den, by simp [hi, Rat.num_div_den]⟩
  | prop =>
    refine ⟨fun n => n = 0, by fun_prop, ?_⟩
    intro p
    exact ⟨if p then 0 else 1, by by_cases h : p <;> simp [h]⟩
  | list _ ih =>
    obtain ⟨_,hf,hs⟩ := ih
    exact list_enum hf hs
  | pair _ _ ih jh =>
    obtain ⟨f,hf,hfs⟩ := ih
    obtain ⟨g,hg,hgs⟩ := jh
    refine ⟨fun n => (f n.unpair.1, g n.unpair.2), by fun_prop, ?_⟩
    rintro ⟨a,b⟩
    obtain ⟨i,rfl⟩ := hfs a
    obtain ⟨j,rfl⟩ := hgs b
    exact ⟨Nat.pair i j, by simp⟩
  | @copyFrom A _ _ e ih =>
    let : Code A := .copy e
    obtain ⟨_,hf,hs⟩ := ih
    exact ⟨_, (F.uncopy e).comp hf, e.symm.surjective.comp hs⟩

/-- A fast enumeration (not claiming fast search). -/
def enum (δ : Type) [Code δ] : ℕ → δ := (exists_enum δ).choose

theorem enum_surjective (δ : Type) [Code δ] : Function.Surjective (enum δ) :=
  (exists_enum δ).choose_spec.2

@[fun_prop] theorem F.enumF {n : α → ℕ} (hn : F n) : F (fun x => enum β (n x)) :=
  (exists_enum β).choose_spec.1.comp hn

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP
