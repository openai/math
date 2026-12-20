module
public import Mathlib.Data.Fintype.Perm
public import OAI.NumberTheory.BSD.C04.G.Planner.Address
public import Mathlib.Algebra.Order.BigOperators.Expect
import OAI.NumberTheory.EllipticRank.Inv.Quote.Expect

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C04.G.Round

open Finset Function
open scoped BigOperators

variable {b : GRW} {r : Round b} {i : Fin b.D}

variable (r) in
/-- Relabel each axis. -/
abbrev Shuffle := (i : Fin b.D) → Equiv.Perm (r.Label i)

/-- Relabel one stock. -/
def Stock.move (π : Equiv.Perm (r.Label i)) (s : r.Stock i) : r.Stock i :=
  s.map (π.prodCongr (Equiv.refl _)).toEmbedding

namespace Stock

variable (π σ : Equiv.Perm (r.Label i)) (s t : r.Stock i)

lemma mem_move (l : r.Label i) (c : r.Cell i) :
    (l, c) ∈ s.move π ↔ (π.symm l, c) ∈ s := by
  simp [move]

lemma move_insert (l : r.Label i) (c : r.Cell i) :
    move π (insert (l, c) s) = insert (π l, c) (s.move π) := by
  rw [move, map_insert]
  rfl

lemma move_union : move π (s ∪ t) = s.move π ∪ t.move π :=
  map_union ..

lemma move_inter : move π (s ∩ t) = s.move π ∩ t.move π :=
  map_inter ..

lemma move_move : (s.move π).move σ = s.move (σ * π) := by
  unfold move
  rw [map_map]
  rfl

lemma mass_move : (s.move π).mass = s.mass := by
  unfold mass move
  rw [sum_map]
  rfl

variable {s t}

lemma move_subset (h : s ⊆ t) : s.move π ⊆ t.move π := map_subset_map.mpr h

lemma move_eq_of_fixed (h : ∀ a ∈ s, π a.1 = a.1) : s.move π = s := by
  simp only [move]
  refine eq_of_subset_of_card_le ?_ (by simp)
  intro b hb
  obtain ⟨a, ha, rfl⟩ := mem_map.mp hb
  change (π a.1, a.2) ∈ s
  simpa [h a ha]

lemma Valid.move (h : s.Valid) : (s.move π).Valid := by
  refine ⟨by rw [mass_move]; exact h.1, ?_⟩
  intro l c c' hc ha
  rw [mem_move, mem_move]
  exact h.2 _ _ _ hc ha

end Stock

namespace Step

/-- Relabel a step. -/
def move (π : Equiv.Perm (r.Label i)) (p : r.Step i) : r.Step i :=
  ⟨p.cell, p.prior.map (fun v ↦ (v.1.move π, π v.2))⟩

variable (π σ : Equiv.Perm (r.Label i)) (p : r.Step i)

lemma cell_move : (p.move π).cell = p.cell := rfl

lemma prior_move {s l} (h : p.prior = some (s, l)) :
    (p.move π).prior = some (s.move π, π l) := by simp [move, h]

lemma move_move : (p.move π).move σ = p.move (σ * π) := by
  cases p with | mk c v =>
  cases v
  · rfl
  · simp [move, Stock.move_move]

lemma move_one : p.move 1 = p := by
  have h (s : r.Stock i) : s.move 1 = s := Stock.move_eq_of_fixed _ (by intros; rfl)
  cases p with | mk c v =>
  cases v
  · rfl
  · simp [move, h]

variable {p} {q : r.Step i}

lemma Valid.move (h : p.Valid) : (p.move π).Valid := by
  cases p with | mk c v =>
  cases v with
  | none => exact h
  | some v =>
    obtain ⟨s, l⟩ := v
    simp only [Step.Valid, move, Option.map_some] at h ⊢
    rw [Stock.mem_move, Equiv.symm_apply_apply, ← Stock.move_insert]
    exact ⟨h.1.move _, h.2.1, h.2.2.move _⟩

lemma Before.move (h : p.Before q) : (p.move π).Before (q.move π) := by
  cases p with | mk c v =>
  cases q with | mk d w =>
  cases v <;> cases w <;> try exact h
  simp only [Step.Before, Step.move, Option.map_some] at h ⊢
  rw [← Stock.move_insert]
  exact Stock.move_subset _ h

end Step

namespace Addr

/-- Relabel the address. -/
def move (π : r.Shuffle) (a : r.Addr) : r.Addr := fun i ↦ (a i).move (π i)

variable (π σ : r.Shuffle) (a : r.Addr)

lemma cells_move : (a.move π).cells = a.cells := rfl

lemma move_move : (a.move π).move σ = a.move (σ * π) :=
  funext fun _ ↦ Step.move_move ..

variable {a} {a' : r.Addr} {t : ℕ}

lemma Agree.move (h : a.Agree a' t) : (a.move π).Agree (a'.move π) t :=
  fun i hi ↦ congrArg (Step.move _) (h i hi)

lemma Valid.move (h : a.Valid) : (a.move π).Valid := fun i ↦ (h i).move _

lemma Sound.move (h : a.Sound t) : (a.move π).Sound t :=
  fun i hi ↦ (h i hi).move _

lemma Before.move (h : a.Before a') : (a.move π).Before (a'.move π) := by
  obtain ⟨i, h1, h2⟩ := h
  exact ⟨i, h1.move _, h2.move _⟩

lemma Tracks.move {l} (h : a.Tracks l) :
    (a.move π).Tracks (fun i ↦ π i (l i)) := by
  intro i s l' hs
  simp only [Addr.move, Step.move, Option.map_eq_some_iff, Prod.mk.injEq] at hs
  obtain ⟨v, hv, -, rfl⟩ := hs
  exact congrArg (π i) (h i _ _ hv)

end Addr

namespace Credit

/-- Symmetric credits have rates independent of label names,
and the bill is invariant under relabeling the stock. -/
structure Symmetric (w : r.Credit) : Prop where
  rate (π : r.Shuffle) (a : r.Addr) (t : ℕ) :
    w.rate (a.move π) t = w.rate a t
  bill (a : r.Addr) (i : Fin b.D) (π : Equiv.Perm (r.Label i)) (s : r.Stock i) :
    w.bill a i (s.move π) = w.bill a i s

variable (w : r.Credit)

/-- Credit averaged over all relabelings. -/
def averaged : r.Credit where
  root := w.root
  rate a t := 𝔼 π, w.rate (a.move π) t
  bill a i s := 𝔼 π, w.bill (a.move π) i (s.move (π i))
  root_mem := w.root_mem
  rate_zero a := by simp [w.rate_zero]
  rate_congr h := expect_congr rfl fun _ _ ↦ w.rate_congr (h.move _)
  bill_congr h := funext fun _ ↦ expect_congr rfl fun π _ ↦ by rw [w.bill_congr (h.move π)]
  rate_mem ht ha :=
    ⟨expect_nonneg fun _ _ ↦ (w.rate_mem ht (ha.move _)).1,
      expect_le univ_nonempty fun _ _ ↦ (w.rate_mem ht (ha.move _)).2⟩
  bill_mem ha hs :=
    ⟨expect_nonneg fun _ _ ↦ (w.bill_mem (ha.move _) (hs.move _)).1,
      expect_le_expect fun _ _ ↦ (w.bill_mem (ha.move _) (hs.move _)).2⟩
  bill_step {a i s l} ha hp := by
    rw [← expect_sub_distrib, mul_expect]
    refine expect_congr rfl fun π _ ↦ ?_
    rw [Stock.move_insert]
    exact w.bill_step (ha.move _) (Step.prior_move _ _ hp)
  bill_mono ha hs ht hst :=
    expect_le_expect fun _ _ ↦
      w.bill_mono (ha.move _) (hs.move _) (ht.move _) (Stock.move_subset _ hst)
  bill_supermod ha hs ht hi hu := by
    rw [← expect_add_distrib, ← expect_add_distrib]
    refine expect_le_expect fun π _ ↦ ?_
    rw [Stock.move_inter, Stock.move_union]
    refine w.bill_supermod (ha.move _) (hs.move _) (ht.move _) ?_ ?_
    · rw [← Stock.move_inter]; exact hi.move _
    · rw [← Stock.move_union]; exact hu.move _

lemma root_averaged : w.averaged.root = w.root := rfl

lemma rate_averaged (a : r.Addr) (t : ℕ) :
    w.averaged.rate a t = 𝔼 π, w.rate (a.move π) t := rfl

lemma symmetric_averaged : w.averaged.Symmetric where
  rate π a t :=
    Fintype.expect_equiv (Equiv.mulRight π) _ _ fun σ ↦ by rw [Addr.move_move]; rfl
  bill a i π s := by
    let τ : r.Shuffle := update 1 i π
    refine Fintype.expect_equiv (Equiv.mulRight τ) _ _ fun σ ↦ ?_
    simp only [Stock.move_move, Equiv.coe_mulRight, Pi.mul_apply, τ, update_self]
    refine congrFun ?_ _
    exact w.bill_congr fun j hj ↦ by
      have h : j ≠ i := Fin.ne_of_lt hj
      simp [Addr.move, h]

end Credit


/-! ### Single-axis costs -/

variable (r) in
/-- Independent uniform block on each axis. -/
abbrev Blocks := Fin b.D → Fin r.k

variable (r) in
/-- Aggregated costs at a history before placing requests at axis i. -/
@[ext]
structure Market (i : Fin b.D) where
  price : ℝ
  bill : r.Stock i → ℝ

/-- Good behavior of a market, including label symmetry. -/
structure Market.Fair (M : r.Market i) : Prop where
  price_mem : M.price ∈ Set.Icc (0:ℝ) 1
  bill_mem {s : r.Stock i} : s.Valid → M.bill s ∈ Set.Icc 0 M.price
  mono {s t : r.Stock i} : s.Valid → t.Valid → s ⊆ t → M.bill s ≤ M.bill t
  supermod {s t : r.Stock i} :
    s.Valid → t.Valid → Stock.Valid (s ∩ t) → Stock.Valid (s ∪ t) →
    M.bill s + M.bill t ≤ M.bill (s ∩ t) + M.bill (s ∪ t)
  move (π : Equiv.Perm (r.Label i)) (s : r.Stock i) : M.bill (s.move π) = M.bill s

namespace Credit

variable (w : r.Credit)

/-- Generate a market from placements depending on the block choices. -/
def market (i : Fin b.D) (a : r.Blocks → r.Addr) : r.Market i where
  price := 𝔼 u, w.rate (a u) i.val
  bill s := 𝔼 u, w.bill (a u) i s

lemma market_congr {a a' : r.Blocks → r.Addr}
    (h : ∀ u, (a u).Agree (a' u) i.val) :
    w.market i a = w.market i a' := by
  ext s
  · exact expect_congr rfl fun u _ ↦ w.rate_congr (h u)
  · exact expect_congr rfl fun u _ ↦ congrFun (w.bill_congr (h u)) _

variable [NeZero r.k]

lemma market_fair (hw : w.Symmetric) {a : r.Blocks → r.Addr}
    (ha : ∀ u, (a u).Sound i.val) :
    (w.market i a).Fair where
  price_mem :=
    ⟨expect_nonneg fun u _ ↦ (w.rate_mem i.isLt.le (ha u)).1,
      expect_le univ_nonempty fun u _ ↦ (w.rate_mem i.isLt.le (ha u)).2⟩
  bill_mem hs :=
    ⟨expect_nonneg fun u _ ↦ (w.bill_mem (ha u) hs).1,
      expect_le_expect fun u _ ↦ (w.bill_mem (ha u) hs).2⟩
  mono hs ht h := expect_le_expect fun u _ ↦ w.bill_mono (ha u) hs ht h
  supermod hs ht hi hu := by
    simp only [market, ← expect_add_distrib]
    exact expect_le_expect fun u _ ↦ w.bill_supermod (ha u) hs ht hi hu
  move _ _ := expect_congr rfl fun _ _ ↦ hw.bill ..

/-- A forward step consuming one fixed cell. The stock used at this
step may depend on the current block, but only that block.
In contrast, the placements *earlier* may not depend on that block. -/
lemma market_step
    (a : r.Blocks → r.Addr) (c : r.Cell i) (l : r.Label i) (s : Fin r.k → r.Stock i)
    (ha : ∀ u, (a u).Sound (i.val + 1))
    (hp : ∀ u, a u i = ⟨c, some (s (u i), l)⟩)
    (hind : ∀ u v, (a u).Agree (a (update u i v)) i.val) :
    (𝔼 v, ((w.market i a).bill (insert (l, c) (s v)) - (w.market i a).bill (s v))) =
    r.mass i c * 𝔼 u, w.rate (a u) (i.val + 1) := by
  rw [EllipticRank.Inv.Palette.expect_update (fun u ↦ w.rate (a u) _) i]
  simp only [market, ← expect_sub_distrib]
  rw [expect_comm]
  simp only [mul_expect]
  refine expect_congr rfl fun u _ ↦ expect_congr rfl fun v _ ↦ ?_
  rw [w.bill_congr (hind u v)]
  have hs := hp (update u i v)
  rw [update_self] at hs
  have hd := w.bill_step (i := i) (s := s v) (l := l) (ha (update u i v)) (by rw [hs])
  rw [hs] at hd
  exact hd

end Credit

end OAI.NumberTheory.BSD.C04.G.Round
