module
public import OAI.NumberTheory.HeckeWeil.Flats.Sort.Pass
public import OAI.NumberTheory.HeckeWeil.Flats.Wire

/-! Stable sorting circuits. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats

variable {n : ℕ} {α β : Type}

/-- Reorder data by stable sorting of keys. -/
def reorder [LinearOrder α] (keys : Fin n → α) (data : Fin n → β) :=
  data ∘ Tuple.sort keys

/-- Original index at each sorted position. -/
def sortIdx [LinearOrder α] (keys : Fin n → α) : Fin n → Fin n := Tuple.sort keys

/-- Sorted position of each index. -/
def sortRank [LinearOrder α] (keys : Fin n → α) : Fin n → Fin n :=
  (Tuple.sort keys).symm

namespace Bitonic

open scoped Classical

variable {h : ℕ} {R : Type}

@[oom_hint] theorem card_pos : Nat.card (Pos h) = 2 ^ h := Nat.card_fin _

lemma pass_cost [Bus R] [Finite (Pin R)] (p : Pass h) {k : ℕ} {le : R → R → Prop}
    (cmp : Gates (fun q : R × R => le q.1 q.2) k) :
    Gates (p.step le) (2 ^ h * 1024 * (1 + k + width R)) := by
  unfold Pass.step
  wire [cmp]
  oom

lemma act_cost [Bus R] [Finite (Pin R)] (ps : List (Pass h)) {k : ℕ} {le : R → R → Prop}
    (cmp : Gates (fun q : R × R => le q.1 q.2) k) :
    Gates (act ps le) (ps.length * (2 ^ h * 1024 * (1 + k + width R))) := by
  induction ps with
  | nil =>
    change Gates (fun x : Pos h → R => x) _
    wire; oom
  | cons p ps ih =>
    change Gates (fun x => act ps le (p.step le x)) _
    wire [pass_cost p cmp, ih]
    rw [List.length_cons, add_mul, one_mul]
    oom

attribute [oom_hint] length_network

/-- If original entries precede all padding by key, a sorting permutation
on the padded array sorts original entries into exactly the unpadded prefix. -/
theorem seq_sorted {γ : Type*} [LinearOrder γ] {m : ℕ} (lt : n ≤ m)
    (x : Fin m → R) (σ : Equiv.Perm (Fin m)) (key : R → γ)
    (mono : Monotone (key ∘ x ∘ σ))
    (sep : ∀ i j : Fin m, i.val < n → n ≤ j.val → key (x i) < key (x j)) :
    ∃ τ : Equiv.Perm (Fin n), ∀ i, σ (Fin.castLE lt i) = Fin.castLE lt (τ i) := by
  have ok (i : Fin n) : (σ (Fin.castLE lt i)).val < n := by
    by_contra! hn
    let a (j : Fin n) := σ.symm (Fin.castLE lt j)
    have h (j) : (a j).val < i.val := by
      by_contra! h
      have e := mono (show Fin.castLE lt i ≤ a j from h)
      exact (sep _ _ j.isLt hn).not_ge (by simpa [a] using e)
    have hinj : Function.Injective (fun j => (⟨(a j).val, h j⟩ : Fin i.val)) := by
      intro j k e
      have e' := congrArg Fin.val e
      exact Fin.castLE_injective lt (σ.symm.injective (Fin.ext e'))
    have := Fintype.card_le_of_injective _ hinj
    simp [Nat.not_le.mpr i.isLt] at this
  let f i := (⟨_, ok i⟩ : Fin n)
  have hinj : Function.Injective f := by
    intro j k e
    have e' := congrArg Fin.val e
    exact Fin.castLE_injective lt (σ.injective (Fin.ext e'))
  exact ⟨Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hinj), fun _ => rfl⟩

@[oom_inline] abbrev Item (n : ℕ) (α β : Type) := Bool × α × Fin n × β

variable [LinearOrder α]

def key (x : Item n α β) : Bool ×ₗ (α ×ₗ Fin n) :=
  toLex (x.1, toLex (x.2.1, x.2.2.1))

/-- Key for sorting: padding bit first (unpadded sorts first), requested key,
then input position for stability. Dummy positions are copies with padding bit set. -/
def packet (i : Fin n) (a : Fin n → α) (b : Fin n → β) (j : Pos h) : Item n α β :=
  if hj : j.val < n then
    let k := (⟨j.val, hj⟩ : Fin n)
    (false, a k, k, b k)
  else (true, a i, i, b i)

def route (i : Fin n) (a : Fin n → α) (b : Fin n → β) : Pos h → Item n α β :=
  act (network h) (fun x y => key x ≤ key y) (packet i a b)

theorem route_data (lt : n ≤ 2 ^ h) (i : Fin n) (a : Fin n → α) (b : Fin n → β) (j : Fin n) :
    (route i a b (Fin.castLE lt j)).2.2.2 = reorder a b j := by
  let x : Pos h → Item n α β := packet i a b
  obtain ⟨σ, e⟩ : ∃ σ : Equiv.Perm (Pos h), route i a b = x ∘ σ := perm ..
  have mono : Monotone (key ∘ x ∘ σ) := by rw [← e]; exact sorted key x
  obtain ⟨τ, d⟩ := seq_sorted lt x σ key mono (by
    intro j k hj hk
    unfold key
    apply Prod.Lex.toLex_lt_toLex.mpr
    left
    simp [x, packet, hj, hk.not_gt])
  have early (k : Fin n) : x (σ (Fin.castLE lt k)) =
      (false, a (τ k), τ k, b (τ k)) := by
    rw [d]
    simp [x, packet]
  have rel (k l : Fin n) (le : k ≤ l) : a (τ k) < a (τ l) ∨ a (τ k) = a (τ l) ∧ τ k ≤ τ l := by
    have := mono (show Fin.castLE lt k ≤ Fin.castLE lt l from le)
    simpa [early, key, Prod.Lex.toLex_le_toLex] using this
  have : τ = Tuple.sort a := Tuple.eq_sort_iff.mpr
    ⟨fun k l le => (rel k l le).elim le_of_lt (fun p => p.1.le),
     fun k l lt eq => ((rel k l lt.le).resolve_left (not_lt.mpr eq.ge)).2.lt_of_ne
        (τ.injective.ne lt.ne)⟩
  rw [e, Function.comp_apply, early, this]
  rfl

theorem ble : Gates (fun p : Bool × Bool => p.1 < p.2) 32 := by
  have h : Gates (fun p : Bool × Bool => (!(p.1)) = true ∧ p.2 = true) 32 := by wire; oom
  exact h.congr (by rintro ⟨_ | _, _ | _⟩ <;> simp)

variable [Bus α] [Bus β] [Finite (Pin α)]

theorem key_cmp {k : ℕ} (cmp : Gates (fun p : α × α => p.1 ≤ p.2) k) :
    Gates (fun p : Item n α β × Item n α β => key p.1 ≤ key p.2)
      (2 ^ 24 * (1 + k + width α + Nat.clog 2 n)) := by
  have lt : Gates (fun p : α × α => p.1 < p.2) (k + 1) := by
    rw [show (fun p : α × α => p.1 < p.2) = fun p => ¬p.2 ≤ p.1 by ext; simp]
    wire [cmp]; oom
  simp only [key, Prod.Lex.toLex_le_toLex]
  wire [ble, lt]
  oom

end Bitonic

open Bitonic

variable [LinearOrder α] [Bus α] [Bus β] [Finite (Pin α)] [Finite (Pin β)]

@[oom_hint] def sortCost (n w : ℕ) :=
  2 ^ (shield 64) * (1 + n) * (1 + Nat.clog 2 n) ^ 2 * (1 + Nat.clog 2 n + w)

@[wire_rule] theorem Gates.reorder_wire {k : ℕ}
    (cmp : Gates (fun p : α × α => p.1 ≤ p.2) k) :
    Gates (fun p : (Fin n → α) × (Fin n → β) => reorder p.1 p.2)
      (sortCost n (k + width α + width β)) := by
  cases isEmpty_or_nonempty (Fin n)
  · refine Gates.congr (f := fun p => p.2) ?_ (fun _ => Subsingleton.elim ..)
    wire; oom
  let i := Classical.ofNonempty (α := Fin n)
  let h := Nat.clog 2 n
  have lt : n ≤ 2 ^ h := Nat.le_pow_clog (by decide) n
  refine Gates.congr (f := fun p : (Fin n → α) × (Fin n → β) =>
    let y := route (h := h) i p.1 p.2
    fun j => (y (Fin.castLE lt j)).2.2.2)
    ?_ (fun _ => funext (route_data lt i _ _))
  unfold route
  wire [act_cost (le := fun x y => key x ≤ key y) (network h)
    (key_cmp (β := β) (n := n) cmp), packet]
  oom

@[wire_rule] theorem Gates.sortIdx_wire {k : ℕ}
    (cmp : Gates (fun p : α × α => p.1 ≤ p.2) k) :
    Gates (@sortIdx n α _) (sortCost n (k + width α + width (Fin n))) := by
  change Gates (fun x : Fin n → α => reorder x id) _
  wire [cmp]; simp

omit [Bus α] [Finite (Pin α)] in
theorem sortRank_eq (keys : Fin n → α) : sortRank keys = sortIdx (sortIdx keys) := by
  unfold sortRank sortIdx
  rw [Tuple.sort_perm]
  rfl

@[wire_rule] theorem Gates.sortRank_wire {k : ℕ}
    (cmp : Gates (fun p : α × α => p.1 ≤ p.2) k) :
    Gates (@sortRank n α _) (2 ^ (shield 32) * sortCost n (k + width α)) := by
  rw [funext sortRank_eq]
  wire [cmp]; oom

end OAI.NumberTheory.HeckeWeil.Flats
