module
public import OAI.Geometry.Langlands.EF.TCGrid.Basic
public import OAI.Geometry.Langlands.EF.DSLOps
public import Mathlib.Data.Fin.Tuple.Sort

import Mathlib.Algebra.Order.BigOperators.Group.Finset
/-! Prefix identities to control volumes for data-dependent interval sums. -/

@[expose] public section
noncomputable section
namespace OAI.Geometry.Langlands.EF.TCGrid.Prefix

variable {ι κ : Type} [Finite ι] [Finite κ] {n m w : ℕ}

def prior (v : Fin n → BitVec w) (i : Fin n) : BitVec w :=
  states n (fun a j => a + v j) 0 i.castSucc

lemma prior_eq (v : Fin n → BitVec w) (i : Fin n) :
    prior v i = BitVec.ofNat w (∑ j, if j < i then (v j).toNat else 0) := by
  suffices ∀ k : Fin (n+1), states n (fun a j => a + v j) 0 k =
      BitVec.ofNat w (∑ j, if j.castSucc < k then (v j).toNat else 0) from this i.castSucc
  intro k
  induction k using Fin.induction with
  | zero => simp
  | succ k ih =>
    rw [states_succ, ih]
    have f (j : Fin n) : (if j.castSucc < k.succ then (v j).toNat else 0) =
        (if j.castSucc < k.castSucc then (v j).toNat else 0) +
          (if j = k then (v j).toNat else 0) := by
      simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> omega
    simp_rw [f]
    rw [Finset.sum_add_distrib, BitVec.ofNat_add]
    simp

abbrev perm (keys : Fin n → BitVec m) :=
  Tuple.sort (BitVec.toNat ∘ keys)

def pool (keys : Fin n → BitVec m) (v : Fin n → BitVec w) : Fin n → BitVec w :=
  prior (v ∘ perm keys) ∘ (perm keys).symm

lemma perm_inv {v} (h : n ≤ 2^v) (σ : Equiv.Perm (Fin n)) :
    perm (fun i ↦ BitVec.ofNat v (σ i).val) = σ.symm := by
  have val (i : Fin n) :
      (BitVec.ofNat v i.val).toNat = i.val := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_lt_of_le i.isLt h)]
  let f (i : Fin n) := (BitVec.ofNat v i.val).toNat
  change Tuple.sort (f ∘ σ) = _
  have hf : StrictMono f := by simp [StrictMono, f, val]
  ext i
  apply Fin.val_eq_of_eq
  apply σ.injective
  rw [Equiv.apply_symm_apply]
  apply hf.injective
  have e := Tuple.comp_perm_comp_sort_eq_comp_sort (f := f) (σ := σ)
  rw [Tuple.sort_eq_refl_iff_monotone.mpr hf.monotone] at e
  exact congrFun e i

lemma pool_eq (keys : Fin n → BitVec m) (v : Fin n → BitVec w) (i : Fin n) :
    pool keys v i =
      BitVec.ofNat w (∑ j, if (perm keys).symm j < (perm keys).symm i then (v j).toNat else 0) := by
  rw [pool, Function.comp_apply, prior_eq, ← (perm keys).symm.sum_comp]
  simp only [Function.comp_apply, Equiv.apply_symm_apply]

lemma cat_val (x : BitVec m) (y : BitVec n) :
    (x ++ y).toNat = x.toNat * 2^n + y.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]

lemma cat_lt (x x' : BitVec m) (y y' : BitVec n) :
    (x ++ y).toNat < (x' ++ y').toNat ↔
      x.toNat < x'.toNat ∨ x.toNat = x'.toNat ∧ y.toNat < y'.toNat := by
  rw [cat_val, cat_val]
  rcases lt_trichotomy x.toNat x'.toNat with h|h|h
  · have := Nat.mul_le_mul_right (2^n) (show x.toNat + 1 ≤ x'.toNat from h)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  · rw [h]; omega
  · have := Nat.mul_le_mul_right (2^n) (show x'.toNat + 1 ≤ x.toNat from h)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega

/-- Prefix sums in parallel, truncated to words. -/
def lower (q : ι → BitVec m) (k : κ → BitVec m) (v : κ → BitVec w) (i : ι) : BitVec w :=
  BitVec.ofNat w (∑ᶠ j, if (k j).toNat < (q i).toNat then (v j).toNat else 0)

def both {α : Type} (e : (ι ⊕ κ) ≃ Fin n) (x : ι → α) (y : κ → α) : Fin n → α :=
  Sum.elim x y ∘ e.symm

lemma lower_eq (e : (ι ⊕ κ) ≃ Fin n)
    (q : ι → BitVec m) (k : κ → BitVec m) (v : κ → BitVec w) (i : ι) :
    lower q k v i =
      pool (both e (fun i => q i ++ 0#1) (fun j => k j ++ 1#1))
        (both e (fun _ => 0) v) (e (.inl i)) := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  set keys := both e (fun i => q i ++ 0#1) (fun j => k j ++ 1#1)
  set s := (perm keys).symm
  have test (j) : s (e (.inr j)) < s (e (.inl i)) ↔ (k j).toNat < (q i).toNat := by
    have le {x y} (h : s x ≤ s y) : (keys x).toNat ≤ (keys y).toNat := by
      simpa [s, perm] using Tuple.monotone_sort (BitVec.toNat ∘ keys) h
    constructor
    · intro h
      have := le h.le
      simp only [keys, both, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl,
        Sum.elim_inr, cat_val] at this
      change _ * 2 + 1 ≤ _ * 2 + 0 at this
      omega
    · intro h
      apply lt_of_not_ge
      intro h'
      apply (le h').not_gt
      simp only [keys, both, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl,
        Sum.elim_inr, cat_lt]
      exact .inl h
  rw [pool_eq, ← e.sum_comp, Fintype.sum_sum_type, lower, finsum_eq_sum_of_fintype]
  rw [show (perm keys).symm = s from rfl]
  simp [test, both]


def window (q q' : ι → BitVec w) (k k' v : κ → BitVec w) (i : ι) : BitVec w :=
  BitVec.ofNat w (∑ᶠ j,
    if (k j).toNat = (q i).toNat ∧ (k' j).toNat < (q' i).toNat then (v j).toNat else 0)

omit [Finite ι] in
lemma window_eq (q q' : ι → BitVec w) (k k' v : κ → BitVec w) (i : ι) :
    window q q' k k' v i =
      lower (fun i => q i ++ q' i) (fun j => k j ++ k' j) v i - lower q k v i := by
  let := Fintype.ofFinite κ
  suffices lower (fun i => q i ++ q' i) (fun j => k j ++ k' j) v i =
      window q q' k k' v i + lower q k v i by rw [this, BitVec.add_sub_cancel]
  unfold lower window
  simp only [finsum_eq_sum_of_fintype, cat_lt]
  rw [← BitVec.ofNat_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> omega


/-! Returning to columns -/

abbrev Arg (ι κ : Type) (w : ℕ) :=
  (ι → BitVec w) × (ι → BitVec w) × (κ → BitVec w) × (κ → BitVec w) × (κ → BitVec w)

def read (x : Arg ι κ w) : ι → BitVec w :=
  window x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2

variable {g : TCGrid} {γ X : Type} [Bits X] {enc : γ → X} {p : ℕ}

def argOf (q q' : ι → ℕ) (k k' v : κ → ℕ) : Arg ι κ w :=
  (fun i => BitVec.ofNat w (q i), fun i => BitVec.ofNat w (q' i),
    fun i => BitVec.ofNat w (k i), fun i => BitVec.ofNat w (k' i),
    fun i => BitVec.ofNat w (v i))

/-- Volume bound on `read` yields column batch sums. -/
lemma col_of_tc (hw : w = g.w * (p+1))
    (tc : TC (g.N * w^9) (read (ι := ι) (κ := κ) (w := w)))
    {q q' : γ → ι → ℕ} {k k' v : γ → κ → ℕ}
    (arg : g.Has enc p (fun a => argOf (w := w) (q a) (q' a) (k a) (k' a) (v a)))
    (ci : Nat.card ι ≤ g.N) (ck : Nat.card κ ≤ g.N)
    (bq : ∀ a i, q a i < 2^w) (bq' : ∀ a i, q' a i < 2^w)
    (bk : ∀ a i, k a i < 2^w) (bk' : ∀ a i, k' a i < 2^w)
    (bv : ∀ a i, v a i < 2^(g.w * p)) :
    g.Col enc (p+1) (fun a i =>
      ∑ᶠ j, if k a j = q a i ∧ k' a j < q' a i then v a j else 0) := by
  subst w
  refine ⟨ci, ?_, (arg.nextTC tc).congr ?_⟩
  · intro a i
    let := Fintype.ofFinite κ
    rw [finsum_eq_sum_of_fintype, Nat.mul_add, Nat.mul_one,
      Nat.add_comm _ g.w, Nat.pow_add]
    refine lt_of_le_of_lt ?_ (Nat.mul_lt_mul_of_pos_right (lt_of_le_of_lt ck g.fits)
      (Nat.two_pow_pos _))
    simpa [Nat.card_eq_fintype_card] using Finset.sum_le_sum (s := Finset.univ)
      (fun j _ => show (if k a j = q a i ∧ k' a j < q' a i then v a j else 0) ≤ 2^(g.w*p) by
        split; exact (bv a j).le; exact Nat.zero_le _)
  · intro a
    funext i
    simp only [read, argOf, window, BitVec.toNat_ofNat]
    congr 1
    apply finsum_congr
    intro j
    have vv := lt_of_lt_of_le (bv a j) (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left _ (Nat.le_succ p)))
    rw [Nat.mod_eq_of_lt (bk ..), Nat.mod_eq_of_lt (bk' ..),
      Nat.mod_eq_of_lt (bq ..), Nat.mod_eq_of_lt (bq' ..), Nat.mod_eq_of_lt vv]

end OAI.Geometry.Langlands.EF.TCGrid.Prefix
