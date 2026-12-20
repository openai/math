module

public import OAI.NumberTheory.HeckeWeil.AR.Rank
public import OAI.NumberTheory.RankCircuits.Cash

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C04.G.Move

open HeckeWeil.AR Finset

/-- Which real upper bounds on cost are valid? -/
structure Wallet (L : Type*) [RankLat L] where
  can : L → ℝ → Prop
  mono {X : L} {e f} : can X e → e ≤ f → can X f
  bot : can ⊥ 0
  nonneg {X : L} {e} : can X e → 0 ≤ e
  least {X : L} {e} : can X e → ∃ x, can X x ∧ ∀ y, can X y → x ≤ y

namespace Wallet

variable {L : Type*} [RankLat L] (B : Wallet L)
variable {X Y P W : L} {k e f c : ℝ}

/-- Local excess/angle price charged at comparison of X and Y.
Total cost decreases by at least `p` when replacing by join and meet. -/
def Credit (X Y : L) (p : ℝ) : Prop :=
  ∀ ⦃x y⦄, B.can X x → B.can Y y →
    ∃ r s, B.can (X ⊓ Y) r ∧ B.can (X ⊔ Y) s ∧ r + s + p ≤ x + y

/-- Above `P`, adjoining `X` lowers cost at rate `k` up to `e`. -/
def Pays (P X : L) (k e : ℝ) : Prop :=
  ∀ ⦃W c⦄, P ≤ W → B.can W c → B.can (X ⊔ W) (c - k * gap X W + e)

variable {B}

lemma Credit.mono (h : B.Credit X Y e) (hle : f ≤ e) : B.Credit X Y f := by
  intro x y hx hy
  obtain ⟨r,s,rh,sh,h⟩ := h hx hy
  exact ⟨_,_,rh,sh, (add_le_add le_rfl hle).trans h⟩

lemma Credit.bound (h : B.Credit X Y e) {x y : ℝ} (hx : B.can X x) (hy : B.can Y y) :
    e ≤ x + y := by
  obtain ⟨r,s,rh,sh,h⟩ := h hx hy
  exact (le_add_of_nonneg_left (add_nonneg (B.nonneg rh) (B.nonneg sh))).trans h

lemma Pays.weaken {k' : ℝ} (h : B.Pays P X k e) (hk : k' ≤ k) (he : e ≤ f) :
    B.Pays P X k' f := by
  intro W c hle hc
  exact B.mono (h hle hc) (add_le_add
    (sub_le_sub le_rfl (mul_le_mul_of_nonneg_right hk (gap_nonneg ..))) he)


lemma Pays.sup (hx : B.Pays P X k e) (hy : B.Pays P Y k f) :
    B.Pays P (X ⊔ Y) k (e+f) := by
  intro W c hle hc
  rw [sup_assoc]
  refine B.mono (hx (hle.trans le_sup_right) (hy hle hc)) ?_
  simp only [gap_eq_sup, sup_assoc]
  exact le_of_eq (by ring)

lemma pays_sup {J : Type*} {s : Finset J} {x : J → L}
    (h : ∀ j ∈ s, B.Pays P (x j) k e) :
    B.Pays P (s.sup x) k (s.card * e) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro W c _ hc
    simpa [gap_eq_sup] using hc
  | @insert j s hj ih =>
    rw [sup_insert, card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      add_comm]
    rw [forall_mem_insert] at h
    exact h.1.sup (ih h.2)

/-- New high level charge via sublevel lower bound. -/
lemma pays_of_lower
    (upper : B.can X (len X + e))
    (lower : ∀ {V w}, V ≤ X → B.can V w → len V - f ≤ w)
    (submod : ∀ W, B.Credit X W 0) :
    B.Pays ⊥ X (-1) (e+f) := by
  intro W c _ hc
  obtain ⟨r,s,rh,sh,h⟩ := submod W upper hc
  apply B.mono sh
  rw [gap_eq]
  cash only [h, lower inf_le_left rh]

/-- Old high level charge via angle with all larger cuts over the new join. -/
lemma pays_of_credit
    (upper : B.can X e)
    (ang : ∀ W, P ≤ W → B.Credit X W (k * gap X W - f)) :
    B.Pays P X k (e+f) := by
  intro W c hle hc
  obtain ⟨r,s,rh,sh,h⟩ := ang W hle upper hc
  apply B.mono sh
  cash only [h, B.nonneg rh]

lemma Pays.upper (h : B.Pays ⊥ X (-1) e) : B.can X (len X + e) := by
  simpa [gap_eq_sup] using h le_rfl B.bot

/-- Combining new join and angle estimate for test. -/
lemma Pays.join {t : ℝ} (h : B.Pays ⊥ P (-1) e)
    (hx : B.can X c) (ang : B.Credit P X (t - len (P ⊓ X))) :
    B.can (P ⊔ X) (len P + e + c - t) := by
  obtain ⟨p,hp,hmin⟩ := B.least h.upper
  obtain ⟨r,s,rh,sh,hs⟩ := ang hp hx
  have add := h bot_le rh
  rw [gap_eq_sup, sup_inf_self] at add
  apply B.mono sh
  cash only [hs, hmin _ add]

/-- Cumulative spending across a threshold grid.

Inductively we add higher layers first. We formulate the induction
in reverse: for a fixed gap target `X`, taking more layers remains
possible after an arbitrary initial enlargement to `W`.
-/
lemma pays_grid {n : ℕ} {x : ℕ → L} (hk : 0 ≤ k)
    (h : ∀ j < n, B.Pays P (x j) ((j+1 : ℝ) * k) e)
    (X : L) (hw : P ≤ W) (hc : B.can W c) :
    (∑ j ∈ range n, k * gap (x j) X) ≤
      c + n * (k * gap W X + e) := by
  induction n generalizing W c with
  | zero => simpa using B.nonneg hc
  | succ n ih =>
    have step := h n n.lt_succ_self hw hc
    have hw' : P ≤ x n ⊔ W := hw.trans le_sup_right
    have prev := ih (fun j hj => h j (Nat.lt_succ_of_lt hj)) hw' step
    have g :
        gap (x n ⊔ W) X ≤ gap (x n) W + gap W X :=
      (gap_triangle _ W _).trans (le_of_eq (by simp [gap_eq_sup]))
    have a := mul_le_mul_of_nonneg_left (gap_triangle (x n) W X) hk
    have b := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left g hk) (Nat.cast_nonneg n)
    rw [sum_range_succ, Nat.cast_succ]
    cash only [prev, a, b]

end Wallet
end OAI.NumberTheory.BSD.C04.G.Move
