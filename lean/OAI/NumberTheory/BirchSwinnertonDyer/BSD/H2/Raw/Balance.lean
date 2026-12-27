module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Test
public import Mathlib.Analysis.Real.Sqrt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Budgeting.Budget
import Mathlib.Tactic.Positivity

/-!
# Balancing and padding

Control the tensor powers of a sum of **equal width** blocks
by tensor powers of that exact pair, up to a test spacer on extra
copies over the unit. Use this in the maximal height construction (H2)
and synchronization.

Informally: tensor out, regroup atoms by type. Each leaf of the
expansion tree of the 2n-fold power would like to have exactly n of
each of the two types. The expected mismatch is only of order √n.
Conditional on a mismatch of k factors, exchange them up to one overall
scalar (absorbed by test spacer), with squared error O(k). Thus root
squared error O(√n), after one suitable global regrouping.

No list bookkeeping needed; reason directly on orbits, build spacer
inductively while bounding error, and use binary variance recurrence.
This keeps exact track of the symmetry on each branch if desired.

Also: padding lemma to pass closure from equal blocks to general pairs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory MonoidalCategory
namespace BSD.H2.Raw

variable {G : Rig} {X : Raw G} {A B D E : G}

private def Paid (x y : X.Orbit) (a : ℝ) : Prop :=
  ∀ ⦃A⦄ (p : X.pt A), X.orb p = x → ∃ E, Gd E (𝟙_ G) ∧
    ∃ (t : Test E) (q : X.pt A),
      X.orb q = y * X.orb (t.eval X) ∧ dist p q ^ 2 ≤ a

private theorem Paid.mk (p q : X.pt A) {y : X.Orbit} {a : ℝ}
    (h : Gd E (𝟙_ G)) (t : Test E)
    (hq : X.orb q = y * X.orb (t.eval X)) (hd : dist p q ^ 2 ≤ a) :
    Paid (X.orb p) y a := by
  intro A' p' h'
  obtain ⟨e,rfl⟩ := orb_eq.mp h'.symm
  exact ⟨E,h,t,e ◃ q, by rwa [orb_act], by rwa [Device.dist_act]⟩

private theorem Paid.shift {x y : X.pt A} {r a : ℝ} (h : dist x (shift r y) ^ 2 ≤ a) :
    Paid (X.orb x) (X.orb y) a := by
  refine mk _ _ (.refl _) (.shift r (.zero _)) ?_ h
  symm
  rw [← orb_ten, Test.eval_shift, Test.eval_zero, ten_shift]
  exact orb_eq.mpr ⟨ρ_ A, by rw [Raw.act_shift, act_rightUnitor]⟩

private theorem Paid.append {x y : X.Orbit} {a : ℝ} (h : Paid x y a) (v : X.Orbit) :
    Paid (x * v) (y * v) a := by
  induction v using Orbit.induction with
  | _ B b =>
    induction x using Orbit.induction with
    | _ A x =>
      obtain ⟨E,g,t,q,hq,hd⟩ := h x rfl
      rw [← orb_ten]
      refine mk _ (q ⊗ₛ b) g t ?_ (by rwa [Device.dist_ten_right])
      rw [orb_ten, hq, mul_right_comm]

private theorem Paid.stack (s : SumFrame A B D)
    {x : X.pt A} {y : X.pt B} {z : X.Orbit} {a b : ℝ}
    (hx : Paid (X.orb x) z a) (hy : Paid (X.orb y) z b) :
    Paid (X.orb s⟬x,y⟭) z (share A B * a + share B A * b) := by
  induction z using Orbit.induction with
  | _ C z =>
    obtain ⟨E,g,t,p,hp,h₁⟩ := hx x rfl
    obtain ⟨E',g',t',q,hq,h₂⟩ := hy y rfl
    obtain ⟨_,⟨d⟩⟩ := (g.trans g'.symm).sum
    refine mk _ s⟬p,q⟭ (d.gd₁.symm.trans g) (.blk d t t') ?_ ?_
    · rw [Test.eval_blk, ← orb_ten, ten_blk]
      exact orb_blk_congr _ _ hp hq
    · rw [dist_blk_sq]
      exact add_le_add (mul_le_mul_of_nonneg_left h₁ (share_pos ..).le)
        (mul_le_mul_of_nonneg_left h₂ (share_pos ..).le)

private theorem Paid.node (s : SumFrame A A D)
    {x y : X.pt A} {v z : X.Orbit} {a b : ℝ}
    (hx : Paid (X.orb x * v) z a) (hy : Paid (X.orb y * v) z b) :
    Paid (X.orb s⟬x,y⟭ * v) z (1/2 * a + 1/2 * b) := by
  induction v using Orbit.induction with
  | _ B w =>
    rw [← orb_ten] at hx hy ⊢
    rw [blk_ten, ← share_self (A ⊗ B)]
    exact stack _ hx hy

private theorem Paid.leaf {x y : X.Orbit} {C : ℝ}
    (hx : ∀ k : ℕ, Paid (x^k) (y^k) (C*k))
    (hy : ∀ k : ℕ, Paid (y^k) (x^k) (C*k))
    {n i j : ℕ} (h : i+j=2*n) :
    Paid (x^i*y^j) (x^n*y^n) (C*|(i:ℝ)-n|) := by
  rcases le_total n i with hni | hin
  · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hni
    have h' := (hx k).append (x^n*y^j)
    rw [← mul_assoc, ← pow_add, mul_left_comm (y^k), ← pow_add,
      show k+j=n by omega, show k+n=i by omega] at h'
    have : (k:ℝ) = i - (n:ℝ) := by simp [hk]
    rwa [← this, abs_of_nonneg (Nat.cast_nonneg k)]
  · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hin
    have h' := (hy k).append (x^i*y^n)
    rw [mul_left_comm (y^k), ← pow_add, ← mul_assoc (x^k), ← pow_add,
      show k+n=j by omega, show k+i=n by omega] at h'
    have : (k:ℝ) = n - (i:ℝ) := by simp [hk]
    rwa [abs_sub_comm, ← this, abs_of_nonneg (Nat.cast_nonneg k)]

/-- Balancing lemma. The one-scalar exchange estimate is the only input:
the squared error for replacing all k copies is O(k) after a scalar shift.
The resulting test spacer lives on an array of copies of grade the unit.
-/
theorem balance (s : SumFrame A A D)
    {x y : X.pt A} {C : ℝ} (hC : 0 ≤ C)
    (thin : ∀ k : ℕ, ∃ t : ℝ, dist (tenPow x k) (shift t (tenPow y k)) ^ 2 ≤ C*k)
    (n : ℕ) :
    ∃ E, Gd E (𝟙_ G) ∧ ∃ (m : Test E) (e : (tPow A n ⊗ tPow A n) ⊗ E ≅ tPow D (2*n)),
      dist (tenPow s⟬x,y⟭ (2*n))
        (e ◃ ((tenPow x n ⊗ₛ tenPow y n) ⊗ₛ m.eval X)) ^ 2 ≤
        C * Real.sqrt (2*n) := by
  let P (i j r : ℕ) (a : ℝ) :=
    Paid (X.orb x ^ i * X.orb y ^ j * X.orb s⟬x,y⟭ ^ r)
      (X.orb x ^ n * X.orb y ^ n) (C*a)
  have hx (k : ℕ) : Paid (X.orb x ^ k) (X.orb y ^ k) (C*k) := by
    obtain ⟨t,ht⟩ := thin k
    simpa only [orb_tenPow] using Paid.shift ht
  have hy (k : ℕ) : Paid (X.orb y ^ k) (X.orb x ^ k) (C*k) := by
    obtain ⟨t,ht⟩ := thin k
    rw [← orb_tenPow, ← orb_tenPow]
    apply Paid.shift (r := -t)
    rw [dist_comm, dist_sq_shift] at ht ⊢
    rw [dist_comm]
    linarith only [ht]
  obtain ⟨a,ha,h⟩ := Budgeting.burn (2*n) (p:=1/2) (q:=1/2)
    (by norm_num) (by norm_num) (by norm_num) P (by
      intro i j hij
      unfold P
      rw [pow_zero, mul_one, Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc (1/2:ℝ)]
      norm_num
      exact Paid.leaf hx hy hij) (by
      intro i j r a b _ hi hj
      unfold P at *
      rw [pow_succ',mul_assoc (X.orb x), mul_assoc (X.orb x)] at hi
      rw [pow_succ',mul_left_comm, mul_assoc] at hj
      rw [pow_succ',mul_left_comm, mul_add, mul_left_comm C, mul_left_comm C]
      exact Paid.node s hi hj)
  unfold P at h
  rw [pow_zero,pow_zero, mul_one, one_mul] at h
  obtain ⟨E,hE,m,q,hq,hd⟩ := h _ (orb_tenPow ..)
  rw [← orb_tenPow, ← orb_tenPow, ← orb_ten, ← orb_ten] at hq
  obtain ⟨e,rfl⟩ := orb_eq.mp hq.symm
  refine ⟨E,hE,m,e,hd.trans (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ?_) hC)⟩
  simpa using ha

/-- Padding with zero to equalize block widths suffices by induction.
An auxiliary additive parameter (e.g. total cost bound) is carried along.
`peel` only removes a zero *first* block. -/
theorem padding {α : Type*} [AddCommMonoid α]
    (P : ∀ {A}, X.pt A → α → Prop)
    (zero : ∀ A, P (0 : X.pt A) 0)
    (act : ∀ {A B} (e : A ≅ B) {x a}, P x a → P (e ◃ x) a)
    (peel : ∀ {A B D} (s : SumFrame A B D) {y a}, P s⟬0,y⟭ a → P y a)
    (double : ∀ {A D} (s : SumFrame A A D) {x y a b}, P x a → P y b → P s⟬x,y⟭ (a+b))
    (s : SumFrame A B D) {x y a b}
    (hx : P x a) (hy : P y b) : P s⟬x,y⟭ (a+b) := by
  induction n : cnt D using Nat.strong_induction_on generalizing A B D x y a b with
  | h n ih =>
    suffices aux : ∀ {A B} (s : SumFrame A B D), cnt A ≤ cnt B →
        ∀ {x y a b}, P x a → P y b → P s⟬x,y⟭ (a+b) by
      rcases le_total (cnt A) (cnt B) with h | h
      · exact aux s h hx hy
      · rw [← blk_swap, add_comm]
        exact aux s.swap h hy hx
    intro A B s h x y a b hx hy
    obtain ⟨_,⟨t⟩⟩ := (Gd.refl B).sum
    rcases h.eq_or_lt with h | h
    · obtain ⟨e⟩ := s.gd.iso h
      simpa using act (t.mapIso s e.symm (.refl _)) (double t (act e hx) hy)
    obtain ⟨U,g,k⟩ := gd_count B (cnt B - cnt A) (by omega)
    obtain ⟨l⟩ := gd_frame g.symm s.gd (by omega)
    apply peel (t.assoc l s)
    rw [blk_assoc]
    apply double t _ hy
    simpa using ih (cnt B) (by have := s.cnt_eq; have := cnt_pos A; omega)
      l (zero _) hx rfl

theorem padding_closure
    (P : ∀ {A}, X.pt A → Prop)
    (zero : ∀ A, P (0 : X.pt A))
    (act : ∀ {A B} (e : A ≅ B) {x}, P x → P (e ◃ x))
    (peel : ∀ {A B D} (s : SumFrame A B D) {y}, P s⟬0,y⟭ → P y)
    (double : ∀ {A D} (s : SumFrame A A D) {x y}, P x → P y → P s⟬x,y⟭)
    (s : SumFrame A B D) {x y}
    (hx : P x) (hy : P y) : P s⟬x,y⟭ :=
  padding (fun x (_ : ℕ) => P x) zero
    (by intros; exact act _ ‹_›)
    (by intros; exact peel _ ‹_›)
    (by intros; exact double _ ‹_› ‹_›)
    s (a:=0) (b:=0) hx hy

/-- Useful for testing a gap against balancing distance errors. -/
theorem balance_gap {g L C : ℝ}
    (h : ∀ n : ℕ, ∃ d : ℝ, d^2 ≤ C * Real.sqrt (2*n) ∧
      (2*n)*g ≤ L * Real.sqrt (2*n) * d) : g ≤ 0 := by
  by_contra! hg
  have hh (n : ℕ) : n * (2*g^2) ≤ (L^2*C) * Real.sqrt (2*n) := by
    obtain ⟨d,hd,hd'⟩ := h n
    by_cases hn : n = 0
    · simp [hn]
    have hp : 0 < (2*(n:ℝ)) := by positivity
    have H := pow_le_pow_left₀ (mul_nonneg hp.le hg.le) hd' 2
    rw [mul_pow, mul_pow (L * _), mul_pow L, Real.sq_sqrt hp.le] at H
    apply (mul_le_mul_iff_right₀ hp).mp
    linarith only [H, mul_le_mul_of_nonneg_left hd (mul_nonneg (sq_nonneg L) hp.le)]
  have bad := Budgeting.vanish (a:=2*g^2) (C:=L^2*C) (L:=2) fun n =>
    ⟨_, by rw [Real.sq_sqrt (by positivity), mul_comm], hh n⟩
  exact (show 0 < 2*g^2 by positivity).not_ge bad

end BSD.H2.Raw

end OAI.NumberTheory.BirchSwinnertonDyer
