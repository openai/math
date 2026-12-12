module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Rep
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window.Definitions
import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window.Counting
import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window.Newton

/-!
# Computing series coefficients

Here we extend the representability calculus to packed data — all coefficients of
a series up to a certain degree. Product of series costs two rounds: one to sum
over distinct terms, one for the binomial multiplicities. It is helpful to allow
an overall extra charge, since we need to compute the expression with a marked
extra slot.

Then we apply this to the Newton iteration of Window. As it already uses products,
addition/subtraction, and masks, this is fairly direct, taking a bit of care with degree
zero. For convergence we appeal to the quadratic accuracy theorem. Thus our use of the
Newton method rather than the paper's degree-by-degree recursion simplifies formula
complexity control. Our bounds on the number of letter operations are quasi-polynomial in the
application; we don't need polynomial bounds in the arguments of the paper's window circuits
lemma.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula

open Window Series

/-- Charges associated to a multiset of slots. -/
def charge {B : ℕ} (s : Multiset (Letter B)) : Charge :=
  ⟨s.card, (s.map Letter.cost).sum, (s.map Letter.scaled).sum, False⟩

@[simp] lemma charge_deg {B : ℕ} (s : Multiset (Letter B)) :
    (charge s).deg = s.card := rfl

@[simp] lemma charge_zero (B : ℕ) : charge (0 : Multiset (Letter B)) = 0 := by
  ext <;> simp [charge]

lemma charge_add {B : ℕ} (s t : Multiset (Letter B)) :
    charge (s + t) = charge s + charge t := by
  ext <;> simp [charge]

/-- Series depending on letter inputs. -/
abbrev Family (p : Setup) := ∀ τ : Input p, Series (Letter p.B) (Matrix p.C p.C τ.R)

variable {p : Setup}

/-- Simultaneous guarantee for all coefficients up to degree `2*k`.
There is no requirement that `c` have positive degree. -/
def Packed (n : ℕ) (c : Charge) (f : Family p) : Prop :=
  ∀ s : Multiset (Letter p.B), s.card ≤ 2 * p.k →
    Rep n (c + charge s) (fun τ => coeff s (f τ))

namespace Packed

variable {c d : Charge} {n n' : ℕ} {f g : Family p}

lemma mono (hf : Packed n c f) (h : n ≤ n') : Packed n' c f :=
  fun _ hs => (hf _ hs).mono h

lemma const {x : Val p} (hx : Rep n c x) : Packed n c (fun τ => const (x τ)) := by
  intro s _
  by_cases hs : s = 0
  · simpa [hs]
  · simp only [coeff_const, ite_eq_right hs]
    exact Rep.zero

lemma one : Packed n 0 (1 : Family p) :=
  const Rep.one

lemma expo : Packed (p := p) 1 0 (fun τ => expo τ.T) := by
  have aux (l : List (Letter p.B)) :
      Rep (p := p) 1 (charge (l : Multiset (Letter p.B))) (fun τ => (l.map τ.T).prod) := by
    induction l with
    | nil =>
      simp only [Multiset.coe_nil, charge_zero, List.map_nil, List.prod_nil]
      exact Rep.one
    | cons a l ih =>
      rw [← Multiset.cons_coe, ← Multiset.singleton_add, charge_add]
      simp only [List.map_cons, List.prod_cons]
      apply Rep.mul _ ih
      simpa [charge] using Rep.letter (p := p) a
  intro s _
  simpa [coeff_expo] using aux s.toList

lemma sub (hf : Packed n c f) (hg : Packed n c g) (hc : 0 < c.deg) :
    Packed (n + 1) c (f - g) := by
  intro s hs
  simp only [Pi.sub_apply, map_sub]
  simp only [sub_eq_add_neg]
  exact Rep.add (by simp; omega) (hf s hs) (hg s hs).neg

lemma mul (hf : Packed n c f) (hg : Packed n d g) : Packed (n + 2) (c + d) (f * g) := by
  intro s hs
  by_cases h : s = 0
  · subst s
    simp only [Pi.mul_apply, coeff_mul_empty]
    apply Rep.mono (n := n) _ (by omega)
    simpa only [charge_zero, add_zero] using! (hf _ hs).mul (hg _ hs)
  have hpos : 0 < s.card := Multiset.card_pos.mpr h
  let pairs := s.antidiagonal
  have hcard : pairs.toFinset.card ≤ p.base :=
    calc
      _ ≤ (2 * p.k + 1) ^ Fintype.card (Letter p.B) := card_antidiagonal_le hs
      _ ≤ (2 * p.k + 1) ^ (2 * p.B + 4) :=
        Nat.pow_le_pow_right (by omega) (by rw [Letter.card]; omega)
      _ ≤ _ := le_max_right ..
  let term (ij : Multiset (Letter p.B) × Multiset (Letter p.B)) : Val p :=
    (fun τ => coeff ij.1 (f τ) * coeff ij.2 (g τ))
  have he : (fun τ => coeff s ((f * g) τ)) = ∑ ij ∈ pairs.toFinset, pairs.count ij • term ij := by
    funext τ
    rw [Pi.mul_apply, coeff_mul, Finset.sum_multiset_map_count, Finset.sum_apply]
    rfl
  rw [he]
  apply Rep.sum (by simp only [Charge.add_deg, charge_deg]; omega) hcard
  rintro ⟨i, j⟩ hij
  have hsum : i + j = s := Multiset.mem_antidiagonal.mp (Multiset.mem_toFinset.mp hij)
  apply Rep.nsmul
  · have hbound : i.card + j.card ≤ 2 * p.k := by rwa [← Multiset.card_add, hsum]
    rw [← hsum, charge_add, add_add_add_comm]
    exact (hf _ (by omega)).mul (hg _ (by omega))
  · calc
      _ ≤ pairs.card := Multiset.count_le_card _ _
      _ = 2 ^ s.card := Multiset.card_antidiagonal s
      _ ≤ p.base ^ (c + d + charge s).deg := by
        simp only [Charge.add_deg, charge_deg]
        have := p.base_ge
        gcongr <;> omega

lemma cut (hf : Packed n c f) (hc : 0 < c.deg) (side : Side) (u : ℝ) (offset : ℕ) :
    Packed (n + 1) c (fun τ => cut side p.t u offset (f τ)) := by
  intro s hs
  simp only [coeff_cut]
  exact (hf _ hs).masked (by simp; omega) _

/-- Variant for correcting a factor. In positive degree this applies a mask and
negates; in degree zero it just returns the identity. -/
lemma correct (hf : Packed n 0 f) (h : ∀ τ, coeff 0 (f τ) = 1) (side : Side) (u : ℝ) :
    Packed (n + 1) 0 (fun τ => 1 - Window.cut side p.t u 0 (f τ - 1)) := by
  intro s hs
  by_cases hs0 : s = 0
  · simp [hs0, coeff_cut, h]
    exact Rep.one
  · simp only [map_sub, coeff_one, coeff_cut, ite_eq_right hs0, map_zero, sub_zero, zero_sub]
    exact ((hf _ hs).masked (by simp [Multiset.card_pos.mpr hs0]) _).neg

lemma newton (p : Setup) (u : ℝ) (n : ℕ) :
    Packed (7 * n + 1) 0 (fun τ => (iterate p.t u τ.T n).1) ∧
    Packed (7 * n + 1) 0 (fun τ => (iterate p.t u τ.T n).2) := by
  induction n with
  | zero => exact ⟨one, one⟩
  | succ n ih =>
    let x : Family p := fun τ => (iterate p.t u τ.T n).1
    let y : Family p := fun τ => (iterate p.t u τ.T n).2
    let sandwich : Family p := fun τ => x τ * Series.expo τ.T * y τ
    have he : Packed (7 * n + 5) 0 sandwich := by
      simpa only [add_zero] using!
        (ih.1.mul (expo.mono (by omega))).mul (ih.2.mono (by omega))
    have he0 (τ) : coeff 0 (sandwich τ) = 1 := by simp [sandwich, x, y, coeff_iterate_empty]
    rw [show 7 * (n + 1) + 1 = 7 * n + 5 + 1 + 2 from by omega]
    constructor
    · simpa only [add_zero] using! (he.correct he0 .fast u).mul (ih.1.mono (by omega))
    · have hy : Packed (7 * n + 5 + 1) 0 y := ih.2.mono (by omega)
      simpa only [add_zero] using! hy.mul (he.correct he0 .slow u)

/-- Both inverse factors are computable within the bounds,
with `n` logarithmic in `k`. -/
lemma factors (hn : 2 * p.k < 2 ^ n) (u : ℝ) :
    Packed (7 * n + 1) 0 (fun τ => fast p.t u τ.T) ∧
    Packed (7 * n + 1) 0 (fun τ => slow p.t u τ.T) := by
  obtain ⟨hx, hy⟩ := newton p u n
  constructor
  · intro s hs
    simp_rw [← (coeff_iterate p.t u _ n s (hs.trans_lt hn)).1]
    exact hx s hs
  · intro s hs
    simp_rw [← (coeff_iterate p.t u _ n s (hs.trans_lt hn)).2]
    exact hy s hs

/-- Insert a pad slot. The resulting charge includes the requirement for a pad
block of displacement at least `a` — the `insertWindow` formula makes that
restriction directly. -/
lemma insert (hn : 2 * p.k < 2 ^ n) (j : Fin p.B) :
    Packed (7 * n + 11) ⟨1, 0, 1, True⟩
      (fun τ => insertWindow p.t p.a p.b τ.T (.pad j)) := by
  let shift : Charge := ⟨1, 0, 1, True⟩
  let l : Val p := fun τ => mask (fun r s => p.a ≤ p.t r - p.t s) (τ.T (.pad j))
  let w : Family p := fun τ => window p.t p.a p.b τ.T
  have hpre (u : ℝ) : Packed (7 * n + 3) 0 (fun τ => fast p.t u τ.T * Series.expo τ.T) := by
    simpa only [add_zero] using! (factors hn u).1.mul (expo.mono (by omega))
  have hw : Packed (7 * n + 5) 0 w := by
    simpa only [add_zero] using! (hpre p.a).mul ((factors hn p.b).2.mono (by omega))
  have hm (u : ℝ) : Packed (7 * n + 8) shift (fun τ => mark p.t u τ.T (l τ)) := by
    have hl : Rep 1 shift l := Rep.masked_pad j
    have h := ((hpre u).mul ((const hl).mono (by omega))).mul
      ((factors hn u).2.mono (by omega))
    rw [add_zero, zero_add] at h
    exact h.cut Nat.zero_lt_one .fast u 1
  replace hw : Packed (7 * n + 8) 0 w := hw.mono (by omega)
  have h₁ := hw.mul (hm p.b)
  have h₂ := (hm p.a).mul hw
  rw [zero_add] at h₁
  rw [add_zero] at h₂
  exact h₁.sub h₂ Nat.zero_lt_one

end Packed

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula
