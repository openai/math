module

public import OAI.ArithmeticGeometry.Langlands.Pack.Arithmetic

/-!
# Token lists, costs and products

Denominators are recorded as finite multiplicity lists. Works for
both number and function settings.
-/

@[expose] public section
noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Pack

open Finset

abbrev Tokens (Λ : Type) := Λ →₀ ℕ

variable {Λ : Type}

/-- Positive price with common base lower bound 1/2. -/
structure Tariff (Λ : Type) where
  rate : Λ → ℝ
  floor : ∀ x, 1/2 ≤ rate x

namespace Tariff

variable (r : Tariff Λ)

theorem pos (x : Λ) : 0 < r.rate x :=
  lt_of_lt_of_le (by norm_num) (r.floor x)

/-- Total cost. -/
def cost : Tokens Λ →+ ℝ where
  toFun d := d.sum fun x n ↦ n * r.rate x
  map_zero' := by simp
  map_add' _ _ := Finsupp.sum_add_index' (by simp) (by simp [add_mul])

theorem cost_eq (d : Tokens Λ) :
    r.cost d = ∑ x ∈ d.support, d x * r.rate x := rfl

@[simp] theorem cost_single (x : Λ) (n : ℕ) :
    r.cost (Finsupp.single x n) = n * r.rate x :=
  Finsupp.sum_single_index (h := fun x (n : ℕ) ↦ n * r.rate x) (by simp)

theorem nonneg (d : Tokens Λ) : 0 ≤ r.cost d := by
  rw [cost_eq]
  exact sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (r.pos _).le

theorem mono : Monotone r.cost := by
  intro d e h
  obtain ⟨j,rfl⟩ := exists_add_of_le h
  rw [map_add]
  exact le_add_of_nonneg_right (r.nonneg _)

theorem cost_part (d : Tokens Λ) (x : Λ) : (d x : ℝ) * r.rate x ≤ r.cost d := by
  rw [← cost_single]
  exact r.mono (Finsupp.single_le_iff.mpr le_rfl)

theorem rate_le {d : Tokens Λ} {x : Λ} (h : x ∈ d.support) :
    r.rate x ≤ r.cost d := by
  have hn : (1:ℝ) ≤ d x := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp h)
  exact (le_mul_of_one_le_left (r.pos x).le hn).trans (r.cost_part ..)

theorem count (d : Tokens Λ) : (d.support.card : ℝ) ≤ 2 * r.cost d := by
  have h : ∑ _x ∈ d.support, (1/2:ℝ) ≤ r.cost d := by
    rw [cost_eq]
    apply sum_le_sum
    intro x hx
    have hn : (1:ℝ) ≤ d x := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hx)
    exact (r.floor x).trans (le_mul_of_one_le_left (r.pos x).le hn)
  rw [sum_const,nsmul_eq_mul] at h
  linarith

theorem level (d : Tokens Λ) (x : Λ) : (d x : ℝ) ≤ 2 * r.cost d := by
  have h := (mul_le_mul_of_nonneg_left (r.floor x) (Nat.cast_nonneg (d x))).trans
    (r.cost_part d x)
  linarith

end Tariff

variable {d e : Tokens Λ}

/-- `d` is a packet of entire primary parts taken out of `e`. -/
def Packet (d e : Tokens Λ) : Prop :=
  ∀ x ∈ d.support, d x = e x

namespace Packet

theorem refl (d : Tokens Λ) : Packet d d := fun _ _ ↦ rfl

theorem le (h : Packet d e) : d ≤ e := by
  intro x
  rcases eq_or_ne (d x) 0 with z|nz
  · simp [z]
  · exact (h x (Finsupp.mem_support_iff.mpr nz)).le

theorem filter (p : Λ → Prop) [DecidablePred p] (d : Tokens Λ) :
    Packet (Finsupp.filter p d) d := by
  intro x hx
  rw [Finsupp.mem_support_iff, Finsupp.filter_apply] at hx
  rw [Finsupp.filter_apply]
  split
  · rfl
  · simp [‹¬ _›] at hx

theorem single (d : Tokens Λ) (x : Λ) :
    Packet (Finsupp.single x (d x)) d := by
  classical
  intro y hy
  rw [Finsupp.mem_support_iff,Finsupp.single_apply] at hy
  have h : x = y := by_contra fun ne ↦ hy (ite_eq_right ne)
  simp [h]

end Packet

open Classical in
/-- Removing primary parts along a packet's support. -/
def outside (d e : Tokens Λ) := Finsupp.filter (· ∉ d.support) e

theorem outside_on {x : Λ} (hx : x ∈ d.support) : outside d e x = 0 := by
  rw [outside, Finsupp.filter_apply, ite_eq_right (not_not.mpr hx)]

theorem outside_off {x : Λ} (hx : x ∉ d.support) : outside d e x = e x := by
  rw [outside, Finsupp.filter_apply, ite_eq_left hx]

theorem outside_disjoint (d e : Tokens Λ) :
    Disjoint d.support (outside d e).support :=
  disjoint_left.mpr fun _ hx hy ↦ (Finsupp.mem_support_iff.mp hy) (outside_on hx)

theorem outside_mono (d : Tokens Λ) : Monotone (outside d) := by
  intro a b h x
  by_cases hx : x ∈ d.support
  · simp [outside_on hx]
  · simpa [outside_off hx] using h x

theorem outside_add (h : Packet d e) : d + outside d e = e := by
  ext x
  rw [Finsupp.add_apply]
  by_cases hx : x ∈ d.support
  · rw [outside_on hx, add_zero, h x hx]
  · rw [outside_off hx, Finsupp.notMem_support_iff.mp hx, zero_add]

/-- A packet used as localizer against a grand denominator `u`.
`d` lists letters of interest. If a row with denominator `e`
has multiplicities bounded by `a` on `d`, it can be cleared by
`outside d u` times `a`. -/
theorem localize_tokens {a u : Tokens Λ} (h : e ≤ u)
    (ha : ∀ x ∈ d.support, e x ≤ a x) :
    e ≤ outside d u + a := by
  intro x
  rw [Finsupp.add_apply]
  by_cases hx : x ∈ d.support
  · exact (ha _ hx).trans (by omega)
  · rw [outside_off hx]
    exact (h x).trans (by omega)

theorem localize_zero {u : Tokens Λ} (h : e ≤ u) (he : Disjoint d.support e.support) :
    e ≤ outside d u := by
  rw [← add_zero (outside ..)]
  exact localize_tokens h (fun _ hx ↦
    (Finsupp.notMem_support_iff.mp (disjoint_left.mp he hx)).le)

variable {A : Type} [CommMonoid A]

def coin (root : Λ → A) (d : Tokens Λ) : A :=
  d.prod (fun x n ↦ root x ^ n)

variable (root : Λ → A)

@[simp] theorem coin_zero : coin root 0 = 1 := by simp [coin]

theorem coin_add (d e : Tokens Λ) :
    coin root (d+e) = coin root d * coin root e :=
  Finsupp.prod_add_index' (by simp) (fun _ _ _ ↦ pow_add ..)

@[simp] theorem coin_single (x : Λ) (n : ℕ) :
    coin root (Finsupp.single x n) = root x ^ n :=
  Finsupp.prod_single_index (h := fun x n ↦ root x ^ n) (pow_zero _)

theorem coin_dvd (h : d ≤ e) : coin root d ∣ coin root e := by
  obtain ⟨j,rfl⟩ := exists_add_of_le h
  rw [coin_add]
  exact dvd_mul_right ..

theorem coin_rel [DecompositionMonoid A]
    (h : ∀ x y, x ≠ y → IsRelPrime (root x) (root y)) (he : Disjoint d.support e.support) :
    IsRelPrime (coin root d) (coin root e) := by
  apply IsRelPrime.prod_left
  intro x hx
  apply IsRelPrime.prod_right
  intro y hy
  exact (h x y (by rintro rfl; exact disjoint_left.mp he hx hy)).pow

theorem support_single {x : Λ} {n : ℕ} {y : Λ} (hy : y ∈ (Finsupp.single x n).support) :
    x = y := by
  classical
  rw [Finsupp.mem_support_iff, Finsupp.single_apply] at hy
  exact by_contra fun ne ↦ hy (ite_eq_right ne)

theorem tokens_sup_apply {ι : Type} (s : Finset ι) (g : ι → Tokens Λ) (x : Λ) :
    (s.sup g) x = s.sup (fun i ↦ (g i) x) := by
  classical
  induction s using Finset.induction with
  | empty => rfl
  | @insert i s _ ih => rw [sup_insert,sup_insert,Finsupp.sup_apply,ih]

end OAI.ArithmeticGeometry.Langlands.Pack
