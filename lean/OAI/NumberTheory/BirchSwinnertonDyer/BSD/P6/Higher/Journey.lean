module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.See
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Travel for periods
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
open Plate Filter Module
open scoped Topology

/-- Evaluation on a subalgebra of germs. Via Period Orbit, we can thus
travel on periods (send to new values, respecting algebra operations). -/
structure Journey where
  gate : (GalAbs ℚ → ℂ) → ℂ → Prop
  constant (c : ℂ) : gate (fun _ => c) c
  add {f h x y} : gate f x → gate h y → gate (f+h) (x+y)
  mul {f h x y} : gate f x → gate h y → gate (f*h) (x*y)
  vanish {f x} : gate f x → f =ᶠ[𝓝 1] 0 → x = 0

namespace Journey

section

variable {t : Journey} {x x' y y' : ℂ}

/-- Moving a period. -/
def Carries (t : Journey) (x x' : ℂ) : Prop :=
  ∃ f, See x f ∧ t.gate f x'

namespace Carries

theorem alg (h : x ∈ alg) : t.Carries x x :=
  ⟨_, see_alg h, t.constant _⟩

theorem add (h : t.Carries x x') (k : t.Carries y y') :
    t.Carries (x+y) (x'+y') := by
  obtain ⟨_, s, a⟩ := h
  obtain ⟨_, u, b⟩ := k
  exact ⟨_, s.add u, t.add a b⟩

theorem mul (h : t.Carries x x') (k : t.Carries y y') :
    t.Carries (x*y) (x'*y') := by
  obtain ⟨_, s, a⟩ := h
  obtain ⟨_, u, b⟩ := k
  exact ⟨_, s.mul u, t.mul a b⟩

theorem vanish (h : t.Carries 0 x) : x = 0 :=
  let ⟨_, s, a⟩ := h
  t.vanish a s.zero_germ

end Carries

/-- Localize, allowing fractions where the denominator travels to
a nonzero value. -/
def Travel (t : Journey) (x x' : ℂ) : Prop :=
  ∃ b b', t.Carries b b' ∧ b' ≠ 0 ∧ t.Carries (x*b) (x'*b')

theorem Carries.travel (h : t.Carries x x') : t.Travel x x' :=
  ⟨1, 1, .alg Plate.alg.one_mem, one_ne_zero, by simpa⟩

theorem travel {f} (s : See x f) (g : t.gate f x') : t.Travel x x' :=
  Carries.travel ⟨_, s, g⟩

namespace Travel

theorem alg (h : x ∈ alg) : t.Travel x x := (Carries.alg h).travel

theorem zero : t.Travel 0 0 := .alg Plate.alg.zero_mem

theorem add (h : t.Travel x x') (k : t.Travel y y') :
    t.Travel (x+y) (x'+y') := by
  obtain ⟨b, b', hb, ne, h⟩ := h
  obtain ⟨c, c', hc, nc, k⟩ := k
  refine ⟨_, _, hb.mul hc, mul_ne_zero ne nc, ?_⟩
  convert (h.mul hc).add (k.mul hb) using 1 <;> ring

theorem mul (h : t.Travel x x') (k : t.Travel y y') :
    t.Travel (x*y) (x'*y') := by
  obtain ⟨b, b', hb, ne, h⟩ := h
  obtain ⟨c, c', hc, nc, k⟩ := k
  refine ⟨_, _, hb.mul hc, mul_ne_zero ne nc, ?_⟩
  rw [mul_mul_mul_comm x, mul_mul_mul_comm x']
  exact h.mul k

theorem vanish (h : t.Travel 0 x) : x = 0 := by
  obtain ⟨_, _, _, ne, h⟩ := h
  rw [zero_mul] at h
  exact (mul_eq_zero.mp h.vanish).resolve_right ne

theorem inv (h : t.Travel x x') (hx : x' ≠ 0) : t.Travel x⁻¹ x'⁻¹ := by
  have hn : x ≠ 0 := by rintro rfl; exact hx h.vanish
  obtain ⟨_, _, hb, ne, h⟩ := h
  exact ⟨_, _, h, mul_ne_zero hx ne, by rwa [inv_mul_cancel_left₀ hn, inv_mul_cancel_left₀ hx]⟩

theorem neg (h : t.Travel x x') : t.Travel (-x) (-x') := by
  simpa using (alg (Plate.alg.neg_mem Plate.alg.one_mem)).mul h

theorem unique (h : t.Travel x x') (k : t.Travel x y) : x' = y := by
  have g := h.add k.neg
  rw [add_neg_cancel, ← sub_eq_add_neg] at g
  exact sub_eq_zero.mp g.vanish

theorem sum {ι : Type*} (s : Finset ι) {a b : ι → ℂ}
    (h : ∀ i ∈ s, t.Travel (a i) (b i)) :
    t.Travel (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))

theorem div (h : t.Travel x x') (k : t.Travel y y') (hy : y' ≠ 0) :
    t.Travel (x/y) (x'/y') := by
  simpa only [div_eq_mul_inv] using h.mul (k.inv hy)

theorem one : t.Travel 1 1 := .alg Plate.alg.one_mem

theorem rat (q : ℚ) : t.Travel q q := .alg (by simp)

theorem pow (h : t.Travel x x') (n : ℕ) : t.Travel (x^n) (x'^n) := by
  induction n with
  | zero => simpa using one
  | succ n ih => simpa only [pow_succ] using ih.mul h

theorem prod {ι : Type*} (s : Finset ι) {a b : ι → ℂ}
    (h : ∀ i ∈ s, t.Travel (a i) (b i)) :
    t.Travel (∏ i ∈ s, a i) (∏ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h i (by simp)).mul (ih (fun j hj => h j (by simp [hj])))

theorem det {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ}
    (h : ∀ i j, t.Travel (A i j) (B i j)) :
    t.Travel A.det B.det := by
  rw [Matrix.det_apply', Matrix.det_apply']
  exact sum _ (fun _ _ => (alg (by simp)).mul (prod _ (fun _ _ => h _ _)))

end Travel

/-- Field of numbers staying put. -/
def stationary (t : Journey) : IntermediateField ℚ ℂ where
  carrier := {x | t.Travel x x}
  algebraMap_mem' q := Travel.alg (alg.algebraMap_mem q)
  add_mem' := Travel.add
  mul_mem' := Travel.mul
  inv_mem' := by
    intro x (h : t.Travel x x)
    by_cases hx : x = 0
    · simpa [hx] using h
    · exact h.inv hx

theorem alg_le_stationary (t : Journey) : alg ≤ t.stationary := fun _ => Travel.alg

theorem stationary_travel (h : x ∈ t.stationary) : t.Travel x x := h

end

open MvPolynomial

variable {K : IntermediateField ℚ ℂ} {ι : Type*} {x y : ι → ℂ} {t : Journey}

theorem travel_aeval (hk : K ≤ t.stationary) (h : ∀ i, t.Travel (x i) (y i))
    (p : MvPolynomial ι K) : t.Travel (aeval x p) (aeval y p) := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [aeval_C, aeval_C]; exact hk c.2
  | add _ _ a b => rw [map_add, map_add]; exact a.add b
  | mul_X _ i a => rw [map_mul, map_mul, aeval_X, aeval_X]; exact a.mul (h i)

/-- Free variation implies algebraic independence. -/
theorem algebraicIndependent (h : ∀ y : ι → ℂ, ∃ t : Journey, K ≤ t.stationary ∧
    ∀ i, t.Travel (x i) (y i)) : AlgebraicIndependent K x := by
  apply algebraicIndependent_iff.mpr
  intro p hp
  apply MvPolynomial.funext
  intro y
  obtain ⟨t, hk, ht⟩ := h (algebraMap K ℂ ∘ y)
  have e := travel_aeval hk ht p
  rw [hp, aeval_algebraMap_apply] at e
  rw [map_zero]
  exact (algebraMap K ℂ).injective (e.vanish.trans (map_zero _).symm)

end Journey

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
