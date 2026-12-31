module

public import Mathlib.Order.Filter.Basic
public import Mathlib.Basic.Real.Basic

/-!
# Averaging transport parameter
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend
open Filter

/-- Weighted averaging with nonnegative weights; not normalized. A partial
function presented relationally (`has`), to include ultralimits.
In applications mass is positive except when considering nullary arrays. -/
structure Mix (ι : Type) where
  support : Filter ι
  mass : ℝ
  has : (ι → ℝ) → ℝ → Prop
  const (a : ℝ) : has (fun _ => a) (mass * a)
  add {f g x y} : has f x → has g y → has (fun i => f i + g i) (x + y)
  mul {f x} : has f x → ∀ c, has (fun i => f i * c) (x * c)
  le {f g x y} : has f x → has g y → f ≤ᶠ[support] g → x ≤ y
  congr {f g x} : has f x → f =ᶠ[support] g → has g x

namespace Mix

variable {ι : Type} (m : Mix ι)

lemma zero : m.has (fun _ => 0) 0 := by simpa using m.const 0

lemma nonneg : 0 ≤ m.mass := by
  simpa using m.le m.zero (m.const 1) (Eventually.of_forall fun _ => zero_le_one)

namespace has

variable {m} {f g : ι → ℝ} {x y : ℝ}

lemma add (h : m.has f x) (k : m.has g y) : m.has (fun i => f i + g i) (x + y) := m.add h k

lemma mul (h : m.has f x) (c : ℝ) : m.has (fun i => f i * c) (x * c) := m.mul h c

lemma mul' (h : m.has f x) (c : ℝ) : m.has (fun i => c * f i) (c * x) := by
  simp_rw [mul_comm c]
  exact h.mul c

lemma neg (h : m.has f x) : m.has (fun i => -f i) (-x) := by simpa using h.mul (-1)

lemma sub (h : m.has f x) (k : m.has g y) : m.has (fun i => f i - g i) (x - y) := by
  simp_rw [sub_eq_add_neg]
  exact h.add k.neg

lemma le (h : m.has f x) (k : m.has g y) : f ≤ᶠ[m.support] g → x ≤ y := m.le h k

lemma le' (h : m.has f x) (k : m.has g y) (hfg : ∀ i, f i ≤ g i) : x ≤ y :=
  h.le k (.of_forall hfg)

lemma congr (h : m.has f x) (e : f =ᶠ[m.support] g) : m.has g x := m.congr h e

lemma congr' (h : m.has f x) (e : ∀ i, f i = g i) : m.has g x :=
  funext e ▸ h

lemma eq (h : m.has f x) (k : m.has g y) (e : f =ᶠ[m.support] g) : x = y :=
  (h.le k e.le).antisymm (k.le h e.symm.le)

lemma eq' (h : m.has f x) (k : m.has g y) (e : ∀ i, f i = g i) : x = y :=
  h.eq k (.of_forall e)

lemma unique (h : m.has f x) (k : m.has f y) : x = y := h.eq' k fun _ => rfl

lemma nonneg (h : m.has f x) (hf : ∀ i, 0 ≤ f i) : 0 ≤ x := m.zero.le' h hf

end has

end Mix

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend
