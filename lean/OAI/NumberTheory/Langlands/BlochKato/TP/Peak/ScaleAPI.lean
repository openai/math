module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Peak.Market.Split

/-! Analytic requirements of the no-arbitrage argument. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Peak

open Tensor Spec.SE Tap Classical

variable {ι Ω A R I J K : Type} [Ring A]

open MeasureTheory NNReal Filter Topology

abbrev seed (P : Plot ι) (base : ℝ) : Bundle ι := ⟨P,base,2,0⟩

abbrev raise (B : Bundle ι) (c : ℝ≥0) (h : ℝ) :=
  (stock B).cons (.mark c h)

/-- Rate of change at magnification `z`. -/
def Rate (z v : ℕ → ℝ) (c : ℝ) := Tendsto (fun n => z n * v n) atTop (𝓝 c)

structure Family (μ : Measure (Mom ι)) (a : ℝ) (A Ω : Type) [Ring A] [Algebra ℚ A] where
  w : ℕ → Market ι A Ω
  z : ℕ → ℝ
  bill : Stock ι → ℕ → ℝ
  nn : ∀ n, 0 ≤ z n
  blank : ∀ n R, (w n).P (R := R) ∅ = 0
  exact_bill : ∀ D, ∀ᶠ n in atTop, (w n).ticket D = bill D n
  small : ∀ c, Rate z (fun n => (w n).scale (.mark c)) 0
  free : ∀ (B : Bundle ι) (c : ℝ≥0) (h : ℝ),
    (∀ ξ ∈ B.plot.region a, h - c * rad ξ ≤ B.h - B.c * rad ξ) →
    Rate z (bill (raise B c h) - bill (stock B)) 0
  pay : ∀ (B : Bundle ι), B.c = 2 → B.plot.capped a → ∀ h, B.h ≤ h →
    ∃ L ≤ B.plot.fee μ a (h-B.h), Rate z (bill (raise B 1 h) - bill (stock B)) L
  init : ∀ (P : Plot ι) base, P.capped a → (∀ ξ ∈ P.region a, base ≤ -(2*rad ξ)) →
    ∀ c : ℝ≥0, c ≤ 2 →
    Rate z (bill (raise (seed P base) c 0) - bill (stock (seed P base))) ((2-c)*P.mass μ a)
  overlap : ∀ B d b, Rate z
    (bill (red B d b) + bill (blue B d b) - bill (stock B) - bill (both B d b)) 0

namespace Rate

variable {z u v : ℕ → ℝ} {c d : ℝ}

theorem zero : Rate z 0 0 := by simp [Rate]

theorem add (h : Rate z u c) (k : Rate z v d) : Rate z (u+v) (c+d) := by
  simpa [Rate,mul_add] using Tendsto.add h k

theorem sub (h : Rate z u c) (k : Rate z v d) : Rate z (u-v) (c-d) := by
  simpa [Rate,mul_sub] using Tendsto.sub h k

theorem mul (h : Rate z u c) (r : ℝ) : Rate z (fun n => u n * r) (c*r) := by
  simpa [Rate,← mul_assoc] using Tendsto.mul_const r h

theorem sum (s : Finset I) {f : I → ℕ → ℝ} {g : I → ℝ} (h : ∀ i, Rate z (f i) (g i)) :
    Rate z (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i).add ih

end Rate

end OAI.NumberTheory.Langlands.BlochKato.TP.Peak
