module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Completion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Signal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Restriction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.StatementsAbelianIsogeny
public import Mathlib.Analysis.Meromorphic.Order
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Ferry
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Level
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.High
import OAI.NumberTheory.BirchSwinnertonDyer.Restriction

/-!
# Using the axis data
-/

set_option autoImplicit false

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar

open BSDSpec Abelian BSDSpec.Sonar
open Complex Filter Set MeasureTheory
open scoped Topology Classical ContDiff

variable {K : Type} [Field K] [NumberField K] {A : Points K}
variable {L : Type} [Field L] [NumberField L] {B : Points L}
variable {m n : ℂ → ℝ}

/-! ## Reflection now pins all the off-axis marks -/

-- Isolate the hypothesis about pole locations to allow different
-- nonvanishing input.
theorem order_off (hA : A.IsAV) {N : ℝ} {Λ : ℂ → ℂ} (h : Completion A N Λ)
    (hm : Marks A.euler m)
    (left : ∀ z, m z ≠ 0 → z.re ≤ 0)
    {z : ℂ} (hz : z.re ≠ 0) : meromorphicOrderAt Λ z = 0 := by
  have right (w : ℂ) (hw : 0 < w.re) : meromorphicOrderAt Λ w = 0 := by
    have hz : m w = 0 := by
      by_contra hn
      exact hw.not_ge (left _ hn)
    obtain ⟨k, hk, hmk⟩ := order_right hA h hm hw.le
    have : k = 0 := by exact_mod_cast hmk.symm.trans hz
    simp [hk, this]
  rcases lt_or_gt_of_ne hz with hneg | hpos
  · exact (order_reflected hA h z).trans (right _ (by simpa))
  · exact right z hpos

theorem mark_off (hA : A.IsAV) (h : Reflects A) (hm : Marks A.euler m)
    (left : ∀ z, m z ≠ 0 → z.re ≤ 0)
    {z : ℂ} (hz : z.re ≠ 0) :
    m z = if ∃ n : ℕ, z = -(n+1 : ℂ) then (gammaDegree A : ℝ) else 0 := by
  obtain ⟨N, Λ, h⟩ := h
  obtain ⟨k, hk, hmk⟩ := order_mark hA h hm z
  have hk0 : k = 0 := WithTop.coe_eq_coe.mp (hk.symm.trans (order_off hA h hm left hz))
  simpa [hk0] using hmk

theorem reflects_elliptic {A : Points ℚ} (hA : A.IsAV) (hd : A.dim = 1) :
    Reflects A := by
  obtain ⟨_, _, h, -⟩ := completion_elliptic hA hd
  exact ⟨_, _, h⟩

theorem mark_nonneg_elliptic {A : Points ℚ} (hA : A.IsAV) (hd : A.dim = 1)
    (hm : Marks A.euler m) (z : ℂ) : 0 ≤ m z := by
  obtain ⟨N, Λ, h, hΛ⟩ := completion_elliptic hA hd
  obtain ⟨k, hk, hmk⟩ := order_mark hA h hm z
  have hk0 := (hΛ.analyticAt z).meromorphicOrderAt_nonneg
  rw [hk] at hk0
  rw [hmk]
  exact add_nonneg (by exact_mod_cast (WithTop.coe_nonneg.mp hk0)) (by split <;> positivity)

/-! ## Isogeny -/

theorem echo_real {A B : Points ℚ} (hA : A.IsAV) (hB : B.IsAV)
    (hm : Marks A.euler m) (hn : Marks B.euler n)
    (h : {z : ℂ | m z ≠ n z ∧ z.im ≠ 0}.Finite) :
    A.Isogenous B := by
  obtain ⟨T,hT⟩ := (h.image im).bddAbove
  apply echo_high hA hB hm hn (H := max T 0) zero_lt_one
  intro z hz _
  rw [max_lt_iff] at hz
  by_contra hx
  exact hz.1.not_ge (hT (mem_image_of_mem im ⟨hx,hz.2.ne'⟩))

private theorem same_nonreal (hA : A.IsAV) (hB : B.IsAV)
    (fa : Reflects A) (fb : Reflects B)
    (hm : Marks A.euler m) (hn : Marks B.euler n)
    (left : ∀ z, m z ≠ 0 → z.re ≤ 0) (left' : ∀ z, n z ≠ 0 → z.re ≤ 0)
    (h : ∀ z : ℂ, z.re = 0 → z ≠ 0 → m z = n z) :
    ∀ z : ℂ, z.im ≠ 0 → m z = n z := by
  intro z hz
  by_cases hr : z.re = 0
  · exact h z hr (by rintro rfl; exact hz rfl)
  · have hx : ¬∃ n : ℕ, z = -(n+1 : ℂ) := by
      rintro ⟨k,rfl⟩
      simp at hz
    rw [mark_off hA fa hm left hr, mark_off hB fb hn left' hr, ite_eq_right hx, ite_eq_right hx]

private theorem isog {X Y : Points ℚ} (hX : X.IsAV) (hY : Y.IsAV)
    (hm : Marks X.euler m) (hn : Marks Y.euler n) (h : ∀ z : ℂ, z.im ≠ 0 → m z = n z) :
    X.Isogenous Y :=
  echo_real hX hY hm hn (finite_empty.subset (fun z hz => False.elim (hz.1 (h z hz.2))))

theorem echo_Q {A B : Points ℚ} (hA : A.IsAV) (hB : B.IsAV)
    (fa : Reflects A) (fb : Reflects B)
    (hm : Marks A.euler m) (hn : Marks B.euler n)
    (left : ∀ z, m z ≠ 0 → z.re ≤ 0) (left' : ∀ z, n z ≠ 0 → z.re ≤ 0)
    (h : ∀ z : ℂ, z.re = 0 → z ≠ 0 → m z = n z) :
    A.Isogenous B :=
  isog hA hB hm hn (same_nonreal hA hB fa fb hm hn left left' h)

theorem echo_res (hA : A.IsAV) (hB : B.IsAV)
    (fa : Reflects A) (fb : Reflects B)
    (hm : Marks A.euler m) (hn : Marks B.euler n)
    (left : ∀ z, m z ≠ 0 → z.re ≤ 0) (left' : ∀ z, n z ≠ 0 → z.re ≤ 0)
    (h : ∀ z : ℂ, z.re = 0 → z ≠ 0 → m z = n z) :
    (A.res ℚ).Isogenous (B.res ℚ) :=
  isog ((weilRestriction ℚ K).res A hA) ((weilRestriction ℚ L).res B hB)
    ((res_marks hA).mp hm) ((res_marks hB).mp hn)
    (same_nonreal hA hB fa fb hm hn left left' h)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar
