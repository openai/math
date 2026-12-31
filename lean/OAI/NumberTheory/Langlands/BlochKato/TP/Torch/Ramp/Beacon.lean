module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp.Centers
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ink
import OAI.NumberTheory.Langlands.PlacesRational

/-!
# A displacement lighting the support of a pin
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp

open MvPolynomial MPoly Filter

variable {μ : Type} {u : Ultrafilter ℕ} {F : GField} {p q : Pin} {a : μ → ℝ}

variable {N : ℕ} {d : Pin}

/-- Nearby partners to all centers at once. Denominators may simultaneously
have large norms at all places on the positive support of d. Elsewhere they
have bounded norms (≤1 at finite places). -/
structure Beacon (d : Pin) (h C : ℝ) (y : Fin N → K) : Prop where
  ne (j : Fin N) : y j ≠ 0
  diff (j : Fin N) : root j ≠ y j
  here (v : PinPoint) (hv : 0 < d v) (j : Fin N) :
    v.abv (root j - y j)⁻¹ ≤ Real.exp (h * d v + C) ∧
    v.abv (root j - y j) ≤ Real.exp (-(h * d v - C))
  away (v : PinPoint) (hv : d v = 0) (j : Fin N) :
    v.abv (root j - y j)⁻¹ ≤ Real.exp (C * Pin.H v)

private theorem partners {D : K} (hD : D ≠ 0) (j : Fin N) :
    ∃ y, y ≠ 0 ∧ root j ≠ y ∧ ∀ v : PinPoint, v.abv (root j-y)⁻¹ = v.abv D := by
  have hi := inv_ne_zero hD
  by_cases e : root j = D⁻¹
  · exact ⟨root j + D⁻¹, by rw [e,← two_mul]; exact mul_ne_zero two_ne_zero hi, by simpa,
      fun v => by simp⟩
  · exact ⟨root j - D⁻¹, sub_ne_zero.mpr e, by simp [sub_eq_add_neg,hD], fun v => by simp⟩

theorem beacon [InkAPI] (hd : 0 ≤ d) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 ≤ h → ∃ y : Fin N → K, Beacon d h C y := by
  obtain ⟨z,hz⟩ := d.finite.exists
  let g := d - Pin.width d • Pin.base z
  obtain ⟨F,hF⟩ := g.eventually_galois.exists
  obtain ⟨c,hc,ink⟩ := ink_ray F hF (by simp [g])
  let C := c * ∑' z, dust z
  have cn : 0 ≤ C := mul_nonneg hc.le (tsum_nonneg fun _ => (dust_pos _).le)
  refine ⟨C, cn, ?_⟩
  intro h hh
  obtain ⟨D,hD⟩ := ink h
  choose y hy diff norm using partners (N:=N) hD.ne
  have err (v : PinPoint) : |Real.log (v.abv (F.emb D)) - h * g v| ≤ C :=
    (hD.error v).trans (mul_le_mul_of_nonneg_left (summable_dust.le_tsum _ (fun z _ => (dust_pos z).le)) hc.le)
  have lp (v : PinPoint) : 0 < v.abv (F.emb D) := v.abv.pos hD.ne
  have le : g ≤ d := fun v => sub_le_self _ (mul_nonneg (Pin.width_nonneg hd) (Pin.base_nonneg z v))
  refine ⟨y,hy,diff,?_,?_⟩
  · intro v hv j
    have ne : v.rational ≠ z := fun e => hv.ne' (hz v e)
    have eq : g v = d v := by simp [g,ne]
    rw [norm,← eq]
    constructor
    · exact (Real.log_le_iff_le_exp (lp v)).mp (by linarith [(abs_le.mp (err v)).2])
    · rw [← inv_inv (root j - y j), map_inv₀, norm, ← Real.log_le_iff_le_exp (inv_pos.mpr (lp v)),
        Real.log_inv]
      linarith [(abs_le.mp (err v)).1]
  · intro v hv j
    have l : h * g v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hh ((le v).trans hv.le)
    rw [norm,H_eq]
    split
    · exact (Real.log_le_iff_le_exp (lp v)).mp (by linarith [(abs_le.mp (err v)).2])
    · rw [mul_zero,Real.exp_zero]
      exact hD.small _ ‹_› l

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp
