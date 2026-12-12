module

public import OAI.AlgebraicGeometry.ZilberPink.Period.PlusTate
public import OAI.AlgebraicGeometry.ZilberPink.Period.ScalarCoordinate
public import OAI.AlgebraicGeometry.ZilberPink.Period.TateLevel
public import OAI.AlgebraicGeometry.ZilberPink.Period.FormPair
import OAI.AlgebraicGeometry.ZilberPink.Period.TensorFlag
import OAI.AlgebraicGeometry.ZilberPink.Period.TensorCost
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.ComparisonDerivative
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.CompatibleMapsResults

/-!
# Adding Tate preserves goodness
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Period

open OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix

open scoped Matrix.Norms.Elementwise

private lemma tate_size {H : Hall} (s : H.Mark) :
    biSize ((Panel.tate 2 H 1).P s) ≤ 2^3 := by
  have hn : ‖tatePeriod‖ = 2 * Real.pi := by
    simp [tatePeriod, abs_of_pos Real.pi_pos]
  rw [biSize, max_le_iff, Matrix.norm_le_iff (by norm_num), Matrix.norm_le_iff (by norm_num)]
  constructor <;> rintro ⟨⟩ ⟨⟩
  · rw [Panel.powers_P, scalar_val, zpow_neg, zpow_one]
    simp [hn]
    have : Real.pi⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
    linarith
  · rw [Panel.powers_P, ← map_inv, zpow_neg, zpow_one, inv_inv, scalar_val]
    simp [hn]
    linarith [Real.pi_le_four]

private lemma tate_gives {i : FI} {H : Hall} (x : i → H.A) :
    Gives (Panel.tate 2 H 1) x 0 := by
  intro g
  rw [Panel.powers_conn]
  simp [Form.atVec]

namespace AffineSystem
variable {i : FI} (A : AffineSystem i)

lemma plusTate_hasTate : A.plusTate.HasTate := by
  refine ⟨.inr (), ?_, ?_⟩
  · intro s u
    change ScalarCoordinate (((A.V.fiber s).sum (MHS.step Unit (-1))).action u).val _ _
    rw [MHS.sum_action]
    refine ScalarCoordinate.inr (B := ((MHS.step Unit (-1)).action u).val) ?_ _
    rw [MHS.step_action]
    simp [ScalarCoordinate]

  · intro s t r
    refine ScalarCoordinate.inr (B := (scalarPadic Unit (A.H.chi 2 r ^ (1 : ℤ))).val) ?_ (A.V.tr s t r).val
    rw [zpow_one]
    change ScalarCoordinate ((GeneralLinearGroup.scalar Unit (A.H.chi 2 r)).val.map
      (algebraMap ℤ_[2] ℚ_[2])) _ ((A.H.chi 2 r).val : ℚ_[2])
    rw [scalar_val]
    simp [ScalarCoordinate]

variable {A}

lemma Good.plusTate (h : A.Good) (hi : Complex.I ∈ A.H.E) :
    A.plusTate.Good := by
  let T := Panel.tate 2 A.H 1
  have ht : T.Sound := by
    let := OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.HorizontalClosure.holds
    exact Panel.Sound.powers ..
  refine {
    adjoin := h.adjoin
    four := h.four.sum (LevelFour.powers (n := Unit) hi 1)
    W := fun s p => sum_W_std (b := fun _ : Unit => -2) (h.W s p) (step_W_std (-1) p)
    F := fun s => sum_F_push (h.F s) (step_F_push (-1) (T.P s))
    weight := inScale_sum (N := 3) (e := fun _ : Unit => -2) h.weight (fun _ => by norm_num)
    grade := inScale_sum (N := 3) (e := fun _ : Unit => -1) h.grade (fun _ => by norm_num)
    sound := sound_sum h.sound ht
    coeff := h.coeff.sum (C := (0 : Form i Unit)) (by intros u r c m; simp)
    gives := h.gives.sum (tate_gives A.coord) h.sound ht
    adapted := h.adapted.sum (C := 0) (d' := fun _ : Unit => -1) (by intros u r c _; rfl)
    finite := h.finite
    cover := h.cover
    sa := h.sa
    isOpen := h.isOpen
    preconnected := h.preconnected
    section_lift := h.section_lift
    continuousOn := h.continuousOn
    growth := ?_
  }
  intro j x hx
  change biSize (glSum (A.P j x, T.P (A.lift j x))) ≤ (2+‖x‖)^(max A.bud 3)
  have hx2 : 2 ≤ 2 + ‖x‖ := by simp
  have hx1 : 1 ≤ 2 + ‖x‖ := by linarith
  apply biSize_sum_le
  · exact (h.growth j x hx).trans (pow_le_pow_right₀ hx1 (le_max_left ..))
  · exact (tate_size _).trans ((pow_le_pow_left₀ (by norm_num) hx2 _).trans
      (pow_le_pow_right₀ hx1 (le_max_right ..)))

lemma plusTate_degree {L : ℕ} (h : A.ω.degree L) : A.plusTate.ω.degree L :=
  h.sum (C := (0 : Form i Unit)) (by intros u r c; simp)

end AffineSystem
end OAI.AlgebraicGeometry.ZilberPink.Period
