module
public import Mathlib.Analysis.Quaternion

/-!
# The five-edge discrepancy system

Suppose y,w,z₀,z₁,z₂ are quaternions (or rows of them). Test
the horizontal relation z₀ - a z₁ + p z₂ and four pair relations
y - s₀ z₀, y - s₁ z₁, w - s₂ z₁, w - s₃ z₂.
For nonzero s₀,s₃, if s₀⁻¹s₁ - a + p s₃⁻¹s₂ ≠ 0 we may express y in terms of these,
with locally bounded coefficients.
-/

@[expose] public section
noncomputable section
open Filter Topology
open scoped Quaternion

namespace OAI.NumberTheory.BSD.RADCOM.Braid

/-- The discrepancy uses both transitions (the second in reverse). -/
def gap (a p : ℍ) (s : Fin 4 → ℍ) : ℍ :=
  (s 0)⁻¹ * s 1 - a + p * ((s 3)⁻¹ * s 2)

def head {A : Type*} (i : Fin 4) (y w : A) : A := ![y,y,w,w] i
def tail {A : Type*} (i : Fin 4) (z₀ z₁ z₂ : A) : A := ![z₀,z₁,z₁,z₂] i

def forms (a p : ℍ) (s : Fin 4 → ℍ) (y w z₀ z₁ z₂ : ℍ) :
    Option (Fin 4) → ℍ
| none => z₀ - a*z₁ + p*z₂
| some i => head i y w - s i * tail i z₀ z₁ z₂

def coeff (a p : ℍ) (s : Fin 4 → ℍ) : Option (Fin 4) → ℍ :=
  let u := (s 0)⁻¹
  let v := p * (s 3)⁻¹
  let b := s 1 * (gap a p s)⁻¹
  fun
    | none => b
    | some i => ![b*u,1-b*u,-(b*v),b*v] i

variable {a p : ℍ} {s : Fin 4 → ℍ}

theorem solve (h₀ : s 0 ≠ 0) (h₃ : s 3 ≠ 0) (hg : gap a p s ≠ 0)
    (y w z₀ z₁ z₂ : ℍ) :
    y = ∑ j, coeff a p s j * forms a p s y w z₀ z₁ z₂ j := by
  have hd : gap a p s * z₁ =
      (s 0)⁻¹ * ((y - s 0*z₀) - (y - s 1*z₁))
      + (z₀ - a*z₁ + p*z₂)
      + p * (s 3)⁻¹ * (-(w - s 2*z₁) + (w - s 3*z₂)) := by
    unfold gap
    simp [sub_eq_add_neg, add_mul, mul_add, mul_assoc, h₀, h₃]
    abel
  calc
    _ = (y - s 1*z₁) + s 1 * (gap a p s)⁻¹ * (gap a p s * z₁) := by
      rw [mul_assoc, inv_mul_cancel_left₀ hg, sub_add_cancel]
    _ = _ := by
      rw [hd, Fintype.sum_option, Fin.sum_univ_four]
      simp [forms, coeff, head, tail, sub_eq_add_neg, add_mul, mul_add, mul_assoc]
      abel

def Fits (a p : ℍ) (s : Fin 4 → ℍ) (b : ℚ) : Prop :=
  ∃ c : Option (Fin 4) → ℍ, ∑ j, ‖c j‖ ^ 2 ≤ (b : ℝ) ∧
    ∀ y w z₀ z₁ z₂, y = ∑ j, c j * forms a p s y w z₀ z₁ z₂ j

theorem neighborhood_fits (h₀ : s 0 ≠ 0) (h₃ : s 3 ≠ 0) (hg : gap a p s ≠ 0) :
    ∃ (r : ℝ) (_ : 0 < r) (b : ℚ) (_ : 0 < b), ∀ t : Fin 4 → ℍ,
      (∀ i, dist (t i) (s i) < r) → Fits a p t b := by
  have ev (i : Fin 4) : ContinuousAt (fun t => t i) s := (continuous_apply i).continuousAt
  have hc : ContinuousAt (gap a p) s :=
    ((((ev 0).inv₀ h₀).mul (ev 1)).sub continuousAt_const).add
      (continuousAt_const.mul (((ev 3).inv₀ h₃).mul (ev 2)))
  have hj (j) : ContinuousAt (fun t => coeff a p t j) s := by
    have hb : ContinuousAt (fun t => t 1 * (gap a p t)⁻¹) s :=
      (continuous_apply _).continuousAt.mul (hc.inv₀ hg)
    have hu := ((continuous_apply _).continuousAt).inv₀ h₀
    have hv := (continuousAt_const (y := p)).mul ((continuous_apply _).continuousAt.inv₀ h₃)
    rcases j with _|i
    · exact hb
    fin_cases i
    · exact hb.mul hu
    · exact continuousAt_const.sub (hb.mul hu)
    · exact (hb.mul hv).neg
    · exact hb.mul hv
  let vol (t) := ∑ j, ‖coeff a p t j‖ ^ 2
  have hvol : ContinuousAt vol s :=
    tendsto_finsetSum _ (fun j _ => (hj j).norm.pow _)
  obtain ⟨b, hb⟩ := exists_rat_gt (vol s)
  have hp : 0 < (b : ℝ) := lt_of_le_of_lt (Finset.sum_nonneg fun _ _ => sq_nonneg _) hb
  have h : ∀ᶠ t in 𝓝 s, Fits a p t b := by
    filter_upwards [hc.eventually_ne hg, (ev 0).eventually_ne h₀, (ev 3).eventually_ne h₃,
      hvol.eventually_lt continuousAt_const hb] with t ht ht₀ ht₃ htvol
    exact ⟨coeff a p t, htvol.le, solve ht₀ ht₃ ht⟩
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp h
  exact ⟨r,hr,b,by exact_mod_cast hp,fun t ht => h ((dist_pi_lt_iff hr).mpr ht)⟩

end OAI.NumberTheory.BSD.RADCOM.Braid
