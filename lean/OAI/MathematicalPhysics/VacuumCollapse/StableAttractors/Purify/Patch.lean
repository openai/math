module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Purify.Base
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FBI.FifthPurifyEnergyDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCoeffAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.PullFacts

/-!
# The wave in FBI coordinates

Let r be the lens frequency, s the full frequency scale, θ the
phase gradient over s, and ρ=r/s. We put the wave operator in
divergence form in terms of the normalized derivatives D. Under
phase conjugation, a derivative divided by i·s becomes θ + ρD.
The formulas below include a cutoff, equal to one on the region
of interest.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Purify

set_option autoImplicit false
open scoped Accelerate FastAdditive
open Filter Topology

@[expose] public section

open FBI
open scoped Matrix Matrix.Norms.Elementwise

theorem output_supp {d : ℕ} {ι : Type} [Fintype ι]
    (P : Op d ι) (u : X d → ι → ℂ) (r : ℝ) :
    tsupport (P.apply r u) ⊆ tsupport u := by
  refine closure_minimal (fun x hx => ?_) (isClosed_tsupport _)
  by_contra hn
  have h := notMem_tsupport_iff_eventuallyEq.mp hn
  apply hx
  have zero {x} {v : X d → ι → ℂ} (hv : v =ᶠ[𝓝 x] fun _ => 0) (i) : D r i v x = 0 := by
    cases i
    · exact hv.eq_of_nhds
    · dsimp only [D]
      rw [pd_congr _ hv, pd_const, smul_zero]
  have row i j : (fun y => P.a i j y • D r j u y) =ᶠ[𝓝 x] 0 := by
    filter_upwards [h.eventuallyEq_nhds] with y hy
    simp [zero hy j]
  have act_zero (a : Matrix ι ι ℝ) : act a 0 = 0 := by funext; simp [act]
  simp [Op.apply, zero (row _ _), zero h, h.eq_of_nhds, act_zero, -Fintype.sum_option]

namespace Patch
open scoped Est TensRing
open Complex (I)

variable {ι : Type}

def ell (P : Wave.LinearEq ι) (x : X 4) : Mat 4 := (P x).p.ell

abbrev potential (P : Wave.LinearEq ι) (x : X 4) : Matrix ι ι ℝ :=
  Matrix.of ((P x).low none)

/-- Wave drift coefficients: the lower terms after conversion
to divergence form. -/
def B [DecidableEq ι] (P : Wave.LinearEq ι) (j : Fin 4) (x : X 4) : Matrix ι ι ℝ :=
  (P x).b j + (∑ i, (pd i (ell P) x) i j) • 1

def leading (ρ : ℝ) (ℓ : Mat 4) (θ : X 4) :
    Option (Fin 4) → Option (Fin 4) → ℝ
  | some i, some j => -ρ * ℓ i j
  | some i, none => -(ℓ.mv θ i)
  | none, some j => -(ℓ.tp.mv θ j)
  | none, none => -ρ⁻¹ * ℓ.bil θ θ

variable [DecidableEq ι]

def drift (ρ : ℝ) (P : Wave.LinearEq ι) (θ : X 4) (x : X 4) :
    Option (Fin 4) → Matrix ι ι ℝ
  | some i => (-ρ) • B P i x
  | none => -∑ i, θ i • B P i x

/-- Conjugated operator (where the cutoff `χ` is one). Leading term
`−s (θ + ρD) ℓ (θ + ρD)`, including mixed terms with one θ. -/
def op (P : Wave.LinearEq ι) (θ : X 4 → X 4) (ρ s : ℝ) (χ : X 4 → ℝ) : Op 4 ι where
  a i j x := χ x * leading ρ (ell P x) (θ x) i j
  b i x := χ x • drift ρ P (θ x) x i
  c x := χ x • (-s⁻¹) • potential P x

variable {P : Wave.LinearEq ι} {x : X 4} {θ : X 4 → X 4} {ρ r s : ℝ}
  {χ : X 4 → ℝ} {z : Ray.Phase 4}

theorem op_symbol (h : χ z.1 = 1) (hρ : ρ ≠ 0) :
    (op P θ ρ s χ).symbol z =
      -ρ⁻¹ * (ell P z.1).bil (θ z.1 + ρ • z.2) (θ z.1 + ρ • z.2) := by
  simp only [op, Op.symbol, Fintype.sum_option, freq, leading, h,
    Mat.bil, Mat.tp, Mat.mv, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  tens_ring [inv_mul_cancel₀ hρ]

theorem op_drift (h : χ z.1 = 1) :
    (op P θ ρ s χ).drift z = -∑ i, (θ z.1 + ρ • z.2) i • B P i z.1 := by
  simp only [Op.drift, freq, op, drift, neg_smul, smul_neg, smul_smul, h, one_smul,
    Fintype.sum_option, Finset.sum_neg_distrib, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    mul_comm ρ, add_smul, Finset.sum_add_distrib, neg_add_rev]
  exact add_comm _ _

theorem op_symm (h : (ell P x).Symm) (i j : Option (Fin 4)) :
    (op P θ ρ s χ).a i j x = (op P θ ρ s χ).a j i x := by
  have e : (ell P x).tp = ell P x := by funext i j; exact h _ _
  cases i <;> cases j <;> simp only [op, leading, e]
  rw [h]

variable [Fintype ι] {u v : X 4 → ι → ℂ}

/-- Flux for the wave operator in divergence form. -/
private def flux (P : Wave.LinearEq ι) (u : X 4 → ι → ℂ) (i : Fin 4) (x : X 4) : ι → ℂ :=
  ∑ j, ell P x i j • pd j u x

omit [DecidableEq ι] in
private theorem lhs_nondiv (hu : CAt 2 u x) :
    lhs P u x = (∑ i, ∑ j, ell P x i j • pd i (pd j u) x) -
      (∑ j, act ((P x).b j) (pd j u x)) - act (potential P x) (u x) := by
  rw [lhs, Wave.Coeff.acc, Wave.Coeff.vel]
  have f : (P x).lower (Wave.jet u (pd 0 u) x) =
      (∑ j, act ((P x).b j) (pd j u x)) + act (potential P x) (u x) := by
    funext k
    rw [Wave.Coeff.lower, Fintype.sum_option, add_comm]
    simp only [Wave.jet_pd, Pi.add_apply, Finset.sum_apply]
    rfl
  rw [f, ell, ← Wave.WP.acc_eq_trace _ hu, Wave.WP.acc]
  abel

omit [DecidableEq ι] in
private theorem flux_data (hu : CAt 2 u x)
    (hd : CAt 1 (ell P) x) (i : Fin 4) :
    PD i (flux P u i) x (fun y =>
      ∑ j, ((pd i (ell P) y i j) • pd j u y + (ell P y i j) • pd i (pd j u) y)) := by
  unfold flux
  est

private theorem lhs_div (hu : CAt 2 u x)
    (hd : CAt 1 (ell P) x) :
    lhs P u x = (∑ i, pd i (flux P u i) x) - (∑ i, act (B P i x) (pd i u x)) -
      act (potential P x) (u x) := by
  have h (j : Fin 4) (w : ι → ℂ) :
      act (B P j x) w =
        act ((P x).b j) w + ∑ i, pd i (ell P) x i j • w := by
    rw [← Finset.sum_smul]
    funext k
    simp [B, act, Matrix.one_apply, add_smul, Finset.sum_add_distrib]
  rw [lhs_nondiv hu]
  simp only [(flux_data hu hd _).eq, h, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => (pd i (ell P) x i j) • pd j u x)]
  abel

/-- Modulation changes the flux rows. -/
private theorem rows {m : ℂ} (hx : χ x = 1)
    (hr : r ≠ 0) (hs : s ≠ 0) (hρ : ρ = r * s⁻¹)
    (hv : v x = m • u x)
    (hpd : ∀ j, pd j v x = (-I * s * (θ x j : ℂ) * m) • u x + m • pd j u x) :
    let T := op P θ ρ s χ
    (∀ i, (∑ j, T.a (some i) j x • D r j v x) =
      (I * (s:ℂ)⁻¹ * m) • flux P u i x) ∧
    (∑ j, T.a none j x • D r j v x) =
      (I * (r:ℂ)⁻¹ * m) • ∑ i, θ x i • flux P u i x ∧
    I • (∑ i, act (T.b i x) (D r i v x)) + act (T.c x) (v x) =
      (- (s:ℂ)⁻¹ * m) • ((∑ i, act (B P i x) (pd i u x)) + act (potential P x) (u x)) := by
  subst ρ
  have h₁ := inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hr)
  have h₂ := inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hs)
  dsimp
  refine ⟨fun i => ?_, ?_, ?_⟩
  all_goals
    funext k
    simp only [op, leading, drift, Fintype.sum_option, D, hv, hpd, hx, flux, act,
      one_mul, one_smul, Mat.mv, Mat.tp, Mat.bil, mul_inv_rev, inv_inv,
      Matrix.neg_apply, Matrix.sum_apply, Matrix.smul_apply,
      Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul,
      Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_sum]
    tens_ring [h₁, h₂, Complex.I_mul_I]

omit [DecidableEq ι] in
private theorem div_row {g : Option (Fin 4) → X 4 → ι → ℂ} {i : Fin 4} {w : X 4 → ι → ℂ}
    (hg : ∀ j, DifferentiableAt ℝ (g j) x) (h : PD i (fun y => ∑ j, g j y) x w) (r : ℝ) :
    (∑ j, D r (some i) (g j) x) = (-I * (r:ℂ)⁻¹) • w x := by
  simp only [D, ← Finset.smul_sum]
  rw [← pd_sum i (fun j _ => hg j), h.eq]

/-- Local operator equality. -/
theorem conjugate {m : X 4 → ℂ} (hx : χ =ᶠ[𝓝 x] 1)
    (hr : r ≠ 0) (hs : s ≠ 0) (hρ : ρ = r * s⁻¹)
    (hu : CAt 2 u x) (hd : CAt 1 (ell P) x) (hm : CAt 2 m x)
    (hv : v =ᶠ[𝓝 x] fun y => m y • u y)
    (hθ : ∀ᶠ y in 𝓝 x, ∀ j, pd j m y = -I * s * (θ y j : ℂ) * m y)
    (ha : ∀ i j, DifferentiableAt ℝ ((op P θ ρ s χ).a i j) x) :
    (op P θ ρ s χ).apply r v x = s⁻¹ • m x • lhs P u x := by
  let T := op P θ ρ s χ
  let row (i j : Option (Fin 4)) (y) := T.a i j y • D r j v y
  have hv' : CAt 2 v x := (hm.smul hu).congr_of_eventuallyEq hv
  have dm (i) : PD i m x (fun y => -I * s * (θ y i : ℂ) * m y) :=
    ⟨hm.lower (by decide), hθ.mono fun _ h => h i⟩
  have hpd := eventually_all.mpr fun i =>
    (((dm i).smul (.leaf (hu.lower (by decide)))).congr hv).ev
  -- Divergence on a row, using the local flux formula.
  have hdr (i j) : DifferentiableAt ℝ (row i j) x := by
    apply (ha _ _).smul
    apply CAt.diff1
    cases j <;> dsimp only [D] <;> est
  have e (i) : (fun y => ∑ j, row (some i) j y) =ᶠ[𝓝 x]
      fun y => (I * (s:ℂ)⁻¹ * m y) • flux P u i y := by
    filter_upwards [hv, hx, hpd] with y hv hx hp using (rows hx hr hs hρ hv hp).1 i
  -- Product rule, keeping derivative of flux unexpanded.
  have hsum i := div_row (hdr (some i))
    (((dm i).const_mul.smul (.leaf (flux_data hu hd i).reg)).congr (e i)) r
  -- Sum: terms with θ cancel against the identity row.
  obtain ⟨-, hno, hlo⟩ := rows (P := P) hx.self_of_nhds hr hs hρ hv.self_of_nhds hpd.self_of_nhds
  rw [Op.apply, add_assoc, hlo, lhs_div hu hd, Fintype.sum_option]
  change r • ((∑ j, (op P θ ρ s χ).a none j x • D r j v x) +
    ∑ i, ∑ j, D r (some i) (row (some i) j) x) + _ = _
  simp only [hno, hsum]
  funext k
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply,
    Complex.real_smul, smul_eq_mul, Complex.ofReal_inv]
  tens_ring [inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hr),
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hs), Complex.I_mul_I]

end Patch

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Purify
