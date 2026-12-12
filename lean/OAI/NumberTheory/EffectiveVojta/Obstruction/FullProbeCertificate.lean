module

public import OAI.NumberTheory.EffectiveVojta.Obstruction.TaylorProbes
public import OAI.NumberTheory.ABC.Certificate
import OAI.NumberTheory.EffectiveVojta.Obstruction.AmplifiedAgreement
import OAI.NumberTheory.Vojta.Geometry.Jacobian.PowerSplitting
import OAI.NumberTheory.ABC.Witt.JetBasic
import OAI.NumberTheory.ABC.Witt.WeightsSubst
import OAI.NumberTheory.Transcendence.Arith.Scl

/-!
# Certifying the full Taylor probes

Amplification gives the radius needed for the bounded-degree Vojta
power-splitting argument. The common jet is already a unit at the target.
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open OAI.NumberTheory.ABC.Witt MvPolynomial Filter Probe

variable (g : JetAgreement)

section
variable (p : ℕ)

private def base : WP g.σ g.s (ZMod p) := aeval (fun i ↦ X (i, 0)) g.m₀

private lemma deg_base : Deg (wt p) (g.C * g.K) (g.base p) := by
  refine ((Deg.total g.m₀).mono g.degree).aeval (fun i ↦ Deg.X ?_)
  simp [wt]

private lemma energy_base : Deg (energy p) 0 (g.base p) := by
  have h : Deg 0 0 g.m₀ := fun _ _ ↦ le_of_eq (OAI.NumberTheory.ABC.Witt.weight_zero _)
  refine h.aeval (fun i ↦ Deg.X ?_)
  simp [energy]

end

private lemma patch_budget (P T : ℕ) :
    T * (g.low * g.K * P) + 4 * g.scale.rho * T * (2 * g.C * g.K * P) ≤
      g.rate false * g.K * (T * (P : ℝ)) := by
  have h : 8 * g.scale.rho * g.C ≤ g.margin := by
    unfold OAI.NumberTheory.ABC.Scale.rho margin; rw [g.scale_S]
    scl only [g.hC]
  rw [rate]
  have := g.K_pos
  linear_combination g.K * (P : ℝ) * (T : ℝ) * h

private lemma patch_degree {p : ℕ} (P T : ℕ) {F U : WP g.σ g.s (ZMod p)}
    (hF : Deg (wt p) (g.low * g.K * P) F) (hU : Deg (wt p) (g.C * g.K * P) U) :
    Deg (wt p) (g.rate false * g.K * (T * (P : ℝ)))
      (patchPower T (4 * g.scale.rho * T) F (g.base p ^ P * U)) := by
  have := g.C_pos
  have := g.K_pos
  have hextra : 0 ≤ 2 * g.C * g.K * (P : ℝ) := by positivity
  refine (deg_patchPower T _ hextra hF ?_).mono (g.patch_budget P T)
  have : 0 ≤ g.low * g.K * (P : ℝ) := by have := g.low_nn; positivity
  refine (((g.deg_base p).pow P).mul hU).mono ?_
  linear_combination this

private lemma patch_energy {p : ℕ} (P T : ℕ) {F U : WP g.σ g.s (ZMod p)}
    (hF : Deg (energy p) (g.C * P) F) (hU : Deg (energy p) (g.C * P) U) :
    Deg (energy p) (g.C * (T * (P : ℝ)))
      (patchPower T (4 * g.scale.rho * T) F (g.base p ^ P * U)) := by
  refine (deg_patchPower T _ le_rfl hF ?_).mono (by apply le_of_eq; ring)
  exact (((g.energy_base p).pow P).mul hU).mono (by simp)

variable {ι : Type}

/-- Full deep-column certificate at the prescribed radius, for any sufficiently
large `T` and arbitrarily large Witt primes `p`. -/
public theorem full_certificate [DecidableEq g.σ] [Fintype ι] (z : ι → g.σ → ℤ)
    (star : ι) (hz : ∀ i, g.label (z i)) (hstar : z star = g.z₀)
    (T : ℕ) (hT : Fintype.card g.σ ≤ T) :
    ∃ᶠ p : ℕ in atTop, ∃ _ : Fact p.Prime,
      OAI.NumberTheory.ABC.HasCert (fun i t ↦ (z i t : W p g.s (ZMod p)))
        (fun i a ↦ (g.full T (z i) a).map Int.cast)
        false star
        (g.scale.Cstar * T * (p : ℝ) ^ (g.s - 1))
        (g.scale.rho * T * (p : ℝ) ^ (g.s - 1)) := by
  classical
  let Z := Finset.univ.image z
  have hZ : ∀ x ∈ Z, g.label x := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact hz i
  refine (g.agree Z hZ).mono ?_
  rintro p ⟨hp, F, U, hdF, heF, hdU, heU, hFn, hjet⟩
  let P := p ^ (g.s - 1)
  let G := g.base p ^ P * U
  let zw (i : ι) (t : g.σ) := (z i t : W p g.s (ZMod p))
  have hFG (i : ι) : Jet (zw i) ((P : ℝ) / 2) F G :=
    hjet _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  have hFn' : waeval (zw star) F ≠ 0 := by unfold zw; rw [hstar]; exact hFn
  have hGn : waeval (zw star) G ≠ 0 := by rw [← (hFG star).waeval (by positivity)]; exact hFn'
  refine ⟨hp, g.plan.certificate (E := g.C) g.rho_pos.le g.rho_small hT
    ?_ ?_ (G ^ T) ?_ ?_⟩
  · have h : g.C + 3 ≤ g.scale.Cstar := by
      unfold OAI.NumberTheory.ABC.Scale.Cstar; rw [g.scale_S]
      scl only [g.hC]
    rw [mul_assoc g.scale.Cstar]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  · exact (mul_assoc ..).le
  · have hTp : 0 < T := Fintype.card_pos.trans_le hT
    have := hp.out.pos
    have := g.rho_pos
    intro hlow
    have heq : constantCoeff (shift (zw star) (G ^ T)) = 0 :=
      hlow.coeff_eq_zero (by rw [map_zero]; positivity)
    rw [constantCoeff_shift, map_pow] at heq
    exact pow_ne_zero _ hGn heq
  · rw [Nat.cast_mul]
    rintro (_ | _)
    · -- low side via patch
      refine ⟨_, g.patch_degree P T hdF hdU, g.patch_energy P T heF heU, fun i ↦ ?_⟩
      rw [show g.plan.q false = 1 from rfl, map_one, one_pow, one_mul]
      have hc : 0 ≤ 4 * g.scale.rho * T := by have := g.rho_pos; positivity
      refine (jet_patchPower T hc (by positivity) (hFG i)).mono ?_
      exact le_of_eq (by unfold P; ring)
    · -- high side exact
      refine ⟨U ^ T, (hdU.pow T).mono ?_, (heU.pow T).mono ?_, fun i ↦ Jet.of_eq ?_⟩
      · rw [show g.plan.K true = g.C * g.K from rfl]
        exact le_of_eq (by ring)
      · exact le_of_eq (by ring)
      · rw [mul_comm T, pow_mul, ← mul_pow]
        rfl

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
