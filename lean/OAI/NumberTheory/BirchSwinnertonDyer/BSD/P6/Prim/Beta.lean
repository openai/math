module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Betti
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Action
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Cof

/-!
# Tate semilinear character
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

open Common
open Nat (Primes)

variable [Palette]

open Complex (I)
open scoped ComplexConjugate
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star

open _root_.Matrix Matrix

variable (p : Primes) (g h : GalAbs ℚ)

private theorem action_red (v : refE.cofShape → ℤ_[p]) (n : ℕ) :
    gRed p n (alpha ℤ_[p] (refE.cof.act p g *ᵥ v)) =
      (betaMod _ g).val * skew g (gRed p n (alpha ℤ_[p] v)) := by
  have ne := pow_ne_zero n p.prop.ne_zero
  apply tor_injective ne
  rw [← tate_eval, ← gal_tor ne, ← tate_eval, GS.tateCofEquiv_act]
  rfl

private theorem exists_beta : ∃ u : (Gauss ℤ_[p])ˣ,
    ∀ n, redLabel p n u = betaMod _ g := by
  let z := alpha ℤ_[p] (refE.cof.act p g *ᵥ (alpha ℤ_[p]).symm 1)
  have red (n) : gRed p n z = (betaMod _ g).val := by simp [z, action_red]
  have : IsUnit z := by
    rw [isUnit_gauss_padic_iff_pow p one_ne_zero, red]
    exact Units.isUnit _
  exact ⟨this.unit, fun n => Units.ext (red n)⟩

def beta : (Gauss ℤ_[p])ˣ := (exists_beta p g).choose

theorem redLabel_beta (n) : redLabel p n (beta p g) = betaMod _ g :=
  (exists_beta p g).choose_spec n

theorem gRed_beta (n) : gRed p n (beta p g).val = (betaMod _ g).val :=
  congrArg Units.val (redLabel_beta p g n)

theorem redLabelOne_beta : redLabelOne p (beta p g) = betaMod _ g := by
  rw [← dropLabel_red_one p (dvd_pow_self _ one_ne_zero), redLabel_beta,
    dropLabel_betaMod _ (pow_ne_zero _ p.prop.ne_zero)]

theorem alpha_act (v : refE.cofShape → ℤ_[p]) :
    alpha ℤ_[p] (refE.cof.act p g *ᵥ v) =
      (beta p g).val * skew g (alpha ℤ_[p] v) :=
  gRed_ext p fun n => by rw [action_red, map_mul, gRed_beta, gRed_skew]

theorem beta_mul : beta p (g * h) = beta p g * skewU g (beta p h) :=
  redLabel_ext p fun n => by simp [redLabel_beta, betaMod_mul]

@[simp] theorem beta_one : beta p 1 = 1 := redLabel_ext p fun _ => by simp [redLabel_beta]

@[simp] theorem beta_conj : beta p qbarConj = 1 := redLabel_ext p fun _ => by simp [redLabel_beta]

@[fun_prop] theorem continuous_beta : Continuous (beta p) := by
  apply (embedding_redLabel p).isEmbedding.continuous_iff.mpr
  apply continuous_pi
  intro n
  simp_rw [Function.comp_apply, redLabel_beta]
  exact (lc_betaMod _).continuous

open Classical in
theorem trace_act : (refE.cof.act p g).trace =
    if g ∈ gSub then gTrace (beta p g).val else 0 :=
  (semilinear _ _ _ _ (alpha_act p g)).2

theorem det_beta : (gChar g).val * (beta p g).val.norm = (cyc ℚ p g).val :=
  (semilinear _ _ _ _ (alpha_act p g)).1.symm.trans (refE.det_cof_act p g)

variable {g}

theorem gN_beta (hg : g ∈ gSub) : gN (beta p g) = cyc ℚ p g := by
  apply Units.ext
  simpa [(gChar_eq_one g).mpr hg] using det_beta p g

theorem beta_conjugate (hg : g ∈ gSub) :
    beta p (h * g * h⁻¹) = skewU h (beta p g) := by
  rw [beta_mul, beta_mul, skewU_mul, skewU_pos hg, mul_comm (beta p h), mul_assoc,
    ← beta_mul, mul_inv_cancel, beta_one, mul_one]

theorem betaMod_conjugate (d : ℕ) (hg : g ∈ gSub) :
    betaMod d (h * g * h⁻¹) = skewU h (betaMod d g) := by
  rw [betaMod_mul, betaMod_mul, skewU_mul, skewU_pos hg, mul_comm (betaMod d h), mul_assoc,
    ← betaMod_mul, mul_inv_cancel, betaMod_one, mul_one]

theorem beta_sq (hg : g ∉ gSub) :
    (beta p (g^2)).val = -(algebraMap ℤ_[p] _) (cyc ℚ p g).val := by
  have s : gChar g = -1 := (Int.units_eq_one_or _).resolve_left
    ((gChar_eq_one g).not.mpr hg)
  rw [sq, beta_mul, skewU_neg hg, ← det_beta, s]
  simp [gN_in]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim
