module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Input
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Conductor.Character.Dir
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Chromatic.Chromatic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.PeriodAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Entire
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Value
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Twist
import OAI.NumberTheory.BirchSwinnertonDyer.MulChar.Dirichlet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.NOSGlobal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TwistAPI
import OAI.NumberTheory.BirchSwinnertonDyer.Independence

/-!
# Dirichlet twists and modular symbols
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Conductor.Character

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open BSD BSD.Common Abelian
open Finset

variable {q : Nat.Primes} {n : ℕ} {z : ℂ} (χ : Character q n) (E : EC ℚ)

/-! ### The central value -/

private theorem geo_eq : χ.geo z = (χ.dir z).geo := by
  ext g
  rw [MulChar.geo_apply, dir, MulChar.ofUnitHom_coe]
  change (phase n z (χ.abs g))⁻¹ = phase n z (χ.hom _)
  rw [map_inv, map_inv]
  rfl

private theorem dir_primitive (hz : z^n = 1) (hz' : z ≠ 1) :
    (χ.dir z).IsPrimitive :=
  ((Nat.dvd_prime q.property).mp (χ.dir z).conductor_dvd_level).resolve_left
    (mt DirichletCharacter.eq_one_iff_conductor_eq_one.mpr (χ.dir_ne hz hz'))

private theorem center_entire {F f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (h : ∀ s : ℂ, 3/2 < s.re → f s = F (s-1)) :
    HasCenter F (f 1) := by
  refine ⟨fun s => f (s+1), fun _ _ => (hf.analyticAt _).comp
    (analyticAt_id.add analyticAt_const), fun s hs => ?_, by simp⟩
  simpa using h (s+1) (by simp; linarith)

private theorem hue (hg : E.GoodAt (ratPlace q)) (hz : z^n = 1) (hz' : z ≠ 1) :
    E.spec.TwistOk (χ.geo z) ∧ χ.L E.spec z = E.hue (χ.dir z) 1 := by
  refine AV.twistOk_of_center (χ.twistLine_geo_open z) (center_entire (E.differentiable_hue _) ?_)
  have hc : q.val.Coprime E.conductor := by
    rw [q.property.coprime_iff_not_dvd, ← E.degree_two]
    rw [E.goodAt_iff_degree, E.dim_eq_one, mul_one] at hg
    exact hg
  intro s hs
  rw [geo_eq]
  exact (E.hasSum_hue _ hs).unique (P8.Quintic.hasSum_twist _ E (χ.dir_primitive hz hz') hc s hs)

theorem sound_ec (hg : E.GoodAt (ratPlace q)) : χ.Sound E.spec := by
  intro z hz
  by_cases hz' : z ≠ 1
  · exact (χ.hue E hg hz hz').1
  obtain rfl := not_ne_iff.mp hz'
  refine (AV.twistOk_of_center (χ.twistLine_geo_open 1)
    (center_entire E.entireL_differentiable ?_)).1
  have e : twistLine (K := ℚ) 1 = Representation.trivial ℂ _ ℂ := by
    ext1 g
    exact map_one (algebraMap ℂ (Module.End ℂ ℂ))
  rw [χ.geo_one, e, E.twistEuler_one_trivial]
  exact fun _ => E.entireL_eq_L

/-! ### Formula -/

open P8.Quintic.Chromatic

/-- A set of coefficients giving the even primitive twist values. -/
@[expose] def Coefficients (f : (ZMod q.val)ˣ → ℂ) : Prop :=
  ∀ ψ : DirichletCharacter ℂ q.val, ψ.IsPrimitive → ψ (-1) = 1 →
    g ψ * E.hue ψ⁻¹ 1 = (∑ u, ψ u.val * f u) * E.period

namespace Coefficients

variable {E} {f : (ZMod q.val)ˣ → ℂ}

theorem of_symbol (hf : ∀ u : (ZMod q.val)ˣ,
    E.bob (slot u.val) + E.bob (-slot u.val : ℚ) = 2 * f u * E.period) :
    Coefficients E f := by
  intro ψ hp he
  apply mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0)
  rw [← mul_assoc, ← brush_signed _ _ hp, brush_units, sum_mul,mul_sum]
  exact sum_congr rfl fun _ _ => by rw [he,one_mul,hf]; ring

theorem theta (hf : Coefficients E f) (hg : E.GoodAt (ratPlace q))
    (hz : z^n = 1) (hz' : z ≠ 1) :
    χ.theta E.spec z = ∑ u : (ZMod q.val)ˣ, (χ.dir z)⁻¹ u * f u := by
  rw [Character.theta, (χ.hue E hg hz hz').2,E.spec_period,
    div_eq_iff (by exact_mod_cast E.period_ne_zero)]
  have t := hf (χ.dir z)⁻¹ (by
    rw [DirichletCharacter.IsPrimitive,DirichletCharacter.conductor_inv]
    exact χ.dir_primitive hz hz') (by rw [MulChar.inv_apply_eq_inv, χ.dir_even,Ring.inverse_one])
  rw [inv_inv] at t
  exact t

end Coefficients

open Polynomial

/-- Sending χ to the exponent of X. -/
def orbitPoly {R : Type} [CommSemiring R] (f : (ZMod q.val)ˣ → R) : Polynomial R :=
  ∑ u, X^(χ u⁻¹).val * C (f u)

theorem Coefficients.poly {E} {R : Type} [CommSemiring R] [Algebra R ℂ]
    {f : (ZMod q.val)ˣ → R} (hf : Coefficients E (fun u => algebraMap R ℂ (f u)))
    (hg : E.GoodAt (ratPlace q)) (hz : z^n = 1) (hz' : z ≠ 1) :
    aeval z (χ.orbitPoly f) = χ.theta E.spec z := by
  rw [hf.theta χ hg hz hz', orbitPoly, map_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [map_mul, map_pow, aeval_X, aeval_C, ← χ.dir_pow χ.pos.ne' hz,
    MulChar.inv_apply, Ring.inverse_unit]

theorem Coefficients.isTheta {E} {f : (ZMod q.val)ˣ → ℤ}
    (hf : Coefficients E (fun u => f u)) (hg : E.GoodAt (ratPlace q))
    (h : ∑ u, f u = 0) :
    χ.IsTheta E.spec (χ.orbitPoly f) := by
  refine ⟨?_, fun _ hz hz' => Coefficients.poly χ hf hg hz hz'⟩
  simpa [orbitPoly, eval_finsetSum]

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Conductor.Character
