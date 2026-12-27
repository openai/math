module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Param.Weave
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Cap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Packet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Puncture
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Param.Sheet

/-!
# Parametrization: Hecke fiber identity, pairing, and radial tables
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Param

open Common Modular Modular.Auto
open Filter _root_.Matrix Matrix
open Nat (Primes)
open scoped Topology UpperHalfPlane Real ComplexConjugate OnePoint

open Spray Polar
open scoped Common.Analytic

variable {E : EC ℚ} {D : ℕ} [NeZero D]

/-- Hecke fiber identity in E. -/
theorem Pin.image_sum (c : Pin E) (t : Style) (b : Band E.conductor t.level D)
    (p : Primes) (hp : ¬ p.val ∣ D)
    (A : ℕ → Label D) (hA : ∀ i, (A i).val = !![(p.val : ZMod D), (i : ZMod D); 0, 1])
    (B : Label D) (hB : B.val = !![1, 0; 0, (p.val : ZMod D)])
    (M : Label D) (z : ℂ) (hz : 0 < z.im) :
    (∑ i ∈ Finset.range p.val, c.image t b (M * A i) ((z - i) / p.val)) +
      c.image t b (M * B) (p.val * z) = E.ap p • c.image t b M z := by
  exact c.fiber t b p hp A hA B hB M z hz

/-- Period displacement from zero to infinity. -/
theorem Pin.ends (c : Pin E) (t : Style) (b : Band E.conductor t.level D) :
    ∃ x : E.cofShape → ℤ,
      Tendsto (fun r : ℝ => (c.swan t b).run 1 (Complex.I * r)) (𝓝[>] 0) (𝓝 (E.perZ x)) ∧
      Tendsto (fun r : ℝ => (c.swan t b).run 1 (Complex.I * r))
        atTop (𝓝 (E.perZ (x + c.tipVec t 1 1))) := by
  exact c.vertical b

namespace Yard

variable {t : Style} {B M : ℕ} [NeZero B]
variable (s : Yard E.conductor t B M D) (c : Comb E)

/-- Higher-weight radial table with raw tile pair. -/
theorem high (k : ℕ) (he : (-1) ^ (k + 1) = c.e) :
    Tracks (k + 1) (fun i => dot (s.seed i)) (fun _ => dot ![0, 1]) (fun _ _ => 1)
      ((c.swan t s.band).K0 c.y)
      (fun z => knots B * c.tip t 1 1 * E.capXi (omitAt M) z) := by
  exact s.track_high c k he

/-- Weight-zero radial table with smoothing and character twist. -/
theorem crit {D₀} [NeZero D₀] (b : Band E.conductor t.level D₀) (r : D₀ ∣ D)
    (u v : ℕ) (hu : u.Coprime D) (hv : v.Coprime D)
    (hu' : u ≡ 1 [MOD E.conductor]) (hv' : v ≡ 1 [MOD E.conductor])
    {m : ℕ} (l : m ∣ M) (χ : DirichletCharacter ℂ m) (he : χ (-1) = c.e) :
    ∃ Λ,
      Tracks 0 (fun i => bean 0 u (s.seed i)) (fun _ => bean 0 v ![0, 1])
        (fun _ g => χ (trim (l.trans s.right) g.val.det))
        (star (fun g => (c.swan t b).K0 c.y (redLabel r g))) Λ ∧
      ∀ f : Primes → ℂ, (∀ q ∉ omitAt M, f q = χ q.val) →
        2 * π * Λ 1 = -c.cross B t u v (χ u)⁻¹ (χ v)⁻¹ * E.twS (omitAt M) f := by
  exact s.track_crit c b r u v hu hv hu' hv' l χ he

end Yard

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Param
