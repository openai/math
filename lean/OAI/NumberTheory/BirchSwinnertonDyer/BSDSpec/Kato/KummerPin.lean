module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato.Pin

/-!
# Further normalization of the de Rham period

The pairing calibrates `ω` by the principal part of `x` (`Pin`). At
Hodge-Tate level, that principal part says how to take multiplicative
Kummer coordinates of **moving points**. This extra property helps when
comparing with differentials.
For the external comparison with Tsuji's normalization, test at the
Gauss field, where the local rule sends a Kummer symbol to dlog.
The identification with Tsuji's periods is informal.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato

open Nat (Primes)
open Filter Topology
open scoped Classical

variable {W : WeierstrassCurve ℤ} {p : Primes} {P : Places}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (F : Frame W p P ι)

/-- Kummer-coordinate property over a field.

At some p-power multiple of any parameter `s`, there is a point
`x` with the prescribed logarithm and elements `u` in the multiplicative
group (one for each coordinate) whose Kummer characters agree with the
coordinates of the Kummer class of `x`. Moreover their logarithms are
given by the same parameter times the coefficients `c`. Test this
over a complete algebraically closed field `H`, on automorphisms fixing
Cₚ and `s`. -/
def KummerCoordinates {H : Type} [NontriviallyNormedField H] [CharZero H]
    (i : Closure p →+* H) (c : ι → H) : Prop :=
  ∀ s : H, ∃ (m : ℕ) (x : Points (W.baseChange ℚ) H) (u : ι → H),
    let a : H := p.val ^ m * s
    (∃ f g : ℕ → H,
      Tendsto (fun j => f j / p.val^j) atTop (𝓝 (F.speed * a)) ∧
      Tendsto (fun j => g j / p.val^j) atTop (𝓝 0) ∧
      ∀ᶠ j in atTop, chart (p.val^j • x) = some (f j, g j)) ∧
    (∀ k, u k ≠ 0 ∧
      Tendsto (fun j : ℕ => (u k ^ (p.val^j) - 1) / p.val^j) atTop (𝓝 (c k * a))) ∧
    ∀ n : ℕ, ∃ y, p.val^n • y = x ∧
      ∃ v : ι → H, (∀ k, v k ^ (p.val^n) = u k) ∧
        ∀ σ : H ≃+* H, Isometry σ → (∀ b, σ (i b) = i b) → σ s = s →
          ∃ z, mapPoint σ.toRingHom y - y =
              mapPoint (i.comp (P.ι p)) (F.torsion z n) ∧
            ∀ k, σ (v k) / v k = i (F.ζ n) ^ (PadicInt.toZModPow n (z k)).val

/-- The principal part of `x` gives Kummer coordinates. -/
def KummerPin (d : Pin P (κ p) F.ρ F.J F.ζ F.v F.s) : Prop :=
  ∃ h : ∀ k, d.B.t * d.x k ∈ d.B.plus,
    ∀ (H : Type) [NontriviallyNormedField H] [CharZero H] [IsUltrametricDist H]
        [CompleteSpace H] [IsAlgClosed H] (e : d.B.C →+* H), Isometry e →
      KummerCoordinates F (e.comp d.B.emb) (fun k => e (d.B.θ ⟨_, h k⟩))

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato
