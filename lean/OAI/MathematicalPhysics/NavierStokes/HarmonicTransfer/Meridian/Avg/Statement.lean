module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.ZonalPotentialAndStream
public import OAI.Analysis.AsymptoticField.StandardScale.Definition
public import OAI.Analysis.AsymptoticField.Integer
public import OAI.Analysis.AsymptoticField.NI


open OAI.Analysis.AsymptoticField.StandardScale
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Meridian.Avg
open NavierStokes Analysis.AsymptoticField Set

section
variable [Scale]

abbrev Pair := 𝓡 × 𝓡

/-- Domain for the canonical transformation. -/
def tube : Set (𝓡 × Pair) := {p | Limited p.2}

/-- Harmonic commands coded as one coefficient per weight. -/
def fieldPoly {b : ℕ} (c : Fin (b+1) → 𝓡) : PolyB b 𝓡 :=
  fun k i => c k * zon 𝓡 k.val i

structure Target {b : ℕ} (M : 𝓡 → PolyB b 𝓡) (σ : 𝓡) : Prop where
  pos : 0 < b
  reg : Regular M
  avr : AvReg M
  period : Function.Periodic M 1
  constant : ∀ t, M t 0 0 = 0
  linear : ∀ t, M t ⟨1,Nat.succ_lt_succ pos⟩ 0 = σ

structure Program (b : ℕ) where
  /-- Harmonic program. -/
  cmd : 𝓡 → Fin (b+1) → 𝓡
  /-- Leading axial stretch factor. -/
  d : 𝓡 → 𝓡
  /-- Effective stream divided by `a`. -/
  eff : 𝓡 → Pair → 𝓡
  /-- Change of coordinates, from effective to physical. -/
  F : 𝓡 → Pair → Pair
  /-- Smooth factor scaling `a`. -/
  scale : 𝓡 → Pair → 𝓡
  /-- Inverse coordinate change, physical to effective. -/
  G : 𝓡 → Pair → Pair

variable {b : ℕ}

def Program.velocity (p : Program b) (t : 𝓡) : Pair → Pair :=
  ham (fieldPoly (p.cmd t)).stream

def Program.drift (p : Program b) (t : 𝓡) : Pair → Pair :=
  ham (fun x => x.1 * p.eff t x)

/-- Unit steps in fast time (jets). -/
def steps (N : 𝓡) := {dt : 𝓡 | dt * N ≼ₐ 1}
def frame (N : 𝓡) := steps N ×ˢ {x : Pair | Limited x}

structure Works (p : Program b) (N σ : 𝓡) (M : 𝓡 → PolyB b 𝓡) : Prop where
  regular_cmd : Regular p.cmd
  period_cmd : Function.Periodic p.cmd 1
  const_cmd : ∀ t, p.cmd t 0 = 0
  linear_cmd : ∀ t k, k.val = 1 → p.cmd t k = σ + deriv p.d t / p.d t
  bound_cmd : ∀ t, VJet .arch (steps N) p.cmd t N
  lower_cmd : ∀ t k, k.val ≠ 1 →
    VJet .arch (steps N) (fun t => p.cmd t k) t 1

  regular_d : Regular p.d
  period_d : Function.Periodic p.d 1
  zero_d : p.d 0 = 1
  range_d : ∀ t, p.d t ∈ Icc (1/2) 2
  bound_d : ∀ t, VJet .arch (steps N) p.d t 1

  reg_eff : RegularOn (Function.uncurry p.eff) tube
  period_eff : Function.Periodic p.eff 1
  origin_eff : ∀ t, p.eff t 0 = 0
  avr_eff : ∀ q ∈ tube, AvRegAt (Function.uncurry p.eff) q
  error_eff : ∀ q ∈ tube,
    AvRegAt (fun z => N^2 * (p.eff z.1 z.2 - (M z.1).eval z.2)) q
  autonomous : (∀ t, M t = M 0) →
    ∀ q ∈ tube, ∀ ds, (∀ d ∈ ds, Limited d) →
      cds univ ds (fun z => p.eff z.1 z.2 - p.eff 0 z.2) q ≺ₚ 1

  reg_F : RegularOn (Function.uncurry p.F) tube
  period_F : Function.Periodic p.F 1
  origin_F : ∀ t, p.F t 0 = 0
  zero_F : ∀ x, Limited x → p.F 0 x = x
  reg_scale : RegularOn (Function.uncurry p.scale) tube
  scale_F : ∀ t x, Limited x → (p.F t x).1 = x.1 * p.scale t x
  error_scale : ∀ q ∈ tube,
    VJet .arch (frame N) (fun z => p.scale z.1 z.2 - (p.d z.1)⁻¹) q N⁻¹
  error_axial : ∀ q ∈ tube,
    VJet .arch (frame N) (fun z => (p.F z.1 z.2).2 - p.d z.1 * z.2.2) q N⁻¹

  limited_F : ∀ t x, Limited x → Limited (p.F t x)
  limited_G : ∀ t x, Limited x → Limited (p.G t x)
  left_inv : ∀ t x, Limited x → p.G t (p.F t x) = x
  right_inv : ∀ t x, Limited x → p.F t (p.G t x) = x
  reg_G : RegularOn (Function.uncurry p.G) tube
  error_G : ∀ q ∈ tube, VJet .arch (frame N)
    (fun z => p.G z.1 z.2 - (p.d z.1 * z.2.1, (p.d z.1)⁻¹ * z.2.2)) q N⁻¹
  intertwine : ∀ t x, Limited x →
    fderiv 𝓡 (Function.uncurry p.F) (t,x) (1,p.drift t x) = p.velocity t (p.F t x)

end

/-- Averaging with a constant top guard in the physical command. The compatible
top profile for the effective target and the amplification bound can be fixed
over ℝ, after specifying an excursion tolerance. -/
class UniformCost : Prop where
  guarded {b : ℕ} (hb : 1 < b) {ε : ℝ} (hε : 0 < ε) :
    ∃ Z : Bin b ℝ, ∃ K : ℝ, 0 < K ∧ ∀ [Scale],
      cmag ((fun i => fixed (Z i)) - zon 𝓡 b) < fixed ε ∧
      ∀ {M : 𝓡 → PolyB b 𝓡} {σ β : 𝓡}, Target M σ → Limited β →
        (∀ t, M t (Fin.last b) = β • (fun i => fixed (Z i))) →
        ∀ {N : 𝓡}, N ∈ cInt → 0 < N → clogN ≼ₐ N^2 →
        ∃ p : Program b, Works p N σ M ∧ (∀ t, |p.d t - 1| < fixed ε) ∧
          (∀ t, p.cmd t (Fin.last b) = β) ∧
          (∀ i ≠ Fin.last b, p.cmd 0 i = 0) ∧
          ∀ t i, i.val ≠ 1 → |p.cmd t i| ≤ fixed K * (cmag (M t) + |β|)

export UniformCost (guarded)

end HarmonicTransfer.Meridian.Avg

end

end OAI.MathematicalPhysics.NavierStokes
