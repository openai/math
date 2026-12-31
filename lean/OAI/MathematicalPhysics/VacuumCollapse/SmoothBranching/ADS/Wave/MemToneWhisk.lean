module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MemWard

/-!
# Moment arm

Reflecting proof (ADS hcell). Angular momentum of a cell.
More explicit Ward identity for rigid rotations:
the external potential contributes the torque obtained by varying the potential
relative to the cell; the rotating-frame term contributes angular momentum.
The differentiated identity is at solved cells.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Pack
open scoped Matrix

variable [Request] [Design] [Block] [Loom]

/-- Angular momentum vector, by pairing with the generators. -/
def Bud.Ω (x : Bud) : Fin 3 → K :=
  fun i => budPair x.lam x.X (fun v => rang (Pi.single i 1) (x.X v)) / 2

namespace Mem

abbrev Stem.dΩ (s : Stem) := difZ Bud.Ω s.toBud

theorem Stem.dΩ_congr {s : Stem} {y z : Bud}
    (hl : y.lam = z.lam) (hx : y.X = z.X) : s.dΩ y = s.dΩ z := by
  apply difZ_congr_line
  refine Filter.Eventually.of_forall fun t => ?_
  unfold Bud.Ω
  simp only [Bud.add_X, Bud.add_lam, Bud.smul_X, Bud.smul_lam, hl, hx]

/-- Torque testing an external potential against a profile. -/
def whisk (a : Fin 3 → K) (W ρ : KS2 → K) : K :=
  ∫ᶻ n, (a ⬝ᵥ fun i => kRderiv i W n) * ρ n ∂kProb2

structure Stem.ΩVariation (s : Stem) (ext : Bool) (p : ℝ) : Prop where
  dΩ_add {y z : Bud} :
    y.Fits s.can ext p → z.Fits s.can ext p → s.dΩ (y + z) = s.dΩ y + s.dΩ z
  dΩ_smul {y : Bud} :
    y.Fits s.can ext p → ∀ t : K, s.dΩ (t • y) = t • s.dΩ y
  dΩ_act {y : Bud} : y.Fits s.can ext p → ∀ r α,
    (s.act r α).dΩ (y.act r α) = KS3.rotate r *ᵥ s.dΩ y
  dΩ_phase (α) : s.dΩ { (0 : Bud) with X := s.X.rPhase α } = 0

variable [Through]

class WhiskLaw : Prop where
  Ω_act {x : Bud} : x.Air → ∀ r α, (x.act r α).Ω = KS3.rotate r *ᵥ x.Ω
  turn {x : Bud} : x.Air → ∀ a,
    budPair x.lam x.G (x.X.rTurn a) = cross3 a x.w ⬝ᵥ x.Ω + whisk a x.W x.ρ
  lin {s : Stem} {primary ext p} {y : Bud} :
    s.Ready primary p → ext ≤ primary → y.Fits s.can ext p →
    s.G = 0 → y.w = 0 → ∀ a,
    budPair s.lam (s.dG y) (s.X.rTurn a) =
      cross3 a s.w ⬝ᵥ s.dΩ y + whisk a s.W (s.dρ y) + whisk a y.W s.ρ
  variation {s : Stem} {primary ext p} :
    s.Ready primary p → ext ≤ primary → s.ΩVariation ext p
  chain {C primary p ext} : DeckOK C primary p → ext ≤ primary →
    ∀ {z : K → Bud} {t} {y}, (∀ i ∈ delta, (z i).Fits C ext p) →
    Arc z → (∀ i ∈ delta, Price t (z i)) → HasDifZ z 0 1 y →
    HasDifZ (Bud.Ω ∘ z) 0 1 (difZ Bud.Ω (z 0) y)

end Mem

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
