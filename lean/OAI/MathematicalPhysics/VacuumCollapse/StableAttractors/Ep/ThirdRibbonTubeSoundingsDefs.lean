module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeCalibration
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Deck.ThirdRibbonTubeDeck
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeWorkshop

/-!
# Additional embedding properties used at horizon crossings

Internal interface for the calibration / Jacobi arguments and Fourth.
Including inverse Lipschitz for close image points with bounded times.
See `Soundings` for proofs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ribbon

variable [Epoch]

open Topology

namespace Reed

variable {n : ℕ} (D : Reed n) (A : ℋ Rail) (σ : ℋ (X n → Seed))

structure Soundings : Prop extends D.Product A σ, Deck.Ride D A σ where
  /-- Inverse Lipschitz secant, used to rule out generator coincidences. -/
  secant {x y : ℋ (X 4)} (hx : On A x) (hy : On A y)
      (h₁ : ordinary.Dom (x 3) 1) (h₂ : ordinary.Dom (y 3) 1)
      (hd : Fleck ((D.draw A σ D.p).emb x) ((D.draw A σ D.p).emb y)) :
    ordinary.Dom (x - y) ‖(D.draw A σ D.p).emb x - (D.draw A σ D.p).emb y‖
  shift {u t : ℋ ℝ} (hu : Ev (|u| ≤ 16 * A.c.s.r)) :
    ordinary.Dom ((σ D.p).slide A.c.s u t - t) A.c.s.r
  clocked {t : ℋ ℝ} {w : ℋ (Ray.Phase 3)}
      (ht : Fleck t 0) (hw : Fleck w A.key) :
    Ev (∀ᶠ z in 𝓝 (t, w), (D.plot A D.p).E z.1 z.2 0 = z.1)

end Reed

def Soundings : Prop :=
  ∀ {n} {D : Reed n} {l : ℋ Kit.Lens} {A : ℋ Rail} {σ : ℋ (X n → Seed)},
    D.Builds l A σ → D.Soundings A σ

/-- Compact first-derivative estimates in the comoving chart, early band
(no warmth or bounded length requirement): spatial part of embedding,
and conormal on axis. -/
def SoundSheet : Prop :=
  ∀ {n} {D : Reed n} {l : ℋ Kit.Lens} {A : ℋ Rail} {σ : ℋ (X n → Seed)},
    D.Builds l A σ →
    let f : ℋ (X 4 → X 4) := A.deep (D.L D.p) (D.draw A σ D.p)
    let g : ℋ (X 4 → X 4) := A.deepBack (D.L D.p) (D.draw A σ D.p)
    (∀ {x : ℋ (X 4)}, On A x → Ev (x 3 ≤ A.mast) →
      ordinary.Sym 1 (fun z => X.tail (f z)) x 1 1) ∧
    (∀ {u t : ℋ ℝ}, On A (ixt u 0 t) → Ev (t ≤ A.mast) →
      ordinary.Sym 1 (fun z => jac g (f (ixt z.1 0 z.2)) 0) (u, t) 1 1)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
