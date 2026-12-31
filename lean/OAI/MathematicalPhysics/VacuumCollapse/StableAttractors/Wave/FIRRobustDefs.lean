module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRMonoDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportHFDefs

/-!
# Robust FIR convergence
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Torus
open scoped Topology Matrix.Norms.Elementwise

variable {ι : Type} [Fintype ι]

structure LF.TorCv (s t u : ℝ) (a : ℋ (LF ι)) (b : LF ι) : Prop where
  sensor (x : ℋ (X 4)) (y : X 4) : Ev (x 0 ∈ Icc t u) → Cv x y → Cv (a.sensor x) (b.sensor y)
  act (r : ℋ ℝ) (p : ℝ) : Ev (r ∈ Icc t u) → Cv r p →
    ∀ ε : ℝ, 0 < ε → Ev (Torus.Bd (s - 1) (slice a.act r - slice b.act p) ε)

namespace LinearBlock

/-- Torus convergence. Regarding coefficients, we require only free evolution
convergence on each subinterval. -/
structure TorCv (s t u : ℝ) (a : ℋ (LinearBlock ι)) (b : LinearBlock ι) : Prop where
  channels : CvList (LF.TorCv s t u) a.channels b.channels
  free (r p : ℋ ℝ) (r₀ p₀ : ℝ) :
    Ev (r ∈ Icc t u ∧ p ∈ Icc t u) → Cv r r₀ → Cv p p₀ →
    StrongStarAt
      (fun (i : Cur) => asOp s ((@a i).eqn.U .raw (@r i) (@p i))) curU
      (asOp s (b.eqn.U .raw r₀ p₀))

/-- Product, compressed evolution of the last block on the left. -/
def product (s : ℝ) (bc : Boundary) (D : Set (X 3)) (t u : ℝ)
    (a : ℕ → LinearBlock ι) : ℕ → SeamOp ι s
  | 0 => 1
  | n + 1 => (a n).compressed s bc D t u * product s bc D t u a n

variable [DecidableEq ι]

/-- Torus convergence with HF propagation by L for the free equation. -/
structure RobustCv (L : LinearEq ι) (s t u : ℝ)
    (a : ℋ (LinearBlock ι)) (b : LinearBlock ι) : Prop extends TorCv s t u a b where
  hf (x : ℋ (State ι)) : HF.Weak (Y ι) s x → HF L s t u x (a.eqn.U .raw u t x)

/-- The limiting equation extends periodically to L, with decay on rays
staying in the closed cylinder (spatially periodic). -/
structure TorDecay (b : LinearBlock ι) (L : LinearEq ι) (s : ℝ)
    (D : Set (X 3)) (t u : ℝ) : Prop where
  lt : t < u
  ready : HF.Ready L univ
  periodic : Function.Periodic L (X.cons (u - t) 0)
  agree : EqOn b.eqn L (slab (Icc t u))
  decay : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ e z,
    RayStays L.wp (closure (cell D)) t (t + n * (u - t)) e z →
      ‖weightedTransport L e s t (t + n * (u - t)) z‖ ≤ ε

end LinearBlock

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave
