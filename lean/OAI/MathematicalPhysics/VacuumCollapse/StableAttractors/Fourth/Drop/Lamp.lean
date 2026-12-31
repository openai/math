module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Cargo

/-!
# Launching regular WKB from the gate

Launch contract `CanLight`: for margin r sufficiently small, each
seam packet arriving at the gate has a detachment launch. See
`Light` for its implementation.

Here the outputs are the launch phase and launch WKB on **regular**
geometry, and the angle lower bound required for downstream
sectors (`tick`). We do not yet transition to actual geometry.
Through this first step the rays can just be followed from the
gate until they definitely exit.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop

set_option autoImplicit false

@[expose] public section
noncomputable section

open Run
open Ep (K root p)
variable [Epoch]
local notation "I" => Region.interior

/-- A seam packet for detachment. -/
structure Voyage (k : Shape) where
  r : ℋ ℝ
  f : ℋ (Trip (Wave.Coeff k.Idx))
  a : ℋ (Atom I k)
  m : ℝ
  c : Clock
  B : ℋ (Book I k)
  margin : Margin r
  cargo : Cargo 0.05 f
  base : (I).base/4 ≤ m
  freq : K.Mag m a.M
  gate : Ev (Gate r a.node)
  works : Book.WorksAt c (coupler f) B a m

variable {k : Shape}

namespace Voyage

variable (t : Voyage k)

abbrev op [Cur] := twin (k := k) t.f
abbrev J [Cur] := t.B.J (coupler t.f) t.a

def Around (x : ℋ (X 4)) : Prop := Ev (dist x t.a.pt ≤ t.r ^ 26)

/-- Properties of the phase through the launch slab. -/
structure Bright (Φ : ℋ (X 4 → ℝ)) : Prop where
  near (x : ℋ (X 4)) : t.Around x → Near x
  thin (x : ℋ (X 4)) : t.Around x → Ev (bar (ψ x) ≤ t.r ^ 20000)
  below : Ev (∀ x, t.J x ≠ 0 → v (ψ x) < -bar (ψ x))
  smooth (x : ℋ (X 4)) : t.Around x → Ev (CAt ⊤ Φ x)
  low (x : ℋ (X 4)) : t.Around x →
    ordinary.Sym 1 (Slab.grad Φ) x (fun _ => 1) t.r⁻¹
  high (x : ℋ (X 4)) : t.Around x →
    K.g.Sym ⊤ (Slab.grad Φ) x (fun _ => K.val ^ (I).mesh) 1
  eik (x : ℋ (X 4)) : t.Around x →
    Ev (WKB.eik 1 (t.op .reg).diag Φ x = 0)
  tick (w : ℋ Win) : Win.Good w → t.Around (w.event 0) →
    Ev (pd 1 (Φ ∘ w.event) 0 ≤ -(t.r ^ 49))

/-- The initial wave, still using regular coefficients. -/
structure Lamp where
  Φ : ℋ (X 4 → ℝ)
  amp : ℋ k.Field
  bright : t.Bright Φ
  symbol (x : ℋ (X 4)) : K.Tame x (I).mesh (1000*t.m) amp
  short : Ev (∀ x, amp x ≠ 0 → dist x t.a.pt ≤ t.r ^ 29)
  error (x : ℋ (X 4)) : Ev (x ∈ Ep.wedge 25) →
    K.Negl ((t.op .reg).act (Slab.osc t.a.M Φ amp) x - t.J x)

end Voyage

def CanLight : Prop :=
  ∃ g : ℋ ℝ, Margin g ∧ ∀ (k : Shape) (t : Voyage k),
    Ev (t.r ≤ g) → Nonempty t.Lamp

/-! ## Aligned metric estimates shared with launch -/

open Ep (cfg)

def aligned [Cur] := pullMetric φ (ER.tensor keel.reg)
def rawAligned [Cur] := pullMetric Ep.chart (ER.tensor keel.raw)

/-- Estimates for the angle-low lemma. -/
class Rigged : Prop where
  through {q y : ℋ (X 4)} : Neck q →
    Ev (y ∈ segment ℝ (X.cons (q 0) Cyl.focus) q) → Neck y
  temporal {q : ℋ (X 4)} : Neck q → Ev (Temporal (aligned q))
  size {q : ℋ (X 4)} : Neck q → ordinary.Dom (temporalSize (aligned q)) 1
  close {q : ℋ (X 4)} : Neck q → K.Negl (aligned q - rawAligned q)
  along {q : ℋ (X 4)} : Neck q → ∃ M : ℝ,
    Ev (∀ y ∈ segment ℝ (X.cons (q 0) Cyl.focus) q,
      TemporalAt (cfg.N+2) rawAligned y ∧ temporalSize (rawAligned y) ≤ M ∧
        ‖tape (cfg.N+2) rawAligned y‖ ≤ M)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop
