module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym

/-!
# Slow fields

ESlow.2; compare [V] H3. Splitting a field into a regular part and a tail.
Field variables in aligned coordinates; tail estimates in comoving coordinates.

`SplitAt` specifies pointwise tests (nonstandard, one event at a time);
`Splits` runs them everywhere. Here is how to read them in a regime with
good geometry, as in `SplitGood`:

* `f` has regularity through order `k` on the closed wedge, and all (fixed) orders
  except at the axis. As always, *ambient* regularity! We may choose `k` lower
  than the intrinsic smoothness on the wedge, to spare work outside it.
* One provides a *witness* `B` giving the regular part in the zone, a neighborhood
  of the axis. In particular `f` and `B` agree exactly under the lower barrier there.
* Ordinary (aligned-coordinate) derivative estimates on `f` on the wedge
  except in the *active* region (between barriers in the zone), and on `B`
  throughout the zone. Cost `R` per derivative.
* Tail estimates on `f - B` in the active region punctured (axis excluded).
  Weight `ρ ^ n`, derivative costs `twoCap` in comoving.
* All sizes relative to `w` evaluated at the current time.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge

set_option autoImplicit false

@[expose] public section
noncomputable section

/-- Geometric parameters for slow estimates. -/
structure Slow extends Drum where
  /-- Zone radius. -/
  radi : ℝ
  /-- Slow derivative cap; intended R ≥ 1. -/
  R : ℝ
  /-- Stripe width l, as a function of time and aligned θ. -/
  stripe : ℝ → X 2 → ℝ
deriving Inhabited

/-- Parabolic transverse scales in labels. -/
def tVec (b : Cyl.Rates) (d : ℝ) : X 2 := fun i ↦ d ^ (1/2 - αs b i)

/-- Two-cost cap of ESlow.2 at depth d and stripe width l. Picture:
room for R oscillations per parabolic scale but no more than one per
stripe width (as derivative bounds, and up to losses). -/
def twoCap (b : Cyl.Rates) (d R l : ℝ) : X 4 :=
  X.cons R (X.cons R fun i ↦ min (R/tVec b d i) l⁻¹)

namespace Drum
variable (D : Drum)

/-- Reference time τ_c to normalize the comoving depth d so ρ = d at the test
event x (used when ρ ≠ 0). -/
def offset (x : X 4) : ℝ := x 0 - Real.log (D.ρ x)/D.b.κ

/-- This canonical comoving chart (comoving → aligned). -/
def boxMap (x : X 4) : X 4 → X 4 := com D.o D.b (D.offset x)

/-- Corresponding test point in comoving coordinates. -/
def boxPt (x : X 4) : X 4 := uncom D.o D.b (D.offset x) x

end Drum

namespace Slow
variable (S : Slow)

/-- Full zone for witnessing regular part. -/
def zone : Set (X 4) := S.cove S.radi

/-- Exact agreement inside lower. -/
def under : Set (X 4) := {x | x ∈ S.zone ∧ S.v x ≤ S.lo (S.θ x)}

/-- Between barriers in zone. -/
def active : Set (X 4) :=
  {x | x ∈ S.zone ∧ S.v x ∈ Set.Icc (S.lo (S.θ x)) (S.hi (S.θ x))}

/-- Away from active. -/
def ordinaryPart : Set (X 4) := S.wedge \ S.active

def wid (x : X 4) : ℝ := S.stripe (x 0) (S.θ x)

def cap (x : X 4) : X 4 := twoCap S.b (S.ρ x) S.R (S.wid x)

end Slow

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (G : Gauge) (S : ℋ Slow) (k : ℕ∞) (n : ℋ ℝ) (w : ℋ (ℝ → ℝ))

/-- One-event test with specified regular witness. -/
structure SplitAt (f B : ℋ (X 4 → E)) (x : ℋ (X 4)) : Prop where
  uc : Ev (x ∈ S.wedge) → UCAt k f x
  smooth : Ev (x ∈ S.wedge ∩ S.punct) → UCAt ⊤ f x
  ordinary : Ev (x ∈ S.ordinaryPart) →
    G.Sym ⊤ f x (fun _ ↦ S.R) (w (x 0))
  regular : Ev (x ∈ S.zone) →
    G.Sym ⊤ B x (fun _ ↦ S.R) (w (x 0))
  agrees : Ev (x ∈ S.under → f x = B x)
  tail : Ev (x ∈ S.active ∩ S.punct) →
    G.Sym ⊤ ((f - B) ∘ S.boxMap x) (S.boxPt x) (S.cap x) (w (x 0) * S.ρ x ^ n)

/-- Full-wedge split bounds with specified regular witness. -/
def Splits (f B : ℋ (X 4 → E)) : Prop :=
  ∀ x : ℋ (X 4), SplitAt G S k n w f B x

/-- Full-wedge split bounds (some witness). -/
def Split (f : ℋ (X 4 → E)) : Prop :=
  ∃ B : ℋ (X 4 → E), Splits G S k n w f B

variable {a : ℕ} (pc : ℋ (ℝ → X a))

open Filter Topology

/-- The corresponding test for a plot (a family with parameter in `X a`),
at parameter `p`. Joint estimates with parameter cap `pc` depending on time;
mask on parameter derivatives (squarefree by default). Agreement as germs
within `under`, allowing differentiation. -/
structure SplitPlotAt (f B : ℋ (X a → X 4 → E)) (p : ℋ (X a)) (x : ℋ (X 4))
    (M : Mask (Fin a) := .simple) : Prop where
  uc : Ev (x ∈ S.wedge) → UCAt k (Function.uncurry f) (p, x)
  smooth : Ev (x ∈ S.wedge ∩ S.punct) → UCAt ⊤ (Function.uncurry f) (p, x)
  ordinary : Ev (x ∈ S.ordinaryPart) →
    G.Sym ⊤ (Function.uncurry f) (p, x) (Sum.elim (pc (x 0)) (fun _ ↦ S.R)) (w (x 0)) M.left
  regular : Ev (x ∈ S.zone) →
    G.Sym ⊤ (Function.uncurry B) (p, x) (Sum.elim (pc (x 0)) (fun _ ↦ S.R)) (w (x 0)) M.left
  agrees : Ev (x ∈ S.under → ∀ᶠ z : X a × X 4 in 𝓝 (p, x),
    z.2 ∈ S.under → f z.1 z.2 = B z.1 z.2)
  tail : Ev (x ∈ S.active ∩ S.punct) →
    G.Sym ⊤ (fun z : X a × X 4 ↦ (f z.1 - B z.1) (S.boxMap x z.2)) (p, S.boxPt x)
      (Sum.elim (pc (x 0)) (S.cap x)) (w (x 0) * S.ρ x ^ n) M.left

/-- Full-wedge split bounds on a plot. -/
def SplitsPlot (f B : ℋ (X a → X 4 → E)) (p : ℋ (X a))
    (M : Mask (Fin a) := .simple) : Prop :=
  ∀ x : ℋ (X 4), SplitPlotAt G S k n w pc f B p x M

/-- Conditions on cap and stripe width. No regularity of width required,
but mild dependence on comoving label: compare at any two times in a shell,
if comoving angular coordinates have norm comparable to 1 and differ by
an infinitesimal (for G). -/
structure Striped : Prop where
  one_le : Ev (1 ≤ S.R)
  pos : Ev (∀ t θ, 0 < S.stripe t θ)
  small (t : ℋ ℝ) (θ : ℋ (X 2)) : G.Dom (S.R * S.stripe t θ) 1
  comparable (t₁ t₂ c : ℋ ℝ) (y₁ y₂ : ℋ (X 2))
      (hb : G.Dom y₁ 1) (hu : G.Dom (1 : ℋ ℝ) ‖y₁‖)
      (h : ¬ G.Dom (1 : ℋ ℝ) ‖y₁-y₂‖) :
    G.Dom (S.stripe t₁ (adil S.b (depth S.b c t₁) y₁))
      (S.stripe t₂ (adil S.b (depth S.b c t₂) y₂))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge
