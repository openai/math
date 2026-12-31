module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Forecast
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Prober.Estimates

/-!
# Step costs

Part of the renewal test, shared by the original (single-history)
proof of Paper IV and the differenced proof of Paper V. In the
latter we need small **persistent** sources; we also allow a tiny
correction to the field for purposes of charging movement.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.IncompressibleFlow
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates
open scoped OAI.Analysis.VectorCalculus

@[expose] public noncomputable section
namespace OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Score

open Analysis.AsymptoticField Set Calendar Lens
open scoped Analysis.VectorCalculus.FastVector

variable [Scale] [Params] [Calendar] [Almanac] [Markers]

/-! ## Regularity -/

structure Imprimatur (i a j : ℕ) (y : Flow) : Prop extends Prober.Safe y where
  jet : JetBoundOn 4 1 1 y (arena i a j) (high 951.999 i)

/-! ## Instantaneous operations -/

/-- Allowed error, from e.g. tail deletion. -/
abbrev cutFee (i : ℕ) := Real.exp (-3 * yFund i)

/-- Removing the edits at donation and assignment (the former
with small additional error); paying the cut. -/
structure Marked (i j : ℕ) (y y' : Flow) : Prop where
  donation : j = dona i → ∀ x ∈ arena i 0 j,
    ‖y' x - (y x - ∑ b ∈ Markers.donors i, b.read y x)‖ ≤ cutFee i
  cut : j = leave i → ∀ x ∈ arena i 0 j, ‖y' x - y x‖ ≤ cutFee i
  assignment : j = assign i → ∀ x ∈ arena i 0 j,
    y' x = y x - (assist i).read y x

/-! ## Movement -/

/-- Larger jet budget for propagation (also fits passive tests). -/
abbrev stow (i : ℕ) := Real.exp (vpow 0.0012 i)

/-- Small positive-step error rate. -/
abbrev dustFee (i a : ℕ) :=
  if a ≤ active then chilly 0.005 i else high 1002 i

abbrev corrFee (i a : ℕ) :=
  if a ≤ active then chilly 0.005 i else (high 1000 i)⁻¹

/-- Source. In active years pay it at logarithmic prices. -/
structure Source (r : Plan) (i a j : ℕ) (g : Flow) : Prop where
  muted : r = .single → g = 0
  ready : Imprimatur i a j g
  base : a ≤ active → ∀ x ∈ bay i a j 0.11, ‖g x‖ ≤ Real.exp (-0.1 * xFund i)
  deep : a ≤ active → Mature i a j → ∀ x, 0.665 ≤ Almanac.D i (time i a j) x → ‖g x‖ ≤ chilly 0.0029 i

omit [Markers] in
lemma Source.zero {d : Plan} {i a j} : Source d i a j 0 where
  muted _ := rfl
  ready := ⟨.zero, fun _ _ => JetBoundAt.zero.weaken (scalePower_pos ..).le⟩
  base _ _ _ := by rw [Pi.zero_apply, norm_zero]; exact (Real.exp_pos _).le
  deep _ _ _ _ := by rw [Pi.zero_apply, norm_zero]; exact (Real.exp_pos _).le

/-- Year-nonzero repeats and charges low on the assignment seal
are treated as movement steps too. -/
structure Move (r : Plan) (i : ℕ) (ν : ℝ) (a j : ℕ) (dt : ℝ) (u z z' : Flow) : Prop where
  jet : JetBoundOn 3 1 1 z (arena i a j) (high 952 i)
  positive : Positive i j → ∃ g : Flow, Source r i a j g ∧
    ∀ x ∈ arena i a j,
      ‖Cubature.defect ν dt u z z' x - dt • g x‖ ≤ dt * dustFee i a
  paused : ¬ Positive i j → ∀ x ∈ arena i a j,
    (a = 0 → j = assign i ∧ Almanac.D i 0.18 x < 0.5) → z' x = z x

/-- Movement through knot c on y, up to a small correction. -/
structure Corrected (r : Plan) (i : ℕ) (p : GeoBudget) (a : ℕ) (f : Film)
    (c : ℕ) (u y z : ℕ → Flow) : Prop where
  change {j} : j ≤ c → ∀ x, ‖z j x - y j x‖ ≤ corrFee i a
  move {j} : j < c → Move r i p.ν a j (f a j).duration (u j) (z j) (z (j + 1))

/-! ## Renewal test -/

variable [Cinema]

/-- Entry knot for an estimate within a single act. -/
def FromEntry (i a b c : ℕ) : Prop :=
  ∃ r : Act, r.Year a ∧ b = r.first i ∧ b < c ∧ c ≤ r.last i

/-- Input prices requested to price knot c: at the preceding
act entry (if c reached in that act); or the preceding knot
(if reaching c across donation, departure cut, or assignment).
For the special issue prices also need the start of the long,
post-departure trip. -/
inductive Requests (i : ℕ) : ℕ → ℕ → ℕ → Prop
  | act {a b c} : FromEntry i a b c → Requests i a c b
  | operation {j} : ¬ Positive i j → Requests i 0 (j + 1) j
  | send : Requests i 0 (K i) (leave i + 1)

omit [Almanac] [Markers] [Cinema] in
theorem Requests.lt {i a b c} (r : Requests i a c b) : b < c := by
  cases r with
  | act h => obtain ⟨_, _, _, lt, _⟩ := h; exact lt
  | operation => exact Nat.lt_succ_self _
  | send => have := marker_order i; omega

/-- Through knot c of a year. Observations before the target;
charged field y. In Paper IV, y is the vorticity residual and
the prior hits are just the observed aims. In Paper V we apply
this same test also to normalized differences; in either case
we price using the observations of just **one** of the paths. -/
structure Play (d : Plan) (i : ℕ) (p : GeoBudget) (a : ℕ) (f : Film)
    (c : ℕ) (u y : ℕ → Flow) : Prop where
  cost : Cost i p
  roll : Roll i a f
  knot : c ≤ K i
  observe {j : ℕ} : j < c → Observation i p a j f (u j)
  prior {j : ℕ} : Requests i a c j → ∀ x, hits d i a j x (y j x)
  ready {j : ℕ} : j < c → Imprimatur i a j (y j)
  marked {j : ℕ} : j < c → a = 0 → Marked i j (y j) (y (j + 1))
  correction : ∃ z, Corrected d i p a f c u y z

/-- Year-internal renewal. -/
class Redeemable (i : ℕ) : Prop where
  collects {d p a f c u y} : Play d i p a f c u y →
    0 < c → ∀ x, hits d i a c x (y c x)

class Redemption : Prop where
  good : Ev i, Redeemable i

end OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Score
