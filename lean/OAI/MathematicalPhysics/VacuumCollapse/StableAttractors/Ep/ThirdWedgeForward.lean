module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeAnchor
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.ThirdWedgeTime
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Shell

/-!
# Forward estimates

ESlow.4, mapping side of the slow inverse. `Forward` bundles:

* Station facts (unit-cost estimates on the base draft `still`; its
  host in Eulerian coordinates is the actual station field).
* Near this draft, exact retraction, slot equations and periodicity preservation.
* Tame estimates, notably: trimming a draft and taking the acceleration
  yields force estimates (tail order one less than the remainder's).
  Including control on varying inputs, by testing on affine plots.

One fixes the slow cap and stripe widths (`Spool`). The inputs have
been scaled small in advance, leaving room to absorb losses; no need
for a higher cap or a large size at the output.

See `slowForward` in `Direct`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

@[expose] public section
noncomputable section

open Wedge Cyl ER Function

/-- Size of perturbations for direct map (leaves room for fixed losses). -/
def trimSmall [Epoch] : ℋ ℝ := H.val ^ (-0.0001 : ℝ)

/-- Still small output scale. -/
def trimOut [Epoch] : ℋ ℝ := H.val ^ (-0.00005 : ℝ)

open Topology Filter
namespace Spool
variable [Epoch] (S : Spool)

/-- Regime for direct map. -/
abbrev Close (x : ℋ Draft) :=
  S.Small (fun _ ↦ trimSmall) (x - still)

variable {n : ℕ} (pc : ℋ (ℝ → X n)) (p : ℋ (X n))
    (x : ℋ (X n → Draft)) (B : ℋ (X n → TenF))

/-- Input: an affine plot of drafts and regular witnesses, tested at
parameter `p` where the deviation from still and stillPart is small.
Each input direction small relative to its price `pc` (time-dependent). -/
structure Plot : Prop where
  weight (i : Fin n) : K.g.SoftEnv (fun t ↦ pc t i)
  base : S.Tiny (fun _ ↦ trimSmall) (x p - still) (B p - stillPart)
  affine : ∃ dx : ℋ (Fin n → Draft), ∃ dB : ℋ (Fin n → TenF),
    Ev (∀ q, x q = x p + ∑ i, (q i - p i) • dx i) ∧
    Ev (∀ q, B q = B p + ∑ i, (q i - p i) • dB i) ∧
    ∀ i, S.Tiny (fun t ↦ trimSmall * pc t i) (dx i) (dB i)

/-- Estimates on outputs, jointly with parameters of that plot at `p`.
Note the explicit witnesses: the remainder and host after trimming
both use `trimPart`; for the acceleration, then apply the local acceleration.
We also get slot equations with the regular witness of the host, as germs,
and some estimates of proximity. -/
structure Direct : Prop where
  correction (y : ℋ (X 4)) : K.g.Sym ⊤
    (fun z : X n × X 4 ↦ ((x z.1).conf.correction rates).rem z.2)
    (p, y) (Sum.elim (pc (y 0)) (fun _ ↦ S.R)) 1
  frame (t : ℋ ℝ) : K.g.Sym ⊤ (uncurry fun q ↦ (x q).trim.frame)
    (p, t) (Sum.elim (pc t) (fun _ ↦ S.R)) 1
  rem : SplitsPlot K.g S.slow kRem nTail 1 pc
    (fun q ↦ (x q).trim.rem) (fun q ↦ (x q).trimPart (B q)) p ⊤
  slots (t : ℋ ℝ) : K.g.Sym ⊤ (uncurry fun q ↦ (x q).trim.slots)
    (p, t) (Sum.elim (pc t) (fun _ ↦ S.R)) 1
  host : SplitsPlot K.g S.slow kRem (Source.m rates) 1 pc
    (fun q ↦ (x q).trim.host) (fun q ↦ (x q).trimPart (B q)) p ⊤
  acc : SplitsPlot K.g S.slow (kAcc + 4) (nTail - 1) 1 pc
    (fun q ↦ (x q).trim.acc)
    (fun q ↦ (x q).trim.accPart ((x q).trimPart (B q))) p ⊤
  -- Properties of the regular witness
  regular : Ev (∀ y ∈ S.slow.zone, Temporal (tensor ((x p).trimPart (B p)) y))
  temporalSize (y : ℋ (X 4)) (hy : Ev (y ∈ S.slow.zone)) :
    ordinary.Dom (StableAttractors.temporalSize (tensor ((x p).trimPart (B p)) y)) 1
  germ : Ev (∀ t : ℝ, ∀ᶠ q in 𝓝 p, ∀ r ≤ t,
    let d := (x q).trim
    let g := (x q).trimPart (B q) ∘ d.back
    (d.frame r).Valid ∧
      HasDerivAt d.slots (Source.velocity (station.law .inner).base g rates r (d.slots r)) r ∧
      skew cfg rates (fun a ↦ pullMetric d.chart (tensor g) (X.cons r a)) = 0)
  -- Smallness estimates
  frame_close (t : ℋ ℝ) : K.g.Sym ⊤ (uncurry fun q ↦ (x q).trim.frame - still.frame)
    (p, t) (Sum.elim (pc t) (fun _ ↦ S.R)) trimOut
  slots_close (t : ℋ ℝ) : K.g.Sym ⊤ (uncurry fun q ↦ (x q).trim.slots - still.slots)
    (p, t) (Sum.elim (pc t) (fun _ ↦ S.R)) trimOut
  host_close : SplitsPlot K.g S.slow kRem (Source.m rates) (fun _ ↦ trimOut) pc
    (fun q ↦ (x q).trim.host - still.host)
    (fun q ↦ (x q).trimPart (B q) - stillPart) p ⊤

/-- Conclusions at a single draft (after trim), including slot equations
with the actual host. -/
structure Proper (x : ℋ Draft) : Prop where
  aligned : Ev x.trim.Aligned
  pose : Ev (∀ t, (x.frame t).Valid)
  fixed : Ev (x.Aligned → x.trim = x)
  periodic : Ev (x.Periodic →
    x.trim.Periodic ∧ Cyl.Periodic x.trim.host Δ ∧ Cyl.Periodic x.trim.lab Δ ∧
      Cyl.Periodic x.trim.acc Δ ∧ Function.Periodic x.trim.slots Δ)
  temporal : Ev (∀ y ∈ S.slow.wedge, Temporal (tensor x.trim.host y))
  velocity : Ev (∀ t, HasDerivAt x.trim.slots
    (Source.velocity (station.law .inner).base x.trim.lab rates t (x.trim.slots t)) t)

end Spool

/-- Facts at the station. -/
structure StillFacts [Epoch] : Prop where
  plain : Spool.plain.Ok
  tiny : Spool.plain.Tiny 1 still stillPart
  host : Wedge.Splits K.g Spool.plain.slow kRem (Source.m rates) 1 still.host stillPart
  aligned : Ev still.Aligned
  periodic : Ev still.Periodic
  part_periodic : Ev (Cyl.Periodic stillPart Δ)
  part_low (y : ℋ (X 4)) :
    ordinary.Sym ↑(48 * root / 100 : ℕ) stillPart y 1 1
  trim : Ev (still.trim = still)
  slots : Ev (still.slots = station.slots)
  lab : Ev (still.lab = station.g .inner)
  acc : Ev (Set.EqOn still.acc 0 (drum 100).wedge)

/-- Basic forward assertions. -/
structure Forward [Epoch] : Prop extends StillFacts where
  proper {S : Spool} {x : ℋ Draft} :
    S.Ok → S.Close x → S.Proper x
  direct {S : Spool} {n : ℕ} {pc : ℋ (ℝ → X n)} {p : ℋ (X n)}
      {x : ℋ (X n → Draft)} {B : ℋ (X n → TenF)} :
    S.Ok → S.Plot pc p x B → S.Direct pc p x B

/-- At a fixed point the regular witness is unchanged. -/
theorem Draft.trimPart_fixed [Epoch] [Cur] {x : Draft} (hx : x.trim = x) (B : TenF) :
    x.trimPart B = B := by
  have e : (x.conf.correction rates).rem = 0 :=
    add_eq_left.mp (congrArg Draft.rem hx)
  exact add_eq_left.mpr e

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
