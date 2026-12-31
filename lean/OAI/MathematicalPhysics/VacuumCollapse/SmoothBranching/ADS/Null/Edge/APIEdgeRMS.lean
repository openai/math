module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APIInputs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APITieT
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Rays.CapsRaysGeometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIAlgebraPencil

/-!
# Exterior profile for the optical estimate

We work on a shell patch outside the core. The field size
(here in local spatial RMS) is capped at almost L^0 in patch units,
for regular inputs. Outside stripes we get an effective saving;
inside, the same saving for the defect in the polarization
condition. See ADS on exterior shells and on escape.

This file gives the contract.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Edge

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra RM Years Action MeasureTheory

open Leak.Rays

structure Window where
  c : ESU
  R : ℝ
  L : ℝ

structure Valid [Request] [Design] [Scene] [Pace] [Span]
    (i : HPane) (w : Hy Window) : Prop where
  shape : Ev (Leak.Rays.Edge w.c w.R)
  halo : arc (mark i) w.c.1 ≲ d ^ (-2 : ℝ)
  pos : Ev (0 < w.L)
  big : N ^ (Bcore + 0.5) ≲[faint] w.L
  size : w.L ≐[faint] w.R * P (mark i)

namespace Window

variable (w : Window)

def h : ℝ := w.R * w.L ^ (-1.003 : ℝ)

def rms {E : Type} [NormedAddCommGroup E] (q : S3) (f : S3 → E) : ℝ :=
  w.h ^ (-1.5 : ℝ) * lpNorm f 2 (area3.restrict (Metric.closedBall q w.h))

def Stripe (a : Sense) (z : ESU) : Prop :=
  Polar w.c w.R ∧ |su a z| ≤ w.R * w.L ^ (-0.1 : ℝ)

variable [StagePt]

def parallel (a : Sense) (z : ESU) : V 4 :=
  rootRay (solderMetric (bothSolder pump z)) .pos (nun a z)

def defect (a : Sense) (z : ESU) (b : Bool) (i j : Fin 4) (r : Ix.State → ℂ) : ℂ :=
  let e := bothSolder pump z
  let n := parallel a z
  let u : V 4 := Pi.single j 1
  (if b then probe e n u else probe e u n) ⬝ᵥ (fun s => r (.inr (i, s)))

variable [Period]

def zone : Set ESU := {z | cdist z w.c ≤ 0.0001 * w.R}

def field (v : RawField) (t : ℝ) (q : S3) : Ix.State → ℂ :=
  (w.R ^ 2 / w.L) • toFn v (t, q)

structure FitsProfile [RawKit] (v : RawField) : Prop where
  conn : lpNorm ((w.R / w.L) • toFn (projectConn v)) 2 (cylVol.restrict w.zone) ≤
      w.R ^ 2 * w.L ^ (-0.9 : ℝ)
  rms : ∃ e : ℝ → ℝ, (∀ t, 0 ≤ e t) ∧ MemLp e 2 volume ∧
    lpNorm e 2 volume ≤ Real.sqrt w.R * w.L ^ (-0.02 : ℝ) ∧
    ∀ᵐ t ∂volume, |t - w.c.1| ≤ 0.0001 * w.R → ∀ q, dist q w.c.2 ≤ 0.0001 * w.R →
      w.rms q (w.field v t) ≤ w.L ^ (0.005 : ℝ) ∧
      ((∀ a, ¬ w.Stripe a (t, q)) → w.rms q (w.field v t) ≤ e t) ∧
      ∀ a, w.Stripe a (t, q) → ∀ b i j,
        w.rms q (defect a (t, q) b i j ∘ w.field v t) ≤ e t

end Window

variable [Request] [Design] [Scene] [Pace]

class RMSAPI [Kit] [RawKit] [Stage] [Tie] : Prop where
  profile [Span] [GoodSpan] {i : HPane} {w : Hy Window} (h : Valid i w)
      {x : Hy RunField} (hx : Tested i x)
      (hwb : Leak.Bw (N ^ 20) (P (mark i)) x)
      {θ : Hy ℝ} (ht : θ ≲[faint] N / P (mark i)) :
    Ev (w.FitsProfile (injectPair x + θ • tie (injectPair x) (injectPair x)))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Edge
