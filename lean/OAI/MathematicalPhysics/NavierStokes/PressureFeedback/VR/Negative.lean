module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VR.Asset
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Berth
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Prices

/-!
# Raw negatives, before probe projection

A real-variable API separating two parts of realization:

* Constructing a negative (smooth scalar representatives before
  taking the probe low-pass).
* Developing the negative: after projection, assembling the Slate
  and proving the raw packet properties.

All quantitative hypotheses are either qualitative smoothness and
exact identities, Gevrey bounds on whole functions (with very loose
tariffs), or **value** bounds on modes.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.VR

open Set ChamberPackets
open scoped FastVector ContDiff Real

variable {p : CostBounds}

/-! ## Overcomplete aperture for storing Gevrey bounds

Keep spatial and packet-generator inputs in independent slots.
Storage radius e.g. `p.a 700.04` in these variables.
-/

abbrev Shutter := R3 × (Gen → ℝ)

section

open ContinuousLinearMap
variable (c : Camera p)

/-- Shutter motions, with generator part anchored at a height. -/
def displacement (z : ℝ) : Shutter →L[ℝ] World :=
  (inl ℝ R3 ChamberPackets.Ang).comp (p.V⁻¹ • fst ..) +
    ∑ i, ((proj i).comp (snd ..)).smulRight (c.gen (c.lane z) i)

lemma displacement_apply (z : ℝ) (v : Shutter) :
    displacement c z v = (p.V⁻¹ • v.1, 0) + ∑ i, v.2 i • c.gen (c.lane z) i := by
  rw [displacement, add_apply, sum_apply]
  rfl

/-- Encoding of spatial directions as moves. -/
def enter (p : CostBounds) : R3 →L[ℝ] Shutter := p.V • inl ..

variable [p.Ready]

lemma enter_le : ‖enter p‖ ≤ p.V := by
  rw [enter, norm_smul, norm_inl, mul_one, Real.norm_of_nonneg p.V_pos.le]

lemma displacement_enter (z : ℝ) (u : R3) : displacement c z (enter p u) = (u, 0) := by
  rw [displacement_apply, show enter p u = p.V • (u, 0) from rfl]
  simp [inv_smul_smul₀ p.V_pos.ne']

end

/-- Gevrey control in shutter coordinates. We allow a **very loose**
constant, to be converted to good prices during projection by
interpolation with value bounds on each mode. -/
def Aperture (c : Camera p) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℝ) (f : World → E) (A : ℝ) :=
  ∀ z x, x.1 ∈ strip p z → ∀ k : ℕ,
    JetBoundOn k 2 r (fun v => f (x + displacement c z v)) (Metric.closedBall 0 r) A

/-! ## Spacetime negatives -/

abbrev Reel := ℝ × World → ℝ

namespace Reel

def atTime (f : Reel) (t : ℝ) (x : World) := f (t, x)

def velocity (f : Reel) (x) := fderiv ℝ f x (1, 0)

def spatial (j : Fin 3) (f : Reel) (x) := fderiv ℝ f x (0, unitVec j, 0)

def Light (p : CostBounds) (n : ℕ) (f : Reel) :=
  ∀ m ≤ n, ∀ t x, ‖mode m (atTime f t) x‖ ≤
    p.a 878 * (p.a 878 / √(p.G)) ^ m

/-- Pre-projection series of a scalar field. -/
structure Exposed (c : Camera p) (n : ℕ) (f : Reel) : Prop where
  smooth : ContDiff ℝ ∞ f
  cyclic (t) : Cyclic (atTime f t)
  zoned (t) : Zoned (atTime f t) (c.A 0)
  aperture (t) : Aperture c (p.a 700.04) (atTime f t) (p.x 1)
  light : Light p n f

/-- Also pay per-mode for first derivatives. No need to pay
first derivatives for the residual, so also keep the weaker form. -/
structure Coarse (c : Camera p) (n : ℕ) (f : Reel) : Prop extends Exposed c n f where
  slope (j) : Light p n (spatial j f)

def showFrame {d : ℕ} (f : Fin d → Reel) (n : ℕ) (x : ℝ × World) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i => lowPass n (atTime (f i) x.1) x.2

end Reel

/-- A scalar gate to cut back to the two tight regions. -/
structure Gate (c : Camera p) (g : R3 → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ g
  aperture : Aperture c (p.a 700.04) (blank g) (p.x 1)
  on : ∀ x ∈ c.A 900 ∪ c.B 900, g x = 1

/-- Fields before projection. -/
structure Negative extends Window where
  pos : Fin 3 → Reel
  u : Fin 3 → Reel
  eta : Fin 3 → Reel
  residual : Fin 2 → Reel
  offset : ℝ
  L : ℝ → R2 →L[ℝ] R2
  bias : ℝ → R2

namespace Negative
open Reel

def shot (v : Negative) (n : ℕ) : Shot where
  Y := showFrame v.pos n
  dot := showFrame (velocity ∘ v.pos) n
  η x := showFrame v.eta n (0, x)

/-- Project to probe degree `n`. Also give degree zero
(the muted print). The gauge shift is for movement
tests of the second. -/
def develop (v : Negative) (n : ℕ) : Asset where
  toWindow := v.toWindow
  full := v.shot n
  mute := v.shot 0
  u := showFrame v.u 0
  lens := {
    off := v.offset
    L := v.L
    a := v.bias
    δ := fun x => showFrame v.residual n (0, x)
    modes := 0
  }

/-- Pre-projection bounds. In particular:

* Pay modes up to `n` (higher ones irrelevant).
* Pay a second spatial derivative on the tight regions only:
  use a cabin cutoff (gate) to give the relevant expression a global tariff.
* Exact closure and support claims on the vorticity. -/
structure Print (v : Negative) (c : Camera p) (n : ℕ) : Prop where
  mask : Super c 400 (blank (c.C.cut 950)) (p.a 878.3)
  gate : Gate c (c.cabinCut 900)
  pos (i) : Coarse c n (v.pos i)
  vel (i) : Coarse c n (velocity (v.pos i))
  pos_fine (i j k) :
    Light p n (fun x => c.cabinCut 900 x.2.1 * spatial j (spatial k (v.pos i)) x)
  eta (i) : Coarse c n (v.eta i)
  eta_closed (x) : (∑ i, spatial i (v.eta i) x) = 0
  eta_lives (i t) : Lives (atTime (v.eta i) t) (c.A 0 ∪ c.B 0)
  eta_horizontal : v.eta 2 = 0
  u (i) : Coarse c n (v.u i)
  u_lives (i t) : Lives (atTime (v.u i) t) (c.A 0)
  u_horizontal : v.u 2 = 0
  residual (i) : Exposed c n (v.residual i)
  residual_small (i) (x : ℝ × World) :
    ‖mode 0 (atTime (v.residual i) x.1) x.2‖ ≤ (p.a 864)⁻¹
  frame (m) : ((v.develop n).aim m).Frame c

structure Good (v : Negative) (p : CostBounds) (n : ℕ) : Prop where
  window : v.toWindow.Ok p
  minor : n ≤ p.minor
  print (e h edge r w) : v.Print (v.camera p e h edge r w) n

end Negative

end PressureFeedback.VR

end

end OAI.MathematicalPhysics.NavierStokes
