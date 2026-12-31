module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Spot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Regular

/-!
# Picking a pitch

ADS `tglide` (arithmetic). Specifications for picking a station,
two rational grids at a time.

`Slope.Theory`:

* Can pick in raw data. Always within a target distance. Works
  at a step in the ultrapower, under geometry and size hypotheses,
  including a quantitative rank condition.
* Can pick just in K at startup.
* Certificate uses only frequencies at that pitch. Stable to small
  changes.
* If we have the certificate and a suitable depth, we have both
  junction and emission tests as desired.

We write `x` for the price-weight (log-frequency weight) for X,
`f` similarly for F. We can afford width up to x/1000.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Slope

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc

section
variable [Zoom]

/-- The Wronskian matrix (positive derivatives only). -/
def mat (phi tau omega : K → K) (p : K) : KMat 3 3 :=
  Matrix.of fun i =>
    ![iterZ (i.val + 1) phi p (fun _ => 1),
      iterZ (i.val + 1) tau p (fun _ => 1),
      iterZ (i.val + 1) omega p (fun _ => 1)]

/-- Signal of rank. -/
def wr (phi tau omega : K → K) (p : K) : K :=
  (mat phi tau omega p).det * difZ phi p 1

def Rank (b : Spine K) (p : K) (w : ℝ) : Prop :=
  Low w (wr b.Φ b.τ b.Ω p)

/-- Sizes and rates. -/
structure Ready (b : Spine K) (w : ℝ) : Prop extends b.Sizes w where
  phi : Rate w b.pitches b.Φ
  tau : Rate w b.pitches b.τ
  omega : Rate w b.pitches b.Ω

theorem Ready.mono {b : Spine K} {w v : ℝ} (h : Ready b w) (e : w ≤ v) :
    Ready b v :=
  ⟨h.toSizes.mono e, h.phi.mono e, h.tau.mono e, h.omega.mono e⟩

structure Sound (b : Spine K) (w : ℝ) : Prop extends Ready b w where
  rank {p} : b.Quiet p → Rank b p w

end

variable [Request] [Design] [Forecast]

open Spot

/-- Station certificate. -/
structure Cert [Zoom] (b : Spine K) (z : Spot K) (m : Menu) (f : ℝ) : Prop where
  j : z.j.Gap (b.τ z.pJ) (b.Ω z.pJ) (f * ν m)
  j_detune :
    High (f * (β m * D₀ m)) (z.j.dx (b.Φ z.pJ) - mon (f * (β m * D₀ m))/2)
  e : z.e.Gap (b.τ z.pJ) (b.Ω z.pJ) (f * γ m * 0.0005)
  e_detune : Price (f * γ m * 0.5) (z.e.dx (b.Φ z.pJ))

class Theory where
  /-- Pick near a pitch y. -/
  pick : Spine ℝ → Menu → (X y : ℝ) → Spot ℝ
  bound (r m) {X} (y) : 1 < X → |(pick r m X y).pJ - y| ≤ 1 / (8 * X)
  works [Zoom] {b : Spine K} {w x : ℝ} {c : K} {r : Hy (Spine ℝ)} {y : Hy ℝ} (m) :
    0 < x → w ≤ x/1000 → Ready b w → b.Link r →
    b.Quiet c → Rank b c w → Reads c y →
    let z : Hy (Spot ℝ) := pick r m (stepR (-x)) y
    (Spot.shadow z).Link z ∧ Cert b (Spot.shadow z) m (x * m.ratio)
  /-- Startup (we don't need a whole raw annulus). -/
  startup [Zoom] {b : Spine K} {w x : ℝ} (m : Menu) :
    0 < x → w ≤ x/1000 → Ready b w → Rank b b.p₀ w →
    ∃ z, Cert b z m (x * m.ratio) ∧ z.JOK b m (x * m.ratio) ∧ High x (z.pJ - b.p₀)
  stable [Zoom] {b b' z m f} : 0 < f → Cert b z m f →
    Price f (b'.Φ z.pJ - b.Φ z.pJ) →
    Price f (b'.τ z.pJ - b.τ z.pJ) →
    Price f (b'.Ω z.pJ - b.Ω z.pJ) →
    Cert b' z m f
  placed [Zoom] {b : Ann K} {w x f : ℝ} {m : Menu} {z} :
    0 < x → f = x * m.ratio → w ≤ x/1000 → Sound b.toSpine w →
    |b.pdag - b.p₀| ≤ b.quiet / 8 →
    Cert b.toSpine z m f → Price f (b.x z.pJ - mon (f * Spot.w m)) →
    z.Placed b m f

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Slope
