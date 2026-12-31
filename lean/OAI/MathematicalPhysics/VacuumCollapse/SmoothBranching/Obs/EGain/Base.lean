module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.Output
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ObsCalendarDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.Shadow

/-!
# Frequency gains in the expanding chamber (Ao1)

Input: an ancient horizon with its north–south dynamics, strong comparison
to the limiting station on each fixed window, a positional shadowing law for
causal travel on the pre side, and the pin estimate for frequency along
projective rays staying near the source. Output: gain through long ray
transits, assigning sink and source contributions from the target angular
label.

Here and below, phase and momentum use the `Bichar` convention (momentum
raises to a **past** null vector). The log gain of frequency in chamber
coordinates is measured with Euclidean length of the spatial momentum.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.EGain

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set Filter Bichar Graph
open Graph.HJ (seam)
open scoped Topology Matrix Matrix.Norms.Elementwise

/-- Forward log frequency gain. -/
def cost (g : Met) (s : ℝ) (e : Phase) (t : ℝ) : ℝ :=
  -Real.log (mult g s e t)

/-- Chamber, pre side including horizon. -/
def pre (G : Horizon) : Set (V 4) :=
  {p ∈ chamber (Iic 0) | G.gap p ≤ 0}

/-- Ray from seam `n` to seam `m` on the closed pre side. Allow further causal
travel, with an exit condition (squared angle discrepancy controlled by
height) at seam 0. Here `a` is the angular target in horizon labels. -/
structure Transit (ge : Met) (G : Horizon) (T C : ℝ) (m n : ℕ)
    (a : V 3) (e : Phase) : Prop where
  angle_unit : rad a = 1
  through : Through ge (pre G) (seam T n) e (seam T m)
  exit : ∃ q, (Lor.ofSlice ge).Causal (chamber (Iic 0))
      (tx (seam T m) (ray ge (seam T n) e (seam T m)).1) q ∧
    q 0 = 0 ∧ G.gap q ≤ 0 ∧ dist (angle (sp q)) a ^ 2 ≤ C * -G.gap q

/-- Gain estimate, uniform over rays, angular labels, and deep starting seam.
The last seam `m` can be fixed to work near a specific observer. -/
def Costs (ge : Met) (G : Horizon) (T : ℝ) (U W : ℕ → ℝ)
    (depth : V 3 → ℕ∞) : Prop :=
  ∀ m C, ∃ D : ℝ, ∀ n, m ≤ n → ∀ a e, Transit ge G T C m n a e →
    |cost ge (seam T n) e (seam T m) - profile U W (depth a) n| ≤ D * sigNoise n

/-- Physical chamber metric `ge`, conformally normalized `g`, limiting model
`g₀` seen on shifted windows. -/
structure Tame (ge g g₀ : Met) (T : ℝ) : Prop where
  pos : 0 < T
  regular : ∀ p, Bichar.Regular ge p
  regular_g : ∀ p, Bichar.Regular g p
  regular_limit : ∀ p, Bichar.Regular g₀ p
  conformal : ∀ p, ∃ c : ℝ, 0 < c ∧ ge p = c • g p
  tends : ∀ p, TendsCAt 2 atTop (fun n => Bichar.shift (seam T n) g) g₀ p

def Calm (ge : Met) (T : ℝ) : Prop :=
  ∃ g g₀, Tame ge g g₀ T

/-! ## Input hypotheses -/

/-- Graph phase in conormal direction. `x` is current angle (not label). -/
def lift (h : RadGraph) (t : ℝ) (x : V 3) : Phase :=
  let p := h.pt (t, x)
  (sp p, angle (sp (grad h.gap p)))

/-- Unit projective ray staying in the given set over the interval `I`. -/
structure Track (g : Met) (S : Set (V 4)) (Z : ℝ → Phase) (I : Set ℝ) : Prop where
  unit : ∀ s ∈ I, rad (Z s).2 = 1
  mem : ∀ s ∈ I, tx s (Z s).1 ∈ S
  lives : ∀ s ∈ I, ∀ t ∈ I, Lives g s (Z s) t
  follows : ∀ s ∈ I, ∀ t ∈ I, pRay g s (Z s) t = Z t

/-- One block's gain. -/
def fee (g : Met) (T : ℝ) (Z : ℝ → Phase) (i : ℕ) : ℝ :=
  cost g (seam T (i+1)) (Z (seam T (i+1))) (seam T i)

/-- Pin gain estimate. Along the source orbit, gains are approximated by
`target`. Compare all local pre-side passages to this actual orbit with
sharp accumulated error. -/
def SharpPin (g : Met) (G : Horizon) (T : ℝ) (e₀ : Phase) (target : ℕ → ℝ) : Prop :=
  ∀ src, Track g {p | G.gap p = 0} src (Iic 0) →
    Tendsto (fun n => src (seam T n)) atTop (𝓝 e₀) →
    ((fun n => fee g T src n - target n) =O[atTop] rr) ∧
    ∃ ε > 0, ∃ N : ℕ, ∃ C : ℝ, ∀ a b, N ≤ a → a ≤ b →
      ∀ Z, Track g (pre G) Z (Icc (seam T b) (seam T a)) →
        (∀ i ∈ Icc a b, dist (Z (seam T i)) e₀ < ε) →
        ∑ i ∈ Finset.Ico a b, |fee g T Z i - fee g T src i| ≤ C * sigNoise b

/-- Lift is the null conormal, at seam zero. -/
def LiftNull (h : RadGraph) (g : Met) (x : V 3) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ v : V 4,
    cov g 0 (lift h 0 x) ⬝ᵥ v = c * fderiv ℝ h.gap (h.pt (0, x)) v

/-- Station assumptions for contraction and gain at the limiting sink. -/
structure Station (m : NSModel) (g₀ : Met) (T χ : ℝ) : Prop where
  radius_pos : ∀ x, rad x = 1 → 0 < m.r.r (0, x)
  null_src : LiftNull m.r g₀ m.src
  null_sink : LiftNull m.r g₀ m.sink
  lives : Lives g₀ 0 (lift m.r 0 m.sink) T
  rate : cost g₀ 0 (lift m.r 0 m.sink) T = χ * T
  contraction : ‖phaseD (pRay g₀) 0 (lift m.r 0 m.sink) T‖ < 1

/-- All non-pin hypotheses. -/
structure Ready (ge g g₀ : Met) (G : Horizon) (m : NSModel) (o T χ : ℝ)
    (v : ℝ × V 3 → V 3) (depth : V 3 → ℕ∞) : Prop where
  tame : Tame ge g g₀ T
  station : Station m g₀ T χ
  good : m.Good T
  pos : 0 < o
  basic : G.Basic 2 (Iio o)
  null : G.Null ge (Iio o)
  tends (t) {x} : rad x = 1 →
    TendsCAt 2 atTop (fun j => HJ.shift (seam T j) G.r) m.r.r (t, x)
  along : G.Along o T m v depth
  shadow : Shadow ge G T

/-- Main theorem for expanding-chamber gains. -/
class API : Prop where
  unique {h : RadGraph} {g : Met} {x : V 3} {e : Phase}
    (null : LiftNull h g x) (hd : DifferentiableAt ℝ h.gap (h.pt (0, x)))
    (life : Lives g 0 e 0)
    (eq : e.1 = sp (h.pt (0, x))) (unit : rad e.2 = 1)
    (hz : ∀ᶠ t in 𝓝 0, h.gap (tx t (ray g 0 e t).1) = 0) :
    e = lift h 0 x
  solve {ge g g₀ G m o T χ v depth target}
    (ready : Ready ge g g₀ G m o T χ v depth)
    (pin : SharpPin g G T (lift m.r 0 m.src) target) :
    ∃ U W : ℕ → ℝ,
      Costs ge G T U W depth ∧
      ((fun n => U (n+1) - U n - target n) =O[atTop] rr) ∧
      Tendsto (fun n => W (n+1) - W n) atTop (𝓝 (χ * T))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.EGain
