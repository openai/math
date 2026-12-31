module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.CausalSkyFarFrameAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Patch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Middle.API

/-!
# Strip estimates (II, Theorem B, future): interface

As in `Far`, the far solution uses the global coordinates `(Y,ζ)`.
Here are the estimates of II.B on the angular charts.
See also the generator and roundness conditions via `Sky.Frame`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Strip

set_option autoImplicit false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching
open SmoothBranching.Far SmoothBranching.Middle Set Filter Topology
open scoped Matrix Matrix.Norms.Elementwise ContDiff

/-! ## Optical estimates

Equivalent chart convention: stereographic `(Y,t,angles)`, sup norm for the angles,
windows strictly covering the sphere (`Far.stereo_cover`). Same Hessian splitting,
connection, conormal, etc. estimates as in `(y,u,angles)`; the two coordinate
systems are smoothly related, preserving the conormal structure. In detail:
`y=Y exp(t)`, `u=-exp(-t)` (SB label is manuscript label plus 1);
`y ∂y = Y ∂Y`, `exp(-t) ∂u = ∂t - Y ∂Y`; normal derivatives proportional by a
smooth nonvanishing factor. The shift conversion between coordinate conventions
is just multiplication by a function of `t`. -/

/-- Defining function in the stereographic coordinates. -/
def height (z : V 4) : ℝ := Real.exp (z 1) * z 0

/-- Transverse speed (absolute value, to also allow past-pointing vectors). -/
def speed (z v : V 4) : ℝ := |fderiv ℝ height z v|

/-- Pointwise estimates in a stereographic chart. -/
structure PointEst (K : Met) (C : ℝ) (z : V 4) : Prop where
  -- `cnorm` takes derivatives in log-normal coordinates (-log(Y)/2 instead of Y).
  metric : cnorm 200 K z ≤ C
  normal : √(height z) * cnorm 200 (pd 0 K) z ≤ C
  shift : cnorm 200 (pd 0 (bsh ∘ K)) z ≤ C
  hessian_grad : ∀ v, bil (Coord.hessian K height z) (Coord.gradUp K height z) v = 0
  hessian : ∃ ψ, √(height z) * |ψ| ≤ C ∧
    ‖Coord.hessian K height z - ψ • Matrix.vecMulVec (grad height z) (grad height z)‖ ≤
      C * √(height z)
  -- Lemma "Transverse speed..."
  christ : √(height z) * cnorm 101 (Coord.christ K) z ≤ C
  christ_grad : ∀ v, ‖v‖ ≤ 1 → ‖Coord.christApply K z (Coord.gradUp K height z) v‖ ≤ C
  causal : ∀ v, ‖v‖ ≤ 1 → bil (K z) v v ≤ 0 →
    ‖Coord.christApply K z v v‖ ≤ C * (1 + speed z v / √(height z)) ∧
    |bil (Coord.hessian K height z) v v| ≤ C * speed z v * (1 + speed z v / √(height z))

/-- Normal L² in a stronger, supremum-square-summed form: on exponential
bands *in the height y* there are square-summable sup bounds for
`√y` times the differentiated quantity. Since the integral of `dy/y` on each
band is one this implies the stated L² estimate directly. -/
def NormalL2 (K : Met) (W : Set (V 4)) : Prop :=
  ∃ a : ℕ → ℝ, (Summable fun i => a i ^ 2) ∧ ∀ i : ℕ, ∀ z ∈ W,
    height z ∈ Icc (Real.exp (-i - 1)) (Real.exp (-i)) →
      √(height z) * cnorm 100 (pd 0 K) z ≤ a i

structure ChartEst (K : Met) (W : Set (V 4)) (C : ℝ) : Prop where
  shape : ∀ z ∈ W, Shape (K z) (z 0)
  holder : ∀ z ∈ W, ∀ z' ∈ W, ‖K z - K z'‖ ≤ C * √‖z - z'‖
  point : ∀ z ∈ W, 0 < z 0 → PointEst K C z
  normal_l2 : NormalL2 K W
  /-- Comparison at displaced point. Includes the flow estimate at once:
  under a smooth flow for time `s`, point and vector move by ≤ `d=C' s`, `C'≥1`. -/
  move : ∀ z ∈ W, ∀ z' ∈ W, ∀ v v' : V 4, ‖v‖ ≤ 1 → bil (K z) v v ≤ 0 →
    ∀ d ∈ Ioc (0 : ℝ) 1, ‖v - v'‖ ≤ d → ‖z - z'‖ ≤ d →
      |bil (K z') v' v' - bil (K z) v v| ≤ C * d * (1 + speed z v / √(height z + d))

def window (G l r : ℝ) : Set (V 4) :=
  { z | z 0 ∈ Ico 0 G ∧ z 1 ∈ Icc l r ∧ ‖sp (sp z)‖ < 3 / 2 }

/-- Optical estimates on every compact u-band. Uses `hExt`, the continuous metric
extension also used in `Far.tab` near the boundary. -/
def Optical (G T : ℝ) (h : Met) : Prop :=
  ∀ b (l r : ℝ), r < T →
    ∃ C : ℝ, ChartEst (localMetric b (hExt h)) (window G l r) C

/-! ## Comparison estimates

We give smallness of differences in a stronger sup norm convention,
using a slowly varying square-summable envelope. Also we give the
estimates directly for the metric and Schouten in coordinates.

Only a few quantities are necessary: in particular, normal derivatives
estimated here can just be integrated from the gate for bounds without
the normal derivative.
-/

structure Envelope where
  f : ℝ → ℝ
  pos (t : ℝ) : 0 < f t
  slow (s t : ℝ) : f s ≤ f t * Real.exp (|s - t| / 512)
  sums : Summable (fun n : ℕ => f (-n) ^ 2)

/-- Interior of a strip, including the gate. -/
def zone (G T r : ℝ) : Set (V 4) :=
  {z | z 0 ∈ Ioc 0 G ∧ z 1 < T ∧ ‖sp (sp z)‖ < r}

/-- Critical cost in the propagation estimate. `wt false t` is exp(t/2). -/
def price (A : Envelope) (z : V 4) :=
  A.f (Real.log (height z)) * wt false (z 1) / √(z 0)

def GateBound (G T : ℝ) (R K : Met) (A : Envelope) : Prop :=
  ∀ z : V 4, z 0 = G → z 1 < T → ‖sp (sp z)‖ < 8 →
    jnorm 400 (K - R) z ≤ A.f (z 1) * wt false (z 1)

def kappa (K : Met) (z : V 4) := z 0 * Syy K z

structure Comparison (G T : ℝ) (R K : Met) (A : Envelope) : Prop where
  vac : ∀ z ∈ zone G T 8, LocalVac 400 K z
  gate : GateBound G T R K A
  sharp : ∀ z ∈ zone G T (3 / 2),
    cnorm 230 (pd 0 K - pd 0 R) z ≤ price A z ∧
    cnorm 230 (kappa K - kappa R) z ≤ price A z ∧
    cnorm 230 (Sya K - Sya R) z ≤ price A z ∧
    cnorm 230 (pd 0 (Saa K) - pd 0 (Saa R)) z ≤ price A z

def Close (G T : ℝ) (href h : Met) (ε : ℝ) : Prop :=
  ∃ A : Envelope, (∀ t, A.f t ≤ ε) ∧ (∑' n : ℕ, A.f (-n) ^ 2) ≤ ε ^ 2 ∧
    ∀ b, Comparison G T (localMetric b href) (localMetric b (hExt h)) A

/-! ## Contract extending `WideAPI` -/

def enhanced (A : Envelope) (R : ℝ) : ℝ := √R / A.f (-Real.log R)

/-- Additional tail control by a square-summable envelope. -/
def SquareTail (B : Base) (d : ℕ → Data) : Prop :=
  ∃ A : Envelope, (∀ x, A.f x ≤ 1) ∧
    TendsCOn 750 (atTop ×ˢ atTop)
      (fun i : ℕ × ℝ => enhanced A i.2 • Data.zoom (d i.1 - Coord.sliceData B.gm 0) i.2)
      0 {z | z ≠ 0}

def AcceptsOptical (B : Base) : Prop :=
  ∀ {g₀ : Met} {d : ℕ → Data},
    B.Ok 1 750 → B.End 1 750 g₀ → Starts B 750 d → WideTail B 750 d → SquareTail B d →
      ∃ u : ℕ → Met, Runs B 1 700 u ∧ Traces B u d ∧
        ∀ {Z : ℕ → V 3 → V 3}, LabelsFor B 600 Z →
          ∃ h : ℕ → Met, ∃ F : ℕ → OpenPartialHomeomorph (V 4) (V 4),
            Reaches B 400 false h ∧
            ∀ ε > 0, ∀ᶠ n in atTop,
              Joins B 1 400 B.low (u n) (Z n) (F n) (phys (h n)) ∧
              Optical B.G B.low (h n) ∧
              Close B.G B.low B.h (h n) ε

class API : Prop where
  small {href : Met} {Ymax T : ℝ} (h : 0 < Ymax) (hr : Ref 500 href Ymax T) :
    ∀ᶠ G in 𝓝[>] (0 : ℝ), ∀ B : Base, B.G = G → B.h = href → B.hi ≤ T → AcceptsOptical B

/-! ## Square-summable envelopes -/

namespace Envelope
open Real

lemma bound (A : Envelope) {s t R : ℝ} (h₁ : t - R ≤ s) (h₂ : s ≤ t + R) :
    A.f s ≤ A.f t * exp (R / 512) :=
  (A.slow s t).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr <| by gcongr; rw [abs_le]; constructor <;> linarith)
    (A.pos t).le)

lemma tends (A : Envelope) : Tendsto A.f atBot (𝓝 0) := by
  have h : Tendsto (fun s : ℝ => A.f (-⌊-s⌋₊)) atBot (𝓝 0) := by
    simpa only [Function.comp_def, sqrt_sq (A.pos _).le, sqrt_zero] using
      (A.sums.tendsto_atTop_zero.comp <|
        tendsto_nat_floor_atTop.comp (tendsto_neg_atBot_atTop (G := ℝ))).sqrt
  refine squeeze_zero' (Eventually.of_forall fun s => (A.pos s).le) ?_
    (by simpa only [zero_mul] using h.mul_const (exp (1 / 512)))
  filter_upwards [eventually_le_atBot 0] with s hs
  exact A.bound (by linarith [Nat.lt_floor_add_one (-s)]) (by linarith [Nat.floor_le (neg_nonneg.mpr hs)])

lemma upper (A : Envelope) (T : ℝ) : ∃ C, ∀ t, t ≤ T → A.f t ≤ C := by
  obtain ⟨b, hb⟩ := eventually_atBot.1 (A.tends.eventually_le_const zero_lt_one)
  refine ⟨max 1 (A.f T * exp ((T - b) / 512)), fun t ht => ?_⟩
  rcases le_total t b with h | h
  · exact le_max_of_le_left (hb t h)
  · exact le_max_of_le_right (A.bound (by linarith) (by linarith))

private lemma sums_kernel (x a : ℕ → ℝ) (hs : Summable fun n => a n ^ 2) :
    Summable fun p : ℕ × ℕ => (a p.2 * exp (-|-p.1 - x p.2| / 512)) ^ 2 := by
  have hg : Summable fun i : ℤ => exp (1 / 256) * exp ((-1 / 256) * |(i : ℝ)|) := by
    apply Summable.mul_left
    rw [summable_int_iff_summable_nat_and_neg]
    simpa using summable_exp_nat_mul_of_ge (c := -1 / 256) (by norm_num)
      (f := Nat.cast) (fun _ => le_rfl)
  have hi : Function.Injective (fun p : ℕ × ℕ => (p.2, (p.1 : ℤ) + ⌊x p.2⌋)) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, h⟩
    simp_all
  apply ((hs.mul_of_nonneg hg (fun _ => sq_nonneg _) (fun _ =>
    mul_nonneg (exp_pos _).le (exp_pos _).le)).comp_injective hi).of_nonneg_of_le
      (fun _ => sq_nonneg _)
  rintro ⟨n, m⟩
  simp only [Function.comp_apply, mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [sq, ← exp_add, ← exp_add, exp_le_exp]
  push_cast
  have : |(n : ℝ)+ ⌊x m⌋| ≤ 1 + |-n - x m| := abs_le.mpr (by
    have := abs_le.mp (le_refl (|-n - x m|))
    constructor <;> linarith [Int.floor_le (x m), Int.lt_floor_add_one (x m)])
  linarith

/-- Majorize a square-summable sequence at prescribed points. -/
lemma create (x a : ℕ → ℝ) (ha : ∀ n, 0 < a n ∧ a n ≤ 1)
    (hs : Summable fun n => a n ^ 2) :
    ∃ A : Envelope, (∀ t, A.f t ≤ 1) ∧ ∀ n, a n ≤ A.f (x n) := by
  let g t n := a n * exp (-|t - x n| / 512)
  let f t := ⨆ n, g t n
  have hu t n : g t n ≤ 1 :=
    (mul_le_of_le_one_left (exp_pos _).le (ha n).2).trans
      (exp_le_one_iff.mpr (by linarith [abs_nonneg (t - x n)]))
  have hg t n : g t n ≤ f t := le_ciSup
    ⟨1, by rintro _ ⟨_, rfl⟩; apply hu⟩ n
  have hp t : 0 < f t := lt_of_lt_of_le (mul_pos (ha _).1 (exp_pos _)) (hg t 0)
  refine ⟨⟨f, hp, ?_, ?_⟩, fun t => ciSup_le (hu t), fun n => ?_⟩
  · intro s t
    apply ciSup_le
    intro n
    apply le_trans _ (mul_le_mul_of_nonneg_right (hg t n) (exp_pos _).le)
    unfold g
    rw [mul_assoc, ← exp_add]
    exact mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (by
        have := abs_sub_le (x n) s t
        rw [abs_sub_comm _ s, abs_sub_comm _ t] at this
        linarith))
      (ha n).1.le
  · have h := sums_kernel x a hs
    apply h.prod.of_nonneg_of_le (fun _ => sq_nonneg _)
    intro n
    rw [← le_sqrt (hp _).le (tsum_nonneg fun _ => sq_nonneg _)]
    exact ciSup_le fun i => le_sqrt_of_sq_le ((h.prod_factor n).le_tsum i (fun _ _ => sq_nonneg _))
  · simpa [g] using hg (x n) n

end Envelope

end
end

end OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Strip
