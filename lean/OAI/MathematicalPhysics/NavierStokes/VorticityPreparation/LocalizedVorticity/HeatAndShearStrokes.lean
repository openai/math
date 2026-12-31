module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Stroke
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Basic
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Lens.CalibratedHeatSchedule
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Lens.Realize
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.PocketCash
import OAI.Analysis.VectorCalculus.Pullback
import OAI.Analysis.Calculus.JetBounds.Basic

/-!
# Heat and shear strokes: passive estimates at stroke scales

Connect the general-purpose passive estimates to actual stroke programs
in the packet construction:

* A prescribed heating stroke behaves like the target heat semigroup
  (`Lens.Heated.compare`).
* A shear stroke enjoys localized comparison with stationary templates
  in labels (`Stroke.shear_bounds`); and sufficiently elementary shear
  programs can be reliably performed this way (`tinyStrokes`).

Cycle realization using both: see Primitive.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.HeatKernel OAI.Analysis.IncompressibleFlow.VolumePreserving
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set Metric
open scoped ContDiff Topology

namespace VorticityPreparation.LocalizedVorticity

open Lens Analysis.AsymptoticField Passive
open scoped FastVector StrokePay

/-! ## Final calibration on a heat stroke
-/

/-- Heating motions (playing on a suitable rig) make admissible strokes. -/
theorem Lens.Heated.ok {p : Cell} [StrokeCash p] {r : Lens.Rig}
    {A : Set R3} {a b σ : ℝ} {F : Motion} (h : Heated p r A a b σ F)
    (hA : A ⊆ closedBall 0 r.seat) (hc : r.pay.P ∈ Icc 1 (p.E ^ strokeTiny))
    (hd : b - a ∈ Icc (p.V ^ (-5 : ℝ)) 1) :
    Stroke.OK ⟨a, b, F⟩ p .heat r.pay.P A r.work where
  duration := hd
  start := h.play.start
  stop := h.play.stop
  cost := hc
  frame := h.play.frame
  guard t _ _ hx := mem_closedBall_zero_iff.mp (h.play.reach t (hA hx))
  disp x _ := by
    change dist (F b x) x ≤ _
    rw [h.closed, id_eq, dist_self]
    pay
  preheat _ := h.warmup

namespace Lens

variable {p : Cell} [StrokeCash p] {r : Rig} {A : Set R3} {σ q : ℝ} {S : Stroke}
  {f g : VF} {M : ℝ} {x : R3}

/-- Conclusion of passive calibrated estimate for heat strokes.
Needs the heat noise bounds, sharp velocity bounds and covariance match.
These hold for Reach witnesses of an OK stroke coming from `Lens.Heated`.
The parameter `q` is that of `Passive.Law`; the buffer cost scales as
`q⁻¹` to a modest power. See `StrokeScale.passive` and
`StrokeScale.passive_of` for obtaining the law.
-/
theorem Heated.compare (h : Heated p r A S.a S.b σ S.F)
    (law : Passive.Law q (p.V ^ 20))
    (hn : S.Noise p .heat A) (hd : p.V ^ (-5 : ℝ) ≤ S.b - S.a)
    (hq : q ∈ Icc (p.E ^ (-0.001 : ℝ)) 1)
    {m L : ℝ} (hm : m ∈ Icc q⁻¹ (p.E ^ 10))
    (hs : σ ∈ Icc (p.h * p.E ^ (-5 : ℝ)) (p.h * p.E ^ (5 : ℝ)))
    (reach : (S.block p .heat A).Reach f g)
    (hA : closedBall x (2 * σ * m / q ^ 8) ⊆ A)
    (hl : ∀ y ∈ closedBall x (2 * σ * m / q ^ 8), ‖f y‖ ≤ L)
    (hf : SupLe f M) :
    ‖g x - heat (σ ^ 2) f x‖ ≤ p.E ^ (-3.39 : ℝ) * L + Real.exp (-m) * M := by
  obtain ⟨-, v, c, w, hp, he, rfl, hg⟩ := reach
  rw [h.closed, pullVec_id] at hg
  rw [← hg]
  have hx : x ∈ A := hA (mem_closedBall_self (by pay [hq.1, hm.1, hs.1]))
  have hc := h.calibrated x hx

  -- Use the passive calibrated estimate (nominal viscosity, final length² = σ²).
  have est := law (hp.setup.mono (by unfold Stroke.q0; pay) hq.1 le_rfl) he
  have facts := And.intro (mem_Icc.mp hq) (And.intro (mem_Icc.mp hm) (mem_Icc.mp hs))
  refine est.calibrated ?_ (by constructor <;> pay [facts]) ?_ hl hf
  · refine {
      duration := by pay [hd]
      radius := by constructor <;> pay [facts]
      tail_rate := ⟨hm.1, by pay [facts]⟩
      tolerance := by constructor <;> pay
      cov_upper := ?_
      viscosity := fun t => (hp.viscosity t).trans (by pay [facts])
      drift := (hp.heat rfl).mono le_rfl (by pay [facts])
      frozen := ?_
      dy := fun t ht y _ => (hn.heat_flat rfl t ht y).trans (by pay [facts]) }
    · have hid : ‖σ ^ 2 • (1 : Mat 3 3)‖ = σ ^ 2 := by
        simp [norm_smul]
      apply (norm_le_norm_sub_add _ (σ ^ 2 • 1)).trans
      pay [facts, hc, hid]
    · have hd' := hn.frozen rfl x _ hA (by pay [facts]) (by pay [facts])
      exact fun t ht y hy => (hd' t ht y hy).trans (by pay [facts])
  · exact hc.trans (by pay [facts])

/-- Uniform version, taking m = q⁻¹. When applying to a literal
stroke constructor, specify `(S := ...)` as needed. -/
theorem Heated.uniform (h : Heated p r A S.a S.b σ S.F)
    (law : Passive.Law q (p.V ^ 20))
    (hn : S.Noise p .heat A) (hd : p.V ^ (-5 : ℝ) ≤ S.b - S.a)
    (hq : q ∈ Icc (p.E ^ (-0.001 : ℝ)) 1)
    (hlog : 4 * Real.log p.E ≤ q⁻¹)
    (hs : σ ∈ Icc (p.h * p.E ^ (-5 : ℝ)) (p.h * p.E ^ (5 : ℝ)))
    (reach : (S.block p .heat A).Reach f g)
    (hA : closedBall x (2 * σ / q ^ 9) ⊆ A)
    (hf : SupLe f M) :
    ‖g x - heat (σ ^ 2) f x‖ ≤ p.E ^ (-3.3 : ℝ) * M := by
  refine (h.compare law hn hd hq ⟨le_rfl, by pay [hq.1]⟩ hs reach ?_
    (fun y _ => hf y) hf).trans ?_
  · convert hA using 2
    field_simp
  · pay [hf.nonneg, lin% hlog, Real.exp_log (by pay : 0 < p.E)]

end Lens

/-! ## The shear primitive

Realization by a stroke, with passive estimates on a single cell.
The shear endpoint itself is implemented exactly.
-/

/-- Resolution (in cells) of the shear. -/
def Cell.shearRad (p : Cell) : ℝ := p.E ^ (-0.0011 : ℝ)

/-- Non-locality error factor beyond `shearRad`. -/
def Cell.shearFee (p : Cell) : ℝ := Real.exp (-(p.E ^ (0.001 : ℝ)))

/-- Estimates on a shear stroke, in labels.
All arguments in chamber units except in `stationary` where
`x y` and the comparison function `Z` use cell units with origin `z`.
-/
structure ShearBounds (p : Cell) (A : Set R3) (W W' : VF) : Prop where
  bound {M} : SupLe W M → SupLe W' (2 * M)

  localize {x M L} :
    SupLe W M →
    (∀ y ∈ closedBall x (p.h * p.shearRad), y ∈ A ∧ ‖W y‖ ≤ L) →
    ‖W' x‖ ≤ (1 + p.E ^ (-0.00001 : ℝ)) * L + p.shearFee * M

  outside {x s L M} :
    0 ≤ s → s + p.h * p.shearRad ≤ p.L / 4 →
    closedBall x (s + p.h * p.shearRad) ⊆ A →
    SupLe W M → 0 ≤ L →
    (∀ y, s ≤ perDist p.L x y → ‖W y‖ ≤ L) →
    ∀ y, s + p.h * p.shearRad ≤ perDist p.L x y →
      ‖W' y‖ ≤ 2 * L + p.shearFee * M

  stationary {z x M L δ} {Z : VF} :
    closedBall (z + p.h • x) (p.h * p.shearRad) ⊆ A →
    SupLe W M → ContDiff ℝ ∞ Z →
    (∀ y ∈ closedBall x p.shearRad,
      JetBoundAt 2 1 1 Z y L ∧ ‖W (z + p.h • y) - Z y‖ ≤ δ) →
    ‖W' (z + p.h • x) - Z x‖ ≤
      2 * δ + p.E ^ (-2.995 : ℝ) * L + p.shearFee * M

/-- Reliable implementation of a shear `f`, time slot `[u,v]`,
with active estimates (`ShearBounds` on `A`) promised for the raw outputs
after pulling into labels. Stretch budget `cost`. -/
structure DoesShear (p : Cell) (r : Rig) (A : Set R3)
    (f : R3 → R3) (cost u v : ℝ) (S : Stroke) : Prop where
  left : S.a = u
  right : S.b = v
  ok : S.OK p .shear r.pay.P A r.work
  endpoint : ∀ x ∈ perBox p.L, (S.F S.b) =ᶠ[𝓝 x] f
  stretch (x) : ‖fderiv ℝ (S.F S.b) x‖ ≤ cost
  performs : S.score.Performs r.pay
  reliable : (S.block p .shear A).Reliable p A r.work (2 * cost)
  bounds {W W'} : (S.block p .shear A).Reach W W' →
    ShearBounds p A W (pullVec (S.F S.b) W')

/-- Request honored for any `Tiny` motion with small displacement
on the active set `A`. There's a default stretch budget or one can provide
a custom derivative bound. -/
def TinyStrokeLaw (p : Cell) (r : Rig) (budget : ℝ) : Prop :=
  ∀ ⦃pitch R Q n f cost⦄,
    pitch ∈ Icc (p.h / budget) (p.h * budget) →
    R ≤ r.scope → 0 < Q → Q ≤ budget → n ≤ 10 ^ 6 →
    Tiny p.h pitch R Q n f 0 →
    1 ≤ cost → (p.E ^ (0.0000001 : ℝ) ≤ cost ∨ ∀ x, ‖fderiv ℝ f x‖ ≤ cost) →
    ∀ A ⊆ closedBall 0 r.scope,
      (∀ x ∈ A, dist (f x) x ≤ p.h * p.E ^ (0.000001 : ℝ)) →
      ∀ u v, v - u ∈ Icc budget⁻¹ 1 →
        ∃ S, DoesShear p r A f cost u v S

namespace Stroke

/-! ## Passive evolution on shear strokes

To get the cell estimates `ShearBounds`, we work with **small-noise**
estimates on one patch in labels. Comparison with templates on such a
patch is by the stationary case of passive estimates; tails use the
`.outside` estimate.
-/

variable {p : Cell} [StrokeCash p]
variable {S : Stroke} {A : Set R3} {v : ℝ → VF} {c : ℝ → ℂ}
variable {w : ℝ → VF}

local notation "r" => (p.h * p.shearRad)
local notation "m" => p.E ^ (0.001 : ℝ)
local notation "q" => p.E ^ (-0.00001 : ℝ)

attribute [local trop_rule] Cell.shearRad.eq_def q0.eq_def

private theorem noise_rate
    (h : S.Noise p .shear A)
    {t} (ht : t ∈ Icc S.a S.b) {x} (hx : x ∈ A) :
    jetNorm 2 1 r (noise p.V S.F t) x ≤ r * p.E ^ (-1.4988 : ℝ) := by
  exact (jetNorm_mono le_rfl le_rfl (by pay)).trans ((h.shear rfl t ht x hx).trans (by pay))

private theorem drift_rate (h : S.Sharp p .shear A v c)
    {t} (ht : t ∈ Ioo S.a S.b) {x} (hx : x ∈ A) :
    jetNorm 1 1 r (drift S.F v t) x ≤ r * (p.E ^ (-3.02 : ℝ)) * transient (t - S.a) := by
  refine (jetNorm_mono le_rfl le_rfl (by pay)).trans ((h.shear rfl t ht x hx).trans ?_)
  pay [transient_pos (sub_pos.mpr ht.1)]

private theorem tail_small : Real.exp (-m) ≤ p.E ^ (-3 : ℝ) := by
  have h : 3 * Real.log p.V ≤ m := by pay
  pay [lin% h, Real.exp_log (by pay : 0 < p.V)]

private theorem err {δ M L : ℝ} (hδ : 0 ≤ δ) (hL : 0 ≤ L) :
    (1 + q) * δ + Real.exp (-m) * (M + L) +
        ((p.E ^ (-1.4988 : ℝ)) ^ 2 + p.E ^ (-3.02 : ℝ)) * L / q ^ 6 ≤
      2 * δ + p.E ^ (-2.995 : ℝ) * L + p.shearFee * M := by
  rw [mul_add, ← add_assoc, add_assoc, add_right_comm, Cell.shearFee]
  gcongr
  · pay
  · pay [hL, tail_small (p := p)]

/-- Put a cell template into chamber variables on the whole shear resolution ball. -/
private theorem template {Z W : VF} {z x : R3} {L δ : ℝ}
    (hz : ContDiff ℝ ∞ Z)
    (ha : ∀ y ∈ closedBall x p.shearRad,
      JetBoundAt 2 1 1 Z y L ∧ ‖W (z + p.h • y) - Z y‖ ≤ δ) :
    ∃ g : VF, ContDiff ℝ ∞ g ∧ g (z + p.h • x) = Z x ∧
      JetBoundOn 2 1 r g (closedBall (z + p.h • x) r) L ∧
      ∀ y ∈ closedBall (z + p.h • x) r, ‖W y - g y‖ ≤ δ := by
  let T := p.h⁻¹ • ContinuousLinearMap.id ℝ R3
  let u y := -T z + T y
  have hp : p.h ≠ 0 := by pay
  have hu (y) : z + p.h • u y = y := by simp [u, T, smul_add, smul_inv_smul₀ hp]
  have hx : u (z + p.h • x) = x := by
    dsimp only [u]
    rw [map_add, neg_add_cancel_left]
    exact inv_smul_smul₀ hp _
  have hn : ‖T‖ = p.h⁻¹ := by
    simp [T, norm_smul, abs_of_pos (by pay : 0 < p.h)]
  have hloc {y} (hy : y ∈ closedBall (z + p.h • x) r) :
      u y ∈ closedBall x p.shearRad := by
    rw [mem_closedBall_iff_norm] at hy ⊢
    rw [← hx]
    dsimp only [u]
    rw [add_sub_add_left_eq_sub, ← map_sub]
    exact (T.le_opNorm _).trans (by pay [hy, hn])
  refine ⟨fun y => Z (u y), hz.comp (contDiff_const.add T.contDiff), congrArg Z hx, ?_, ?_⟩
  · exact fun y hy => (ha _ (hloc hy)).1.pull T (by pay [hn])
  · intro y hy
    simpa [hu] using (ha _ (hloc hy)).2

/-- Estimates available also independently of the tiny play construction;
need only the noise and sharpness witnesses, and passive evolution. Obtain
`law` by `StrokeScale.passive`. -/
theorem shear_bounds
    (law : Passive.Law q (p.V ^ 20))
    (hn : S.Noise p .shear A) (hp : S.Sharp p .shear A v c)
    (he : Evolves p.L p.V S.F v c S.a S.b w) :
    ShearBounds p A (w S.a) (w S.b) := by
  have est := law (hp.setup.mono (by pay) (by pay) le_rfl) he
  have hr : r ∈ Icc (1 / p.V ^ 20) (p.L / 4) := by constructor <;> pay
  have hm : m ∈ Icc 1 (p.V ^ 20) := by constructor <;> pay
  have small {t} (ht : t ∈ Icc S.a S.b) {x} (hx : x ∈ A) :
      ‖noise p.V S.F t x‖ ≤ q ^ 6 * r / m :=
    norm_le_jetNorm.trans ((noise_rate hn ht hx).trans (by pay))
  constructor
  · intro M h x
    exact (est.sup h x).trans (by pay [h.nonneg])
  · intro x M L hM hl
    refine est.center hr hm (Or.inl ?_) (fun _ hy => (hl _ hy).2) hM
    exact fun t ht y hy => small ht (hl _ hy).1
  · intro x s L M hs hx hA hM hL h0 y hy
    refine (est.outside hs ?_ hx hm (Or.inl ?_) hL h0 hM y hy).trans ?_
    · rwa [add_sub_cancel_left]
    · intro t ht z hz
      rw [add_sub_cancel_left]
      exact small ht (hA hz)
    · exact add_le_add (mul_le_mul_of_nonneg_right (by pay) hL) le_rfl
  · intro z x M L δ Z hA hM hz ha
    obtain ⟨g, hg, hx, hj, hi⟩ := template hz ha
    rw [← hx]
    refine (est.stationary hr hm hg (fun y hy => (hj y hy).le) hi hM
      (fun t ht y hy => noise_rate hn ht (hA hy)) (by pay)
      (fun t ht y hy => drift_rate hp ht (hA hy)) (by pay)).trans ?_
    have h := ha _ (mem_closedBall_self (by pay))
    exact err ((norm_nonneg _).trans h.2) h.1.nonneg

end Stroke

/-- For rigs along an admissible scaling, tiny shear strokes can be performed.
Uses `RigScale.realize` to realize the motion and `Stroke` theory to pass to the PDE. -/
theorem tinyStrokes [Passive.Theory] [Stroke.Theory]
    [Scale] {p r g s b} (h : RigScale p r g s b) :
    Ev i, TinyStrokeLaw (p i) (r i) (scalePower g i) := by
  filter_upwards [h.numbers, h.seat, h.cash,
    h.passive (by norm_num : (-0.00001 : ℝ) < 0) 20,
    Stroke.Theory.eventual p h.toStrokeScale,
    RigScale.realize h] with i num seat cash passive stroke realize
  set p := p i
  set r := r i
  set B := scalePower g i
  have seat : r.scope ≤ r.seat := by pay [seat]

  intro pitch R Q n f cost hp hr hq hq' hn tiny hc hf A hA hd u v time
  -- Synthesize, and check hypotheses for a single stroke.
  obtain ⟨G, play, mild, eq, hend⟩ :=
    realize pitch hp n hn f 0 (tiny.mono hr hq hq') A hA u v time.1
  specialize hend rfl
  let S : Stroke := ⟨u, v, G⟩
  have ok : S.OK p .shear r.pay.P A r.work := {
    duration := ⟨(show _ ≤ B⁻¹ by pay [num.facts]).trans time.1, time.2⟩
    start := play.start
    stop := play.stop
    cost := by constructor <;> pay [num.facts]
    frame := play.frame
    guard := fun t _ _ hx => mem_closedBall_zero_iff.mp <|
      play.reach t (closedBall_subset_closedBall seat (hA hx))
    disp := by
      intro x hx
      change dist (G v x) _ ≤ _
      rw [eq hx]
      exact hd x hx
    preheat := by simp }
  have stretch (x) : ‖G.D v x‖ ≤ cost := by
    rcases hf with d | cheap
    · exact (mild x).1.trans (le_trans (by pay [num.facts]) d)
    · obtain ⟨z, hz⟩ := (mild x).2 rfl
      rw [hz]
      exact cheap z
  refine ⟨S, rfl, rfl, ok, hend, stretch, play.performs,
    stroke.reliable ok hc stretch, ?_⟩
  rintro W W' ⟨-, v', c, w, hp, he, h₁, h₂⟩
  rw [← h₁, ← h₂]
  exact Stroke.shear_bounds passive (stroke.noise ok) hp he

end VorticityPreparation.LocalizedVorticity

end

end OAI.MathematicalPhysics.NavierStokes
