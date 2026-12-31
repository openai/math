module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Menu

/-!
# Planar logarithms

Basic toolkit for the traps of ADS (membrane proof). See the menu for the
definitions of trap, potential and the pairing with the log kernel.
Here we have a contract `PolarTheory` for the polar measure calculation,
regularization with error bounds over K, liftability and calculus including
the Green identity. In particular we can test against `log |y|` *exactly*
with good error/pricing rules even though it is not liftable at zero.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Pack
open scoped ComplexConjugate

section

variable [Zoom]

/-- Radial unit vector. -/
def yDir (θ : K) : Y := arr2 (K.cos θ) (K.sin θ)

/-- Cartesian axis. -/
def yAxis (i : Fin 2) : Y := Pi.single i 1

/-- A regularized `log |y|`. Also used at ε = 0; there is then no
liftability at zero, and the value at zero should not be significant. -/
def regLog (ε : K) (y : Y) : K := K.log (ε ^ 2 + pairZ y y) / 2

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

/-- Pairing with the regularized logarithm, for nonzero `ε`. -/
def regPair (ε : K) (φ : Y → A) : A := ∫ᶻ y, regLog ε y • φ y

/-- The pairing against `∂ᵥ log |y| = ⟨v, y⟩ / |y|²`, defined by duality.
Used on soft test functions. See also `gradPair_radial`. -/
def gradPair (v : Y) (φ : Y → A) : A := -logPair fun y => difZ φ y v

theorem logPair_eq (φ : Y → A) :
    logPair φ = ∫ᶻ r, (|r| * K.log |r| / 2) •
      ∫ᶻ θ in 0..2 * K.pi, φ (r • yDir θ) := by
  have hc (r θ : K) :
      r • yDir θ = arr2 (r * K.cos θ) (r * K.sin θ) := by
    ext i; fin_cases i <;> rfl
  simp only [logPair, hc]

theorem map_logPair {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    (L : A →ₗ[K] B) (φ : Y → A) : L (logPair φ) = logPair (fun y => L (φ y)) := by
  simp only [logPair, map_integralZ, map_smul]

theorem logPair_add (φ ψ : Y → A) : logPair (φ + ψ) = logPair φ + logPair ψ := by
  simp only [logPair, Pi.add_apply, integralZ_add, smul_add]

theorem logPair_smul (c : K) (φ : Y → A) : logPair (c • φ) = c • logPair φ := by
  simp only [logPair, Pi.smul_apply, integralZ_smul]
  rw [← integralZ_smul]
  exact integralZ_congr' fun _ _ => smul_comm _ _ _

/-- Pairing as a linear map over K. -/
def logPairLinear : (Y → A) →ₗ[K] A where
  toFun := logPair
  map_add' := logPair_add
  map_smul' := logPair_smul

@[simp] theorem logPairLinear_apply (φ : Y → A) : logPairLinear φ = logPair φ := rfl

theorem logPair_sub (φ ψ : Y → A) : logPair (φ - ψ) = logPair φ - logPair ψ :=
  map_sub logPairLinear φ ψ

@[simp] theorem logPair_neg (φ : Y → A) : logPair (-φ) = -logPair φ :=
  map_neg logPairLinear φ

@[simp] theorem logPair_zero : logPair (0 : Y → A) = 0 :=
  map_zero logPairLinear

theorem pairZ_y (x y : Y) : pairZ x y = x 0 * y 0 + x 1 * y 1 := by
  rw [pairZ_pi, Fin.sum_univ_two, pairZ_k, pairZ_k]

@[simp] theorem pairZ_yAxis_left (i : Fin 2) (x : Y) :
    pairZ (yAxis i) x = x i := by
  simp [pairZ_pi, yAxis, Pi.single_apply]

@[simp] theorem pairZ_yAxis_right (x : Y) (i : Fin 2) :
    pairZ x (yAxis i) = x i := by
  rw [pairZ_comm, pairZ_yAxis_left]

@[simp] theorem knorm_yDir (θ : K) : knorm (yDir θ) = 1 := by
  rw [← sq_eq_sq₀ (knorm_nonneg _) zero_le_one, knorm_sq, one_pow, pairZ_y]
  rw [yDir, arr2_0, arr2_1, ← sq, ← sq, add_comm, K.sin_sq_add_cos_sq]

theorem regLog_zero (y : Y) : regLog 0 y = K.log (knorm y) := by
  rw [regLog, zero_pow (OfNat.ofNat_ne_zero 2), zero_add, ← knorm_sq, K.log_pow]
  norm_num

end

local macro "∀shape " A:ident R:ident ", " b:term : term =>
  `(∀ {$A $R : Type} [AddCommGroup $A] [Module K $A] [Prices $A] [Arcs $A] [Cart $A]
    [Reps $A $R] [AddCommGroup $R] [Module ℝ $R] [RepsCart $A $R], $b)

class PolarTheory : Prop where
  /- Polar formulas. We use both a signed-radius convention (as in
  `logPair`) and integration out to a radius `R`. In the latter case
  it suffices to assume the test liftable with visible support bound `R`. -/
  volumeZ_polar : ∀ [Zoom], ∀shape A S, ∀ {φ : Y → A},
    IntegrableZ φ volumeZ →
    (∫ᶻ y, φ y) = ∫ᶻ r, (|r| / (2:K)) •
      ∫ᶻ θ in 0..2 * K.pi, φ (r • yDir θ)

  volumeZ_radial : ∀ [Zoom], ∀shape A S, ∀ {φ : Y → A} {R : K},
    Lifts φ → 0 ≤ R → (∀ y, φ y ≠ 0 → knorm y ≤ R) →
    (∫ᶻ y, φ y) = ∫ᶻ r in 0..R, r •
      ∫ᶻ θ in 0..2 * K.pi, φ (r • yDir θ)

  logPair_radial : ∀ [Zoom], ∀shape A S, ∀ {φ : Y → A} {R : K},
    Lifts φ → 0 ≤ R → (∀ y, φ y ≠ 0 → knorm y ≤ R) →
    logPair φ = ∫ᶻ r in 0..R, (r * K.log r) •
      ∫ᶻ θ in 0..2 * K.pi, φ (r • yDir θ)

  gradPair_radial : ∀ [Zoom], ∀shape A S, ∀ {φ : Y → A} {R : K},
    SoftZ φ → 0 ≤ R → (∀ y, φ y ≠ 0 → knorm y ≤ R) → ∀ v,
    gradPair v φ = ∫ᶻ r in 0..R,
      ∫ᶻ θ in 0..2 * K.pi, pairZ v (yDir θ) • φ (r • yDir θ)

  /- Regularizing with ε. In `price_regPair_error`, `Price a` on y
  means support on that scale (for example a < 0 allows a large box). -/
  regPair_error : ∀ [Zoom], ∀shape A S, ∀ {φ : Y → A} {R ε B : K},
    Lifts φ → 0 ≤ R → (∀ y, φ y ≠ 0 → knorm y ≤ R) →
    (∀ y, knorm (φ y) ≤ B) → ε ≠ 0 →
    knorm (regPair ε φ - logPair φ) ≤ 10 * |ε| * R * B

  price_regPair_error : ∀ [Zoom], ∀shape A S, ∀ {φ : Y → A} {ε : K} {p a b : ℝ},
    Lifts φ → (∀ y, φ y ≠ 0 → Price a y) → Price b φ →
    ε ≠ 0 → Price p ε →
    Price (p + a + b) (regPair ε φ - logPair φ)

  convs_logPair : ∀ [Zoom], ∀shape A S, ∀ {φ : Y → A},
    IntegrableZ φ volumeZ → Convs (fun n => regPair (mon n) φ) (logPair φ)

  logPair_eq_integral : ∀ [Zoom], ∀shape A S, ∀ {φ : Y → A},
    IntegrableZ φ volumeZ → Lifts (fun y => K.log (knorm y) • φ y) →
    logPair φ = ∫ᶻ y, K.log (knorm y) • φ y

  logPair_far : ∀ [Zoom], ∀shape A S, ∀ {φ : Y → A} {D : K},
    IntegrableZ φ volumeZ → 0 < D → (∀ y, φ y ≠ 0 → D ≤ knorm y) →
    IntegrableZ (fun y => K.log (knorm y) • φ y) volumeZ ∧
    logPair φ = ∫ᶻ y, K.log (knorm y) • φ y

  price_logPair : ∀ [Zoom], ∀shape A S, ∀ {φ : Y → A} {a b : ℝ},
    Lifts φ → (∀ y, φ y ≠ 0 → Price a y) → Price b φ →
    Price (2 * a + b) (logPair φ)

  price_logPotential : ∀ [Zoom], ∀shape A S, ∀ {φ : Y → A} {a b : ℝ},
    Lifts φ → (∀ y, φ y ≠ 0 → Price a y) → Price b φ →
    Price (2 * a + b) (logPotential φ)

  price_logScaled : ∀ [Zoom], ∀shape A S, ∀ {φ : Y → A} {a b : ℝ},
    Lifts φ → (∀ y, φ y ≠ 0 → Price a y) → Price b φ →
    ∀ t, Price (2 * a + b) (logScaled t φ)

  /- Covariance, commutation. -/
  logPair_orth : ∀ [Zoom], ∀shape A S, ∀ {φ : Y → A} {e : Y → Y},
    IntegrableZ φ volumeZ → KOrth e → logPair (fun y => φ (e y)) = logPair φ

  logPair_scale : ∀ [Zoom], ∀shape A S, ∀ {φ : Y → A} {t : K},
    IntegrableZ φ volumeZ → t ≠ 0 →
    t ^ 2 • logPair (fun y => φ (t • y)) =
      logPair φ - K.log t • ∫ᶻ y, φ y

  logScaled_eq : ∀ [Zoom], ∀shape A S, ∀ {φ : Y → A} {t : K},
    IntegrableZ φ volumeZ → t ≠ 0 → ∀ x,
    logScaled t φ x = logPotential φ (t⁻¹ • x) + K.log t • ∫ᶻ y, φ y

  integralZ_logPair : ∀ [Zoom], ∀shape A S, ∀ {α U : Type} [Reps α U]
    {μ : MeasureZ α} [μ.Local] {φ : α → Y → A},
    LiftsOn (Function.uncurry φ) (μ.set ×ˢ Set.univ) →
    SupportZ (Function.uncurry φ) (μ.set ×ˢ Set.univ) →
    (∫ᶻ a, logPair (φ a) ∂μ) = logPair (fun y => ∫ᶻ a, φ a y ∂μ)

  integralZ_mul_logPotential : ∀ [Zoom] {φ ψ : Y → KC},
    IntegrableZ φ volumeZ → IntegrableZ ψ volumeZ →
    (∫ᶻ x, φ x * logPotential ψ x) =
    logPair (fun y => ∫ᶻ x, φ x * ψ (x - y))

  integralZ_mul_logPotential_swap : ∀ [Zoom] {φ ψ : Y → KC},
    IntegrableZ φ volumeZ → IntegrableZ ψ volumeZ →
    (∫ᶻ x, φ x * logPotential ψ x) = ∫ᶻ x, ψ x * logPotential φ x

  /- Regularity in parameters. For lifts we need support control,
  for arcs we don't. -/
  liftsOn_logPair : ∀ [Zoom], ∀shape A S, ∀ {α U : Type} [Reps α U]
    {φ : α → Y → A} {s : Set α} {p : ℝ},
    LiftsOn (Function.uncurry φ) (s ×ˢ Set.univ) →
    (∀ a ∈ s, ∀ y, φ a y ≠ 0 → Price p y) →
    LiftsOn (fun a => logPair (φ a)) s

  liftsOn_logPair_radius : ∀ [Zoom], ∀shape A S, ∀ {α U : Type} [Reps α U]
    {φ : α → Y → A} {s : Set α} {R : α → K},
    LiftsOn (Function.uncurry φ) (s ×ˢ Set.univ) →
    LiftsOn R s → (∀ a ∈ s, ∀ y, φ a y ≠ 0 → knorm y ≤ R a) →
    LiftsOn (fun a => logPair (φ a)) s

  arc_logPair : ∀ [Zoom], ∀shape A S, ∀ {φ : K → Y → A},
    Arc φ → (∀ t ∈ delta, IntegrableZ (φ t) volumeZ) →
    Arc (fun t => logPair (φ t))

  hasDifZ_logPair_arc : ∀ [Zoom], ∀shape A S, ∀ {φ : K → Y → A} {t : K},
    Arc φ → (∀ t ∈ delta, IntegrableZ (φ t) volumeZ) →
    t ∈ delta → ∀ v,
    HasDifZ (fun s => logPair (φ s)) t v
      (logPair fun y => difZ (fun s => φ s y) t v)

  lifts_logPotential : ∀ [Zoom], ∀shape A S, ∀ {φ : Y → A},
    IntegrableZ φ volumeZ → Lifts (logPotential φ)

  hol_logPotential : ∀ [Zoom], ∀shape A S, ∀ {φ : Y → A} {p q : ℝ},
    PhaseBand p q φ → ∀ x, Hol (logPotential φ) (disc q x)

  /- Green identities. -/
  hasDifZ_logPotential : ∀ [Zoom], ∀shape A S, ∀ {φ : Y → A},
    SoftZ φ → ∀ x v,
    HasDifZ (logPotential φ) x v (logPotential (fun y => difZ φ y v) x)

  gradPair_green : ∀ [Zoom], ∀shape A S, ∀ {φ : Y → A},
    SoftZ φ →
    (∑ i, gradPair (yAxis i) (fun y => difZ φ y (yAxis i))) = -((2 * K.pi) • φ 0)

  gradPair_dot : ∀ [Zoom], ∀shape A S, ∀ {φ : Y → A},
    SoftZ φ →
    (∑ i, gradPair (yAxis i) (fun y => y i • φ y)) = ∫ᶻ y, φ y

  lap_logPotential : ∀ [Zoom], ∀shape A S, ∀ {φ : Y → A},
    SoftZ φ → ∀ x,
    (∑ i, difZ (fun y => difZ (logPotential φ) y (yAxis i)) x (yAxis i)) =
      (2 * K.pi) • φ x

  gradPair_rotate : ∀ [Zoom], ∀shape A S, ∀ {φ : Y → A},
    SoftZ φ → ∀ i j,
    gradPair (yAxis i) (fun y => y j • φ y) =
      gradPair (yAxis j) (fun y => y i • φ y)

export PolarTheory (
  volumeZ_polar volumeZ_radial logPair_radial gradPair_radial regPair_error price_regPair_error
  convs_logPair logPair_eq_integral logPair_far price_logPair price_logPotential price_logScaled
  logPair_orth logPair_scale logScaled_eq integralZ_logPair integralZ_mul_logPotential
  integralZ_mul_logPotential_swap liftsOn_logPair liftsOn_logPair_radius arc_logPair
  hasDifZ_logPair_arc lifts_logPotential hol_logPotential hasDifZ_logPotential gradPair_green
  gradPair_dot lap_logPotential gradPair_rotate)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
