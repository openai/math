module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WaveBud
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeTotal

/-!
# Through-interaction fields

Vocabulary for the reflecting proof (ADS, station mechanics).
For the interaction between two distinct sites, one needs through dipole order.
Bundle the three types of through data (monopole; time and impact dipoles)
as a `Trio`. Use this both for data and for coefficients in the interaction
energy. Pair the two with the probability area measure.

* `Trio.pair`, `act` (active rotation), `rTurn` (generator).
* `Trio.Good` (parity and bandwidth).
* `budTrio` (moments).
* `Trio.bend` (operator with these coefficients).
* `Trio.share` (interaction coefficients coming from a partner site).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix

section
variable [Zoom]

/-- Through data (or coefficients). Impact is a vector, in Cartesian components. -/
abbrev Trio := KS2 → K × K × (Fin 3 → K)

namespace Trio

def first (Y : Trio) (n : KS2) : K := (Y n).1
def second (Y : Trio) (n : KS2) : K := (Y n).2.1
def third (Y : Trio) (n : KS2) : Fin 3 → K := (Y n).2.2

def mk (ρ T : KS2 → K) (J : KS2 → Fin 3 → K) : Trio := fun n => (ρ n, T n, J n)

/-- A field coupling only to the angular energy density. -/
def scalar (f : KS2 → K) : Trio := mk f 0 0

def act (r : KS3) (Y : Trio) : Trio :=
  let pull := KS2.rotate r⁻¹
  mk (Y.first ∘ pull) (Y.second ∘ pull) (fun n => KS3.rotate r *ᵥ Y.third (pull n))

/-- Infinitesimal active rotation, including rotation of the vector index. -/
def rTurn (a : Fin 3 → K) (Y : Trio) : Trio :=
  mk
    (fun n => -∑ i, a i * kRderiv i Y.first n)
    (fun n => -∑ i, a i * kRderiv i Y.second n)
    (fun n => cross3 a (Y.third n) -
      ∑ i, a i • (fun j => kRderiv i (fun x => Y.third x j) n))

def pair (Y Z : Trio) : K :=
  ∫ᶻ n, Y.first n * Z.first n + Y.second n * Z.second n + Y.third n ⬝ᵥ Z.third n ∂kProb2

/-- Joint liftability with parameters. -/
abbrev Joint {P R : Type} [Reps P R] (Y : P → Trio) (U : Set P) : Prop :=
  LiftsOn (fun p : P × KS2 => Y p.1 p.2) {p | p.1 ∈ U}

/-- Bandwidth and parity. -/
structure Good (p : ℝ) (Y : Trio) : Prop where
  first : EvenZ p Y.first
  second : EvenZ p Y.second
  odd (n : KS2) : Y.third (-n) = -Y.third n
  third : RegularZ p Y.third Set.univ

def Tangent (Y : Trio) : Prop := ∀ n : KS2, n.1 ⬝ᵥ Y.third n = 0

def integral {P : Type} (μ : MeasureZ P) (Y : P → Trio) : Trio :=
  fun n => ∫ᶻ x, Y x n ∂μ

/-- Coefficients at a base site due to the data at a partner.
`τ` is base through time minus partner through time;
`u` is base time scale and `v` partner time scale (for converting dipoles).
Use `u = v = 0` to omit all dipoles. -/
def share [Through] (τ u v : K) (Z : Trio) : Trio :=
  mk (Through.total τ Z.first + v • Through.dipAdj (-τ) Z.second Z.third)
     (u • Through.totalTime τ Z.first)
     (u • KS2.grad (Through.impact τ Z.first))

/-- Packet operator. -/
def applyRad (Y : Trio) (x : Rad) : Rad :=
  Pack.mADens (fun n => Y.first n) x +
    Pack.mATime (fun n => Y.second n) x +
    Pack.mAImpact (fun n i => Y.third n i) x

/-! ### Elementary API -/

section Components

variable (Y Z : Trio) (a : K) (ρ T : KS2 → K) (J : KS2 → Fin 3 → K)

@[simp] theorem zero_first : (0 : Trio).first = 0 := rfl
@[simp] theorem add_first : (Y + Z).first = Y.first + Z.first := rfl
@[simp] theorem sub_first : (Y - Z).first = Y.first - Z.first := rfl
@[simp] theorem neg_first : (-Y).first = -Y.first := rfl
@[simp] theorem smul_first : (a • Y).first = a • Y.first := rfl
@[simp] theorem mk_first : (mk ρ T J).first = ρ := rfl
@[simp] theorem scalar_first : (scalar ρ).first = ρ := rfl

@[simp] theorem zero_second : (0 : Trio).second = 0 := rfl
@[simp] theorem add_second : (Y + Z).second = Y.second + Z.second := rfl
@[simp] theorem sub_second : (Y - Z).second = Y.second - Z.second := rfl
@[simp] theorem neg_second : (-Y).second = -Y.second := rfl
@[simp] theorem smul_second : (a • Y).second = a • Y.second := rfl
@[simp] theorem mk_second : (mk ρ T J).second = T := rfl
@[simp] theorem scalar_second : (scalar ρ).second = 0 := rfl

@[simp] theorem zero_third : (0 : Trio).third = 0 := rfl
@[simp] theorem add_third : (Y + Z).third = Y.third + Z.third := rfl
@[simp] theorem sub_third : (Y - Z).third = Y.third - Z.third := rfl
@[simp] theorem neg_third : (-Y).third = -Y.third := rfl
@[simp] theorem smul_third : (a • Y).third = a • Y.third := rfl
@[simp] theorem mk_third : (mk ρ T J).third = J := rfl
@[simp] theorem scalar_third : (scalar ρ).third = 0 := rfl

end Components

theorem ext {Y Z : Trio} (h₁ : Y.first = Z.first) (h₂ : Y.second = Z.second)
    (h₃ : Y.third = Z.third) : Y = Z :=
  funext fun _ => Prod.ext (congrFun h₁ _) (Prod.ext (congrFun h₂ _) (congrFun h₃ _))

theorem price_iff {p : ℝ} {Y : Trio} :
    Price p Y ↔ Price p Y.first ∧ Price p Y.second ∧ Price p Y.third :=
  ⟨fun h => ⟨fun n => (h n).1, fun n => (h n).2.1, fun n => (h n).2.2⟩,
    fun h n => ⟨h.1 n, h.2.1 n, h.2.2 n⟩⟩

theorem arc_iff {Y : K → Trio} :
    Arc Y ↔ Arc (fun t => (Y t).first) ∧ Arc (fun t => (Y t).second) ∧
      Arc (fun t => (Y t).third) :=
  ⟨fun h => ⟨fun n => (h n).1, fun n => (h n).2.1, fun n => (h n).2.2⟩,
    fun h n => ⟨h.1 n, h.2.1 n, h.2.2 n⟩⟩

section

variable {p q : ℝ} {Y : Trio}

theorem Good.reg (h : Y.Good p) : RegularZ p Y Set.univ :=
  h.first.reg.pair (h.second.reg.pair h.third)

theorem Good.weaken (h : Y.Good p) (hp : p ≤ q) : Y.Good q :=
  ⟨h.first.weaken hp, h.second.weaken hp, h.odd, h.third.weaken hp⟩

theorem Good.lifts (h : Y.Good p) : Lifts Y := h.reg.liftsOn

theorem good_scalar {f : KS2 → K} (h : EvenZ p f) : (scalar f).Good p :=
  ⟨h, ⟨fun _ => rfl, .const _⟩, fun _ => neg_zero.symm, .const _⟩

theorem Good.zero : (0 : Trio).Good p :=
  good_scalar (f := 0) ⟨fun _ => rfl, .const _⟩

end

section Integral

variable {P : Type} (μ : MeasureZ P) (Y Z : P → Trio)

theorem integral_first (n : KS2) :
    (integral μ Y).first n = ∫ᶻ x, (Y x).first n ∂μ := fst_integralZ ..

theorem integral_second (n : KS2) :
    (integral μ Y).second n = ∫ᶻ x, (Y x).second n ∂μ := by
  unfold second integral
  rw [snd_integralZ, fst_integralZ]

theorem integral_third (n : KS2) :
    (integral μ Y).third n = ∫ᶻ x, (Y x).third n ∂μ := by
  unfold third integral
  rw [snd_integralZ, snd_integralZ]

theorem integral_add :
    integral μ (fun x => Y x + Z x) = integral μ Y + integral μ Z :=
  funext fun _ => integralZ_add ..

theorem integral_sub :
    integral μ (fun x => Y x - Z x) = integral μ Y - integral μ Z :=
  funext fun _ => integralZ_sub ..

theorem integral_smul (a : K) :
    integral μ (fun x => a • Y x) = a • integral μ Y :=
  funext fun _ => integralZ_smul ..

@[simp] theorem integral_zero : integral μ (fun _ => 0) = 0 :=
  funext fun _ => integralZ_zero _

end Integral

variable (X Y Z : Trio) (a : K) (f : KS2 → K)

theorem pair_comm : Y.pair Z = Z.pair Y :=
  integralZ_congr' fun _ _ => by rw [mul_comm, mul_comm (Y.second _), dotProduct_comm]

theorem add_pair : (X + Y).pair Z = X.pair Z + Y.pair Z := by
  unfold pair
  rw [← integralZ_add]
  refine integralZ_congr' fun _ _ => ?_
  simp only [add_first, add_second, add_third, Pi.add_apply, add_dotProduct, add_mul]
  abel

theorem pair_add : X.pair (Y + Z) = X.pair Y + X.pair Z := by
  rw [pair_comm, add_pair, pair_comm Y, pair_comm Z]

theorem smul_pair : (a • Y).pair Z = a * Y.pair Z := by
  unfold pair
  rw [← integralZ_const_mul]
  refine integralZ_congr' fun _ _ => ?_
  simp only [smul_first, smul_second, smul_third, Pi.smul_apply, smul_dotProduct, smul_eq_mul,
    mul_add, mul_assoc]

theorem pair_smul : Y.pair (a • Z) = a * Y.pair Z := by
  rw [pair_comm, smul_pair, pair_comm]

theorem scalar_pair : (scalar f).pair Y = ∫ᶻ n, f n * Y.first n ∂kProb2 := by
  simp [pair]

@[simp] theorem zero_pair : pair 0 Y = 0 := by
  simp [pair]

@[simp] theorem pair_zero : Y.pair 0 = 0 := by rw [pair_comm, zero_pair]

@[simp] theorem neg_pair : (-Y).pair Z = -Y.pair Z := by
  simpa using smul_pair Y Z (-1)

@[simp] theorem pair_neg : Y.pair (-Z) = -Y.pair Z := by
  rw [pair_comm, neg_pair, pair_comm Z]

theorem sub_pair : (X - Y).pair Z = X.pair Z - Y.pair Z := by
  simp only [sub_eq_add_neg, add_pair, neg_pair]

theorem pair_sub : X.pair (Y - Z) = X.pair Y - X.pair Z := by
  simp only [sub_eq_add_neg, pair_add, pair_neg]

end Trio
end

variable [Request] [Design] [Block] [Loom]

/-! ## The data, and operator with given coefficients -/

def budTrio (lam : K) (X : Sheaf) : Trio :=
  Trio.mk (budρ lam X) (budTime lam X) (budImpact lam X)

def Trio.bend (Y : Trio) (X : Sheaf) : Sheaf :=
  fun w => Y.applyRad (X w)

section

variable (lam : K) (X : Sheaf)

@[simp] theorem budTrio_first : (budTrio lam X).first = budρ lam X := rfl
@[simp] theorem budTrio_second : (budTrio lam X).second = budTime lam X := rfl
@[simp] theorem budTrio_third : (budTrio lam X).third = budImpact lam X := rfl

end

/-! ## Other single-cell operators -/

namespace Sheaf

/-- Angular momentum term plus color-phase term in the detuning.
Self-adjoint convention; the detuning generator on a bank uses a
time term plus i times this operator. -/
def detune (Ω : Fin 3 → K) (ν : Word) (X : Sheaf) : Sheaf :=
  fun w => Pack.rang Ω (X w) + (w ⬝ᵥ ν) • X w

/-- Retardation in cell time. -/
def shift (t : K) (X : Sheaf) : Sheaf :=
  fun w => Pack.rshift t (X w)

end Sheaf

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
