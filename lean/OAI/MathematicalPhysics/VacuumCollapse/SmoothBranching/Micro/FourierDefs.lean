module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoords
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Fourier infrastructure for microlocal analysis

We work on the unit-periodic torus in any fixed dimension.
Indices `k : Λ n` are integer frequencies; the associated angular frequency is
`freq k = 2πk`. Physical functions are represented on the universal cover.
Distributional objects are usually represented directly by Fourier coefficients,
in `Arr (Λ n)` (scalar) or `FSeq n I` (with fiber `I → ℂ`, typically `[Fintype I]`).

To avoid domains in operator algebra, we extend operators linearly to **all**
arrays (`Op`). Their action will matter only on weighted square-summable inputs.
For instance, `liftK` extends matrix-vector multiplication, agreeing with the
usual product whenever the defining row sum converges absolutely. Estimates
then live at the level of closed weighted balls (`Ball`, `Bd`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro

set_option autoImplicit false

public section

noncomputable section

open MeasureTheory
open scoped ComplexConjugate

variable {I J K L : Type} {n : ℕ}

abbrev Arr (I : Type) := I → ℂ
abbrev Op (I J : Type) := Arr I →ₗ[ℂ] Arr J

/-! ## Hamel extensions -/

private theorem exists_extend_conj (P : Arr I → Prop) (f : Arr I → ℂ)
    (zero : P 0)
    (add : ∀ x y, P x → P y → P (x + y) ∧ f (x + y) = f x + f y)
    (smul : ∀ c : ℂ, ∀ x, P x → P (c • x) ∧ f (c • x) = c • f x)
    (hstar : ∀ x, P x → P (star x) ∧ f (star x) = star (f x)) :
    ∃ g : Arr I →ₗ[ℂ] ℂ, (∀ x, P x → g x = f x) ∧ ∀ x, g (star x) = star (g x) := by
  let V : Submodule ℂ (Arr I) := {
    carrier := {x | P x}
    zero_mem' := zero
    add_mem' := fun hx hy => (add _ _ hx hy).1
    smul_mem' := fun c _ hx => (smul c _ hx).1
  }
  let l : V →ₗ[ℂ] ℂ := {
    toFun := fun x => f x
    map_add' := fun x y => (add x y x.2 y.2).2
    map_smul' := fun c x => (smul c x x.2).2
  }
  obtain ⟨g, hg⟩ := l.exists_extend
  have h (x) (hx : P x) : g x = f x := DFunLike.congr_fun hg ⟨x, hx⟩
  let u : Arr I →ₗ[ℂ] ℂ := {
    toFun := fun x => (g x + star (g (star x))) / 2
    map_add' := by
      intro x y
      rw [star_add, map_add, map_add, star_add]
      ring
    map_smul' := by
      intro c x
      rw [star_smul, map_smul, map_smul, star_smul, star_star,
        ← smul_add, smul_eq_mul, mul_div_assoc]
      rfl
  }
  refine ⟨u, ?_, ?_⟩
  · intro x hx
    change (g x + star (g (star x))) / 2 = _
    rw [h x hx, h _ (hstar x hx).1, (hstar x hx).2, star_star]
    ring
  · intro x
    change (g (star x) + star (g (star (star x)))) / 2 = star ((g x + star (g (star x))) / 2)
    simp [add_comm]

private theorem sum_exists (I : Type) :
    ∃ g : Arr I →ₗ[ℂ] ℂ, (∀ x, Summable x → g x = ∑' i, x i) ∧
      ∀ x, g (star x) = star (g x) :=
  exists_extend_conj _ _ summable_zero
    (fun _ _ hx hy => ⟨hx.add hy, hx.tsum_add hy⟩)
    (fun c _ hx => ⟨hx.const_smul c, hx.tsum_const_smul c⟩)
    (fun _ hx => ⟨hx.star, tsum_star.symm⟩)

/-- Linear extension of summation. -/
def hsum : Arr I →ₗ[ℂ] ℂ := (sum_exists I).choose

theorem hsum_eq {x : Arr I} (hx : Summable x) : hsum x = ∑' i, x i :=
  (sum_exists I).choose_spec.1 x hx

theorem hsum_star (x : Arr I) : hsum (star x) = star (hsum x) :=
  (sum_exists I).choose_spec.2 x

section
variable [MeasurableSpace I] (μ : Measure I)

private theorem integral_exists :
    ∃ g : Arr I →ₗ[ℂ] ℂ, (∀ x, Integrable x μ → g x = ∫ i, x i ∂μ) ∧
      ∀ x, g (star x) = star (g x) :=
  exists_extend_conj _ _ (integrable_zero ..)
    (fun _ _ hx hy => ⟨hx.add hy, integral_add hx hy⟩)
    (fun c _ hx => ⟨hx.smul c, integral_smul c _⟩)
    (fun _ hx => ⟨Complex.conjCLE.toContinuousLinearMap.integrable_comp hx, integral_conj⟩)

/-- Linear extension of integration against `μ`. -/
def hintegral : Arr I →ₗ[ℂ] ℂ := (integral_exists μ).choose

theorem hintegral_eq {x : Arr I} (hx : Integrable x μ) :
    hintegral μ x = ∫ i, x i ∂μ :=
  (integral_exists μ).choose_spec.1 x hx

theorem hintegral_star (x : Arr I) :
    hintegral μ (star x) = star (hintegral μ x) :=
  (integral_exists μ).choose_spec.2 x
end

@[expose] section

/-! ## Operators -/

/-- Fourier-side pairing (sesquilinear, conjugate-linear in the first argument). -/
def pair (x y : Arr I) : ℂ :=
  hsum fun i => conj (x i) * y i

def unit (i : I) : Arr I := Set.indicator {i} (fun _ => 1)

/-- Finite support. -/
def FinSupp (x : Arr I) : Prop := (Function.support x).Finite

/-- Matrix coefficient (output index first). -/
def mat (T : Op I J) (j : J) (i : I) : ℂ := T (unit i) j

/-- The operator gives matrix-vector multiplication wherever the row sum exists. -/
def Produces (T : Op I J) (M : J → I → ℂ) : Prop :=
  ∀ j x z, HasSum (fun i => M j i * x i) z → T x j = z

/-- Diagonal multiplier. -/
def diagOp : (I → ℂ) →ₗ[ℂ] Op I I :=
  LinearMap.mul ℂ _

/-- Coordinate projector. -/
def projOp (s : Set I) : Op I I :=
  diagOp (s.indicator fun _ => 1)

/-- Matrix-vector multiplication using linear functional `g` to sum. -/
def liftWith (g : Arr I →ₗ[ℂ] ℂ) : (J → I → ℂ) →ₗ[ℂ] Op I J where
  toFun M := LinearMap.pi fun j => g ∘ₗ diagOp (M j)
  map_add' M N := by
    ext x j
    change g ((M j + N j) * x) = g (M j * x) + g (N j * x)
    rw [add_mul, map_add]
  map_smul' c M := by
    ext x j
    change g ((c • M j) * x) = c • g (M j * x)
    rw [smul_mul_assoc, map_smul]

/-- Matrix-vector multiplication using `hsum`. -/
def liftK : (J → I → ℂ) →ₗ[ℂ] Op I J := liftWith hsum

/-- Adjoint on the level of matrix coefficients. -/
def adj (T : Op I J) : Op J I :=
  liftK fun i j => conj (mat T j i)

def reindexOp (f : J → I) : Op I J where
  toFun x j := x (f j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-! ### Block operators -/

/-- Extract one fiber component. -/
def pr (i : I) : Op (K × I) K :=
  reindexOp fun k => (k, i)

/-- Include as a single fiber component. -/
def inj (i : I) : Op K (K × I) :=
  diagOp (fun p => unit i p.2) ∘ₗ reindexOp Prod.fst

def entry (T : Op (K × I) (L × J)) (j : J) (i : I) : Op K L :=
  pr j ∘ₗ T ∘ₗ inj i

/-- Operator with prescribed blocks. -/
def block [Fintype I] :
    (J → I → Op K L) →ₗ[ℂ] Op (K × I) (L × J) where
  toFun T := {
    toFun := fun x p => ∑ i, T p.2 i (pr i x) p.1
    map_add' := fun x y => funext fun p => by
      simp only [map_add, Pi.add_apply, Finset.sum_add_distrib]
    map_smul' := fun c x => funext fun p => by
      simp only [map_smul, Pi.smul_apply, ← Finset.smul_sum, RingHom.id_apply]
  }
  map_add' T U := by
    apply LinearMap.ext
    intro x; funext p
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply,
      Finset.sum_add_distrib]
  map_smul' c T := by
    apply LinearMap.ext
    intro x; funext p
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
      ← Finset.smul_sum, RingHom.id_apply]

/-- Matrix multiplier (diagonal in the `K` index). -/
def mmulOp [Fintype I] :
    (K → Matrix J I ℂ) →ₗ[ℂ] Op (K × I) (K × J) :=
  block ∘ₗ LinearMap.pi fun j => LinearMap.pi fun i => diagOp ∘ₗ {
    toFun := fun M k => M k j i
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }

/-! ## Weighted estimates -/

/-- A strictly positive weight. -/
@[ext]
structure Wt (I : Type) where
  val : I → ℝ
  pos' (i) : 0 < val i

instance : CoeFun (Wt I) (fun _ => I → ℝ) := ⟨Wt.val⟩

theorem Wt.pos (w : Wt I) (i) : 0 < w i := w.pos' i

instance : One (Wt I) := ⟨⟨fun _ => 1, fun _ => one_pos⟩⟩
instance : Mul (Wt I) := ⟨fun w z => ⟨fun i => w i * z i, fun i => mul_pos (w.pos i) (z.pos i)⟩⟩
instance : Inv (Wt I) := ⟨fun w => ⟨fun i => (w i)⁻¹, fun i => inv_pos.mpr (w.pos i)⟩⟩
instance : Div (Wt I) := ⟨fun w z => ⟨fun i => w i / z i, fun i => div_pos (w.pos i) (z.pos i)⟩⟩

def Wt.pull (w : Wt I) (f : J → I) : Wt J := ⟨fun j => w (f j), fun _ => w.pos _⟩

def Wt.fiber (w : Wt K) : Wt (K × I) := w.pull Prod.fst

/-- Weighted closed ball, tested by finite sums. -/
structure Ball (w : Wt I) (x : Arr I) (r : ℝ) : Prop where
  nonneg : 0 ≤ r
  bound (s : Finset I) : ∑ i ∈ s, (w i * ‖x i‖) ^ 2 ≤ r ^ 2

def Fits (w : Wt I) (x : Arr I) : Prop := ∃ r, Ball w x r

/-- `T` maps weight `w` into weight `z`, with operator norm ≤ `c`. -/
structure Bd (w : Wt I) (z : Wt J) (T : Op I J) (c : ℝ) : Prop where
  nonneg : 0 ≤ c
  ap {x : Arr I} {r : ℝ} : Ball w x r → Ball z (T x) (c * r)

def Maps (w : Wt I) (z : Wt J) (T : Op I J) : Prop := ∃ c, Bd w z T c

def weightOp (w : Wt I) : Op I I := diagOp fun i => ↑(w i)

/-- Pairing giving the energy at weight `w`. -/
def wpair (w : Wt I) (x y : Arr I) : ℂ :=
  pair (weightOp w x) (weightOp w y)

open Filter Topology in
/-- Criterion for compact weighted embedding. -/
def CompactWt (w z : Wt I) : Prop :=
  Tendsto (fun i => z i / w i) cofinite (𝓝 0)

/-! ## Frequency conventions -/

abbrev Λ (n : ℕ) := Fin n → ℤ

def grid (k : Λ n) : V n := fun i => k i

def freq (k : Λ n) : V n := fun i => 2 * Real.pi * k i

/-- Japanese bracket. -/
def brk [Fintype I] (x : I → ℝ) : ℝ :=
  Real.sqrt (1 + ∑ i, (x i) ^ 2)

theorem brk_pos [Fintype I] (x : I → ℝ) : 0 < brk x := by
  unfold brk
  positivity

def sob (s : ℝ) : Wt (Λ n) :=
  ⟨fun k => brk (freq k) ^ s, fun _ => Real.rpow_pos_of_pos (brk_pos _) _⟩

/-- Same Sobolev weight for every fiber component. -/
abbrev vsob (s : ℝ) : Wt (Λ n × I) := (sob s).fiber

abbrev FSeq (n : ℕ) (I : Type) := Arr (Λ n × I)
abbrev FOp (n : ℕ) (I J : Type) := Op (Λ n × I) (Λ n × J)

/-- Summation, symmetrized under frequency reflection. -/
def freqSum : Arr (Λ n) →ₗ[ℂ] ℂ :=
  (2 : ℂ)⁻¹ • (hsum + hsum ∘ₗ reindexOp Neg.neg)

/-! ## Fourier transform on the torus -/

/-- Periodic (period one in each coordinate). -/
def TPer {E : Type*} (f : V n → E) : Prop :=
  ∀ x (k : Λ n), f (x + grid k) = f x

def tvol : Measure (V n) := volume.restrict (Set.Icc 0 1)

def cis (t : ℝ) : ℂ := Complex.exp (Complex.I * t)

def osc (k : Λ n) (x : V n) : ℂ := cis (freq k ⬝ᵥ x)

/-- Fourier coefficients, extended linearly. -/
def analyze : (V n → ℂ) →ₗ[ℂ] Arr (Λ n) :=
  LinearMap.pi fun k => hintegral tvol ∘ₗ diagOp (osc (-k))

/-- Synthesis, extended linearly. -/
def synth : Arr (Λ n) →ₗ[ℂ] (V n → ℂ) :=
  LinearMap.pi fun x => freqSum ∘ₗ diagOp (fun k => osc k x)

def vanalyze : (V n → I → ℂ) →ₗ[ℂ] FSeq n I :=
  LinearMap.pi fun p => LinearMap.proj p.1 ∘ₗ analyze ∘ₗ {
    toFun := fun f x => f x p.2
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }

def vsynth : FSeq n I →ₗ[ℂ] (V n → I → ℂ) :=
  LinearMap.pi fun x => LinearMap.pi fun i =>
    LinearMap.proj x ∘ₗ synth ∘ₗ pr i

def manalyze : (V n → Matrix J I ℂ) →ₗ[ℂ] (Λ n → Matrix J I ℂ) where
  toFun f k := Matrix.of fun j i => analyze (fun x => f x j i) k
  map_add' f g := by
    funext k
    ext j i
    exact congrFun (map_add analyze (fun x => f x j i) (fun x => g x j i)) k
  map_smul' c f := by
    funext k
    ext j i
    exact congrFun (map_smul analyze c (fun x => f x j i)) k

/-- Reality involution, corresponding to pointwise complex conjugation. -/
def flipConj : Arr (Λ n) →ₗ[ℝ] Arr (Λ n) where
  toFun x k := conj (x (-k))
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' _ _ := funext fun _ => by simp

def vflipConj : FSeq n I →ₗ[ℝ] FSeq n I where
  toFun x p := conj (x (-p.1, p.2))
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' _ _ := funext fun _ => by simp

/-- Weighted Sobolev ball for continuous periodic functions into a real
normed space. Uses all real scalar projections (like `PDE.HBall`, which it
generalizes to any dimension and weight). -/
structure TorBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : Wt (Λ n)) (f : V n → E) (r : ℝ) : Prop where
  per : TPer f
  continuous : Continuous f
  nonneg : 0 ≤ r
  bound (L : E →L[ℝ] ℝ) : Ball w (analyze fun x => ↑(L (f x))) (‖L‖ * r)

/-! ## Operators in Fourier space -/

def scalarK : (Λ n → Λ n → ℂ) →ₗ[ℂ] Op (Λ n) (Λ n) := liftWith freqSum

/-- Frequency kernel, matrix-valued (output index first). -/
def matK [Fintype I] :
    (Λ n → Λ n → Matrix J I ℂ) →ₗ[ℂ] FOp n I J :=
  block ∘ₗ LinearMap.pi fun j => LinearMap.pi fun i => scalarK ∘ₗ {
    toFun := fun M k l => M k l j i
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }

/-- Frequency convolution, using `freqSum`. -/
def convOp : Arr (Λ n) →ₗ[ℂ] Op (Λ n) (Λ n) :=
  scalarK ∘ₗ {
    toFun := fun a k l => a (k - l)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }

/-- Multiplication by a scalar coefficient. -/
def mulOp : (V n → ℂ) →ₗ[ℂ] Op (Λ n) (Λ n) :=
  convOp ∘ₗ analyze

/-- Multiplication by a matrix coefficient. -/
def vmulOp [Fintype I] :
    (V n → Matrix J I ℂ) →ₗ[ℂ] FOp n I J :=
  matK ∘ₗ {
    toFun := fun a k l => a (k - l)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  } ∘ₗ manalyze

/-- Differentiation in coordinate `i`. -/
def diffOp (i : Fin n) : Op (Λ n) (Λ n) :=
  diagOp fun k => Complex.I * freq k i

def vdiffOp (i : Fin n) : FOp n I I :=
  diagOp fun p => Complex.I * freq p.1 i

/-! ### Interface at irreducibility cuts -/

theorem pair_def (x y : Arr I) : pair x y = hsum (fun i => conj (x i) * y i) := rfl

theorem liftWith_apply (g : Arr I →ₗ[ℂ] ℂ) (M : J → I → ℂ) (x : Arr I) (j) :
    liftWith g M x j = g (fun i => M j i * x i) := rfl

theorem block_apply [Fintype I] (T : J → I → Op K L) (x : Arr (K × I)) (p) :
    block T x p = ∑ i, T p.2 i (pr i x) p.1 := rfl

theorem analyze_def (f : V n → ℂ) (k) :
    analyze f k = hintegral tvol (fun x => osc (-k) x * f x) := rfl

theorem synth_def (a : Arr (Λ n)) (x) :
    synth a x = freqSum (fun k => osc k x * a k) := rfl

attribute [irreducible] pair liftWith block analyze synth

/-! ## Euclidean Fourier transform -/

section
variable [Fintype I] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def ft (f : (I → ℝ) → E) (ξ : I → ℝ) : E :=
  ∫ x, cis (-(ξ ⬝ᵥ x)) • f x

def ift (a : (I → ℝ) → E) (x : I → ℝ) : E :=
  ((2 * Real.pi) ^ Fintype.card I)⁻¹ •
    ∫ ξ, cis (ξ ⬝ᵥ x) • a ξ
end

def periodSum {E : Type*} [NormedAddCommGroup E] (f : V n → E) (x : V n) : E :=
  ∑' k : Λ n, f (x + grid k)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro
