module

import OAI.Analysis.AsymptoticField.Representatives
public import Mathlib.Topology.MetricSpace.Ultra.Pi
public import Mathlib.Data.Fintype.Vector
public import OAI.Analysis.AsymptoticField.Array
public import OAI.Analysis.AsymptoticField.Vector
public import OAI.Analysis.AsymptoticField.Point
public import OAI.Analysis.AsymptoticField.NearlyInternalFunctions
public import OAI.Analysis.AsymptoticField.AnalyticDisc.Basic


open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace StableCascade.MaterialKernel

open Analysis.AsymptoticField Set
open Real (exp)
open scoped FastCol Matrix Matrix.Norms.Elementwise

section
variable [Scale]

/-- Exponents used by the aperture experiment. -/
structure Aperture where
  w : ℝ
  ω : ℝ
  β : ℝ
  d : ℝ
  q : ℝ
  p : ℝ
  w_pos : 0 < w
  w_le : w ≤ ω
  ω_le : 10^12 * ω ≤ β
  β_le : 10^12 * β ≤ d
  d_le : 10^12 * d ≤ q
  q_le : 10^12 * q ≤ p

structure Motion where
  t₀ : 𝓡
  t₁ : 𝓡
  star : 𝓡
  F : 𝓡 → AsymptoticVector3 → AsymptoticVector3
  Y : 𝓡 → AsymptoticVector3 → AsymptoticVector3
  /-- Variation of the clock rate. -/
  clock : 𝓡 → 𝓡

namespace Aperture
variable (a : Aperture)

/-- Region of the motion in label coordinates. -/
def domain : Set AsymptoticVector3 :=
  {x | ‖x‖ ≤ exp (-a.w) ∧ ‖x 1‖ ≤ exp (-a.q - a.β)}

/-- Smaller normal depth where we shall have the infinitesimal observation. -/
def core : Set AsymptoticVector3 :=
  {x | ‖x‖ < exp (-a.w) ∧ ‖x 1‖ ≤ exp (-1000 * a.q)}

end Aperture

/-- Principal kernel. -/
def K₀ (A : AsymptoticMatrix3) (X : AsymptoticVector3) : AsymptoticMatrix3 :=
  let r := clen (A *ᵥ X)
  (3 / r ^ 5) • Matrix.vecMulVec X X - (1 / r ^ 3) • (A⁻¹ * (A⁻¹)ᵀ)

/-- First variation of the principal kernel. -/
def dK₀ (A D : AsymptoticMatrix3) (X : AsymptoticVector3) : AsymptoticMatrix3 :=
  dirDerivWithin univ D (fun B => K₀ B X) A

namespace Motion
variable (m : Motion)

def I : Set 𝓡 := Icc m.t₀ m.t₁

def A (t : 𝓡) (x : AsymptoticVector3) : AsymptoticMatrix3 := jacobianWithin univ (m.F t) x
def dA (t : 𝓡) (x : AsymptoticVector3) : AsymptoticMatrix3 := jacobianWithin univ (m.Y t) x

/-- Variation with relabeling. -/
def Z (v : AsymptoticVector3 → AsymptoticVector3) (t : 𝓡)
    (x : AsymptoticVector3) : AsymptoticVector3 :=
  m.Y t x + m.A t x *ᵥ v x

/-- Variation of `A` with relabeling and determinant correction. -/
def D (v : AsymptoticVector3 → AsymptoticVector3) (t : 𝓡)
    (x : AsymptoticVector3) : AsymptoticMatrix3 :=
  jacobianWithin univ (m.Z v t) x - ((jacobianWithin univ v x).trace / 3) • m.A t x

/-- Infinitesimal metric observation with relabeling and amplitude fee (CO5). -/
def signal (v : AsymptoticVector3 → AsymptoticVector3)
    (h : AsymptoticVector3 → 𝓡) (x X : AsymptoticVector3) : AsymptoticMatrix3 :=
  intervalIntegral m.t₀ m.t₁ fun t =>
    dK₀ (m.A t x) (m.D v t x) X + (h x + m.clock t) • K₀ (m.A t x) X

end Motion

section
variable (a : Aperture) (m : Motion)

structure NullSignal (v : AsymptoticVector3 → AsymptoticVector3)
    (h : AsymptoticVector3 → 𝓡) : Prop where
  reg_v : RegularOn v a.core
  reg_h : RegularOn h a.core
  jet_v : ∀ x ∈ a.core, JetBound {u | ‖u‖ ≤ exp (-1000 * a.q)} v x (exp a.d)
  jet_h : ∀ x ∈ a.core, JetBound {u | ‖u‖ ≤ exp (-1000 * a.q)} h x (exp a.d)
  low : ∀ x ∈ a.core, ‖jacobianWithin univ v x‖ ≤ exp a.d
  signal : ∃ n, ∀ x ∈ a.core, ∀ b, ‖b‖ ≤ exp a.ω →
    TateApprox n (exp (-1.19 * a.p)) (fun q => m.signal v h x ![-b, 1, q])

/-- Margin for geometric rates; much smaller than the exponents separating probe depths. -/
def Aperture.α : ℝ := a.β / 10^8

def Aperture.dirs (k : ℝ) : Set AsymptoticVector3 :=
  {u | ‖u‖ ≤ exp (-a.α) ∧ ‖u 1‖ ≤ exp (-k - a.α)}

/-- Geometric controls when the exponent of the normal stretch is `k`. -/
structure Stretch (t : 𝓡) (k : ℝ) : Prop where
  nonneg : 0 ≤ k
  le : k ≤ a.q
  jet_F : ∀ x ∈ a.domain, JetBound (a.dirs k) (m.F t) x (exp a.α)
  jet_Y : ∀ x ∈ a.domain, JetBound (a.dirs k) (m.Y t) x (exp (k + a.d / 10^4))
  normal : ∀ x ∈ a.domain, ∀ y ∈ a.domain,
    exp (k - a.α) * ‖x 1 - y 1‖ ≤ ‖m.F t x - m.F t y‖
  third : ∀ x ∈ a.domain, ∀ y ∈ a.domain,
    exp (-a.α) * ‖x 2 - y 2‖ ≤ ‖m.F t x - m.F t y‖

/-- The motion is globally smoothly extended for convenience;
bounds and volume conditions are local. Time smoothness here avoids
a separate joint calculus and is suitable for regularized variations.
We use no bound for time derivatives of any order. -/
structure Controls : Prop where
  time : m.t₀ < m.t₁
  star : m.star ∈ m.I
  length : ‖m.t₁ - m.t₀‖ ≤ 1
  regular_F : Regular (Function.uncurry m.F)
  regular_Y : Regular (Function.uncurry m.Y)
  regular_clock : Regular m.clock
  clock : ∀ t ∈ m.I, ‖m.clock t‖ ≤ exp (a.d / 10^4)
  det : ∀ t ∈ m.I, ∀ x ∈ a.domain, (m.A t x).det = 1
  tangent : ∀ t ∈ m.I, ∀ x ∈ a.domain, (m.dA t x * (m.A t x)⁻¹).trace = 0
  stretch : ∀ t ∈ m.I, ∃ k, Stretch a m t k

end

/-! ## Elementary aperture geometry -/

section
def box (l s : ℝ) : Set AsymptoticVector3 := {u | ‖u‖ ≤ exp s ∧ ‖u 1‖ ≤ exp l}

def disk (l : ℝ) : Set 𝓡 := {x | ‖x‖ ≤ exp l}

namespace Aperture
omit [Scale]
variable (a : Aperture)

/-- Collected exponent inequalities, suitable as input to the tropical solver. -/
lemma budget :
    1 < exp a.w ∧
    exp a.w ≤ exp a.ω ∧
    exp (10^12 * a.ω) ≤ exp a.β ∧
    exp (10^12 * a.β) ≤ exp a.d ∧
    exp (10^12 * a.d) ≤ exp a.q ∧
    exp (10^12 * a.q) ≤ exp a.p ∧
    exp a.α = exp (a.β / 10^8) :=
  ⟨Real.one_lt_exp_iff.mpr a.w_pos, Real.exp_le_exp.mpr a.w_le,
    Real.exp_le_exp.mpr a.ω_le, Real.exp_le_exp.mpr a.β_le,
    Real.exp_le_exp.mpr a.d_le, Real.exp_le_exp.mpr a.q_le, rfl⟩

lemma ω_pos : 0 < a.ω := a.w_pos.trans_le a.w_le
lemma β_pos : 0 < a.β :=
  (mul_pos (by positivity) a.ω_pos).trans_le a.ω_le
lemma d_pos : 0 < a.d :=
  (mul_pos (by positivity) a.β_pos).trans_le a.β_le
lemma q_pos : 0 < a.q :=
  (mul_pos (by positivity) a.d_pos).trans_le a.d_le
lemma p_pos : 0 < a.p :=
  (mul_pos (by positivity) a.q_pos).trans_le a.q_le

lemma α_pos : 0 < a.α := div_pos a.β_pos (by positivity)

end Aperture

lemma isOpen_disk (l) : IsOpen (disk l) :=
  um_box_isOpen (Real.exp_pos _)

private lemma isOpen_normal (l) : IsOpen {u : AsymptoticVector3 | ‖u 1‖ ≤ exp l} := by
  change IsOpen ((fun u : AsymptoticVector3 => u 1) ⁻¹' disk l)
  exact (isOpen_disk l).preimage (continuous_apply 1)

lemma isOpen_box (l s) : IsOpen (box l s) :=
  (um_box_isOpen (Real.exp_pos s)).inter (isOpen_normal l)

variable (a : Aperture)

lemma Aperture.isOpen_domain : IsOpen a.domain :=
  isOpen_box ..

lemma Aperture.isOpen_core : IsOpen a.core :=
  (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_normal _)

lemma Aperture.core_subset_domain : a.core ⊆ a.domain := by
  rintro u ⟨h, h1⟩
  exact ⟨h.le, h1.trans <| Real.exp_le_exp.mpr <| by linarith [a.β_pos, a.β_le, a.d_le]⟩

section
variable {l l' s s' : ℝ} {u v : AsymptoticVector3} {c : 𝓡}

lemma box_subset (hl : l ≤ l') (hs : s ≤ s') : box l s ⊆ box l' s' :=
  fun _ hx => ⟨hx.1.trans (Real.exp_le_exp.mpr hs), hx.2.trans (Real.exp_le_exp.mpr hl)⟩

lemma disk_subset (hl : l ≤ l') : disk l ⊆ disk l' :=
  fun _ hx => le_trans hx (Real.exp_le_exp.mpr hl)

@[simp] lemma zero_mem_disk : 0 ∈ disk l := by simp [disk, Real.exp_nonneg]
@[simp] lemma zero_mem_box : 0 ∈ box l s := by simp [box, Real.exp_nonneg]

lemma add_mem_box (hu : u ∈ box l s) (hv : v ∈ box l s) : u + v ∈ box l s :=
  ⟨um_add hu.1 hv.1, um_add hu.2 hv.2⟩

lemma smul_mem_box (hu : u ∈ box l s) (hc : ‖c‖ ≤ 1) : c • u ∈ box l s :=
  ⟨um_smul_left hc hu.1, um_smul_left hc hu.2⟩

end

end

/-!
## Aperture grids

Grid addresses are internal finite indices. The locations are nearly
internal to allow restricting rank arguments to boxes. We only
need a net; for example, a Cartesian grid.
-/

structure Grid where
  size : ℕ → ℕ
  size_ne (i : ℕ) : NeZero (size i)
  loc : Ultra (fun i => Fin (size i)) → AsymptoticVector3
  ni : NearlyInternal loc
  inj : Function.Injective loc

namespace Grid

attribute [instance] size_ne

abbrev Index (G : Grid) (i) := Fin (G.size i)

def sites (G : Grid) : Set AsymptoticVector3 := Set.range G.loc

/-- Positive sign for receivers and negative sign for sources. -/
structure Valid (G : Grid) (a : Aperture) (sign : 𝓡) : Prop where
  subset : G.sites ⊆ a.domain
  sign_pos : ∀ x ∈ G.sites, 0 < sign * x 1
  depth : ∀ x ∈ G.sites, exp (-a.q - 90 * a.β) ≤ ‖x 1‖
  dense : ∀ x : AsymptoticVector3,
    ‖x‖ < exp (-a.w) → 0 < sign * x 1 →
    exp (-a.q - 80 * a.β) ≤ ‖x 1‖ → ‖x 1‖ ≤ exp (-a.q - 2 * a.β) →
    ∃ y ∈ G.sites, ‖y - x‖ ≤ exp (-a.q - 100 * a.β)

end Grid

/-- Low rank on receiver-source samples. The real factors themselves
need not be moderate. -/
structure RankFactors (a : Aperture) (R S : Grid)
    (M : AsymptoticVector3 → AsymptoticVector3 → AsymptoticMatrix3) where
  k : ℕ → ℕ
  α : ∀ i, R.Index i → Fin 3 → Fin (k i) → ℝ
  β : ∀ i, S.Index i → Fin 3 → Fin (k i) → ℝ
  small : Ev i, (k i : ℝ) ≤ scalePower (0.02 * a.q) i
  factored (r : ∀ i, R.Index i) (s : ∀ i, S.Index i) (u v : Fin 3) :
    Represents (fun i => ∑ j, α i (r i) u j * β i (s i) v j)
      (M (R.loc (Ultra.mk r)) (S.loc (Ultra.mk s)) u v)

def LowRank (a : Aperture) (R S : Grid)
    (M : AsymptoticVector3 → AsymptoticVector3 → AsymptoticMatrix3) : Prop :=
  Nonempty (RankFactors a R S M)

end

/-!
## Ordinary endpoint differential operators

IV, CO. An order-`j` homogeneous operator from vector fields to vector fields is
represented by a matrix per monomial in the three commuting derivatives.
Only the restriction to solenoidal inputs is intrinsic. We use the canonical
representative eliminating the third derivative-direction on the third input
component by `∂₃v₃ = -∂₁v₁ - ∂₂v₂`.

Here are just the data types and operations.
-/

section
/-- Multi-index on three coordinates of total degree `j`. See `Sym`, in
particular cons `i ::ₛ m` and `m.erase`. -/
abbrev Multi (j : ℕ) := Sym (Fin 3) j

variable {j : ℕ}

def Multi.count (m : Multi j) (i : Fin 3) : ℕ := m.val.count i

def Multi.mono {R : Type*} [CommMonoid R] (m : Multi j) (ξ : Fin 3 → R) : R :=
  (m.val.map ξ).prod

/-- Polynomial symbol evaluation. -/
def psym {R E : Type*} [CommMonoid R] [AddCommMonoid E] [SMul R E]
    (a : Multi j → E) (ξ : Fin 3 → R) : E :=
  ∑ m, Multi.mono m ξ • a m

/-- Multiply the symbol by the `i`-th variable. -/
def pshift {E : Type*} [Zero E] (i : Fin 3) (a : Multi j → E) : Multi (j + 1) → E :=
  fun m => if h : i ∈ m then a (m.erase i h) else 0

/-- Partial derivative of symbol w.r.t. `i`-th variable. -/
def pdiff {E : Type*} [AddMonoid E] (i : Fin 3) (a : Multi (j + 1) → E) : Multi j → E :=
  fun m => (m.count i + 1) • a (i ::ₛ m)

abbrev Op (R : Type*) (j : ℕ) := Multi j → Matrix (Fin 3) (Fin 3) R
abbrev Scalar (R : Type*) (j : ℕ) := Multi j → R

section
variable {R : Type*}

def Op.Canon [Zero R] (a : Op R j) : Prop :=
  ∀ m : Multi j, (2 : Fin 3) ∈ m → ∀ i, a m i 2 = 0

def Op.proj [AddGroup R] : {j : ℕ} → Op R j → Op R j
  | 0, a => a
  | j + 1, a => fun m => Matrix.of fun i k =>
    a m i k - pshift k (fun l : Multi j => a (2 ::ₛ l) i 2) m

/-- Entry 11, a left inverse to canonical scalar inclusion. -/
def Op.first (a : Op R j) : Scalar R j := fun m => a m 0 0

def Scalar.toOp [Zero R] (p : Scalar R j) : Op R j :=
  fun m => Matrix.diagonal fun _ => p m

/-- Canonical representative of scalar operator. -/
def Scalar.proj [AddGroup R] (p : Scalar R j) : Op R j := p.toOp.proj

end

variable [Scale]

abbrev COp (j : ℕ) := Op 𝓡 j
abbrev CScalar (j : ℕ) := Scalar 𝓡 j

variable {E : Type} [NormedAddCommGroup E] [NormedSpace 𝓡 E]

def md (m : Multi j) (f : AsymptoticVector3 → E) (x : AsymptoticVector3) : E :=
  cds Set.univ (m.val.toList.map asymptoticUnitVec) f x

def Op.act (a : COp j) (f : AsymptoticVector3 → AsymptoticVector3)
    (x : AsymptoticVector3) : AsymptoticVector3 :=
  ∑ m, a m *ᵥ md m f x

def Op.actMat (a : COp j) (f : AsymptoticVector3 → AsymptoticMatrix3)
    (x : AsymptoticVector3) : AsymptoticMatrix3 :=
  ∑ m, a m * md m f x

def Scalar.act (p : CScalar j) (f : AsymptoticVector3 → E) (x : AsymptoticVector3) : E :=
  ∑ m, p m • md m f x

end

/-!
## Frozen tests for recognizing conormal coefficients (IV, CO)

We need a finite, stable inverse at each frozen base point.
The condition here is on the **nominal motion only** and
does not involve variation or endpoint arrays.
-/

variable [Scale]

/-- Heat coefficient, represented by its response in the top order
to an arbitrary cumulative inverse metric. We store the upper triangle. -/
abbrev Heat (j : ℕ) := Fin 3 → Fin 3 → COp j

variable {j : ℕ}

def Heat.Canon (T : Heat j) : Prop :=
  ∀ i k, (T i k).Canon ∧ (k < i → T i k = 0)

def Heat.top (T : Heat j) (g : AsymptoticMatrix3) : COp j :=
  ∑ i, ∑ k, g i k • T i k

namespace Motion
variable (m : Motion)

/-- Cumulative inverse metric. -/
def cum (t : 𝓡) (x : AsymptoticVector3) : AsymptoticMatrix3 :=
  intervalIntegral m.star t fun s => (m.A s x)⁻¹ * ((m.A s x)⁻¹)ᵀ

def principal (x X : AsymptoticVector3) : AsymptoticMatrix3 :=
  intervalIntegral m.t₀ m.t₁ fun t => K₀ (m.A t x) X

def heated (x : AsymptoticVector3) (i k : Fin 3) (X : AsymptoticVector3) : AsymptoticMatrix3 :=
  intervalIntegral m.t₀ m.t₁ fun t => m.cum t x i k • K₀ (m.A t x) X

/-- Frozen conormal expression of order `j`. Here `a` is a receiver
operator and `b` is a source operator with sign already absorbed.
`p` is a common scalar displacement operator one order higher;
`c` accounts for its derivative in space. -/
def conormal (x : AsymptoticVector3) (a b : COp j) (T : Heat j)
    (p : CScalar (j + 1)) (c : Fin 3 → CScalar (j + 1)) (X : AsymptoticVector3) : AsymptoticMatrix3 :=
  a.actMat (m.principal x) X +
    (b.actMat (m.principal x) X)ᵀ +
    (∑ i, ∑ k, (T i k).actMat (m.heated x i k) X) +
    (∑ i, X i • (c i).act (m.principal x) X) +
    ∑ i, Scalar.act (pdiff i p)
      (fun X => dirDerivWithin univ (asymptoticUnitVec i) (fun z => m.principal z X) x) X

end Motion

/-- Polynomial cancellation test on one disk. -/
structure Moment (n : ℕ) where
  size : ℕ
  pt : Fin size → 𝓡
  wt : Fin size → 𝓡
  small (i) : ‖pt i‖ ≤ 1
  bound (i) : ‖wt i‖ ≤ 1
  annihilates (k : ℕ) (hk : k < n) : ∑ i, wt i * pt i ^ k = 0

/-- Test along the third angular coordinate, keeping the slope fixed. -/
structure Test (n : ℕ) where
  b : 𝓡
  small : ‖b‖ ≤ 1
  moment : Moment n

section
variable {n : ℕ} {E : Type*} [AddCommMonoid E] [SMul 𝓡 E]

def Moment.apply (τ : Moment n) (f : 𝓡 → E) : E :=
  ∑ i, τ.wt i • f (τ.pt i)

def Test.apply (τ : Test n) (f : AsymptoticVector3 → E) : E :=
  τ.moment.apply fun q => f ![-τ.b, 1, q]
end

/-- Normalization of the derivative contribution. We can eliminate
these monomials from `c` using Euler homogeneity. -/
def Irred (c : Fin 3 → CScalar (j + 1)) : Prop :=
  ∀ s, (2 : Fin 3) ∈ s → c 2 s = 0

/-- Separation condition at an order, for normalized tuples.
Allows heat at every order under consideration (even though only
orders 1 and 2 carry top heat data in our application). -/
def SeparatesAt (A : Aperture) (m : Motion) (j n : ℕ) (s : Finset (Test n)) : Prop :=
  ∀ x ∈ A.domain, ∀ (a b : COp j) (T : Heat j)
    (p : CScalar (j + 1)) (c : Fin 3 → CScalar (j + 1)),
    a.Canon → b.Canon → T.Canon → Irred c → b.first = 0 →
    ∃ τ ∈ s, ‖(a, b, T, p, c)‖ ≤ ‖τ.apply (m.conormal x a b T p c)‖

/-- Nominal separation by dwell tests; we include the simpler
order-minus-one test in the second field. -/
structure Separates (A : Aperture) (m : Motion) : Prop where
  tests (j : ℕ) (hj : j ≤ 3) (n : ℕ) : ∃ s, SeparatesAt A m j n s
  scalar (n : ℕ) (x : AsymptoticVector3) (hx : x ∈ A.domain) (c : AsymptoticVector3) :
    ∃ τ : Test n, ‖c‖ ≤ ‖τ.apply (fun X => (X ⬝ᵥ c) • m.principal x X)‖

end StableCascade.MaterialKernel

end

end OAI.MathematicalPhysics.NavierStokes
