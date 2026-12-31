module

public import OAI.Analysis.AsymptoticField.Matrix
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.MaterialKernel.Aperture
public import OAI.Analysis.AsymptoticField.Vector
import OAI.Analysis.AsymptoticField.Ultrametric
import OAI.Analysis.AsymptoticField.Representatives

/-!
# Recovery through a thin aperture (IV, CO)

This interface specifies the inputs for the recovery theorem
(`MaterialKernel.recover` in Recovery) used in the observer argument:
from responses of low rank on an aperture grid, known modulo endpoint
operator terms as in `Fit`, we recover angular observations on the
whole aperture core. This combines the coarse and fine tests.
-/

open OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

/-!
## Aperture kernel and its desingularization (IV, CO)

We work in the (varying) Lagrangian chart, with Euclidean Leray kernel
off the diagonal given by the Hessian of `1/r` (apart from the factor
`1/(4π)`). For defining first variations of the pulled-back kernel we
extend from volume-preserving motions using the adjugate of the
deformation gradient at each endpoint; in particular solenoidality
continues to hold. See `Motion.K`, `Motion.dK` and `K₀`, `dK₀`.

On a ray `(x, y)=(x, x-rX)` with `X` transverse to the aperture plane,
we have a joint smooth extension `IncompressibleFlow.VolumePreserving.Motion.B` of `r^3 K` from `r>0`.
Its value at zero is `K₀`; similarly for first variation. We give
anisotropic all-orders bounds in terms of the stretch exponent `k`.
In particular there is gain for differentiation of tangential
components of `X`, useful when sampling in the third angular component
with polynomial cancellation.

This file gives definitions. See Kernel.Identities (kernel identities
and regularity) and Kernel.Estimates (all-orders estimates).
-/

@[expose] public noncomputable section
namespace StableCascade.MaterialKernel

open Analysis.AsymptoticField Set
open Real (exp)
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

namespace Motion
variable (m : Motion)

/-- Linear path effecting the first variation (with `mat` its spatial Jacobian). -/
def affine (t e : 𝓡) (x : AsymptoticVector3) : AsymptoticVector3 := m.F t x + e • m.Y t x

def mat (t e : 𝓡) (x : AsymptoticVector3) : AsymptoticMatrix3 := m.A t x + e • m.dA t x

/-- Two-point kernel along the path; adjugates implement Piola pullback. -/
def twoPoint (t e : 𝓡) (x y : AsymptoticVector3) : AsymptoticMatrix3 :=
  (m.mat t e x).adjugate * colHessian (m.affine t e x - m.affine t e y) *
    (m.mat t e y).adjugateᵀ

/-- Desingularized `(φ(x) - φ(x-rX)) / r` for `φ = m.affine t e`. -/
def secant (t e : 𝓡) (x : AsymptoticVector3) (r : 𝓡) (X : AsymptoticVector3) : AsymptoticVector3 :=
  intervalIntegral 0 1 fun s => m.mat t e (x - (s * r) • X) *ᵥ X

def blown (t e : 𝓡) (x : AsymptoticVector3) (r : 𝓡) (X : AsymptoticVector3) : AsymptoticMatrix3 :=
  (m.mat t e x).adjugate * colHessian (m.secant t e x r X) *
    (m.mat t e (x - r • X)).adjugateᵀ

/-- Off-diagonal Leray kernel in label coordinates. -/
def K (t : 𝓡) (x y : AsymptoticVector3) : AsymptoticMatrix3 :=
  m.twoPoint t 0 x y

/-- First variation of the off-diagonal kernel, in label coordinates. -/
def dK (t : 𝓡) (x y : AsymptoticVector3) : AsymptoticMatrix3 :=
  dirDerivWithin univ 1 (fun e => m.twoPoint t e x y) 0

/-- Desingularization with receiver as base point. -/
def B (t : 𝓡) (x : AsymptoticVector3) (r : 𝓡) (X : AsymptoticVector3) : AsymptoticMatrix3 :=
  m.blown t 0 x r X

def dB (t : 𝓡) (x : AsymptoticVector3) (r : 𝓡) (X : AsymptoticVector3) : AsymptoticMatrix3 :=
  dirDerivWithin univ 1 (fun e => m.blown t e x r X) 0

end Motion

namespace Aperture
variable (a : Aperture)

/-- Pairs separated in the normal coordinate. -/
def pairs : Set (AsymptoticVector3 × AsymptoticVector3) :=
  {p | p.1 ∈ a.domain ∧ p.2 ∈ a.domain ∧ p.1 1 ≠ p.2 1}

/-- Lower-bound exponents for separation normal to the aperture and (if `l < s`)
in the third coordinate. -/
structure Gap (x y : AsymptoticVector3) (l s : ℝ) : Prop where
  rx : x ∈ a.domain
  tx : y ∈ a.domain
  le : l ≤ s
  lower : -2 * a.q ≤ l
  normal : exp l ≤ ‖x 1 - y 1‖
  third : s = l ∨ exp s ≤ ‖x 2 - y 2‖

def angles : Set AsymptoticVector3 := {X | ‖X‖ ≤ exp a.ω ∧ ‖X 1‖ = 1}

def rays : Set (AsymptoticVector3 × 𝓡 × AsymptoticVector3) :=
  a.domain ×ˢ disk (-a.q - a.β) ×ˢ a.angles

/-- Differentiation box for pair estimates. -/
def pairDirs (l s : ℝ) : Set (AsymptoticVector3 × AsymptoticVector3) :=
  box (l - 100 * a.α) (s - 100 * a.α) ×ˢ box (l - 100 * a.α) (s - 100 * a.α)

/-- Differentiation box for ray estimates at stretch `k`. -/
def rayDirs (k : ℝ) : Set (AsymptoticVector3 × 𝓡 × AsymptoticVector3) :=
  box (-k - 100 * a.α) (-100 * a.α) ×ˢ disk (-k - 100 * a.α) ×ˢ
    box (-100 * a.α) (k - 100 * a.α)

/-! ### Elementary aperture geometry -/

lemma isOpen_pairs : IsOpen a.pairs :=
  (a.isOpen_domain.preimage continuous_fst).inter <|
    (a.isOpen_domain.preimage continuous_snd).inter <|
    isOpen_ne_fun ((continuous_apply 1).comp continuous_fst)
      ((continuous_apply 1).comp continuous_snd)

lemma isOpen_angles : IsOpen a.angles := by
  have h : IsOpen {x : 𝓡 | ‖x‖ = 1} := by
    simpa [Metric.sphere] using IsUltrametricDist.isOpen_sphere (0 : 𝓡) one_ne_zero
  have e : Continuous (fun X : AsymptoticVector3 => X 1) := continuous_apply 1
  exact (um_box_isOpen (Real.exp_pos _)).inter (h.preimage e)

lemma isOpen_rays : IsOpen a.rays :=
  a.isOpen_domain.prod ((isOpen_disk _).prod a.isOpen_angles)

variable {a} {x y X : AsymptoticVector3} {l s : ℝ} {r : 𝓡}

lemma pairs_symm (h : (x, y) ∈ a.pairs) : (y, x) ∈ a.pairs :=
  ⟨h.2.1, h.1, Ne.symm h.2.2⟩

lemma Gap.pairs (h : a.Gap x y l s) : (x, y) ∈ a.pairs :=
  ⟨h.rx, h.tx, sub_ne_zero.mp (norm_pos_iff.mp ((Real.exp_pos l).trans_le h.normal))⟩

lemma Gap.symm (h : a.Gap x y l s) : a.Gap y x l s :=
  ⟨h.tx, h.rx, h.le, h.lower, by rw [norm_sub_rev]; exact h.normal,
    by rw [norm_sub_rev]; exact h.third⟩

lemma Gap.normal_scale_le (h : a.Gap x y l s) : l ≤ -a.q - a.β :=
  Real.exp_le_exp.mp (h.normal.trans (um_sub h.rx.2 h.tx.2))

lemma Gap.scale_le (h : a.Gap x y l s) : s ≤ -a.w := by
  have aux (i : Fin 3) := (norm_le_pi_norm (x - y) i).trans (um_sub h.rx.1 h.tx.1)
  refine Real.exp_le_exp.mp ?_
  rcases h.third with rfl | h'
  · exact h.normal.trans (aux _)
  · exact h'.trans (aux _)

lemma angle_ne_zero (h : X ∈ a.angles) : X ≠ 0 := by
  rintro rfl
  simpa using h.2

lemma ray_scale {c : 𝓡} (h : (x, r, X) ∈ a.rays) (hc : ‖c‖ ≤ 1) :
    (x, c * r, X) ∈ a.rays :=
  ⟨h.1, um_mul_left hc h.2.1, h.2.2⟩

lemma ray_normal_gap (h : (x, r, X) ∈ a.rays) :
    ‖x 1 - (x - r • X) 1‖ = ‖r‖ := by
  rw [Pi.sub_apply, Pi.smul_apply, sub_sub_cancel, norm_smul, h.2.2.2, mul_one]

lemma ray_source (h : (x, r, X) ∈ a.rays) : x - r • X ∈ a.domain := by
  rcases h with ⟨hx, hr, hX, h1⟩
  have hbound : ‖r • X‖ < exp (-a.w) := by
    refine (norm_smul_le_of_le hr hX).trans_lt ?_
    rw [← Real.exp_add, Real.exp_lt_exp]
    linarith [a.w_le, a.ω_pos, a.ω_le, a.q_pos]
  refine ⟨um_sub hx.1 hbound.le, um_sub hx.2 ?_⟩
  rw [Pi.smul_apply, norm_smul, h1, mul_one]
  exact hr

lemma ray_pairs (h : (x, r, X) ∈ a.rays) (hr : r ≠ 0) :
    (x, x - r • X) ∈ a.pairs :=
  ⟨h.1, ray_source h, sub_ne_zero.mp (norm_pos_iff.mp
    ((ray_normal_gap h).symm ▸ norm_pos_iff.mpr hr))⟩

end Aperture

/-! ## Recovery -/

variable {j : ℕ} in
open IsUltrametricDist in
lemma Heat.top_le (T : Heat j) (A : AsymptoticMatrix3) : ‖T.top A‖ ≤ ‖A‖ * ‖T‖ :=
  norm_sum_le_of_forall_le_of_nonempty Finset.univ_nonempty fun i _ =>
    norm_sum_le_of_forall_le_of_nonempty Finset.univ_nonempty fun k _ =>
      norm_smul_le_of_le A.norm_entry_le_entrywise_sup_norm
        ((norm_le_pi_norm (T i) k).trans (norm_le_pi_norm T i))

/-- Receiver or source operator, ordinary parts of orders 0 through 3. -/
abbrev Ops := (j : Fin 4) → COp j.val

def Ops.Canon (a : Ops) : Prop := ∀ j, (a j).Canon

def Ops.mult (c : 𝓡) : Ops :=
  fun j _ => if j = 0 then c • (1 : AsymptoticMatrix3) else 0

def Ops.actMat (a : Ops) (f : AsymptoticVector3 → AsymptoticMatrix3)
    (x : AsymptoticVector3) : AsymptoticMatrix3 :=
  ∑ j, (a j).actMat f x

abbrev Heats := (j : Fin 4) → Heat j.val

def Motion.reading (m : Motion) (x y : AsymptoticVector3)
    (a b : Ops) (r : 𝓡 → Ops) : AsymptoticMatrix3 :=
  intervalIntegral m.t₀ m.t₁ fun t =>
    m.dK t x y + m.clock t • m.K t x y +
      (a + r t).actMat (fun z => m.K t z y) x +
      (b.actMat (fun z => (m.K t x z)ᵀ) y)ᵀ

variable (A : Aperture) (m : Motion)

/-- Receiver heat response. In top order it is linear in the cumulative
inverse metric. We can leave its lower-order parts unspecified; their
sizes must be controlled by top-order coefficients. -/
structure HeatResponse (x : AsymptoticVector3) (r : 𝓡 → Ops) (T : Heats) : Prop where
  reg : RegularOn r m.I
  bound : ∀ t ∈ m.I, ‖r t‖ ≤ exp (2 * A.p)
  canon : ∀ j, (T j).Canon
  support : ∀ j, j ≠ 1 → j ≠ 2 → T j = 0
  bound_T : ‖T‖ ≤ exp (2 * A.p)
  top : ∀ t ∈ m.I, ∀ j c, 0 ≤ c → (∀ i, j < i → ‖T i‖ ≤ c) →
    ‖r t j - (T j).top (m.cum t x)‖ ≤ exp (100 * A.q) * c

/-- Permitted smooth term for cross-patch comparisons only. -/
structure SmoothError (x : AsymptoticVector3) (E : AsymptoticVector3 → AsymptoticMatrix3) : Prop where
  reg : RegularOn E {y | (x, y) ∈ A.pairs}
  jet : ∀ y l s, A.Gap x y l s →
    JetBound (box (l - 100 * A.α) (s - 100 * A.α)) E y (exp (2 * A.p))

/-- Fit required of a low-rank response matrix. At `c = d = 0` this
gives coarse accuracy. The scalar shifts allow improvement once we
have bounded the ordinary operators modulo opposite scalars. The
heat response in the fit can depend arbitrarily on receiver and on the
shifts; no spatial regularity of endpoint arrays is assumed. -/
structure Fit (R S : Grid) (M : AsymptoticVector3 → AsymptoticVector3 → AsymptoticMatrix3)
    (a b : AsymptoticVector3 → Ops) : Prop where
  receiver : ∀ x ∈ R.sites, (a x).Canon ∧ ‖a x‖ ≤ exp (1.04 * A.p)
  source : ∀ y ∈ S.sites, (b y).Canon ∧ ‖b y‖ ≤ exp (1.04 * A.p)
  fit : ∀ x ∈ R.sites, ∀ c d : 𝓡, ‖c‖ ≤ exp (1.05 * A.p) → ‖d‖ ≤ exp (1.05 * A.p) →
    ∃ r T E, HeatResponse A m x r T ∧ SmoothError A x E ∧ (c = d → E = 0) ∧
    ∀ y ∈ S.sites, ‖M x y - m.reading x y (a x) (b y) r - E y‖ ≤
      exp (-1.25 * A.p) * max 1 (max ‖a x - Ops.mult c‖ ‖b y + Ops.mult d‖)

end StableCascade.MaterialKernel
end

namespace StableCascade.MaterialKernel.Fast

open Analysis.AsymptoticField
open scoped Matrix Matrix.Norms.Elementwise

public meta section

scoped macro "cache_CO " E:term:max : command => `(
  fast_space 𝓡 $E
  cached_instances high $E [] [IsUltrametricDist, FiniteDimensional 𝓡])

end

@[expose] public noncomputable section

variable [Scale]
cache_CO AsymptoticVector3
cache_CO AsymptoticMatrix3

variable {j : ℕ}
cache_CO (COp j)
cache_CO (CScalar j)
cache_CO Ops
cache_CO (Heat j)

end
end StableCascade.MaterialKernel.Fast

end OAI.MathematicalPhysics.NavierStokes
