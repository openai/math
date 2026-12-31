module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierDefs

/-!
# Inward operators on the torus

See the reference *Visible singularities ...*, A3.1 and A4.

Definitions for vanishing of distributions on open subsets, inward smoothing
and extension operators, and the one-sided paraproduct. Based on a **stencil**:
a finite smooth partition of unity with localized cones for sampling. A whole
family of domains can share a stencil, allowing for moving domains.

The sampling kernels are compactly supported; at each dyadic scale we use a
finite version of A3.1's entire-function moment cancellation.

The operators act on all Fourier arrays per conventions in `Fourier.Defs`.
Identities of analytic interest generally concern arrays fitting Sobolev weights.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro

set_option autoImplicit false

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff

variable {n : ℕ} {I J : Type}

/-! ## Distributional vanishing -/

/-- Periodic open set. -/
structure TorOpen (O : Set (V n)) : Prop where
  isOpen : IsOpen O
  shift (x : V n) (k : Λ n) : x + grid k ∈ O ↔ x ∈ O

def Distr (u : Arr (Λ n)) : Prop := ∃ s : ℝ, Fits (sob s) u

def Rapid (u : Arr (Λ n)) : Prop := ∀ s : ℝ, Fits (sob s) u

def VDistr (u : FSeq n I) : Prop := ∃ s : ℝ, Fits (vsob s) u

def VRapid (u : FSeq n I) : Prop := ∀ s : ℝ, Fits (vsob s) u

/-- `u` is distributional and annihilates all smooth tests supported in `O`.
Typically `TorOpen O`. -/
structure Gone (O : Set (V n)) (u : Arr (Λ n)) : Prop where
  distr : Distr u
  test {v : Arr (Λ n)} : Rapid v → tsupport (synth v) ⊆ O → pair v u = 0

/-- Distributional vanishing on `O`, componentwise. -/
def Vanish (O : Set (V n)) (u : FSeq n I) : Prop :=
  ∀ i, Gone O (pr i u)

/-! ## Stencil -/

structure Patch (n : ℕ) where
  χ : V n → ℝ
  per : TPer χ
  nonneg (x : V n) : 0 ≤ χ x
  smooth : ContDiff ℝ ∞ χ
  center : V n
  radius : ℝ
  pos : 0 < radius
  bump : V n → ℝ
  bump_smooth : ContDiff ℝ ∞ bump
  bump_support : tsupport bump ⊆ Metric.ball center radius
  mass : (∫ x, bump x) = 1

def Patch.dirs (p : Patch n) : Set (V n) :=
  Metric.ball p.center p.radius

/-- The cone from `x` on scale `τ`. -/
def Patch.cone (p : Patch n) (x : V n) (τ : ℝ) : Set (V n) :=
  {z | ∃ y ∈ p.dirs, ∃ t ∈ Ioc 0 τ, z = x + t • y}

def Patch.reach (p : Patch n) : ℝ := ‖p.center‖ + p.radius

def Patch.buffer (p : Patch n) : Set (V n) :=
  ⋃ x ∈ tsupport p.χ, Metric.ball x p.reach

structure Stencil (n : ℕ) where
  size : ℕ
  patch : Fin size → Patch n
  total (x : V n) : ∑ i, (patch i).χ x = 1

def Stencil.Narrow (st : Stencil n) (r : ℝ) : Prop :=
  ∀ i, (st.patch i).reach < r

/-- All cone samples on `U` are in the open domain `O`. -/
structure Stencil.Samples (st : Stencil n) (O U : Set (V n)) : Prop where
  torOpen : TorOpen O
  sub (i : Fin st.size) {x : V n} :
    x ∈ U → x ∈ (st.patch i).buffer → (st.patch i).cone x 1 ⊆ O

abbrev Stencil.Inward (st : Stencil n) (O : Set (V n)) : Prop :=
  st.Samples O (closure O)

/-! ## Patch operators -/

/-- Pointwise sum with Hamel extension. -/
def hseries {K : Type} (a : K → Op I J) : Op I J :=
  LinearMap.pi fun j => hsum ∘ₗ LinearMap.pi fun k => LinearMap.proj j ∘ₗ a k

/-- Apply an operator componentwise. -/
def componentOp {K : Type} : Op I J →ₗ[ℂ] Op (I × K) (J × K) where
  toFun a := LinearMap.pi fun p => LinearMap.proj p.1 ∘ₗ a ∘ₗ pr p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pr_componentOp {K : Type} (a : Op I J) (u : Arr (I × K)) (i : K) :
    pr i (componentOp a u) = a (pr i u) := rfl

theorem componentOp_apply {K : Type} (a : Op I J) (u : Arr (I × K)) (p : J × K) :
    componentOp a u p = a (pr p.2 u) p.1 := rfl

theorem componentOp_id {K : Type} :
    componentOp (LinearMap.id : Op I I) = (LinearMap.id : Op (I × K) (I × K)) := rfl

theorem componentOp_comp {K L : Type} (a : Op J L) (b : Op I J) :
    componentOp (K := K) (a ∘ₗ b) = componentOp a ∘ₗ componentOp b := rfl

def dyad (k : ℕ) : ℝ := 2 ^ k

theorem one_le_dyad (k : ℕ) : 1 ≤ dyad k := one_le_pow₀ (by norm_num)
theorem dyad_pos (k : ℕ) : 0 < dyad k := one_pos.trans_le (one_le_dyad _)

namespace Patch

variable (p : Patch n)

def weight : Op (Λ n) (Λ n) :=
  mulOp fun x => ↑(p.χ x)

/-- Dyadic smoother multiplier profile in rescaled frequency.
Uniformly Schwartz; minus 1 flat at zero through degree k. -/
def profile : ℕ → V n → ℂ
  | 0, ξ => ft (fun x => (p.bump x : ℂ)) ((-1 / 8 : ℝ) • ξ)
  | k + 1, ξ =>
    let q := (dyad (k + 1))⁻¹
    (1 - q)⁻¹ • (profile k ξ - q • profile k ((2 : ℝ) • ξ))

attribute [irreducible] profile

def μ (k : ℕ) (ξ : V n) : ℂ :=
  p.profile k ((dyad k)⁻¹ • ξ)

def low (k : ℕ) : Op (Λ n) (Λ n) :=
  diagOp fun l => p.μ k (freq l)

def prev (k : ℕ) : V n → ℂ :=
  if k = 0 then 0 else p.μ (k - 1)

def δ (k : ℕ) (ξ : V n) : ℂ :=
  p.μ k ξ - p.prev k ξ

def band (k : ℕ) : Op (Λ n) (Λ n) :=
  diagOp fun l => p.δ k (freq l)

/-- Partner annular multiplier. `part * δ` telescopes to 1. -/
def part (k : ℕ) (ξ : V n) : ℂ :=
  let s := p.μ k ξ
  let t := p.prev k ξ
  3 * (s + t) - 2 * (s^2 + s*t + t^2)

def partner (k : ℕ) : Op (Λ n) (Λ n) :=
  diagOp fun l => p.part k (freq l)

def mask (O : Set (V n)) : Set (V n) :=
  O ∩ p.buffer

def extTerm (O : Set (V n)) (k : ℕ) : Op (Λ n) (Λ n) :=
  p.partner k ∘ₗ analyze ∘ₗ projOp (p.mask O) ∘ₗ synth ∘ₗ p.band k

def extension (O : Set (V n)) : Op (Λ n) (Λ n) :=
  hseries (p.extTerm O)

attribute [irreducible] extension

end Patch

/-! ## Smoothing and extension -/

namespace Stencil

variable (st : Stencil n)

/-- Patch together operators. -/
def glue : (Patch n → Op (Λ n) (Λ n)) →ₗ[ℂ] Op (Λ n) (Λ n) where
  toFun a := ∑ i, (st.patch i).weight ∘ₗ a (st.patch i)
  map_add' a b := by simp only [Pi.add_apply, LinearMap.comp_add, Finset.sum_add_distrib]
  map_smul' z a := by simp only [Pi.smul_apply, LinearMap.comp_smul, ← Finset.smul_sum,
    RingHom.id_apply]

theorem glue_eq (a : Patch n → Op (Λ n) (Λ n)) :
    st.glue a = ∑ i, (st.patch i).weight ∘ₗ a (st.patch i) := rfl

/-- Smoothing at dyadic scale. -/
def ssmooth (k : ℕ) : Op (Λ n) (Λ n) :=
  st.glue fun p => p.low k

def smooth (k : ℕ) : FOp n I I :=
  componentOp (st.ssmooth k)

def sAvgSmooth (k len : ℕ) : Op (Λ n) (Λ n) :=
  (len : ℂ)⁻¹ • ∑ i ∈ Finset.range len, st.ssmooth (k + i)

/-- Average of smoothers, for better high-pass symbol bounds. -/
def avgSmooth (k len : ℕ) : FOp n I I :=
  componentOp (st.sAvgSmooth k len)

/-- Extension from the open set `O`; projects along `Gone O` when inward. -/
def sextend (O : Set (V n)) : Op (Λ n) (Λ n) :=
  st.glue fun p => p.extension O

def extend (O : Set (V n)) : FOp n I I :=
  componentOp (st.sextend O)

theorem avgSmooth_eq (k len : ℕ) :
    st.avgSmooth (I := I) k len =
      (len : ℂ)⁻¹ • ∑ i ∈ Finset.range len, st.smooth (k + i) := by
  rw [avgSmooth, sAvgSmooth, map_smul, map_sum]
  rfl

attribute [irreducible] glue sAvgSmooth

theorem pr_smooth (k : ℕ) (u : FSeq n I) (i : I) :
    pr i (st.smooth k u) = st.ssmooth k (pr i u) := rfl

theorem pr_avgSmooth (k len : ℕ) (u : FSeq n I) (i : I) :
    pr i (st.avgSmooth k len u) = st.sAvgSmooth k len (pr i u) := rfl

theorem pr_extend (O : Set (V n)) (u : FSeq n I) (i : I) :
    pr i (st.extend O u) = st.sextend O (pr i u) := rfl

end Stencil

/-! ## Paraproduct -/

structure ParaCfg (n : ℕ) where
  stencil : Stencil n
  /-- Coarse dyadic exponent. -/
  start : ℕ
  /-- Include coarse term. -/
  coarse : Bool

namespace ParaCfg

variable (c : ParaCfg n)

def scale : ℝ := dyad c.start

theorem one_le_scale : 1 ≤ c.scale := one_le_dyad _
theorem scale_pos : 0 < c.scale := dyad_pos _

/-- Scale exponent for the coefficient smoother (floor 0.8 k). -/
def slow (k : ℕ) : ℕ := (4 * k) / 5

/-- Input multiplier at step k. -/
def input (p : Patch n) (k : ℕ) : V n → ℂ :=
  if c.start < k then p.δ k
  else if c.start = k ∧ c.coarse then p.μ k
  else 0

/-- Bilinear multiplier (coefficient frequency first). -/
def symbol (p : Patch n) (ξ η : V n) : ℂ :=
  ∑' k, p.μ (slow k) ξ * c.input p k η

attribute [irreducible] symbol

/-- Unpatched paraproduct in Fourier variables with given bilinear multiplier. -/
def bilOp (m : V n → V n → ℂ) : Arr (Λ n) →ₗ[ℂ] Op (Λ n) (Λ n) :=
  scalarK ∘ₗ {
    toFun := fun a k l => a (k - l) * m (freq (k - l)) (freq l)
    map_add' := fun _ _ => funext fun _ => funext fun _ => add_mul ..
    map_smul' := fun _ _ => funext fun _ => funext fun _ => mul_assoc ..
  }

/-- Paraproduct with coefficient array. -/
def pconv : Arr (Λ n) →ₗ[ℂ] Op (Λ n) (Λ n) :=
  c.stencil.glue ∘ₗ LinearMap.pi fun p => bilOp (c.symbol p)

/-- Scalar paraproduct. -/
def spmul : (V n → ℂ) →ₗ[ℂ] Op (Λ n) (Λ n) :=
  c.pconv ∘ₗ analyze

/-- Matrix-coefficient paraproduct. -/
def pmul [Fintype I] : (V n → Matrix J I ℂ) →ₗ[ℂ] FOp n I J :=
  block ∘ₗ LinearMap.pi fun j => LinearMap.pi fun i => c.spmul ∘ₗ {
    toFun := fun a x => a x j i
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }

theorem pconv_eq (a : Arr (Λ n)) :
    c.pconv a = c.stencil.glue (fun p => bilOp (c.symbol p) a) := rfl

theorem pmul_eq [Fintype I] (a : V n → Matrix J I ℂ) :
    c.pmul a = block (fun j i => c.spmul (fun x => a x j i)) := rfl

attribute [irreducible] pconv pmul

end ParaCfg

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro
