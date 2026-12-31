module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Field
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Series.BJetUnit

/-!
# Curvature for formal series of fields

This file sets up a calculus for using the Einstein density and action
with formal parameters. Typical applications are to interaction
coefficients and Ward identities for wave packets or junction probes.
See ADS, bchirp and jfabric; compare F, A3.

Here each **coefficient** is an actual field. We can evaluate (with
`pack`, or `packM` for the metric, etc.) at a coordinate point $x$
to get series of scalars, over which we do the usual curvature algebra.
Definitions are total; for differential calculations we typically want
the coefficients all regular near $x$, but don't require a common
neighborhood.

The convention for operators is as in `EE.Spot`. In particular $Λ$
is constant in spacetime (though it can depend on formal parameters).
We take the volume $μ$ as explicit; use `vol` to get it from a choice
of branch in degree zero.

* Pointwise formulas are exposed; e.g., `packM_density`.
* The formal metric is regular (`IsMetricAt`) if every coefficient is a
  regular symmetric germ, and determinant is nonzero in degree zero.
* Here we specialize to volume satisfying $μ^2=-\det g$.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE

set_option autoImplicit false

noncomputable section
namespace Formal
open scoped Matrix

/-! ## Packing -/

section
variable {σ X ι E : Type}

def pack (f : Series σ (X → E)) (x : X) : Series σ E :=
  ⟨fun n => f n x⟩

def unpack (f : X → Series σ E) : Series σ (X → E) :=
  ⟨fun n x => f x n⟩

def packV (f : Series σ (X → ι → E)) (x : X) (i : ι) : Series σ E :=
  ⟨fun n => f n x i⟩

def unpackV (f : X → ι → Series σ E) : Series σ (X → ι → E) :=
  ⟨fun n x i => f x i n⟩

def packM (g : Series σ (X → Matrix ι ι E)) (x : X) : Matrix ι ι (Series σ E) :=
  Series.unmat (pack g x)

def unpackM (g : X → Matrix ι ι (Series σ E)) : Series σ (X → Matrix ι ι E) :=
  unpack fun x => Series.mat (g x)

@[simp] theorem pack_apply (f : Series σ (X → E)) (x n) :
    pack f x n = f n x := rfl

@[simp] theorem unpack_apply (f : X → Series σ E) (n x) :
    unpack f n x = f x n := rfl

@[simp] theorem pack_unpack (f : X → Series σ E) :
    pack (unpack f) = f := rfl

@[simp] theorem unpack_pack (f : Series σ (X → E)) :
    unpack (pack f) = f := rfl

theorem ext_pack {f g : Series σ (X → E)} (h : ∀ x, pack f x = pack g x) :
    f = g :=
  congrArg unpack (funext h)

@[simp] theorem packV_apply (f : Series σ (X → ι → E)) (x i n) :
    packV f x i n = f n x i := rfl

@[simp] theorem unpackV_apply (f : X → ι → Series σ E) (n x i) :
    unpackV f n x i = f x i n := rfl

@[simp] theorem packV_unpackV (f : X → ι → Series σ E) :
    packV (unpackV f) = f := rfl

@[simp] theorem unpackV_packV (f : Series σ (X → ι → E)) :
    unpackV (packV f) = f := rfl

theorem ext_packV {f g : Series σ (X → ι → E)} (h : ∀ x, packV f x = packV g x) :
    f = g :=
  congrArg unpackV (funext h)

@[simp] theorem packM_apply (f : Series σ (X → Matrix ι ι E)) (x i j n) :
    packM f x i j n = f n x i j := rfl

@[simp] theorem unpackM_apply (f : X → Matrix ι ι (Series σ E)) (n x i j) :
    unpackM f n x i j = f x i j n := rfl

@[simp] theorem packM_unpackM (f : X → Matrix ι ι (Series σ E)) :
    packM (unpackM f) = f := rfl

@[simp] theorem unpackM_packM (f : Series σ (X → Matrix ι ι E)) :
    unpackM (packM f) = f := rfl

theorem ext_packM {f g : Series σ (X → Matrix ι ι E)} (h : ∀ x, packM f x = packM g x) :
    f = g :=
  congrArg unpackM (funext h)

theorem pack_zero [Zero E] (x : X) : pack (0 : Series σ (X → E)) x = 0 := rfl

theorem pack_add [Add E] (f g : Series σ (X → E)) (x : X) :
    pack (f + g) x = pack f x + pack g x := rfl

theorem pack_smul {R : Type} [SMul R E] (r : R) (f : Series σ (X → E)) (x : X) :
    pack (r • f) x = r • pack f x := rfl

theorem pack_lower [AddCommMonoid E] (j : σ) (f : Series σ (X → E)) (x : X) :
    pack (f.lower j) x = (pack f x).lower j := rfl

theorem packV_zero [Zero E] (x : X) : packV (0 : Series σ (X → ι → E)) x = 0 := rfl

theorem packV_add [Add E] (f g : Series σ (X → ι → E)) (x : X) :
    packV (f + g) x = packV f x + packV g x := rfl

theorem packV_smul {R : Type} [SMul R E] (r : R) (f : Series σ (X → ι → E)) (x : X) :
    packV (r • f) x = r • packV f x := rfl

theorem packV_lower [AddCommMonoid E] (j : σ) (f : Series σ (X → ι → E)) (x : X) :
    packV (f.lower j) x = fun i => (packV f x i).lower j := rfl

theorem packM_zero [Zero E] (x : X) : packM (0 : Series σ (X → Matrix ι ι E)) x = 0 := rfl

theorem packM_add [Add E] (f g : Series σ (X → Matrix ι ι E)) (x : X) :
    packM (f + g) x = packM f x + packM g x := rfl

theorem packM_smul {R : Type} [SMul R E] (r : R) (f : Series σ (X → Matrix ι ι E)) (x : X) :
    packM (r • f) x = r • packM f x := rfl

theorem packM_lower [AddCommMonoid E] (j : σ) (f : Series σ (X → Matrix ι ι E)) (x : X) :
    packM (f.lower j) x = (packM f x).map (Series.lower j) := rfl

variable [Semiring E] [Finite σ]

def packHom (x : X) : Series σ (X → E) →+* Series σ E :=
  Series.mapRing (Pi.evalRingHom _ x)

theorem pack_mul (f g : Series σ (X → E)) (x : X) :
    pack (f * g) x = pack f x * pack g x :=
  map_mul (packHom x) f g

theorem pack_C (f : X → E) (x : X) :
    pack (σ := σ) (Series.C f) x = Series.C (f x) :=
  Series.mapRing_C (Pi.evalRingHom (fun _ => E) x) f

theorem packV_C (f : X → ι → E) (x : X) :
    packV (σ := σ) (Series.C f) x = fun i => Series.C (f x i) :=
  funext fun i => Series.mapRing_C
    ((Pi.evalRingHom (fun _ => E) i).comp (Pi.evalRingHom (fun _ => ι → E) x)) f

variable [Fintype ι] [DecidableEq ι]

theorem packM_C (g : X → Matrix ι ι E) (x : X) :
    packM (σ := σ) (Series.C g) x = Series.C.mapMatrix (g x) := by
  rw [packM, pack_C, Series.unmat_C]

theorem packM_mul (g h : Series σ (X → Matrix ι ι E)) (x : X) :
    packM (g * h) x = packM g x * packM h x := by
  rw [packM, pack_mul, Series.unmat_mul]
  rfl

end

/-! ## Operators on series of fields -/

abbrev Scalar (σ ι F E : Type) := Series σ ((ι → F) → E)
abbrev Vector (σ ι F E : Type) := Series σ ((ι → F) → ι → E)
abbrev Tensor (σ ι F E : Type) := Series σ ((ι → F) → Matrix ι ι E)

variable {σ ι F E : Type}

section
variable [Fintype ι] [DecidableEq ι] [Cal.Spots F E]

def ds (f : Scalar σ ι F E) (i : ι) : Scalar σ ι F E := f.map (Cal.D i)

def dv (Y : Vector σ ι F E) (i : ι) : Vector σ ι F E :=
  Y.map fun v x => Spot.dv v x i

def dm (g : Tensor σ ι F E) (i : ι) : Tensor σ ι F E :=
  g.map fun t x => Spot.dm t x i

def ddm (g : Tensor σ ι F E) (i j : ι) : Tensor σ ι F E :=
  dm (dm g j) i

theorem ds_apply (f : Scalar σ ι F E) (i n) :
    ds f i n = Cal.D i (f n) := rfl

theorem dv_apply (Y : Vector σ ι F E) (i n x) :
    dv Y i n x = Spot.dv (Y n) x i := rfl

theorem dm_apply (g : Tensor σ ι F E) (i n x) :
    dm g i n x = Spot.dm (g n) x i := rfl

theorem ddm_apply (g : Tensor σ ι F E) (i j n x) :
    ddm g i j n x = Spot.ddm (g n) x i j := rfl

def packDV (Y : Vector σ ι F E) (x : ι → F) (i : ι) : ι → Series σ E :=
  packV (dv Y i) x

def packDM (g : Tensor σ ι F E) (x : ι → F) (i : ι) : Matrix ι ι (Series σ E) :=
  packM (dm g i) x

def packDDM (g : Tensor σ ι F E) (x : ι → F) (i j : ι) : Matrix ι ι (Series σ E) :=
  packM (ddm g i j) x

end

section
variable [Fintype ι] [DecidableEq ι] [Finite σ] [Field E]

def det (g : Tensor σ ι F E) : Scalar σ ι F E :=
  unpack fun x => (packM g x).det

def upper (g : Tensor σ ι F E) : Tensor σ ι F E :=
  unpackM fun x => Series.invM (Series.C (g 0 x).det⁻¹) (packM g x)

/-- Volume with chosen head $b$. -/
def vol [Algebra ℚ E] (g : Tensor σ ι F E) (b : (ι → F) → E) : Scalar σ ι F E :=
  unpack fun x => Series.volM half (Series.C (g 0 x).det⁻¹) (Series.C (b x)) (packM g x)

theorem pack_det (g : Tensor σ ι F E) (x) :
    pack (det g) x = (packM g x).det := rfl

theorem packM_upper (g : Tensor σ ι F E) (x) :
    packM (upper g) x = Series.invM (Series.C (g 0 x).det⁻¹) (packM g x) := rfl

theorem pack_vol [Algebra ℚ E] (g : Tensor σ ι F E) (b : (ι → F) → E) (x) :
    pack (vol g b) x =
      Series.volM half (Series.C (g 0 x).det⁻¹) (Series.C (b x)) (packM g x) := rfl

end

section
variable [Fintype ι] [Finite σ] [Field E]
variable (μ : Scalar σ ι F E) (g h : Tensor σ ι F E) (Y : Vector σ ι F E)

def pair : Scalar σ ι F E :=
  unpack fun x =>
    EE.pair (packM g x) (packM h x)

def mv : Vector σ ι F E :=
  unpackV fun x =>
    (packM g x) *ᵥ (packV Y x)

def smv : Vector σ ι F E :=
  unpackV fun x =>
    (pack μ x) • (packV Y x)

variable (x : ι → F)

theorem pack_pair :
    pack (pair g h) x =
      EE.pair (packM g x) (packM h x) := rfl

theorem packV_mv :
    packV (mv g Y) x =
      (packM g x) *ᵥ (packV Y x) := rfl

omit [Fintype ι] in
theorem packV_smv :
    packV (smv μ Y) x =
      (pack μ x) • (packV Y x) := rfl

end

section
variable [Fintype ι] [Finite σ] [Field E] [DecidableEq ι] [Cal.Spots F E] [Algebra ℚ E]
variable (Λ : Series σ E) (μ : Scalar σ ι F E) (g h : Tensor σ ι F E) (Y : Vector σ ι F E)

def linVol : Scalar σ ι F E :=
  unpack fun x =>
    EE.linVol (pack μ x) (packM (upper g) x) (packM h x)

def divDen : Vector σ ι F E :=
  unpackV fun x =>
    EE.divDen (EE.christ (packM (upper g) x) (packDM g x)) (packM h x) (packDM h x)

def ricci : Tensor σ ι F E :=
  unpackM fun x =>
    EE.ricci (packM (upper g) x) (packDM g x) (packDDM g x)

def density : Tensor σ ι F E :=
  unpackM fun x =>
    EE.density Λ (pack μ x) (packM g x) (packM (upper g) x) (packDM g x) (packDDM g x)

def lagr : Scalar σ ι F E :=
  unpack fun x =>
    EE.lagr Λ (pack μ x) (packM (upper g) x) (packDM g x) (packDDM g x)

def linDensity : Tensor σ ι F E :=
  unpackM fun x =>
    EE.linDensity Λ (pack μ x) (packM g x) (packM (upper g) x) (packDM g x) (packDDM g x)
      (packM h x) (packDM h x) (packDDM h x)

def linLagr : Scalar σ ι F E :=
  unpack fun x =>
    EE.linLagr Λ (pack μ x) (packM (upper g) x) (packDM g x) (packDDM g x)
      (packM h x) (packDM h x) (packDDM h x)

def boundary : Vector σ ι F E :=
  unpackV fun x =>
    EE.boundary (pack μ x) (packM (upper g) x) (packDM g x) (packM h x) (packDM h x)

def komar : Tensor σ ι F E :=
  unpackM fun x =>
    EE.komar (pack μ x) (packM (upper g) x)
      (EE.nablaVec (EE.christ (packM (upper g) x) (packDM g x)) (packV Y x) (packDV Y x))

variable (x : ι → F)

omit [Cal.Spots F E] in
theorem pack_linVol :
    pack (linVol μ g h) x =
      EE.linVol (pack μ x) (packM (upper g) x) (packM h x) := rfl

theorem packV_divDen :
    packV (divDen g h) x =
      EE.divDen (EE.christ (packM (upper g) x) (packDM g x)) (packM h x) (packDM h x) := rfl

theorem packM_ricci :
    packM (ricci g) x =
      EE.ricci (packM (upper g) x) (packDM g x) (packDDM g x) := rfl

theorem packM_density :
    packM (density Λ μ g) x =
      EE.density Λ (pack μ x) (packM g x) (packM (upper g) x) (packDM g x) (packDDM g x) := rfl

theorem pack_lagr :
    pack (lagr Λ μ g) x =
      EE.lagr Λ (pack μ x) (packM (upper g) x) (packDM g x) (packDDM g x) := rfl

theorem packM_linDensity :
    packM (linDensity Λ μ g h) x =
      EE.linDensity Λ (pack μ x) (packM g x) (packM (upper g) x) (packDM g x) (packDDM g x)
        (packM h x) (packDM h x) (packDDM h x) := rfl

theorem pack_linLagr :
    pack (linLagr Λ μ g h) x =
      EE.linLagr Λ (pack μ x) (packM (upper g) x) (packDM g x) (packDDM g x)
        (packM h x) (packDM h x) (packDDM h x) := rfl

theorem packV_boundary :
    packV (boundary μ g h) x =
      EE.boundary (pack μ x) (packM (upper g) x) (packDM g x) (packM h x) (packDM h x) := rfl

theorem packM_komar :
    packM (komar μ g Y) x =
      EE.komar (pack μ x) (packM (upper g) x)
        (EE.nablaVec (EE.christ (packM (upper g) x) (packDM g x)) (packV Y x) (packDV Y x)) := rfl

end

section
variable [Fintype ι] [Finite σ] [Field E] [DecidableEq ι] [Cal.Spots F E]
variable (Y : Vector σ ι F E) (g : Tensor σ ι F E)

def lieCov : Tensor σ ι F E :=
  unpackM fun x =>
    EE.lieCov (packV Y x) (packDV Y x) (packM g x) (packDM g x)

def lieDen : Tensor σ ι F E :=
  unpackM fun x =>
    EE.lieDen (packV Y x) (packDV Y x) (packM g x) (packDM g x)

variable (x : ι → F)

theorem packM_lieCov :
    packM (lieCov Y g) x =
      EE.lieCov (packV Y x) (packDV Y x) (packM g x) (packDM g x) := rfl

theorem packM_lieDen :
    packM (lieDen Y g) x =
      EE.lieDen (packV Y x) (packDV Y x) (packM g x) (packDM g x) := rfl

end

section
variable [Fintype ι] [DecidableEq ι] [Field E] [Cal.Spots F E]

def div (Y : Vector σ ι F E) : Scalar σ ι F E :=
  Y.map Spot.div

theorem div_apply (Y : Vector σ ι F E) (n) : div Y n = Spot.div (Y n) := rfl

theorem pack_div (Y : Vector σ ι F E) (x) :
    pack (div Y) x = ∑ i, packDV Y x i i := by
  apply Series.ext
  intro n
  rw [Series.sum_apply]
  rfl

end

/-! ## Weighted Euler operators -/

section
variable [Finite σ] [Field E]

/-- Multiply each coefficient by the weighted degree. -/
def euler {R : Type} [SMul E R] (w : σ → E) (f : Series σ R) : Series σ R :=
  ⟨fun n => n.weight w • f n⟩

theorem euler_apply {R : Type} [SMul E R] (w : σ → E) (f : Series σ R) (n : MI σ) :
    euler w f n = n.weight w • f n := rfl

theorem pack_euler (w : σ → E) (μ : Scalar σ ι F E) (x) :
    pack (euler w μ) x = euler w (pack μ x) := rfl

theorem packM_euler (w : σ → E) (g : Tensor σ ι F E) (x) :
    packM (euler w g) x = (packM g x).map (euler w) := rfl

end

/-! ## Regularity predicates -/

open Filter

section
variable [Fintype ι] [DecidableEq ι] [Finite σ]
variable [Cal.Streets F] [Field E] [Cal.Spots F E]

def IsSymmAt (h : Tensor σ ι F E) (x : ι → F) : Prop :=
  ∀ n, Spot.IsSymmAt (h n) x

structure IsMetricAt (g : Tensor σ ι F E) (x : ι → F) : Prop where
  isSymmAt : IsSymmAt g x
  det_ne : (g 0 x).det ≠ 0

structure IsVolumeAt (g : Tensor σ ι F E) (μ : Scalar σ ι F E) (x : ι → F) : Prop where
  nice (n) : Cal.nice (μ n) x
  sq (n) : ∀ᶠ y in Cal.hood x, (pack μ y ^ 2) n = (-(packM g y).det) n

end

/-! ## Pointwise algebra of inverse and volume -/

variable [Fintype ι] [DecidableEq ι] [Finite σ] [Field E]

section
variable (g : Tensor σ ι F E) (x : ι → F)

theorem head_packM : Series.head.mapMatrix (packM g x) = g 0 x := rfl

theorem det_zero : (packM g x).det 0 = (g 0 x).det :=
  Series.head.map_det (packM g x)

theorem upper_zero : upper g 0 x = (g 0 x)⁻¹ := by
  ext i j
  rw [← packM_apply, packM_upper, Series.invM_zero, Series.C_zero, head_packM,
    Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]

variable {g x}

theorem isUnit_det (h : (g 0 x).det ≠ 0) : IsUnit (packM g x).det :=
  Series.isUnit_iff.mpr (by rw [det_zero]; exact h.isUnit)

theorem C_inv_det (h : (g 0 x).det ≠ 0) :
    Series.C (g 0 x).det⁻¹ (0 : MI σ) * (packM g x).det 0 = 1 := by
  rw [Series.C_zero, det_zero, inv_mul_cancel₀ h]

theorem upper_eq_inv (h : (g 0 x).det ≠ 0) :
    packM (upper g) x = (packM g x)⁻¹ := by
  rw [packM_upper]
  symm
  apply Matrix.inv_eq_right_inv
  apply Series.mul_invM
  exact C_inv_det h

variable [Algebra ℚ E]

theorem vol_zero (g : Tensor σ ι F E) (b) : vol g b 0 = b := by
  funext y
  rw [← pack_apply, pack_vol, Series.volM_zero, Series.C_zero]

theorem pack_vol_sq (h : (g 0 x).det ≠ 0) {b : (ι → F) → E}
    (hb : b x ^ 2 = -(g 0 x).det) :
    pack (vol g b) x ^ 2 = -(packM g x).det := by
  rw [pack_vol, sq]
  apply Series.volM_sq_neg (C_inv_det h) half_add_half
  rw [← map_mul, ← map_mul, ← sq, hb, neg_mul, mul_inv_cancel₀ h, map_neg, map_one]

end

/-! ## Jets -/

variable [Field F] [Cal.Streets F] [Cal.Spots F F] [LinearOrder F]
  [IsStrictOrderedRing F] [Cal.City F] [Cal.Spots F E]
variable {g h : Tensor σ ι F E} {x : ι → F}

theorem IsVolumeAt.pack_sq {μ : Scalar σ ι F E} (hμ : IsVolumeAt g μ x) :
    pack μ x ^ 2 = -(packM g x).det :=
  Series.ext fun n => Cal.hood_self (p := fun y => (pack μ y ^ 2) n = (-(packM g y).det) n)
    (hμ.sq n)

omit [Field F] [Cal.Spots F F] [LinearOrder F] [IsStrictOrderedRing F] [Cal.City F] [Finite σ] in
theorem IsMetricAt.zero (hg : IsMetricAt g x) : Spot.IsMetricAt (g 0) x :=
  ⟨(hg.isSymmAt 0).nice, (hg.isSymmAt 0).eventually_isSymm, hg.det_ne⟩

omit [Finite σ] [Field E] in
theorem IsSymmAt.isSymm (hh : IsSymmAt h x) : (packM h x).IsSymm :=
  Matrix.ext fun i j => Series.ext fun n => (hh n).isSymm.apply i j

theorem IsMetricAt.metric (hg : IsMetricAt g x) : IsMetric (packM g x) :=
  ⟨hg.isSymmAt.isSymm, isUnit_det hg.det_ne⟩

variable [Algebra F E] [Cal.Laws F E]

omit [Finite σ] in
theorem IsSymmAt.jet (hh : IsSymmAt h x) :
    IsSymmJet (packM h x) (packDM h x) (packDDM h x) where
  isSymm := hh.isSymm
  d_symm k := Matrix.ext fun i j => Series.ext fun n => ((hh n).jet.d_symm k).apply i j
  dd_symm k l := Matrix.ext fun i j => Series.ext fun n => ((hh n).jet.dd_symm k l).apply i j
  comm k l := Matrix.ext fun i j => Series.ext fun n => congrArg (· i j) ((hh n).jet.comm k l)

theorem IsMetricAt.jet (hg : IsMetricAt g x) :
    IsMetricJet (packM g x) (packDM g x) (packDDM g x) :=
  ⟨hg.isSymmAt.jet, hg.metric.isUnit_det⟩

/-! ## Linearity and lowering the jets -/

omit [Finite σ] [LinearOrder F] [IsStrictOrderedRing F] [Cal.City F]
  [Field F] [Cal.Spots F F] [Algebra F E] [Cal.Laws F E] in
theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot.LocalLinear.nsmul {κ σ A : Type}
    [AddCommGroup A] [Module E A]
    {f : ((ι → F) → Matrix κ σ E) → (ι → F) → A}
    (hf : Spot.LocalLinear f) (m : ℕ) {a} (ha : Cal.niceM a x) :
    f (m • a) x = m • f a x := by
  rw [← Nat.cast_smul_eq_nsmul E m a, ← Nat.cast_smul_eq_nsmul E m (f a x)]
  exact hf.smul _ ha

section
omit [LinearOrder F] [IsStrictOrderedRing F] [Cal.City F]

theorem packDM_euler (w : σ → E) (hg : ∀ n, Cal.niceM (g n) x) (i) :
    packDM (euler w g) x i = (packDM g x i).map (euler w) := by
  ext a b n
  exact congrArg (· i a b) (Spot.dm_linear.smul (n.weight w) (hg n))

omit [Finite σ]

theorem packDM_lower (k : σ) (hg : ∀ n, Cal.niceM (g n) x) (i) :
    packDM (g.lower k) x i = (packDM g x i).map (Series.lower k) := by
  ext a b n
  exact congrArg (· i a b) (Spot.dm_linear.nsmul (n k + 1) (hg (n + MI.basis k)))

theorem packDM_add (hg : ∀ n, Cal.niceM (g n) x) (hh : ∀ n, Cal.niceM (h n) x) :
    packDM (g + h) x = packDM g x + packDM h x := by
  ext i a b n
  exact congrArg (· i a b) (Spot.dm_linear.add (hg n) (hh n))

theorem packDM_congr (hg : ∀ n, Cal.niceM (g n) x) (e : ∀ n, g n =ᶠ[Cal.hood x] h n) :
    packDM g x = packDM h x := by
  ext i a b n
  exact congrArg (· i a b) (Spot.dm_linear.congr (hg n) (e n))

end

section

theorem packDDM_euler (w : σ → E) (hg : ∀ n, Cal.niceM (g n) x) (i j) :
    packDDM (euler w g) x i j = (packDDM g x i j).map (euler w) := by
  ext a b n
  exact congrArg (· i j a b) (Spot.ddm_linear.smul (n.weight w) (hg n))

omit [Finite σ]

theorem packDDM_lower (k : σ) (hg : ∀ n, Cal.niceM (g n) x) (i j) :
    packDDM (g.lower k) x i j = (packDDM g x i j).map (Series.lower k) := by
  ext a b n
  exact congrArg (· i j a b) (Spot.ddm_linear.nsmul (n k + 1) (hg (n + MI.basis k)))

theorem packDDM_add (hg : ∀ n, Cal.niceM (g n) x) (hh : ∀ n, Cal.niceM (h n) x) :
    packDDM (g + h) x = packDDM g x + packDDM h x := by
  ext i j a b n
  exact congrArg (· i j a b) (Spot.ddm_linear.add (hg n) (hh n))

theorem packDDM_congr (hg : ∀ n, Cal.niceM (g n) x) (e : ∀ n, g n =ᶠ[Cal.hood x] h n) :
    packDDM g x = packDDM h x := by
  ext i j a b n
  exact congrArg (· i j a b) (Spot.ddm_linear.congr (hg n) (e n))

end

variable [Algebra ℚ E]
variable (Λ : Series σ E) (μ : Scalar σ ι F E) (G : Tensor σ ι F E) {k : Tensor σ ι F E}

theorem linLagr_add (hh : ∀ n, Cal.niceM (h n) x) (hk : ∀ n, Cal.niceM (k n) x) :
    pack (linLagr Λ μ G (h + k)) x =
      pack (linLagr Λ μ G h) x + pack (linLagr Λ μ G k) x := by
  simp only [pack_linLagr, packM_add, packDM_add hh hk, packDDM_add hh hk,
    (EE.linLagr_linear ..).add]

theorem linDensity_add (hh : ∀ n, Cal.niceM (h n) x) (hk : ∀ n, Cal.niceM (k n) x) :
    packM (linDensity Λ μ G (h + k)) x =
      packM (linDensity Λ μ G h) x + packM (linDensity Λ μ G k) x := by
  simp only [packM_linDensity, packM_add, packDM_add hh hk, packDDM_add hh hk,
    (EE.linDensity_linear ..).add]

omit [LinearOrder F] [IsStrictOrderedRing F] [Cal.City F] in
theorem boundary_add (hh : ∀ n, Cal.niceM (h n) x) (hk : ∀ n, Cal.niceM (k n) x) :
    packV (boundary μ G (h + k)) x =
      packV (boundary μ G h) x + packV (boundary μ G k) x := by
  simp only [packV_boundary, packM_add, packDM_add hh hk, (EE.boundary_linear ..).add]

end Formal

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE
