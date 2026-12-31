module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot.Spot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Algebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Time

/-!
# Further curvature operators for fields

* `Spot` versions of Weyl, wave, and other operators from `Theory`.
* The field jets are symmetric for nice symmetric fields.
* Coordinate transformation of curvature (application of `Theory` at the pointwise jet).
* Linearity at a point.

See also `Geometry` for further results on the field curvature, including Bianchi identities.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE

set_option autoImplicit false

noncomputable section

section
namespace Spot

open Filter Cal
open scoped Matrix

variable {ι F E : Type} [Fintype ι] [DecidableEq ι]
variable [Field F] [Field E] [Algebra F E] [Streets F] [Spots F F] [Spots F E]
variable [Algebra ℚ E]

/-- Jacobian matrix over the coefficient field. -/
def jac (E : Type) [Field E] [Algebra F E] (f : (ι → F) → ι → F) (x : ι → F) :
    Matrix ι ι E :=
  (Jac f x).map (algebraMap F E)

def pull (f : (ι → F) → ι → F) (g : (ι → F) → Matrix ι ι E) (x : ι → F) :
    Matrix ι ι E :=
  EE.pull (jac E f x) (g (f x))

/-- A regular change of coordinates (no need to assume an actual inverse). -/
structure IsChartAt (f : (ι → F) → ι → F) (x : ι → F) : Prop where
  nice : niceV f x
  det_ne : (Jac f x).det ≠ 0

/-- A regular, germwise symmetric field. -/
structure IsSymmAt (g : (ι → F) → Matrix ι ι E) (x : ι → F) : Prop where
  nice : niceM g x
  eventually_isSymm : ∀ᶠ y in hood x, (g y).IsSymm

section Ops

variable (X : (ι → F) → ι → E) (W : (ι → F) → ι → ι → ι → ι → E) (x : ι → F)

def div : E :=
  ∑ i, dv X x i i

def dFour (a i j k l : ι) : E :=
  D a (fun y => W y i j k l) x

def lieFour : ι → ι → ι → ι → E :=
  EE.lieFour (X x) (dv X x) (W x) (dFour W x)

end Ops

def komar (μ : (ι → F) → E) (g : (ι → F) → Matrix ι ι E) (X : (ι → F) → ι → E)
    (x : ι → F) : Matrix ι ι E :=
  EE.komar (μ x) (g x)⁻¹ (nablaVec g X x)

section Weight

variable (z : (ι → F) → E) (g : (ι → F) → Matrix ι ι E) (x : ι → F)

def ds (i : ι) : E :=
  D i z x

def dds : Matrix ι ι E :=
  Matrix.of (dv (ds z) x)

def weightOne : ι → Matrix ι ι E :=
  EE.weightOne (z x) (ds z x) (g x) (dm g x)

def weightTwo : ι → ι → Matrix ι ι E :=
  EE.weightTwo (z x) (ds z x) (dds z x) (g x) (dm g x) (ddm g x)

end Weight

section Curvature

variable (g h t : (ι → F) → Matrix ι ι E) (W : (ι → F) → ι → ι → ι → ι → E)
variable (T : (ι → F) → ι → Matrix ι ι E) (w : (ι → F) → ι → E)
variable (z : (ι → F) → E) (x : ι → F)

def linRiemann : ι → ι → ι → ι → E :=
  EE.linRiemann (g x) (g x)⁻¹ (dm g x) (ddm g x) (h x) (dm h x) (ddm h x)

def schouten : Matrix ι ι E :=
  EE.schouten (g x) (g x)⁻¹ (dm g x) (ddm g x)

def linSchouten : Matrix ι ι E :=
  EE.linSchouten (g x) (g x)⁻¹ (dm g x) (ddm g x) (h x) (dm h x) (ddm h x)

def weyl : ι → ι → ι → ι → E :=
  EE.weyl (g x) (g x)⁻¹ (dm g x) (ddm g x)

def linWeyl : ι → ι → ι → ι → E :=
  EE.linWeyl (g x) (g x)⁻¹ (dm g x) (ddm g x) (h x) (dm h x) (ddm h x)

def varDivCov : ι → E :=
  EE.divCov (linInv (g x)⁻¹ (h x)) (christ g x) (t x) (dm t x) +
    EE.divCov (g x)⁻¹ (linChrist g h x) (t x) 0

def varDivDen : ι → E :=
  EE.divDen (linChrist g h x) (t x) 0

def nablaFour : ι → ι → ι → ι → ι → E :=
  EE.nablaFour (christ g x) (W x) (dFour W x)

def nablaThree : ι → ι → Matrix ι ι E :=
  EE.nablaThree (christ g x) (T x) (fun i j => dm (fun y => T y j) x i)

def second : ι → ι → Matrix ι ι E :=
  nablaThree g (nabla g h) x

def secondCov (i j k : ι) : E :=
  nabla g (fun y => Matrix.of (nablaCov g w y)) x i j k

def hess : Matrix ι ι E :=
  EE.hess (christ g x) (ds z x) (dds z x)

def wave : Matrix ι ι E :=
  ∑ i, ∑ j, (g x)⁻¹ i j • second g h x i j

def waveCov : ι → E :=
  ∑ i, ∑ j, (g x)⁻¹ i j • secondCov g w x i j

def bGauge : ι → E :=
  divCov g (fun y => rev (g y) (g y)⁻¹ (h y)) x

def deform : Matrix ι ι E :=
  Matrix.of fun i j => nablaCov g w x i j + nablaCov g w x j i

end Curvature

variable [LinearOrder F] [IsStrictOrderedRing F] [City F] [Laws F E]
variable {x : ι → F} {g h : (ι → F) → Matrix ι ι E}

/-! ## Field jets -/

section

omit [Algebra ℚ E]

omit [LinearOrder F] [IsStrictOrderedRing F] [City F] in
theorem dds_isSymm {z : (ι → F) → E} (hz : nice z x) : (dds z x).IsSymm := by
  ext i j
  exact D_comm hz j i

omit [LinearOrder F] [IsStrictOrderedRing F] [City F] [Algebra F E] [Spots F F] [Laws F E]
  [Field F] in
theorem IsMetricAt.isSymmAt (hg : IsMetricAt g x) : IsSymmAt g x :=
  ⟨hg.nice, hg.eventually_isSymm⟩

namespace IsSymmAt

omit [Field E] [Algebra F E] [Laws F E] in
theorem isSymm (hg : IsSymmAt g x) : (g x).IsSymm :=
  hood_self (x := x) (p := fun y => (g y).IsSymm) hg.eventually_isSymm

theorem eventually (hg : IsSymmAt g x) : ∀ᶠ y in hood x, IsSymmAt g y :=
  (hg.nice.eventually.and (hood_hood hg.eventually_isSymm)).mono fun _ h => ⟨h.1, h.2⟩

omit [LinearOrder F] [IsStrictOrderedRing F] [City F] in
theorem congr (hg : IsSymmAt g x) (e : g =ᶠ[hood x] h) : IsSymmAt h x := by
  refine ⟨hg.nice.congr e, ?_⟩
  filter_upwards [hg.eventually_isSymm, e] with y hy ey
  rwa [← ey]

theorem jet (hg : IsSymmAt g x) : IsSymmJet (g x) (dm g x) (ddm g x) :=
  ⟨hg.isSymm, dm_isSymm hg.nice hg.eventually_isSymm,
    ddm_isSymm hg.nice hg.eventually_isSymm, ddm_comm hg.nice⟩

end IsSymmAt

theorem IsMetricAt.jet (hg : IsMetricAt g x) : IsMetricJet (g x) (dm g x) (ddm g x) :=
  ⟨hg.isSymmAt.jet, hg.det_ne.isUnit⟩

end

namespace IsSymmAt

variable (hg : IsSymmAt g x)
include hg

theorem christ_symm (i j k : ι) : christ g x i j k = christ g x i k j :=
  EE.christ_symm _ hg.jet.d_symm i j k

theorem ricci_isSymm : (ricci g x).IsSymm :=
  hg.jet.ricci_isSymm hg.isSymm.inv

variable (Λ : E) (μ : (ι → F) → E)

theorem einstein_isSymm : (einstein Λ g x).IsSymm :=
  hg.jet.einstein_isSymm hg.isSymm.inv Λ

theorem density_isSymm : (density Λ μ g x).IsSymm :=
  hg.jet.density_isSymm hg.isSymm.inv Λ (μ x)

variable (hh : IsSymmAt h x)
include hh

theorem linRicci_isSymm : (linRicci g h x).IsSymm :=
  hg.jet.linRicci_isSymm hg.isSymm.inv hh.jet

theorem linEinstein_isSymm : (linEinstein Λ g h x).IsSymm :=
  hg.jet.linEinstein_isSymm hg.isSymm.inv hh.jet Λ

theorem linDensity_isSymm : (linDensity Λ μ g h x).IsSymm :=
  hg.jet.linDensity_isSymm hg.isSymm.inv hh.jet Λ (μ x)

end IsSymmAt

namespace IsMetricAt

variable (hg : IsMetricAt g x)
include hg

theorem nabla_self : nabla g g x = 0 :=
  hg.isMetric.nabla_self hg.jet.d_symm

theorem riemann_isCurv : IsCurv (riemann g x) :=
  hg.jet.riemann_isCurv

theorem weyl_isCurv : IsCurv (weyl g x) :=
  hg.jet.weyl_isCurv

theorem linRiemann_isCurv (hh : IsSymmAt h x) : IsCurv (linRiemann g h x) :=
  hg.jet.linRiemann_isCurv hh.jet

theorem linWeyl_isCurv (hh : IsSymmAt h x) : IsCurv (linWeyl g h x) :=
  hg.jet.linWeyl_isCurv hh.jet

end IsMetricAt

/-! ## Linearity

For example, `(linDensity_linear Λ μ g).add hh hk`.
-/

section Linear

variable {A κ σ : Type} [AddCommGroup A] [Module E A]

/-- Linear on regular germs (no regularity required of the output). -/
structure LocalLinear (f : ((ι → F) → Matrix κ σ E) → (ι → F) → A) : Prop where
  add {x : ι → F} {h k} (hh : niceM h x) (hk : niceM k x) :
    f (fun y => h y + k y) x = f h x + f k x
  smul {x : ι → F} {h} (a : E) (hh : niceM h x) :
    f (fun y => a • h y) x = a • f h x
  congr {x : ι → F} {h k} (hh : niceM h x) (e : h =ᶠ[hood x] k) :
    f h x = f k x

omit [Algebra ℚ E]

section

omit [LinearOrder F] [IsStrictOrderedRing F] [City F]

variable {τ : Type*} {s : Finset τ}

/-- Pointwise sum of regular fields. -/
theorem nice_sumM {a : τ → (ι → F) → Matrix κ σ E}
    (ha : ∀ t ∈ s, niceM (a t) x) :
    niceM (fun y => ∑ t ∈ s, a t y) x := by
  intro i j
  simp only [Matrix.sum_apply]
  exact nice_sum' fun t ht => ha t ht i j

namespace LocalLinear

variable {f : ((ι → F) → Matrix κ σ E) → (ι → F) → A}
variable {h k : (ι → F) → Matrix κ σ E}

theorem zero (hf : LocalLinear f) (x : ι → F) : f (fun _ => 0) x = 0 := by
  simpa only [zero_smul] using hf.smul (x := x) 0 (niceM.const 0)

omit [Field F] [Algebra F E] [Spots F F] [Laws F E] in
theorem neg (hf : LocalLinear f) (hh : niceM h x) : f (fun y => -h y) x = -f h x := by
  simpa only [neg_one_smul] using hf.smul (-1) hh

theorem sub (hf : LocalLinear f) (hh : niceM h x) (hk : niceM k x) :
    f (fun y => h y - k y) x = f h x - f k x := by
  simp only [sub_eq_add_neg]
  rw [hf.add hh hk.neg, hf.neg hk]

theorem sum (hf : LocalLinear f) {a : τ → (ι → F) → Matrix κ σ E}
    (ha : ∀ t ∈ s, niceM (a t) x) :
    f (fun y => ∑ t ∈ s, a t y) x = ∑ t ∈ s, f (a t) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, hf.zero]
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at ha
    simp only [Finset.sum_insert hi]
    rw [hf.add ha.1 (nice_sumM ha.2), ih ha.2]

theorem sum' (hf : LocalLinear f) {a : τ → (ι → F) → Matrix κ σ E}
    (ha : ∀ t ∈ s, niceM (a t) x) :
    f (∑ t ∈ s, a t) x = ∑ t ∈ s, f (a t) x := by
  rw [← hf.sum ha]
  congr 1
  funext y
  rw [Finset.sum_apply]

end LocalLinear
end

omit [LinearOrder F] [IsStrictOrderedRing F] [City F] in
theorem dm_linear : LocalLinear (dm (ι := ι) (F := F) (E := E) (κ := κ) (σ := σ)) :=
  ⟨fun hh hk => dm_add hh hk, fun a hh => dm_const_smul a hh, fun hh e => dm_congr hh e⟩

theorem ddm_linear : LocalLinear (ddm (ι := ι) (F := F) (E := E) (κ := κ) (σ := σ)) :=
  ⟨fun hh hk => ddm_add hh hk, fun a hh => ddm_const_smul a hh, fun hh e => ddm_congr hh e⟩

theorem linear_dm {f : (ι → F) → Matrix κ σ E → (ι → Matrix κ σ E) → A}
    (hf : ∀ x, JointLinear2 E (f x)) :
    LocalLinear (fun h x => f x (h x) (dm h x)) where
  add hh hk := by rw [dm_add hh hk, (hf _).add]
  smul a hh := by rw [dm_const_smul a hh, (hf _).smul]
  congr hh e := by rw [hood_self e, dm_congr hh e]

theorem linear_ddm
    {f : (ι → F) → Matrix κ σ E → (ι → Matrix κ σ E) → (ι → ι → Matrix κ σ E) → A}
    (hf : ∀ x, JointLinear3 E (f x)) :
    LocalLinear (fun h x => f x (h x) (dm h x) (ddm h x)) where
  add hh hk := by rw [dm_add hh hk, ddm_add hh hk, (hf _).add]
  smul a hh := by rw [dm_const_smul a hh, ddm_const_smul a hh, (hf _).smul]
  congr hh e := by rw [hood_self e, dm_congr hh e, ddm_congr hh e]

end Linear

section

variable (Λ : E) (μ : (ι → F) → E) (g : (ι → F) → Matrix ι ι E)

theorem linChrist_linear : LocalLinear (linChrist g) :=
  linear_dm fun x => EE.linChrist_linear (g x)⁻¹ (dm g x)

theorem linDChrist_linear : LocalLinear (linDChrist g) :=
  linear_ddm fun x => EE.linDChrist_linear (g x)⁻¹ (dm g x) (ddm g x)

theorem linRiemannUp_linear : LocalLinear (linRiemannUp g) :=
  linear_ddm fun x => EE.linRiemannUp_linear (g x)⁻¹ (dm g x) (ddm g x)

theorem linRicci_linear : LocalLinear (linRicci g) :=
  linear_ddm fun x => EE.linRicci_linear (g x)⁻¹ (dm g x) (ddm g x)

theorem linScalar_linear : LocalLinear (linScalar g) :=
  linear_ddm fun x => EE.linScalar_linear (g x)⁻¹ (dm g x) (ddm g x)

theorem linEinstein_linear : LocalLinear (linEinstein Λ g) :=
  linear_ddm fun x => EE.linEinstein_linear Λ (g x) (g x)⁻¹ (dm g x) (ddm g x)

theorem linDensity_linear : LocalLinear (linDensity Λ μ g) :=
  linear_ddm fun x => EE.linDensity_linear Λ (μ x) (g x) (g x)⁻¹ (dm g x) (ddm g x)

theorem linLagr_linear : LocalLinear (linLagr Λ μ g) :=
  linear_ddm fun x => EE.linLagr_linear Λ (μ x) (g x)⁻¹ (dm g x) (ddm g x)

theorem boundary_linear : LocalLinear (boundary μ g) :=
  linear_dm fun x => EE.boundary_linear (μ x) (g x)⁻¹ (dm g x)

theorem nabla_linear : LocalLinear (nabla g) :=
  linear_dm fun x => EE.nabla_linear (christ g x)

theorem divCov_linear : LocalLinear (divCov g) :=
  linear_dm fun x => EE.divCov_linear (g x)⁻¹ (christ g x)

theorem divDen_linear : LocalLinear (divDen g) :=
  linear_dm fun x => EE.divDen_linear (christ g x)

theorem linRiemann_linear : LocalLinear (linRiemann g) :=
  linear_ddm fun x => EE.linRiemann_linear (g x) (g x)⁻¹ (dm g x) (ddm g x)

theorem linSchouten_linear : LocalLinear (linSchouten g) :=
  linear_ddm fun x => EE.linSchouten_linear (g x) (g x)⁻¹ (dm g x) (ddm g x)

theorem linWeyl_linear : LocalLinear (linWeyl g) :=
  linear_ddm fun x => EE.linWeyl_linear (g x) (g x)⁻¹ (dm g x) (ddm g x)

end

/-! ## Pullback -/

variable {f f' : (ι → F) → ι → F}

section Pull

omit [Algebra ℚ E]

/-- Contravariant density. We transform with the Jacobian determinant (not absolute
value); likewise for volume, thus use as is with orientation-preserving changes. -/
def pullDen (f : (ι → F) → ι → F) (t : (ι → F) → Matrix ι ι E) (x : ι → F) :
    Matrix ι ι E :=
  (jac E f x).det • ((jac E f x)⁻¹ * t (f x) * ((jac E f x)⁻¹)ᵀ)

section

omit [LinearOrder F] [IsStrictOrderedRing F] [City F] [Streets F] [Spots F E] [Laws F E]
variable (E)

theorem jac_apply (f : (ι → F) → ι → F) (x : ι → F) (i j : ι) :
    jac E f x i j = algebraMap F E (D j (fun y => f y i) x) := rfl

theorem jac_self (f : (ι → F) → ι → F) (x : ι → F) :
    jac F f x = Jac f x := rfl

theorem det_jac (f : (ι → F) → ι → F) (x : ι → F) :
    (jac E f x).det = algebraMap F E (Jac f x).det :=
  ((algebraMap F E).map_det _).symm

theorem IsChartAt.det_jac_ne (hf : IsChartAt f x) : (jac E f x).det ≠ 0 := by
  rw [det_jac]
  exact (map_ne_zero _).mpr hf.det_ne

variable {E}

theorem pull_det : (pull f g x).det = (jac E f x).det ^ 2 * (g (f x)).det := by
  rw [pull, EE.pull, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, sq, mul_right_comm]

theorem pull_isSymm (h : (g (f x)).IsSymm) : (pull f g x).IsSymm := by
  simp only [Matrix.IsSymm, pull, EE.pull, Matrix.transpose_mul, Matrix.transpose_transpose,
    h.eq, Matrix.mul_assoc]

end

omit [Laws F E] in
theorem vol_pull {g : (ι → F) → Matrix ι ι F} :
    vol (pull f g) x = |(Jac f x).det| * vol g (f x) := by
  rw [vol, pull_det, rt_mul, rt_sq_abs, jac_self, vol]

section

omit [LinearOrder F] [IsStrictOrderedRing F] [City F]

theorem D_comp_jac {a : (ι → F) → E} (ha : nice a (f x)) (hf : niceV f x) (i : ι) :
    D i (fun y => a (f y)) x = ∑ j, jac E f x j i * D j a (f x) := by
  rw [D_comp ha hf]
  simp only [jac_apply, Algebra.smul_def]

theorem dm_comp_jac (hg : niceM g (f x)) (hf : niceV f x) (i : ι) :
    dm (fun y => g (f y)) x i = ∑ j, jac E f x j i • dm g (f x) j := by
  ext j k
  rw [Matrix.sum_apply]
  exact D_comp_jac (hg j k) hf i

variable [Laws F F]
variable (E)

theorem nice_jac (hf : niceV f x) : niceM (jac E f) x :=
  fun i j => nice_map (hf.jac i j)

theorem dm_jac_symm (hf : niceV f x) (i j k : ι) :
    dm (jac E f) x i k j = dm (jac E f) x j k i := by
  simp only [dm_apply, jac_apply, D_map ((hf k).diff _)]
  rw [D_comm (hf k) i j]

theorem IsChartAt.jet (hf : IsChartAt f x) :
    IsJacJet (jac E f x) (dm (jac E f) x) (ddm (jac E f) x) := by
  have n := nice_jac E hf.nice
  refine ⟨(hf.det_jac_ne E).isUnit, dm_jac_symm E hf.nice, fun a i j k => ?_, ddm_comm n⟩
  exact D_congr (nice_dm n i k j) (g := fun y => dm (jac E f) y j k i)
    (hf.nice.eventually.mono fun _ hy => dm_jac_symm E hy i j k) a

omit [Spots F E] [Laws F E] in
theorem jac_comp (hf : niceV f (f' x)) (hf' : niceV f' x) :
    jac E (fun y => f (f' y)) x = jac E f (f' x) * jac E f' x := by
  rw [jac, Jac_comp hf hf', Matrix.map_mul]
  rfl

variable {E}

theorem IsChartAt.eventually (hf : IsChartAt f x) : ∀ᶠ y in hood x, IsChartAt f y :=
  (hf.nice.eventually.and (hf.nice.jac.det.eventually_ne hf.det_ne)).mono fun _ h => ⟨h.1, h.2⟩

theorem IsChartAt.comp (hf : IsChartAt f (f' x)) (hf' : IsChartAt f' x) :
    IsChartAt (fun y => f (f' y)) x := by
  refine ⟨hf.nice.comp hf'.nice, ?_⟩
  rw [Jac_comp hf.nice hf'.nice, Matrix.det_mul]
  exact mul_ne_zero hf.det_ne hf'.det_ne

theorem nice_pull (hf : niceV f x) (hg : niceM g (f x)) : niceM (pull f g) x :=
  ((nice_jac E hf).transpose.mul (hg.comp hf)).mul (nice_jac E hf)

theorem nice_pullDen (hf : IsChartAt f x) (hg : niceM g (f x)) : niceM (pullDen f g) x := by
  have j := nice_jac E hf.nice
  have u := j.inv (hf.det_jac_ne E)
  exact ((u.mul (hg.comp hf.nice)).mul u.transpose).smul j.det

omit [Spots F E] [Laws F E] in
theorem pull_comp (hf : niceV f (f' x)) (hf' : niceV f' x) (g : (ι → F) → Matrix ι ι E) :
    pull (fun y => f (f' y)) g x = pull f' (pull f g) x := by
  simp only [pull, jac_comp E hf hf', EE.pull, Matrix.transpose_mul, Matrix.mul_assoc]

theorem dm_pull (hf : niceV f x) (hg : niceM g (f x)) :
    dm (pull f g) x = pullD (jac E f x) (dm (jac E f) x) (g (f x)) (dm g (f x)) := by
  have j := nice_jac E hf
  have m := hg.comp hf
  funext i
  unfold pull EE.pull pullD
  rw [dm_mul (j.transpose.mul m) j, dm_mul j.transpose m, dm_comp_jac hg hf, dm_transpose]

end

omit [LinearOrder F] [IsStrictOrderedRing F] [City F] in
theorem ddm_mul (hg : niceM g x) (hh : niceM h x) (i j : ι) :
    ddm (fun y => g y * h y) x i j =
      ddm g x i j * h x + dm g x j * dm h x i +
        (dm g x i * dm h x j + g x * ddm h x i j) := by
  have g' := nice_dm hg j
  have h' := nice_dm hh j
  have e := (hg.eventually.and hh.eventually).mono fun _ hy => dm_mul hy.1 hy.2 j
  unfold ddm
  rw [dm_congr (nice_dm (hg.mul hh) j)
    (g := fun y => dm g y j * h y + g y * dm h y j) e,
    dm_add (g'.mul hh) (hg.mul h'), Pi.add_apply, dm_mul g' hh, dm_mul hg h']

variable [Laws F F]

theorem ddm_comp_jac (hg : niceM g (f x)) (hf : niceV f x) (i j : ι) :
    ddm (fun y => g (f y)) x i j = ∑ b, (dm (jac E f) x i b j • dm g (f x) b +
      jac E f x b j • (∑ a, jac E f x a i • ddm g (f x) a b)) := by
  have e : (fun y => dm (fun z => g (f z)) y j) =ᶠ[hood x]
      fun y => ∑ b, jac E f y b j • dm g (f y) b := by
    filter_upwards [hf.eventually, (tendsto_hood hf).eventually hg.eventually] with y hy gy
    exact dm_comp_jac gy hy j
  have n : ∀ b, niceM (fun y => dm g (f y) b) x :=
    fun b => (nice_dm hg b).comp hf
  have m : ∀ b, nice (fun y => jac E f y b j) x :=
    fun b => nice_jac E hf b j
  rw [ddm, dm_congr (nice_dm (hg.comp hf) j) e,
    dm_linear.sum (a := fun b y => jac E f y b j • dm g (f y) b)
      (fun b _ => (n b).smul (m b)), Finset.sum_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [dm_smul (m b) (n b), dm_comp_jac (nice_dm hg b) hf]
  rfl

theorem ddm_pull (hf : niceV f x) (hg : niceM g (f x)) :
    ddm (pull f g) x =
    pullDD (jac E f x) (dm (jac E f) x) (ddm (jac E f) x)
      (g (f x)) (dm g (f x)) (ddm g (f x)) := by
  have n := nice_jac E hf
  have m := hg.comp hf
  funext i j
  unfold pull EE.pull
  rw [ddm_mul (n.transpose.mul m) n, ddm_mul n.transpose m, dm_mul n.transpose m,
    dm_mul n.transpose m, ddm_comp_jac hg hf, dm_comp_jac hg hf, dm_comp_jac hg hf]
  rfl

theorem IsSymmAt.pull (hg : IsSymmAt g (f x)) (hf : niceV f x) : IsSymmAt (Spot.pull f g) x :=
  ⟨nice_pull hf hg.nice,
    ((tendsto_hood hf).eventually hg.eventually_isSymm).mono fun _ h => pull_isSymm h⟩

theorem IsMetricAt.pull (hg : IsMetricAt g (f x)) (hf : IsChartAt f x) :
    IsMetricAt (Spot.pull f g) x := by
  have h := hg.isSymmAt.pull hf.nice
  refine ⟨h.nice, h.eventually_isSymm, ?_⟩
  rw [pull_det]
  exact mul_ne_zero (pow_ne_zero _ (hf.det_jac_ne E)) hg.det_ne

end Pull

section

omit [Algebra ℚ E] [Field F] [Algebra F E] [Streets F] [Spots F F] [Spots F E]
  [LinearOrder F] [IsStrictOrderedRing F] [City F] [Laws F E]
variable {J : Matrix ι ι E} {r : E}

theorem eq_of_push (hj : IsUnit J.det) {s t : Matrix ι ι E}
    (e : J * t * Jᵀ = r • s) : t = r • (J⁻¹ * s * (J⁻¹)ᵀ) := by
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← e, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hj, Matrix.one_mul, Matrix.mul_assoc, ← Matrix.transpose_mul,
    Matrix.nonsing_inv_mul _ hj, Matrix.transpose_one, Matrix.mul_one]

theorem vec_eq_of_push (hj : IsUnit J.det) {s t : ι → E}
    (e : J *ᵥ t = r • s) : t = r • (J⁻¹ *ᵥ s) := by
  rw [← Matrix.mulVec_smul, ← e, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hj,
    Matrix.one_mulVec]

end

namespace IsChartAt

variable [Laws F F] [Theory]
variable (hf : IsChartAt f x) (hg : IsMetricAt g (f x))
include hf hg

/-! ### Covariance of curvature -/

theorem pullFacts :
    PullFacts (jac E f x) (dm (jac E f) x) (ddm (jac E f) x)
      (g (f x)) (dm g (f x)) (ddm g (f x))
      (pull f g x) (dm (pull f g) x) (ddm (pull f g) x) := by
  rw [dm_pull hf.nice hg.nice, ddm_pull hf.nice hg.nice]
  exact (hf.jet E).pullFacts hg.jet

theorem pullVarFacts (hh : IsSymmAt h (f x)) :
    PullVarFacts (jac E f x)
      (g (f x)) (dm g (f x)) (ddm g (f x))
      (pull f g x) (dm (pull f g) x) (ddm (pull f g) x)
      (h (f x)) (dm h (f x)) (ddm h (f x))
      (pull f h x) (dm (pull f h) x) (ddm (pull f h) x) := by
  rw [dm_pull hf.nice hh.nice, ddm_pull hf.nice hh.nice]
  exact (hf.pullFacts hg).lin hh.jet

theorem inv_pull :
    jac E f x * (pull f g x)⁻¹ * (jac E f x)ᵀ = (g (f x))⁻¹ :=
  (hf.pullFacts hg).inv_pull

theorem christ_pull (i j k : ι) :
    ∑ a, jac E f x i a * christ (pull f g) x a j k =
      (∑ b, ∑ c, jac E f x b j * jac E f x c k * christ g (f x) i b c) +
        dm (jac E f) x j i k :=
  (hf.pullFacts hg).christ_pull i j k

theorem riemann_pull :
    riemann (pull f g) x =
    pullFour (jac E f x) (riemann g (f x)) :=
  (hf.pullFacts hg).riemann_pull

theorem ricci_pull :
    ricci (pull f g) x = pull f (ricci g) x :=
  (hf.pullFacts hg).ricci_pull

theorem scalar_pull :
    scalar (pull f g) x = scalar g (f x) :=
  (hf.pullFacts hg).scalar_pull

theorem weyl_pull :
    weyl (pull f g) x =
    pullFour (jac E f x) (weyl g (f x)) :=
  (hf.pullFacts hg).weyl_pull

theorem einstein_pull (Λ : E) :
    einstein Λ (pull f g) x = pull f (einstein Λ g) x :=
  (hf.pullFacts hg).einstein_pull Λ

section

variable (Λ : E) (μ : (ι → F) → E) {ν : (ι → F) → E}

theorem density_push (r : E) (hμ : ν x = r * μ (f x)) :
    jac E f x * density Λ ν (pull f g) x * (jac E f x)ᵀ =
      r • density Λ μ g (f x) := by
  rw [density, hμ]
  exact (hf.pullFacts hg).density_pull Λ (μ (f x)) r

theorem density_pull (hμ : ν x = (jac E f x).det * μ (f x)) :
    density Λ ν (pull f g) x = pullDen f (density Λ μ g) x :=
  eq_of_push (hf.det_jac_ne E).isUnit (hf.density_push hg Λ μ _ hμ)

theorem lagr_pull (r : E) (hμ : ν x = r * μ (f x)) :
    lagr Λ ν (pull f g) x = r * lagr Λ μ g (f x) := by
  rw [lagr, hμ]
  exact (hf.pullFacts hg).lagr_pull Λ (μ (f x)) r

end

variable (hh : IsSymmAt h (f x))
include hh

theorem linChrist_pull (i j k : ι) :
    ∑ a, jac E f x i a * linChrist (pull f g) (pull f h) x a j k =
      ∑ b, ∑ c, jac E f x b j * jac E f x c k * linChrist g h (f x) i b c :=
  (hf.pullVarFacts hg hh).linChrist_pull i j k

theorem linRiemann_pull :
    linRiemann (pull f g) (pull f h) x =
    pullFour (jac E f x) (linRiemann g h (f x)) :=
  (hf.pullVarFacts hg hh).linRiemann_pull

theorem linRicci_pull :
    linRicci (pull f g) (pull f h) x = pull f (linRicci g h) x :=
  (hf.pullVarFacts hg hh).linRicci_pull

theorem linScalar_pull :
    linScalar (pull f g) (pull f h) x = linScalar g h (f x) :=
  (hf.pullVarFacts hg hh).linScalar_pull

theorem linWeyl_pull :
    linWeyl (pull f g) (pull f h) x =
    pullFour (jac E f x) (linWeyl g h (f x)) :=
  (hf.pullVarFacts hg hh).linWeyl_pull

theorem linEinstein_pull (Λ : E) :
    linEinstein Λ (pull f g) (pull f h) x = pull f (linEinstein Λ g h) x :=
  (hf.pullVarFacts hg hh).linEinstein_pull Λ

section

variable (Λ : E) (μ : (ι → F) → E) {ν : (ι → F) → E}

theorem linDensity_push (r : E) (hμ : ν x = r * μ (f x)) :
    jac E f x * linDensity Λ ν (pull f g) (pull f h) x * (jac E f x)ᵀ =
      r • linDensity Λ μ g h (f x) := by
  rw [linDensity, hμ]
  exact (hf.pullVarFacts hg hh).linDensity_pull Λ (μ (f x)) r

theorem linDensity_pull (hμ : ν x = (jac E f x).det * μ (f x)) :
    linDensity Λ ν (pull f g) (pull f h) x = pullDen f (linDensity Λ μ g h) x :=
  eq_of_push (hf.det_jac_ne E).isUnit (hf.linDensity_push hg hh Λ μ _ hμ)

theorem linLagr_pull (r : E) (hμ : ν x = r * μ (f x)) :
    linLagr Λ ν (pull f g) (pull f h) x = r * linLagr Λ μ g h (f x) := by
  rw [linLagr, hμ]
  exact (hf.pullVarFacts hg hh).linLagr_pull Λ (μ (f x)) r

end

theorem boundary_pull (μ : (ι → F) → E) {ν : (ι → F) → E}
    (r : E) (hμ : ν x = r * μ (f x)) :
    jac E f x *ᵥ boundary ν (pull f g) (pull f h) x =
      r • boundary μ g h (f x) := by
  rw [boundary, hμ]
  exact (hf.pullVarFacts hg hh).boundary_pull (μ (f x)) r

end IsChartAt

/-! ## Constant metric scaling

For the density we specialize to the volume scaling of interest in dimension four.
Use `EE.density_rescale` etc directly for the general case.
-/

section

omit [LinearOrder F] [IsStrictOrderedRing F] [City F]

section

omit [Algebra ℚ E]

theorem IsMetricAt.smul (hg : IsMetricAt g x) {a : (ι → F) → E}
    (ha : Cal.nice a x) (hn : a x ≠ 0) :
    IsMetricAt (fun y => a y • g y) x := by
  refine ⟨hg.nice.smul ha, hg.eventually_isSymm.mono fun _ h => h.smul _, ?_⟩
  rw [Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ hn) hg.det_ne

theorem inv_smul {a : E} (ha : a ≠ 0) (G : Matrix ι ι E) :
    (a • G)⁻¹ = a⁻¹ • G⁻¹ := by
  by_cases h : IsUnit G.det
  · exact smul_inv_eq (mul_inv_cancel₀ ha) h
  · have h' : ¬ IsUnit (a • G).det := by
      rw [Matrix.det_smul]
      exact fun h' => h (isUnit_of_mul_isUnit_right h')
    rw [Matrix.nonsing_inv_apply_not_isUnit _ h', Matrix.nonsing_inv_apply_not_isUnit _ h,
      smul_zero]

end

variable {a : E} (ha : a ≠ 0) (hg : niceM g x)
include ha hg

theorem christ_smul : christ (fun y => a • g y) x = christ g x := by
  rw [christ, christ, dm_const_smul _ hg, inv_smul ha]
  simpa only [mul_one, one_smul] using christ_rescale (mul_inv_cancel₀ ha) 1 (g x)⁻¹ (dm g x)

theorem divDen_smul_metric (t : (ι → F) → Matrix ι ι E) :
    divDen (fun y => a • g y) t x = divDen g t x := by
  rw [divDen, christ_smul ha hg]
  rfl

theorem ricci_smul : ricci (fun y => a • g y) x = ricci g x := by
  rw [ricci, ricci, dm_const_smul _ hg, ddm_const_smul _ hg, inv_smul ha]
  simpa only [mul_one, one_pow, one_smul] using
    ricci_rescale (mul_inv_cancel₀ ha) 1 (g x)⁻¹ (dm g x) (ddm g x)

variable (Λ : E) (μ : (ι → F) → E) {ν : (ι → F) → E}

theorem density_smul (hμ : ν x = a ^ 2 * μ x) :
    density (a⁻¹ * Λ) ν (fun y => a • g y) x = density Λ μ g x := by
  rw [density, density, dm_const_smul _ hg, ddm_const_smul _ hg, inv_smul ha, hμ]
  have e := density_rescale (mul_inv_cancel₀ ha) 1 (a ^ 2) Λ (μ x) (g x) (g x)⁻¹ (dm g x) (ddm g x)
  simp only [one_pow, mul_one] at e
  rw [← mul_pow, mul_inv_cancel₀ ha, one_pow, one_smul] at e
  exact e

theorem linDensity_smul_metric (hh : niceM h x) (hμ : ν x = a ^ 2 * μ x) :
    linDensity (a⁻¹ * Λ) ν (fun y => a • g y) (fun y => a • h y) x =
      linDensity Λ μ g h x := by
  rw [linDensity, linDensity, dm_const_smul _ hg, ddm_const_smul _ hg, dm_const_smul _ hh,
    ddm_const_smul _ hh, inv_smul ha, hμ]
  have e := linDensity_rescale (mul_inv_cancel₀ ha) 1 (a ^ 2) Λ (μ x) (g x) (g x)⁻¹
    (dm g x) (ddm g x) (h x) (dm h x) (ddm h x)
  simp only [one_pow, mul_one] at e
  rw [← mul_pow, mul_inv_cancel₀ ha, one_pow, one_smul] at e
  exact e

end

theorem vol_smul {g : (ι → F) → Matrix ι ι F}
    (hd : Fintype.card ι = 4) (a : (ι → F) → F) :
    vol (fun y => a y • g y) x = a x ^ 2 * vol g x := by
  rw [vol, Matrix.det_smul, hd, show (4 : ℕ) = 2 * 2 from rfl, pow_mul,
    rt_mul, rt_sq_abs, abs_of_nonneg (sq_nonneg _), vol]

end Spot
end

/-! ## Hessian of a curvature-like tensor -/

variable {ι R : Type} [Fintype ι] [CommRing R]

def pullFive (J : Matrix ι ι R) (V : ι → ι → ι → ι → ι → R) (a i j k l : ι) : R :=
  ∑ b, J b a * pullFour J (V b) i j k l

def pullSix (J : Matrix ι ι R) (V : ι → ι → ι → ι → ι → ι → R) (a b i j k l : ι) : R :=
  ∑ c, J c a * pullFive J (V c) b i j k l

namespace Spot

open Cal

variable [DecidableEq ι]
variable {F E : Type} [Field E] [Algebra ℚ E] [Spots F E]
variable (g : (ι → F) → Matrix ι ι E)

def nablaFive (V : (ι → F) → ι → ι → ι → ι → ι → E) (x : ι → F)
    (a b i j k l : ι) : E :=
  nablaFour g (fun y => V y b) x a i j k l -
    ∑ c, christ g x c a b * V x c i j k l

def secondFour (W : (ι → F) → ι → ι → ι → ι → E) (x : ι → F) :
    ι → ι → ι → ι → ι → ι → E :=
  nablaFive g (nablaFour g W) x

end Spot

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE
