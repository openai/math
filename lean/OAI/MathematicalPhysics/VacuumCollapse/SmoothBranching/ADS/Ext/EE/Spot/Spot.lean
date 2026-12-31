module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Base

/-!
# Curvature of fields

Applying the curvature polynomials to fields with partial derivatives. This interface is
shared between ordinary real coordinates, and the zoom calculus in the exterior construction.

Arguments as in `CoordD`, with a final argument for the point of evaluation. Λ is still
a scalar (constant); μ now a field. Real volumes are canonical. For complex volumes, or
simply when not needing the canonical choice, use `IsVolumeAt`.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot

set_option autoImplicit false

noncomputable section

open Filter Cal
open scoped Matrix

variable {F E ι κ σ : Type} [Fintype ι] [DecidableEq ι]
variable [Field F] [Streets F]
variable [Field E] [Algebra ℚ E] [Spots F E]

def dm (g : (ι → F) → Matrix κ σ E) (x : ι → F) (i : ι) : Matrix κ σ E :=
  Matrix.of fun j k => D i (fun y => g y j k) x

def ddm (g : (ι → F) → Matrix κ σ E) (x : ι → F) (i j : ι) : Matrix κ σ E :=
  dm (fun y => dm g y j) x i

def dv (X : (ι → F) → κ → E) (x : ι → F) (i : ι) (j : κ) : E :=
  D i (fun y => X y j) x

/-- Absolute volume, real metric. -/
def vol (g : (ι → F) → Matrix ι ι F) (x : ι → F) : F :=
  rt (g x).det

structure IsMetricAt (g : (ι → F) → Matrix ι ι E) (x : ι → F) : Prop where
  nice : niceM g x
  eventually_isSymm : ∀ᶠ y in hood x, (g y).IsSymm
  det_ne : (g x).det ≠ 0

structure IsVolumeAt (g : (ι → F) → Matrix ι ι E) (μ : (ι → F) → E) (x : ι → F) : Prop where
  nice : nice μ x
  compat : ∀ᶠ y in hood x, ∀ i, D i μ y = linVol (μ y) (g y)⁻¹ (dm g y i)

section Ops

variable (Λ : E) (μ : (ι → F) → E)

section Curvature

variable (g h : (ι → F) → Matrix ι ι E) (w X : (ι → F) → ι → E) (x : ι → F)

def christ : ι → ι → ι → E :=
  EE.christ (g x)⁻¹ (dm g x)

def dChrist : ι → ι → ι → ι → E :=
  EE.dChrist (g x)⁻¹ (dm g x) (ddm g x)

def riemannUp : ι → ι → ι → ι → E :=
  EE.riemannUp (g x)⁻¹ (dm g x) (ddm g x)

def riemann : ι → ι → ι → ι → E :=
  EE.riemann (g x) (g x)⁻¹ (dm g x) (ddm g x)

def ricci : Matrix ι ι E :=
  EE.ricci (g x)⁻¹ (dm g x) (ddm g x)

def scalar : E :=
  EE.scalar (g x)⁻¹ (dm g x) (ddm g x)

def einstein : Matrix ι ι E :=
  EE.einstein Λ (g x) (g x)⁻¹ (dm g x) (ddm g x)

def density : Matrix ι ι E :=
  EE.density Λ (μ x) (g x) (g x)⁻¹ (dm g x) (ddm g x)

def lagr : E :=
  EE.lagr Λ (μ x) (g x)⁻¹ (dm g x) (ddm g x)

def linChrist : ι → ι → ι → E :=
  EE.linChrist (g x)⁻¹ (dm g x) (h x) (dm h x)

def linDChrist : ι → ι → ι → ι → E :=
  EE.linDChrist (g x)⁻¹ (dm g x) (ddm g x) (h x) (dm h x) (ddm h x)

def linRiemannUp : ι → ι → ι → ι → E :=
  EE.linRiemannUp (g x)⁻¹ (dm g x) (ddm g x) (h x) (dm h x) (ddm h x)

def linRicci : Matrix ι ι E :=
  EE.linRicci (g x)⁻¹ (dm g x) (ddm g x) (h x) (dm h x) (ddm h x)

def linScalar : E :=
  EE.linScalar (g x)⁻¹ (dm g x) (ddm g x) (h x) (dm h x) (ddm h x)

def linEinstein : Matrix ι ι E :=
  EE.linEinstein Λ (g x) (g x)⁻¹ (dm g x) (ddm g x) (h x) (dm h x) (ddm h x)

def linDensity : Matrix ι ι E :=
  EE.linDensity Λ (μ x) (g x) (g x)⁻¹ (dm g x) (ddm g x) (h x) (dm h x) (ddm h x)

def linLagr : E :=
  EE.linLagr Λ (μ x) (g x)⁻¹ (dm g x) (ddm g x) (h x) (dm h x) (ddm h x)

def boundary : ι → E :=
  EE.boundary (μ x) (g x)⁻¹ (dm g x) (h x) (dm h x)

def nabla : ι → Matrix ι ι E :=
  EE.nabla (christ g x) (h x) (dm h x)

def nablaCov : ι → ι → E :=
  EE.nablaCov (christ g x) (w x) (dv w x)

def nablaVec : ι → ι → E :=
  EE.nablaVec (christ g x) (X x) (dv X x)

def divCov : ι → E :=
  EE.divCov (g x)⁻¹ (christ g x) (h x) (dm h x)

def divDen : ι → E :=
  EE.divDen (christ g x) (h x) (dm h x)

end Curvature

variable (X : (ι → F) → ι → E) (h : (ι → F) → Matrix ι ι E) (x : ι → F)

def lieCov : Matrix ι ι E :=
  EE.lieCov (X x) (dv X x) (h x) (dm h x)

def lieDen : Matrix ι ι E :=
  EE.lieDen (X x) (dv X x) (h x) (dm h x)

end Ops

/-! ## Calculus -/

variable {x : ι → F}

section Def

omit [Field F] [Streets F] [Field E] [Algebra ℚ E]

theorem dm_apply (g : (ι → F) → Matrix κ σ E) (x : ι → F) (i : ι) (j : κ) (k : σ) :
    dm g x i j k = D i (fun y => g y j k) x := rfl

theorem ddm_apply (g : (ι → F) → Matrix κ σ E) (x : ι → F) (i j : ι) (k : κ) (l : σ) :
    ddm g x i j k l = D i (D j (fun y => g y k l)) x := rfl

theorem dv_apply (X : (ι → F) → κ → E) (x : ι → F) (i : ι) (j : κ) :
    dv X x i j = D i (fun y => X y j) x := rfl

theorem dm_transpose (g : (ι → F) → Matrix κ σ E) (x : ι → F) (i : ι) :
    dm (fun y => (g y)ᵀ) x i = (dm g x i)ᵀ := rfl

end Def

variable [Spots F F]

section Calculus

variable [Algebra F E] [Laws F E]

omit [Algebra ℚ E]

section Matrix

variable {f g : (ι → F) → Matrix κ σ E}

theorem nice_dm (hf : niceM f x) (i : ι) : niceM (fun y => dm f y i) x :=
  fun j k => (hf j k).diff i

theorem dm_congr (hf : niceM f x) (he : f =ᶠ[hood x] g) : dm f x = dm g x := by
  ext i j k
  exact D_congr (hf j k) (he.mono fun _ h => congrArg (fun m => m j k) h) i

theorem dm_const (c : Matrix κ σ E) (x : ι → F) : dm (fun _ => c) x = 0 := by
  ext i j k
  exact D_const i _

theorem dm_neg (hf : niceM f x) : dm (fun y => -f y) x = -dm f x := by
  ext i j k
  exact D_neg (hf j k) i

theorem dm_add (hf : niceM f x) (hg : niceM g x) :
    dm (fun y => f y + g y) x = dm f x + dm g x := by
  ext i j k
  exact D_add (hf j k) (hg j k) i

theorem dm_sub (hf : niceM f x) (hg : niceM g x) :
    dm (fun y => f y - g y) x = dm f x - dm g x := by
  ext i j k
  exact D_sub (hf j k) (hg j k) i

theorem dm_const_smul (a : E) (hf : niceM f x) :
    dm (fun y => a • f y) x = a • dm f x := by
  ext i j k
  exact D_const_mul a (hf j k) i

theorem dm_smul {a : (ι → F) → E} (ha : nice a x) (hf : niceM f x) (i : ι) :
    dm (fun y => a y • f y) x i = D i a x • f x + a x • dm f x i := by
  ext j k
  exact D_mul ha (hf j k) i

theorem dm_smul_base {a : (ι → F) → F} (ha : nice a x) (hf : niceM f x) (i : ι) :
    dm (fun y => a y • f y) x i = D i a x • f x + a x • dm f x i := by
  ext j k
  exact D_smul ha (hf j k) i

theorem dm_comp {τ : Type} [Fintype τ] [DecidableEq τ]
    {f : (τ → F) → Matrix κ σ E} {g : (ι → F) → τ → F}
    (hf : niceM f (g x)) (hg : niceV g x) (i : ι) :
    dm (fun y => f (g y)) x i = ∑ l, dv g x i l • dm f (g x) l := by
  ext j k
  rw [Matrix.sum_apply]
  exact D_comp (hf j k) hg i

end Matrix

section Vector

variable {f g : (ι → F) → κ → E}

theorem nice_dv (hf : niceV f x) (i : ι) : niceV (fun y => dv f y i) x :=
  fun j => (hf j).diff i

theorem dv_congr (hf : niceV f x) (he : f =ᶠ[hood x] g) : dv f x = dv g x := by
  ext i j
  exact D_congr (hf j) (he.mono fun _ h => congrArg (fun m => m j) h) i

theorem dv_const (c : κ → E) (x : ι → F) : dv (fun _ => c) x = 0 := by
  ext i j
  exact D_const i _

theorem dv_neg (hf : niceV f x) : dv (fun y => -f y) x = -dv f x := by
  ext i j
  exact D_neg (hf j) i

theorem dv_add (hf : niceV f x) (hg : niceV g x) :
    dv (fun y => f y + g y) x = dv f x + dv g x := by
  ext i j
  exact D_add (hf j) (hg j) i

theorem dv_sub (hf : niceV f x) (hg : niceV g x) :
    dv (fun y => f y - g y) x = dv f x - dv g x := by
  ext i j
  exact D_sub (hf j) (hg j) i

theorem dv_const_smul (a : E) (hf : niceV f x) :
    dv (fun y => a • f y) x = a • dv f x := by
  ext i j
  exact D_const_mul a (hf j) i

theorem dv_smul {a : (ι → F) → E} (ha : nice a x) (hf : niceV f x) (i : ι) :
    dv (fun y => a y • f y) x i = D i a x • f x + a x • dv f x i := by
  ext j
  exact D_mul ha (hf j) i

theorem dv_smul_base {a : (ι → F) → F} (ha : nice a x) (hf : niceV f x) (i : ι) :
    dv (fun y => a y • f y) x i = D i a x • f x + a x • dv f x i := by
  ext j
  exact D_smul ha (hf j) i

theorem dv_comp {τ : Type} [Fintype τ] [DecidableEq τ]
    {f : (τ → F) → κ → E} {g : (ι → F) → τ → F}
    (hf : niceV f (g x)) (hg : niceV g x) (i : ι) :
    dv (fun y => f (g y)) x i = ∑ l, dv g x i l • dv f (g x) l := by
  ext j
  rw [Finset.sum_apply]
  exact D_comp (hf j) hg i

end Vector

theorem D_dotProduct [Fintype κ] {f g : (ι → F) → κ → E}
    (hf : niceV f x) (hg : niceV g x) (i : ι) :
    D i (fun y => f y ⬝ᵥ g y) x = dv f x i ⬝ᵥ g x + f x ⬝ᵥ dv g x i := by
  simp only [dotProduct]
  rw [D_sum (fun j => (hf j).mul (hg j)), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => D_mul (hf j) (hg j) i

theorem dm_mul {τ : Type} [Fintype σ] {f : (ι → F) → Matrix κ σ E}
    {g : (ι → F) → Matrix σ τ E} (hf : niceM f x) (hg : niceM g x) (i : ι) :
    dm (fun y => f y * g y) x i = dm f x i * g x + f x * dm g x i := by
  ext j k
  exact D_dotProduct (hf j) (fun l => hg l k) i

theorem dv_mulVec [Fintype σ] {f : (ι → F) → Matrix κ σ E} {g : (ι → F) → σ → E}
    (hf : niceM f x) (hg : niceV g x) (i : ι) :
    dv (fun y => f y *ᵥ g y) x i = dm f x i *ᵥ g x + f x *ᵥ dv g x i := by
  ext j
  exact D_dotProduct (hf j) hg i

theorem dv_vecMul [Fintype κ] {f : (ι → F) → κ → E} {g : (ι → F) → Matrix κ σ E}
    (hf : niceV f x) (hg : niceM g x) (i : ι) :
    dv (fun y => f y ᵥ* g y) x i = dv f x i ᵥ* g x + f x ᵥ* dm g x i := by
  ext j
  exact D_dotProduct hf (fun l => hg l j) i

theorem dm_inv [Fintype κ] [DecidableEq κ] {f : (ι → F) → Matrix κ κ E}
    (hf : niceM f x) (hn : (f x).det ≠ 0) (i : ι) :
    dm (fun y => (f y)⁻¹) x i = linInv (f x)⁻¹ (dm f x i) := by
  have hu := hf.inv hn
  have h := dm_congr (hu.mul hf) (g := fun _ => 1)
    ((hf.det.eventually_ne hn).mono fun _ hy => Matrix.nonsing_inv_mul _ hy.isUnit)
  have d := dm_mul hu hf i
  rw [h, dm_const, Pi.zero_apply] at d
  have e := congrArg (· * (f x)⁻¹) d
  rw [zero_mul, add_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hn.isUnit, Matrix.mul_one] at e
  exact eq_neg_of_add_eq_zero_left e.symm

theorem dm_isSymm {g : (ι → F) → Matrix κ κ E}
    (hg : niceM g x) (hs : ∀ᶠ y in hood x, (g y).IsSymm) (i : ι) : (dm g x i).IsSymm :=
  congrFun (dm_congr hg.transpose (g := g) hs) i

variable {f g : (ι → F) → Matrix κ σ E}

theorem nice_ddm (hf : niceM f x) (i j : ι) : niceM (fun y => ddm f y i j) x :=
  nice_dm (nice_dm hf j) i

theorem ddm_comm (hf : niceM f x) (i j : ι) : ddm f x i j = ddm f x j i := by
  ext k l
  exact D_comm (hf k l) i j

theorem ddm_const (c : Matrix κ σ E) (x : ι → F) : ddm (fun _ => c) x = 0 := by
  funext i j
  simp only [ddm, dm_const, Pi.zero_apply]

-- For algebra laws on ddm each entry is scalar; no finiteness needed.

theorem ddm_neg (hf : niceM f x) : ddm (fun y => -f y) x = -ddm f x := by
  ext i j k l
  have h := (hf k l)
  have e := h.eventually.mono fun _ hy => D_neg hy j
  exact (D_congr (h.neg.diff j) (g := fun y => -dm f y j k l) e i).trans
    (D_neg (h.diff j) i)

theorem ddm_add (hf : niceM f x) (hg : niceM g x) :
    ddm (fun y => f y + g y) x = ddm f x + ddm g x := by
  ext i j k l
  have e := ((hf k l).eventually.and (hg k l).eventually).mono fun _ hy =>
    D_add hy.1 hy.2 j
  exact (D_congr ((hf.add hg k l).diff j) (g := fun y => dm f y j k l + dm g y j k l) e i).trans
    (D_add ((hf k l).diff j) ((hg k l).diff j) i)

theorem ddm_sub (hf : niceM f x) (hg : niceM g x) :
    ddm (fun y => f y - g y) x = ddm f x - ddm g x := by
  simp only [sub_eq_add_neg, ddm_add hf hg.neg, ddm_neg hg]

theorem ddm_const_smul (a : E) (hf : niceM f x) :
    ddm (fun y => a • f y) x = a • ddm f x := by
  ext i j k l
  have h := hf k l
  have e := h.eventually.mono fun _ hy => D_const_mul a hy j
  exact (D_congr (((nice_const a).mul h).diff j) (g := fun y => a * dm f y j k l) e i).trans
    (D_const_mul a (h.diff j) i)

variable [LinearOrder F] [IsStrictOrderedRing F] [City F]

theorem ddm_congr (hf : niceM f x) (he : f =ᶠ[hood x] g) : ddm f x = ddm g x := by
  ext i j k l
  apply D_congr ((hf k l).diff j)
  exact ((hf k l).eventually.and (hood_hood he)).mono fun _ hy =>
    D_congr hy.1 (hy.2.mono fun _ h => congrArg (fun m => m k l) h) j

theorem ddm_isSymm {g : (ι → F) → Matrix κ κ E}
    (hg : niceM g x) (hs : ∀ᶠ y in hood x, (g y).IsSymm) (i j : ι) :
    (ddm g x i j).IsSymm :=
  congrFun (congrFun (ddm_congr hg.transpose (g := g) hs) i) j

end Calculus

/-! ## Metric and volume predicates -/

variable [LinearOrder F] [IsStrictOrderedRing F] [City F]
variable {g g' : (ι → F) → Matrix ι ι E}

namespace IsMetricAt

omit [Algebra ℚ E]

theorem isSymm (hg : IsMetricAt g x) : (g x).IsSymm :=
  hood_self (x := x) (p := fun y => (g y).IsSymm) hg.eventually_isSymm

theorem isMetric (hg : IsMetricAt g x) : IsMetric (g x) :=
  ⟨hg.isSymm, hg.det_ne.isUnit⟩

variable [Algebra F E] [Laws F E]

theorem eventually (hg : IsMetricAt g x) : ∀ᶠ y in hood x, IsMetricAt g y :=
  ((hg.nice.eventually.and (hood_hood hg.eventually_isSymm)).and
    (hg.nice.det.eventually_ne hg.det_ne)).mono fun _ h => ⟨h.1.1, h.1.2, h.2⟩

theorem congr (hg : IsMetricAt g x) (he : g =ᶠ[hood x] g') : IsMetricAt g' x := by
  refine ⟨hg.nice.congr he, (hg.eventually_isSymm.and he).mono fun y h => ?_, ?_⟩
  · rw [← h.2]
    exact h.1
  · rw [← hood_self he]
    exact hg.det_ne

end IsMetricAt

namespace IsVolumeAt

variable {μ μ' : (ι → F) → E}

theorem D_eq (hμ : IsVolumeAt g μ x) (i : ι) :
    D i μ x = linVol (μ x) (g x)⁻¹ (dm g x i) :=
  hood_self hμ.compat i

variable [Algebra F E] [Laws F E]

theorem eventually (hμ : IsVolumeAt g μ x) : ∀ᶠ y in hood x, IsVolumeAt g μ y :=
  (hμ.nice.eventually.and (hood_hood hμ.compat)).mono fun _ h => ⟨h.1, h.2⟩

theorem congr (hμ : IsVolumeAt g μ x) (hg : niceM g x)
    (eg : g =ᶠ[hood x] g') (eμ : μ =ᶠ[hood x] μ') : IsVolumeAt g' μ' x := by
  refine ⟨hμ.nice.congr eμ, ?_⟩
  filter_upwards [hμ.eventually, hg.eventually, hood_hood eg, hood_hood eμ] with y hy hny egy eμy
  intro i
  rw [← D_congr hy.nice eμy, ← hood_self eμy, ← hood_self egy, ← dm_congr hny egy]
  exact hy.D_eq i

end IsVolumeAt

namespace IsMetricAt

variable {g : (ι → F) → Matrix ι ι F}

theorem vol_pos (hg : IsMetricAt g x) : 0 < vol g x :=
  rt_pos hg.det_ne

theorem vol_ne (hg : IsMetricAt g x) : vol g x ≠ 0 :=
  hg.vol_pos.ne'

theorem nice_vol [Laws F F] (hg : IsMetricAt g x) : Cal.nice (vol g) x :=
  nice_rt hg.nice.det hg.det_ne

end IsMetricAt

theorem vol_sq (g : (ι → F) → Matrix ι ι F) (x : ι → F) :
    vol g x ^ 2 = |(g x).det| :=
  rt_sq _

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot
