module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Formal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.More
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Time
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BTreeCore

/-!
# Ward identities for series of fields

See also F A3 on Ward identities for interactions, ADS bchirp and jfabric.
Here we give identities such as vanishing of the covariant divergence
of the density (Bianchi), or the first variation formulas, in the setting
of formal series of fields. In particular, to go together with our
series density etc., we can now work in a differential algebra (series
of field germs) and use general geometric identities there.

* Variation identities for lowering by a leg, or for Euler (tag-weight)
  derivatives (`lower_lagr`, etc.), even with varying $Λ$.
* Chart change for a fixed spacetime chart; also constant metric scaling.
* `Formal.IsMetricAt.first_variation`, `.divDen_density`, `.torque`.
* Lie variations, e.g. `linDensity_lie` and `boundary_lie`.
* Ward identity for a constant matrix (`trace_stress`).
* Joint families and the time derivative (`JointMetric.dot_lagr` etc.).
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE

set_option autoImplicit false

noncomputable section

open scoped Matrix

/-! ## Rescaling the Lagrangian variation -/

section
variable {ι R : Type} [Fintype ι] [CommRing R] [Algebra ℚ R]
variable {a b : R} (hab : a * b = 1) (c r Λ μ : R) (u : Matrix ι ι R) (dg : ι → Matrix ι ι R)
  (ddg : ι → ι → Matrix ι ι R) (h : Matrix ι ι R) (dh : ι → Matrix ι ι R)
  (ddh : ι → ι → Matrix ι ι R)
include hab

lemma linLagr_rescale :
    linLagr (b * c ^ 2 * Λ) (r * μ) (b • u) ((a * c) • dg) ((a * c ^ 2) • ddg)
      (a • h) ((a * c) • dh) ((a * c ^ 2) • ddh) =
      r * b * c ^ 2 * linLagr Λ μ u dg ddg h dh ddh := by
  have e := lagr_rescale (duo_mul_eq_one hab) (duo c 0) (duo r 0)
    (duo Λ 0) (duo μ (linVol μ u h)) (duoM u (linInv u h))
    (fun i => duoM (dg i) (dh i)) (fun i j => duoM (ddg i j) (ddh i j))
  simp only [duo_pow, duo_mul, zero_mul, add_zero, mul_zero, duoM_smul, zero_smul,
    duo_smul_d, duo_smul_dd, ← linInv_rescale hab, ← linVol_rescale hab, lagr_duo] at e
  exact congrArg TrivSqZeroExt.snd e

end

/-! ## Varying the density and Lagrangian (general rings) -/

section
variable {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [Algebra ℚ R]
variable {μ : R} {g : Matrix ι ι R}

theorem deriv_vol_of_sq_neg (δ : Derivation ℚ R R)
    (hg : IsMetric g) (hμ : μ ^ 2 = -g.det) :
    δ μ = linVol μ g⁻¹ (g.map δ) := by
  rw [← neg_one_mul] at hμ
  refine deriv_eq_linVol_of_sq δ hg ?_ ?_ hμ
  · rw [map_neg, δ.map_one_eq_zero, neg_zero]
  · apply isUnit_of_mul_isUnit_left (y := μ)
    rw [← pow_two, hμ]
    exact isUnit_one.neg.mul hg.isUnit_det

variable (δ : Derivation ℚ R R) (Λ : R) (hg : IsUnit g.det)
    (hμ : δ μ = linVol μ g⁻¹ (g.map δ))
    (dg : ι → Matrix ι ι R) (ddg : ι → ι → Matrix ι ι R)
include hg hμ

theorem deriv_density :
    (density Λ μ g g⁻¹ dg ddg).map δ =
      linDensity Λ μ g g⁻¹ dg ddg (g.map δ)
        (fun i => (dg i).map δ) (fun i j => (ddg i j).map δ) +
      (2 * μ * δ Λ) • g⁻¹ := by
  have e := map_density (tangent δ) Λ μ g g⁻¹ dg ddg
  simp only [tangent_apply, map_tangent, deriv_inv δ hg, hμ] at e
  rw [density_duo' (e := g.nonsing_inv_mul hg)] at e
  exact congrArg (Matrix.map · TrivSqZeroExt.snd) e

theorem deriv_lagr :
    δ (lagr Λ μ g⁻¹ dg ddg) =
      linLagr Λ μ g⁻¹ dg ddg (g.map δ)
        (fun i => (dg i).map δ) (fun i j => (ddg i j).map δ) +
      4 * μ * δ Λ := by
  have e := map_lagr (tangent δ) Λ μ g⁻¹ dg ddg
  simp only [tangent_apply, map_tangent, deriv_inv δ hg, hμ] at e
  rw [lagr_duo'] at e
  exact congrArg TrivSqZeroExt.snd e

end

/-! ## Series fields -/

namespace Formal
open Cal Filter

variable {σ ι F E : Type} [Fintype ι] [DecidableEq ι]

section

variable [Finite σ]

def lowerD {R : Type} [CommRing R] [Algebra ℚ R] (j : σ) :
    Derivation ℚ (Series σ R) (Series σ R) where
  toFun := Series.lower j
  map_add' := Series.lower_add j
  map_smul' q f := Series.ext fun _ => smul_comm _ _ _
  map_one_eq_zero' := Series.lower_one j
  leibniz' a b := (Series.lower_mul j a b).trans (by rw [add_comm, mul_comm _ b]; rfl)

end

variable {μ : Scalar σ ι F E} {g h : Tensor σ ι F E} {x : ι → F}

section
variable [Streets F] [Spots F E]

theorem IsSymmAt.nice (hh : IsSymmAt h x) (n) : niceM (h n) x :=
  (hh n).nice

theorem IsMetricAt.nice [Field E] (hg : IsMetricAt g x) (n) : niceM (g n) x :=
  hg.isSymmAt.nice n

end

/-! ## Lowering and Euler identities -/

section
variable [Field F] [Field E] [Streets F] [Spots F F] [Spots F E]
variable [LinearOrder F] [IsStrictOrderedRing F] [City F]
variable [Algebra F E] [Laws F E] [Algebra ℚ E]
variable [Finite σ]

namespace IsMetricAt

variable (hg : IsMetricAt g x)
include hg

omit [Algebra F E] [Laws F E] in
theorem deriv_vol (hμ : IsVolumeAt g μ x)
    (δ : Derivation ℚ (Series σ E) (Series σ E)) :
    δ (pack μ x) =
      EE.linVol (pack μ x) (packM g x)⁻¹ ((packM g x).map δ) :=
  deriv_vol_of_sq_neg δ hg.metric hμ.pack_sq

variable (Λ : Series σ E) (hμ : IsVolumeAt g μ x)
include hμ

section
variable (j : σ)

omit [Algebra F E] [Laws F E] in
theorem lower_volume :
    pack (Series.lower j μ) x = pack (linVol μ g (Series.lower j g)) x := by
  rw [pack_linVol, upper_eq_inv hg.det_ne]
  exact hg.deriv_vol hμ (lowerD j)

theorem lower_density :
    packM (Series.lower j (density Λ μ g)) x =
      packM (linDensity Λ μ g (Series.lower j g)) x +
        (2 * pack μ x * Series.lower j Λ) • packM (upper g) x := by
  rw [packM_lower, packM_density, packM_linDensity, upper_eq_inv hg.det_ne,
    funext (packDM_lower j hg.nice),
    funext fun i => funext (packDDM_lower j hg.nice i)]
  exact deriv_density (lowerD j) _ hg.metric.isUnit_det (hg.deriv_vol hμ _) _ _

theorem lower_lagr :
    pack (Series.lower j (lagr Λ μ g)) x =
      pack (linLagr Λ μ g (Series.lower j g)) x + 4 * pack μ x * Series.lower j Λ := by
  rw [pack_lower, pack_lagr, pack_linLagr, upper_eq_inv hg.det_ne,
    funext (packDM_lower j hg.nice),
    funext fun i => funext (packDDM_lower j hg.nice i)]
  exact deriv_lagr (lowerD j) _ hg.metric.isUnit_det (hg.deriv_vol hμ _) _ _

end

section
variable (j : σ → E)

omit [Algebra F E] [Laws F E] in
theorem euler_volume :
    pack (euler j μ) x = pack (linVol μ g (euler j g)) x := by
  rw [pack_linVol, upper_eq_inv hg.det_ne]
  exact hg.deriv_vol hμ (Series.weightD j)

theorem euler_density :
    packM (euler j (density Λ μ g)) x =
      packM (linDensity Λ μ g (euler j g)) x +
        (2 * pack μ x * euler j Λ) • packM (upper g) x := by
  rw [packM_euler, packM_density, packM_linDensity, upper_eq_inv hg.det_ne,
    funext (packDM_euler j hg.nice),
    funext fun i => funext (packDDM_euler j hg.nice i)]
  exact deriv_density (Series.weightD j) _ hg.metric.isUnit_det (hg.deriv_vol hμ _) _ _

theorem euler_lagr :
    pack (euler j (lagr Λ μ g)) x =
      pack (linLagr Λ μ g (euler j g)) x + 4 * pack μ x * euler j Λ := by
  rw [pack_euler, pack_lagr, pack_linLagr, upper_eq_inv hg.det_ne,
    funext (packDM_euler j hg.nice),
    funext fun i => funext (packDDM_euler j hg.nice i)]
  exact deriv_lagr (Series.weightD j) _ hg.metric.isUnit_det (hg.deriv_vol hμ _) _ _

end

end IsMetricAt
end

/-! ## Coefficient extraction for products with constants -/

namespace Coeff
variable [Field E] [Finite σ]
variable (n : MI σ) (a : E) (A : Matrix ι ι E) (B : Matrix ι ι (Series σ E))

omit [Fintype ι] [DecidableEq ι] [Field E] [Finite σ] in
theorem ext {B B' : Matrix ι ι (Series σ E)} (e : ∀ n, Series.mat B n = Series.mat B' n) :
    B = B' :=
  congrArg Series.unmat (Series.ext e)

omit [Fintype ι] [DecidableEq ι] [Finite σ] in
theorem sum {α : Type*} [Fintype α] (B : α → Matrix ι ι (Series σ E)) :
    Series.mat (∑ i, B i) n = ∑ i, Series.mat (B i) n := by
  ext
  simp only [Series.mat_apply, Matrix.sum_apply, Series.sum_apply]

omit [Fintype ι] [DecidableEq ι] in
theorem smul : Series.mat (Series.C (σ := σ) a • B) n = a • Series.mat B n :=
  Matrix.ext fun _ _ => Series.C_mul_apply ..

theorem left :
    Series.mat (Series.C.mapMatrix A * B) n = A * Series.mat B n := by
  rw [Series.mat_mul, ← Series.unmat_C, Series.mat_unmat, Series.C_mul_apply]

theorem right :
    Series.mat (B * Series.C.mapMatrix A) n = Series.mat B n * A := by
  rw [Series.mat_mul, ← Series.unmat_C, Series.mat_unmat, Series.mul_C_apply]

theorem map_transpose :
    ((Series.C (σ := σ)).mapMatrix A)ᵀ = Series.C.mapMatrix Aᵀ := rfl

theorem pull :
    Series.mat (EE.pull (Series.C.mapMatrix A) B) n = EE.pull A (Series.mat B n) := by
  rw [EE.pull, right, map_transpose, left]; rfl

end Coeff

/-! ## Scaling -/

section
variable [Field F] [Field E] [Streets F] [Spots F F] [Spots F E] [Algebra F E] [Laws F E]

private theorem smul_symm {h : (ι → F) → Matrix ι ι E} (hh : Spot.IsSymmAt h x) (a : E) :
    Spot.IsSymmAt (a • h) x :=
  ⟨hh.nice.smul (nice_const a), hh.eventually_isSymm.mono fun _ he => he.smul a⟩

theorem IsSymmAt.smul (hh : IsSymmAt h x) (a : E) : IsSymmAt (a • h) x :=
  fun n => smul_symm (hh n) a

theorem IsSymmAt.lower (hh : IsSymmAt h x) (j : σ) : IsSymmAt (h.lower j) x := by
  intro n
  rw [Series.lower_apply, ← Nat.cast_smul_eq_nsmul E (n j + 1)]
  exact smul_symm (hh _) _

theorem IsMetricAt.smul (hg : IsMetricAt g x) {a : E} (ha : a ≠ 0) : IsMetricAt (a • g) x :=
  ⟨hg.isSymmAt.smul a, (hg.zero.smul (nice_const a) ha).det_ne⟩

variable [Finite σ]

theorem IsSymmAt.euler (hh : IsSymmAt h x) (w : σ → E) : IsSymmAt (euler w h) x :=
  fun n => smul_symm (hh n) _

omit [Field F] [Streets F] [Spots F F] [Spots F E] [Algebra F E] [Laws F E]
  [Fintype ι] [DecidableEq ι] in
theorem packM_smul_C (a : E) :
    packM (a • g) x = Series.C (σ := σ) a • packM g x :=
  Coeff.ext fun n => (Coeff.smul n a (packM g x)).symm

theorem packDM_smul (a : E) (hg : ∀ n, niceM (g n) x) :
    packDM (a • g) x = Series.C (σ := σ) a • packDM g x := by
  funext i
  refine Coeff.ext fun n => ?_
  rw [Pi.smul_apply, Coeff.smul]
  exact congrFun (Spot.dm_linear.smul a (hg n)) i

variable [LinearOrder F] [IsStrictOrderedRing F] [City F]

theorem packDDM_smul (a : E) (hg : ∀ n, niceM (g n) x) :
    packDDM (a • g) x = Series.C (σ := σ) a • packDDM g x := by
  funext i j
  refine Coeff.ext fun n => ?_
  rw [Pi.smul_apply, Pi.smul_apply, Coeff.smul]
  exact congrFun (congrFun (Spot.ddm_linear.smul a (hg n)) i) j

variable [Algebra ℚ E] (Λ : Series σ E) (μ : Scalar σ ι F E)

theorem linLagr_smul (G : Tensor σ ι F E) (a : E) (hh : ∀ n, niceM (h n) x) :
    pack (linLagr Λ μ G (a • h)) x =
      Series.C (σ := σ) a • pack (linLagr Λ μ G h) x := by
  rw [pack_linLagr, packM_smul_C, packDM_smul a hh, packDDM_smul a hh,
    (EE.linLagr_linear ..).smul]
  rfl

theorem linLagr_congr (G : Tensor σ ι F E) (hg : ∀ n, niceM (g n) x)
    (e : ∀ n, g n =ᶠ[hood x] h n) :
    pack (linLagr Λ μ G g) x = pack (linLagr Λ μ G h) x := by
  have eq : packM g x = packM h x :=
    Coeff.ext fun n => hood_self (p := fun y => g n y = h n y) (e n)
  rw [pack_linLagr, eq, packDM_congr hg e, packDDM_congr hg e]; rfl

theorem linDensity_smul (G : Tensor σ ι F E) (a : E) (hh : ∀ n, niceM (h n) x) :
    packM (linDensity Λ μ G (a • h)) x =
      Series.C (σ := σ) a • packM (linDensity Λ μ G h) x := by
  rw [packM_linDensity, packM_smul_C, packDM_smul a hh, packDDM_smul a hh,
    (EE.linDensity_linear ..).smul]
  rfl

theorem linDensity_congr (G : Tensor σ ι F E) (hg : ∀ n, niceM (g n) x)
    (e : ∀ n, g n =ᶠ[hood x] h n) :
    packM (linDensity Λ μ G g) x = packM (linDensity Λ μ G h) x := by
  have eq : packM g x = packM h x :=
    Coeff.ext fun n => hood_self (p := fun y => g n y = h n y) (e n)
  rw [packM_linDensity, eq, packDM_congr hg e, packDDM_congr hg e]; rfl

end

section
variable [Field F] [Field E] [Streets F] [Spots F F] [Spots F E]
variable [LinearOrder F] [IsStrictOrderedRing F] [City F]
variable [Algebra F E] [Laws F E] [Algebra ℚ E]
variable [Finite σ]

namespace IsMetricAt
variable (hg : IsMetricAt g x)
include hg

omit [Algebra F E] [Laws F E] in
theorem boundary_self (μ : Scalar σ ι F E) : packV (boundary μ g g) x = 0 := by
  rw [packV_boundary, upper_eq_inv hg.det_ne]
  exact hg.metric.boundary_self _

theorem linDensity_self (hd : Fintype.card ι = 4) (Λ : Series σ E) (μ : Scalar σ ι F E) :
    packM (linDensity Λ μ g g) x = (2 * pack μ x * Λ) • packM (upper g) x := by
  rw [packM_linDensity, upper_eq_inv hg.det_ne]
  exact hg.jet.linDensity_self hd _ _

theorem linLagr_self (hd : Fintype.card ι = 4) (Λ : Series σ E) (μ : Scalar σ ι F E) :
    pack (linLagr Λ μ g g) x = pack (lagr Λ μ g) x + 4 * pack μ x * Λ := by
  rw [pack_linLagr, pack_lagr, upper_eq_inv hg.det_ne]
  exact hg.jet.linLagr_self hd _ _

variable {a : E} (ha : a ≠ 0)
include ha

omit hg [Algebra ℚ E] in
private theorem ca : Series.C (σ := σ) a * Series.C a⁻¹ = 1 := by
  rw [← map_mul, mul_inv_cancel₀ ha, map_one]

omit [Algebra ℚ E] in
theorem upper_smul :
    packM (upper (a • g)) x = Series.C (σ := σ) a⁻¹ • packM (upper g) x := by
  rw [upper_eq_inv (hg.smul ha).det_ne, upper_eq_inv hg.det_ne, packM_smul_C]
  exact smul_inv_eq (ca ha) hg.metric.isUnit_det

omit hg [Algebra ℚ E] in
private theorem ca2 : Series.C (σ := σ) a ^ 2 * Series.C a⁻¹ = Series.C a := by
  rw [sq, mul_assoc, ca ha, mul_one]

variable (Λ : Series σ E) (μ : Scalar σ ι F E) {ν : Scalar σ ι F E}
variable (hμ : pack ν x = Series.C a ^ 2 * pack μ x)
include hμ

theorem density_smul :
    packM (density (Series.C a⁻¹ * Λ) ν (a • g)) x =
      packM (density Λ μ g) x := by
  rw [packM_density, hg.upper_smul ha, hμ, packM_smul_C, packDM_smul a hg.nice,
    packDDM_smul a hg.nice]
  have e := density_rescale (ca ha) 1 (Series.C a ^ 2) Λ (pack μ x)
    (packM g x) (packM (upper g) x) (packDM g x) (packDDM g x)
  simp only [one_pow, mul_one] at e
  rw [← mul_pow, ca ha, one_pow, one_smul] at e
  exact e

theorem lagr_smul :
    pack (lagr (Series.C a⁻¹ * Λ) ν (a • g)) x =
      Series.C (σ := σ) a * pack (lagr Λ μ g) x := by
  rw [pack_lagr, hg.upper_smul ha, hμ, packDM_smul a hg.nice,
    packDDM_smul a hg.nice]
  have e := lagr_rescale (ca ha) 1 (Series.C a ^ 2) Λ (pack μ x)
    (packM (upper g) x) (packDM g x) (packDDM g x)
  simp only [one_pow, mul_one] at e
  rw [ca2 ha] at e
  exact e

theorem linDensity_smul (hh : ∀ n, niceM (h n) x) :
    packM (linDensity (Series.C a⁻¹ * Λ) ν (a • g) (a • h)) x =
      packM (linDensity Λ μ g h) x := by
  rw [packM_linDensity, hg.upper_smul ha, hμ, packM_smul_C, packDM_smul a hg.nice,
    packDDM_smul a hg.nice, packM_smul_C, packDM_smul a hh, packDDM_smul a hh]
  have e := linDensity_rescale (ca ha) 1 (Series.C a ^ 2) Λ (pack μ x)
    (packM g x) (packM (upper g) x) (packDM g x) (packDDM g x)
    (packM h x) (packDM h x) (packDDM h x)
  simp only [one_pow, mul_one] at e
  rw [← mul_pow, ca ha, one_pow, one_smul] at e
  exact e

theorem linLagr_smul (hh : ∀ n, niceM (h n) x) :
    pack (linLagr (Series.C a⁻¹ * Λ) ν (a • g) (a • h)) x =
      Series.C (σ := σ) a * pack (linLagr Λ μ g h) x := by
  rw [pack_linLagr, hg.upper_smul ha, hμ, packDM_smul a hg.nice,
    packDDM_smul a hg.nice, packM_smul_C, packDM_smul a hh, packDDM_smul a hh]
  have e := linLagr_rescale (ca ha) 1 (Series.C a ^ 2) Λ (pack μ x)
    (packM (upper g) x) (packDM g x) (packDDM g x)
    (packM h x) (packDM h x) (packDDM h x)
  simp only [one_pow, mul_one] at e
  rw [ca2 ha] at e
  exact e

theorem boundary_smul (hh : ∀ n, niceM (h n) x) :
    packV (boundary ν (a • g) (a • h)) x =
      Series.C (σ := σ) a • packV (boundary μ g h) x := by
  rw [packV_boundary, hg.upper_smul ha, hμ, packDM_smul a hg.nice, packM_smul_C, packDM_smul a hh]
  have e := boundary_rescale (ca ha) 1 (Series.C a ^ 2) (pack μ x)
    (packM (upper g) x) (packDM g x)
    (packM h x) (packDM h x)
  simp only [mul_one] at e
  rw [ca2 ha] at e
  exact e

end IsMetricAt
end

/-! ## Chart changes -/

variable [Field F] [Field E] [Spots F F] [Algebra F E]
variable {f : (ι → F) → ι → F}

def pull (f : (ι → F) → ι → F) (g : Tensor σ ι F E) : Tensor σ ι F E :=
  g.map (Spot.pull f)

theorem pull_apply (n) : pull f g n = Spot.pull f (g n) := rfl

section
variable (σ E)
variable [Finite σ]
variable (f : (ι → F) → ι → F) (x : ι → F)

/-- Jacobian as constant series. -/
def jac : Matrix ι ι (Series σ E) :=
  Series.C.mapMatrix (Spot.jac E f x)

theorem det_jac : (jac σ E f x).det = Series.C (Spot.jac E f x).det := by
  rw [jac, (Series.C (σ := σ)).map_det (Spot.jac E f x)]

variable [Spots F E]

def jacD (i : ι) : Matrix ι ι (Series σ E) :=
  Series.C.mapMatrix (Spot.dm (Spot.jac E f) x i)

def jacDD (i j : ι) : Matrix ι ι (Series σ E) :=
  Series.C.mapMatrix (Spot.ddm (Spot.jac E f) x i j)

end

theorem packM_pull [Finite σ] :
    packM (pull f g) x = EE.pull (jac σ E f x) (packM g (f x)) := by
  unfold jac
  refine Coeff.ext fun n => ?_
  rw [Coeff.pull]
  rfl

variable [Streets F] [Spots F E] [Laws F E] [Laws F F]
variable [Finite σ]

theorem jac_jet (σ E : Type) [Finite σ] [Field E] [Spots F E] [Algebra F E] [Laws F E]
    (hf : Spot.IsChartAt f x) :
    IsJacJet (jac σ E f x) (jacD σ E f x) (jacDD σ E f x) where
  isUnit_det := by rw [det_jac]; exact (hf.jet E).isUnit_det.map _
  mixed i j k := congrArg Series.C ((hf.jet E).mixed i j k)
  dd_mixed a i j k := congrArg Series.C ((hf.jet E).dd_mixed a i j k)
  comm i j := congrArg Series.C.mapMatrix ((hf.jet E).comm i j)

private theorem map_app (A : Matrix ι ι E) (i j) :
    (Series.C (σ := σ)).mapMatrix A i j = Series.C (A i j) := rfl

theorem packDM_pull (hf : niceV f x) (hg : ∀ n, niceM (g n) (f x)) :
    packDM (pull f g) x =
      pullD (jac σ E f x) (jacD σ E f x) (packM g (f x)) (packDM g (f x)) := by
  funext i
  refine Coeff.ext fun n => ?_
  simp only [jac, jacD, pullD, Coeff.map_transpose, Series.mat_add, Series.add_apply, Coeff.sum,
    Coeff.right, Coeff.left, map_app, Coeff.smul]
  exact congrFun (Spot.dm_pull hf (hg n)) i

variable [LinearOrder F] [IsStrictOrderedRing F] [City F]

theorem packDDM_pull (hf : niceV f x) (hg : ∀ n, niceM (g n) (f x)) :
    packDDM (pull f g) x =
      pullDD (jac σ E f x) (jacD σ E f x) (jacDD σ E f x)
        (packM g (f x)) (packDM g (f x)) (packDDM g (f x)) := by
  funext i j
  refine Coeff.ext fun n => ?_
  simp only [jac, jacD, jacDD, pullDD, Coeff.map_transpose, Series.mat_add, Series.add_apply,
    Coeff.sum, Coeff.right, Coeff.left, map_app, Coeff.smul]
  exact congrFun (congrFun (Spot.ddm_pull hf (hg n)) i) j

omit [Finite σ] in
theorem IsSymmAt.pull (hh : IsSymmAt h (f x)) (hf : niceV f x) : IsSymmAt (pull f h) x :=
  fun n => (hh n).pull hf

omit [Finite σ] in
theorem IsMetricAt.pull (hg : IsMetricAt g (f x)) (hf : Spot.IsChartAt f x) :
    IsMetricAt (pull f g) x :=
  ⟨hg.isSymmAt.pull hf.nice, (hg.zero.pull hf).det_ne⟩

variable [Algebra ℚ E]
section
variable [Theory]
variable (hf : Spot.IsChartAt f x) (hg : IsMetricAt g (f x))
include hf hg

theorem pullFacts :
    PullFacts (jac σ E f x) (jacD σ E f x) (jacDD σ E f x)
      (packM g (f x)) (packDM g (f x)) (packDDM g (f x))
      (packM (pull f g) x) (packDM (pull f g) x) (packDDM (pull f g) x) := by
  rw [packM_pull, packDM_pull hf.nice hg.nice, packDDM_pull hf.nice hg.nice]
  exact (jac_jet σ E hf).pullFacts hg.jet

theorem pullVarFacts (hh : IsSymmAt h (f x)) :
    PullVarFacts (jac σ E f x)
      (packM g (f x)) (packDM g (f x)) (packDDM g (f x))
      (packM (pull f g) x) (packDM (pull f g) x) (packDDM (pull f g) x)
      (packM h (f x)) (packDM h (f x)) (packDDM h (f x))
      (packM (pull f h) x) (packDM (pull f h) x) (packDDM (pull f h) x) := by
  rw [packM_pull (g := h), packDM_pull hf.nice hh.nice, packDDM_pull hf.nice hh.nice]
  exact (pullFacts hf hg).lin hh.jet

variable (Λ : Series σ E) (μ : Scalar σ ι F E) {ν : Scalar σ ι F E}
variable (r : Series σ E) (hμ : pack ν x = r * pack μ (f x))
include hμ

theorem density_pull :
    jac σ E f x *
        packM (density Λ ν (pull f g)) x * (jac σ E f x)ᵀ =
      r • packM (density Λ μ g) (f x) := by
  rw [packM_density, packM_density, upper_eq_inv (hg.pull hf).det_ne, upper_eq_inv hg.det_ne,
    hμ]
  exact (pullFacts hf hg).density_pull Λ _ r

theorem lagr_pull :
    pack (lagr Λ ν (pull f g)) x =
      r * pack (lagr Λ μ g) (f x) := by
  rw [pack_lagr, pack_lagr, upper_eq_inv (hg.pull hf).det_ne, upper_eq_inv hg.det_ne,
    hμ]
  exact (pullFacts hf hg).lagr_pull Λ _ r

theorem linDensity_pull (hh : IsSymmAt h (f x)) :
    jac σ E f x *
        packM (linDensity Λ ν (pull f g) (pull f h)) x * (jac σ E f x)ᵀ =
      r • packM (linDensity Λ μ g h) (f x) := by
  rw [packM_linDensity, packM_linDensity, upper_eq_inv (hg.pull hf).det_ne, upper_eq_inv hg.det_ne,
    hμ]
  exact (pullVarFacts hf hg hh).linDensity_pull Λ _ r

theorem linLagr_pull (hh : IsSymmAt h (f x)) :
    pack (linLagr Λ ν (pull f g) (pull f h)) x =
      r * pack (linLagr Λ μ g h) (f x) := by
  rw [pack_linLagr, pack_linLagr, upper_eq_inv (hg.pull hf).det_ne, upper_eq_inv hg.det_ne,
    hμ]
  exact (pullVarFacts hf hg hh).linLagr_pull Λ _ r

theorem boundary_pull (hh : IsSymmAt h (f x)) :
    jac σ E f x *ᵥ
        packV (boundary ν (pull f g) (pull f h)) x =
      r • packV (boundary μ g h) (f x) := by
  rw [packV_boundary, packV_boundary, upper_eq_inv (hg.pull hf).det_ne, upper_eq_inv hg.det_ne,
    hμ]
  exact (pullVarFacts hf hg hh).boundary_pull _ r

end

/-! ## Volume under scaling and chart change

The construction with a prescribed head is natural even without assuming
that the head satisfies the square relation. In particular it is useful
for consistently transforming a signed or complex determination.
-/

section
omit [Streets F] [Spots F E] [Laws F E] [Laws F F] [LinearOrder F] [IsStrictOrderedRing F] [City F]

variable (b : (ι → F) → E) {c : (ι → F) → E}

omit [Field F] [Spots F F] [Algebra F E] in
theorem vol_of_det {y : ι → F} {a : E} (ha : a ≠ 0)
    (hd : (packM h y).det = Series.C a * (packM g x).det)
    (r : E) (hc : c y = r * b x) :
    pack (vol h c) y = Series.C r * pack (vol g b) x := by
  have hd₀ : (h 0 y).det = a * (g 0 x).det := by
    rw [← det_zero h y, hd, Series.C_mul_apply, det_zero]
  rw [pack_vol, pack_vol, Series.volM, Series.volM, hd₀, hd, ← mul_assoc _ (Series.C a),
    ← map_mul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ ha, mul_one, hc, map_mul, mul_assoc]

omit [Field F] [Spots F F] [Algebra F E] in
theorem vol_smul {a : E} (ha : a ≠ 0) (r : E) (hc : c x = r * b x) :
    pack (vol (a • g) c) x = Series.C r * pack (vol g b) x := by
  apply vol_of_det _ (pow_ne_zero (Fintype.card ι) ha) _ r hc
  rw [packM_smul_C, Matrix.det_smul, map_pow]

theorem vol_pull (hf : Spot.IsChartAt f x) (r : E) (hc : c x = r * b (f x)) :
    pack (vol (pull f g) c) x = Series.C r * pack (vol g b) (f x) := by
  apply vol_of_det _ (pow_ne_zero 2 (hf.det_jac_ne E)) _ r hc
  rw [packM_pull, EE.pull, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    det_jac, map_pow, sq, mul_right_comm]

end

/-! ## Example: boosted chart -/

variable [Theory]
variable (hf : Spot.IsChartAt f x) (hg : IsMetricAt g (f x))
variable {a : E} (ha : a ≠ 0) (Λ : Series σ E)
    (b : (ι → F) → E) {c : (ι → F) → E} (r : E) (hc : c x = a ^ 2 * r * b (f x))
include hf hg ha hc

/-- Pushing the density, with both boost `a` and volume factor
`r` (e.g., determinant). -/
theorem density_smul_pull (n) :
    let g' := a • pull f g
    Spot.jac E f x *
        density (Series.C a⁻¹ * Λ) (vol g' c) g' n x * (Spot.jac E f x)ᵀ =
      r • density Λ (vol g b) g n (f x) := by
  let d := fun y => r * b (f y)
  let g' := a • pull f g
  have e : pack (vol g' c) x = Series.C a ^ 2 * pack (vol (pull f g) d) x := by
    rw [← map_pow]
    exact vol_smul d ha (a ^ 2) (hc.trans (mul_assoc ..))

  have e' : pack (vol (pull f g) d) x = Series.C r * pack (vol g b) (f x) :=
    vol_pull b hf r rfl
  have i := density_pull hf hg Λ _ _ e'
  rw [← (hg.pull hf).density_smul ha Λ _ e, jac, Coeff.map_transpose] at i
  have j := congrArg (fun B => Series.mat B n) i
  rw [Coeff.right, Coeff.left, Coeff.smul] at j
  exact j

end Formal

/-! ## Extending derivations coefficientwise -/

section

variable {σ ι R : Type} [Finite σ] [CommRing R] [Algebra ℚ R]

def seriesDeriv (δ : Derivation ℚ R R) : Derivation ℚ (Series σ R) (Series σ R) :=
  Derivation.mk' {
    toFun := fun a => a.map δ
    map_add' a b := Series.ext fun _ => map_add δ _ _
    map_smul' q a := Series.ext fun _ => δ.map_smul _ _
  } (by
    intro a b
    ext n
    change δ ((a * b) n) = (a * b.map δ + b * a.map δ) n
    rw [mul_comm b]
    simp only [Series.add_apply, Series.mul_apply, map_sum, δ.leibniz,
      Finset.sum_add_distrib, Series.map_apply, smul_eq_mul]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => mul_comm ..)

def CoordD.series (D : CoordD ι R) : CoordD ι (Series σ R) where
  der i := seriesDeriv (D i)
  commute i j a := Series.ext fun n => D.commute i j (a n)

theorem CoordD.series_apply (D : CoordD ι R) (i) (a : Series σ R) (n) :
    D.series i a n = D i (a n) := rfl

end

namespace Formal
open Cal Filter
open Spot (Fiber)

/-! ## Representation

At a point $x$ we work in `Series σ (Fiber x E)`, series of
germs represented by regular fields. We do *not* need a shared
neighborhood of regularity for all coefficients.
-/

variable {σ ι F E : Type} [Fintype ι] [DecidableEq ι]
variable [Field F] [Field E] [Streets F] [Spots F F] [Spots F E] [Algebra F E] [Laws F E]
variable {x : ι → F}

namespace Witness

def Rep (a : Series σ (Fiber x E)) (f : (ι → F) → Series σ E) : Prop :=
  ∀ n, Fiber.Rep (a n) (fun y => f y n)

section
variable {a b : Series σ (Fiber x E)} {f g : (ι → F) → Series σ E}

namespace Rep

theorem nice (hf : Rep a f) (n) : Cal.nice (fun y => f y n) x :=
  (hf n).nice

theorem iff (hf : Rep a f) (hg : Rep b g) :
    a = b ↔ ∀ n, ∀ᶠ y in hood x, f y n = g y n :=
  ⟨fun e n => ((hf n).iff (hg n)).mp (congrArg (·.coeff n) e),
    fun e => Series.ext fun n => ((hf n).iff (hg n)).mpr (e n)⟩

theorem eq [LinearOrder F] [IsStrictOrderedRing F] [City F]
    (hf : Rep a f) (hg : Rep b g) (e : a = b) : f x = g x :=
  Series.ext fun n => (hf n).eq (hg n) (congrArg (·.coeff n) e)

theorem zero : Rep (0 : Series σ (Fiber x E)) (fun _ => 0) :=
  fun _ => .zero

theorem add (hf : Rep a f) (hg : Rep b g) : Rep (a + b) (fun y => f y + g y) :=
  fun n => (hf n).add (hg n)

theorem neg (hf : Rep a f) : Rep (-a) (fun y => -f y) :=
  fun n => (hf n).neg

theorem sub (hf : Rep a f) (hg : Rep b g) : Rep (a - b) (fun y => f y - g y) :=
  fun n => (hf n).sub (hg n)

theorem sum {τ : Type*} [Fintype τ] {a : τ → Series σ (Fiber x E)}
    {f : (ι → F) → τ → Series σ E} (hf : ∀ i, Rep (a i) (fun y => f y i)) :
    Rep (∑ i, a i) (fun y => ∑ i, f y i) := by
  intro n
  simp only [Series.sum_apply]
  exact Fiber.Rep.sum fun i => hf i n

variable [Finite σ]

theorem C {a : Fiber x E} {f} (hf : Fiber.Rep a f) :
    Rep (Series.C (σ := σ) a) (fun y => Series.C (f y)) := by
  intro n
  by_cases hn : n = 0
  · simpa only [hn, Series.C_zero] using hf
  · simp only [Series.C_ne _ hn]; exact .zero

theorem one : Rep (1 : Series σ (Fiber x E)) (fun _ => 1) :=
  C .one

theorem two : Rep (2 : Series σ (Fiber x E)) (fun _ => 2) := by
  simp only [← one_add_one_eq_two]
  exact one.add one

theorem mul (hf : Rep a f) (hg : Rep b g) : Rep (a * b) (fun y => f y * g y) := by
  intro n
  simp only [Series.mul_apply]
  exact Fiber.Rep.sum fun k => (hf k.1).mul (hg k.2)

theorem sq (hf : Rep a f) : Rep (a ^ 2) (fun y => f y ^ 2) := by
  simp only [pow_two]; exact hf.mul hf

theorem half [Algebra ℚ E] : Rep (half : Series σ (Fiber x E)) (fun _ => half) :=
  C Fiber.Rep.half

theorem inv1 (hf : Rep a f) : Rep a.inv1 (fun y => (f y).inv1) := by
  have step (k : ℕ) : Rep (Series.inv1It k a) (fun y => Series.inv1It k (f y)) := by
    induction k with
    | zero => simp only [Series.inv1It_zero]; exact one
    | succ k ih =>
      simp only [Series.inv1It_succ]
      exact one.sub (hf.mul ih)
  exact fun n => step n.size n

theorem sqrt1 [Algebra ℚ E] (hf : Rep a f) :
    Rep (Series.sqrt1 EE.half a) (fun y => Series.sqrt1 EE.half (f y)) := by
  have step (k : ℕ) : Rep (Series.sqrt1Tail k EE.half a)
      (fun y => Series.sqrt1Tail k EE.half (f y)) := by
    induction k with
    | zero => simp only [Series.sqrt1Tail_zero]; exact zero
    | succ k ih =>
      simp only [Series.sqrt1Tail_succ]
      exact half.mul (hf.sub (ih.mul ih))
  exact one.add (fun n => step n.size n)

end Rep
end

variable {κ : Type}

def RepV (A : κ → Series σ (Fiber x E)) (f : (ι → F) → κ → Series σ E) : Prop :=
  ∀ i, Rep (A i) (fun y => f y i)

section
variable {A B : κ → Series σ (Fiber x E)} {f g : (ι → F) → κ → Series σ E}

theorem RepV.eq [LinearOrder F] [IsStrictOrderedRing F] [City F]
    (hf : RepV A f) (hg : RepV B g) (e : A = B) : f x = g x :=
  funext fun i => (hf i).eq (hg i) (congrArg (· i) e)

theorem RepV.zero : RepV (0 : κ → Series σ (Fiber x E)) (fun _ => 0) :=
  fun _ => .zero

theorem RepV.add (hf : RepV A f) (hg : RepV B g) :
    RepV (A + B) (fun y => f y + g y) :=
  fun i => (hf i).add (hg i)

theorem RepV.smul [Finite σ] {c : Series σ (Fiber x E)} {h}
    (hf : RepV A f) (hh : Rep c h) :
    RepV (c • A) (fun y => h y • f y) :=
  fun i => hh.mul (hf i)

end

def RepM (A : Matrix κ κ (Series σ (Fiber x E))) (f : (ι → F) → Matrix κ κ (Series σ E)) : Prop :=
  ∀ i j, Rep (A i j) (fun y => f y i j)

section
variable {A B : Matrix κ κ (Series σ (Fiber x E))} {f g : (ι → F) → Matrix κ κ (Series σ E)}

theorem RepM.eq [LinearOrder F] [IsStrictOrderedRing F] [City F]
    (hf : RepM A f) (hg : RepM B g) (e : A = B) : f x = g x :=
  Matrix.ext fun i j => (hf i j).eq (hg i j) (congrArg (· i j) e)

theorem RepM.zero : RepM (0 : Matrix κ κ (Series σ (Fiber x E))) (fun _ => 0) :=
  fun _ _ => .zero

theorem RepM.add (hf : RepM A f) (hg : RepM B g) :
    RepM (A + B) (fun y => f y + g y) :=
  fun i j => (hf i j).add (hg i j)

theorem RepM.smul [Finite σ] {c : Series σ (Fiber x E)} {h}
    (hf : RepM A f) (hh : Rep c h) :
    RepM (c • A) (fun y => h y • f y) :=
  fun i j => hh.mul (hf i j)

end

variable [Finite σ]

def C (x : ι → F) : Series σ E →+* Series σ (Fiber x E) :=
  Series.mapRing (Fiber.C x)

theorem rep_C (x : ι → F) (a : Series σ E) : Rep (C x a) (fun _ => a) :=
  fun _ => Fiber.rep_C _ _

variable [Algebra ℚ E]

def rel (x : ι → F) : Rel (Series σ (Fiber x E)) ((ι → F) → Series σ E) where
  r _ := Rep
  mono h _ := h
  zero := .zero
  neg h := Rep.neg h
  add h k := Rep.add h k
  one := .one
  mul h k := Rep.mul h k
  half := .half

/-! ## Representing the inverse and volume -/

section
variable [Fintype κ] [DecidableEq κ]
variable {G : Matrix κ κ (Series σ (Fiber x E))} {g : (ι → F) → Matrix κ κ (Series σ E)}

theorem RepM.det (hg : RepM G g) : Rep G.det (fun y => (g y).det) :=
  (rel x).det_pi (p := 0) hg

theorem RepM.isUnit_det (hg : RepM G g) (hn : (g x).det 0 ≠ 0) : IsUnit G.det :=
  Series.isUnit_iff.mpr ((hg.det 0).isUnit hn)

theorem RepM.adjugate (hg : RepM G g) : RepM G.adjugate (fun y => (g y).adjugate) :=
  (rel x).adjugate_pi (p := 0) hg

theorem RepM.inv (hg : RepM G g) (hn : (g x).det 0 ≠ 0) :
    RepM G⁻¹ (fun y => Series.invM (Series.C ((g y).det 0)⁻¹) (g y)) := by
  have hd := hg.det 0
  let i := Fiber.germ x (fun y => ((g y).det 0)⁻¹)
  have hi : Fiber.Rep i (fun y => ((g y).det 0)⁻¹) :=
    Fiber.rep (hd.nice.inv hn)
  have h : G⁻¹ = Series.invM (Series.C i) G := by
    apply Matrix.inv_eq_right_inv
    apply Series.mul_invM
    rw [Series.C_zero]
    exact ((hi.mul hd).iff .one).mpr
      ((hd.nice.eventually_ne hn).mono fun _ e => inv_mul_cancel₀ e)
  rw [h]
  have hr := Rep.C (σ := σ) hi
  exact hg.adjugate.smul (hr.mul (((hr.mul hg.det).sub .one).inv1))

theorem RepM.nice_vol (hg : RepM G g) (hn : (g x).det 0 ≠ 0)
    {b} (hb : nice b x) (n) :
    nice (fun y => Series.volM half (Series.C ((g y).det 0)⁻¹) (Series.C (b y)) (g y) n) x := by
  have hr := Rep.C (σ := σ) (Fiber.rep ((hg.det 0).nice.inv hn))
  exact ((Rep.C (Fiber.rep hb)).mul (((hr.mul hg.det).sub .one).sqrt1)).nice n

end

/-! ## Passing between packed families and series of fields -/

end Witness

variable {μ : Scalar σ ι F E} {g h : Tensor σ ι F E} {v : Vector σ ι F E}
variable {M : Series σ (Fiber x E)} {G H : Matrix ι ι (Series σ (Fiber x E))}
variable {V : ι → Series σ (Fiber x E)}

namespace Witness

def germ (x : ι → F) (μ : Scalar σ ι F E) : Series σ (Fiber x E) :=
  μ.map (Fiber.germ x)

def germV (x : ι → F) (v : Vector σ ι F E) : ι → Series σ (Fiber x E) :=
  fun i => v.map fun W => Fiber.germ x fun y => W y i

def germM (x : ι → F) (g : Tensor σ ι F E) : Matrix ι ι (Series σ (Fiber x E)) :=
  Matrix.of fun i j => g.map fun t => Fiber.germ x fun y => t y i j

theorem rep (hμ : ∀ n, nice (μ n) x) : Rep (germ x μ) (pack μ) :=
  fun n => Fiber.rep (hμ n)

theorem repV (hv : ∀ n, niceV (v n) x) : RepV (germV x v) (packV v) :=
  fun i n => Fiber.rep (hv n i)

theorem repM (hg : ∀ n, niceM (g n) x) : RepM (germM x g) (packM g) :=
  fun i j n => Fiber.rep (hg n i j)

theorem RepV.nice (hv : RepV V (packV v)) (n) : niceV (v n) x :=
  fun i => (hv i).nice n

theorem RepM.nice (hg : RepM G (packM g)) (n) : niceM (g n) x :=
  fun i j => (hg i j).nice n

theorem RepM.isSymm_iff (hg : RepM G (packM g)) :
    G.IsSymm ↔ IsSymmAt g x := by
  have h (n) : Fiber.RepM (Series.mat G n) (g n) :=
    fun i j => hg i j n
  constructor
  · intro e n
    exact ⟨hg.nice n, (h n).isSymm_iff.mp
      (Matrix.ext fun i j => congrArg (·.coeff n) (e.apply i j))⟩
  · intro e
    exact Matrix.ext fun i j => Series.ext fun n =>
      ((h n).isSymm_iff.mpr (e n).eventually_isSymm).apply i j

/-- A matrix germ and its representative, with nonsingular head. -/
structure Frame (G : Matrix ι ι (Series σ (Fiber x E))) (g : Tensor σ ι F E) : Prop where
  rep : RepM G (packM g)
  det_ne : (g 0 x).det ≠ 0

end Witness

open Witness

theorem IsSymmAt.rep (hg : IsSymmAt g x) : RepM (germM x g) (packM g) :=
  repM hg.nice

theorem IsSymmAt.germSymm (hg : IsSymmAt g x) : (germM x g).IsSymm :=
  hg.rep.isSymm_iff.mpr hg

theorem IsMetricAt.frame (hg : IsMetricAt g x) : Frame (germM x g) g :=
  ⟨repM hg.nice, hg.det_ne⟩

variable [Finite σ]

theorem IsVolumeAt.rep (hμ : IsVolumeAt g μ x) : Rep (germ x μ) (pack μ) :=
  Witness.rep hμ.nice

namespace Witness

theorem Frame.pack_det_ne (hg : Frame G g) : (packM g x).det 0 ≠ 0 := by
  rw [det_zero]; exact hg.det_ne

theorem RepM.mul {f f' : (ι → F) → Matrix ι ι (Series σ E)}
    (hg : RepM G f) (hh : RepM H f') :
    RepM (G * H) (fun y => f y * f' y) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact Rep.sum fun k => (hg i k).mul (hh k j)

theorem RepM.mv (hg : RepM G (packM g)) (hv : RepV V (packV v)) :
    RepV (G *ᵥ V) (packV (mv g v)) := by
  intro i
  simp only [packV_mv, Matrix.mulVec, dotProduct]
  exact Rep.sum fun j => (hg i j).mul (hv j)

theorem RepV.smv (hv : RepV V (packV v)) (hμ : Rep M (pack μ)) :
    RepV (M • V) (packV (smv μ v)) :=
  hv.smul hμ

end Witness

variable [Algebra ℚ E]

namespace Witness

theorem RepM.pair (hg : RepM G (packM g)) (hh : RepM H (packM h)) :
    Rep (EE.pair G H) (pack (pair g h)) :=
  (rel x).pair_pi (p := 0) hg hh

theorem Frame.inv (hg : Frame G g) :
    RepM G⁻¹ (packM (upper g)) := by
  have e := hg.rep.inv hg.pack_det_ne
  simp only [det_zero] at e
  exact e

end Witness

theorem IsMetricAt.germMetric (hg : IsMetricAt g x) : IsMetric (germM x g) :=
  ⟨hg.isSymmAt.germSymm, hg.frame.rep.isUnit_det hg.frame.pack_det_ne⟩

theorem IsMetricAt.nice_det (hg : IsMetricAt g x) (n) : Cal.nice (det g n) x :=
  hg.frame.rep.det.nice n

theorem IsMetricAt.nice_upper (hg : IsMetricAt g x) (n) : niceM (upper g n) x :=
  hg.frame.inv.nice n

theorem IsMetricAt.nice_vol (hg : IsMetricAt g x) {b} (hb : Cal.nice b x) (n) :
    Cal.nice (vol g b n) x := by
  have e := hg.frame.rep.nice_vol hg.frame.pack_det_ne hb n
  simp only [det_zero] at e
  exact e

theorem IsMetricAt.isVolumeAt (hg : IsMetricAt g x) {b} (hb : Cal.nice b x)
    (e : ∀ᶠ y in hood x, b y ^ 2 = -(g 0 y).det) :
    IsVolumeAt g (vol g b) x := by
  refine ⟨hg.nice_vol hb, fun n => ?_⟩
  filter_upwards [e, (hg.nice 0).det.eventually_ne hg.det_ne] with y ey hy
  rw [pack_vol_sq hy ey]

variable [LinearOrder F] [IsStrictOrderedRing F] [City F]

/-! ## Coordinates -/

namespace Witness

def coord (x : ι → F) : CoordD ι (Series σ (Fiber x E)) :=
  (Fiber.coord x).series

theorem isConst_C (x : ι → F) (a : Series σ E) : (coord x).IsConst (C x a) :=
  fun i => Series.ext fun n => Fiber.isConst_C x (a n) i

theorem Rep.deriv (hμ : Rep M (pack μ)) (i : ι) :
    Rep (coord x i M) (pack (ds μ i)) :=
  fun n => (hμ n).deriv i

theorem RepV.dv (hv : RepV V (packV v)) (i : ι) :
    RepV ((coord x).dv V i) (packV (dv v i)) :=
  fun j n => (hv j n).deriv i

theorem RepM.dm (hg : RepM G (packM g)) (i : ι) :
    RepM ((coord x).dm G i) (packM (dm g i)) :=
  fun j k n => (hg j k n).deriv i

theorem RepM.ddm (hg : RepM G (packM g)) (i j : ι) :
    RepM ((coord x).ddm G i j) (packM (ddm g i j)) :=
  (hg.dm j).dm i

theorem RepV.div (hv : RepV V (packV v)) :
    Rep ((coord x).div V) (pack (div v)) := by
  rw [CoordD.div, funext (pack_div v)]
  exact Rep.sum fun i => hv.dv i i

/-! ## Representing geometric operations -/

theorem RepV.lieCov (hv : RepV V (packV v)) (hg : RepM G (packM g)) :
    RepM ((coord x).lieCov V G) (packM (lieCov v g)) :=
  (rel x).lieCov_pi (p := 0) hv hv.dv hg hg.dm

theorem Frame.density (hg : Frame G g) (Λ : Series σ E) (hμ : Rep M (pack μ)) :
    RepM ((coord x).density (C x Λ) M G) (packM (density Λ μ g)) :=
  (rel x).density_pi (p := 0) (rep_C x Λ) hμ hg.rep hg.inv hg.rep.dm hg.rep.ddm

theorem RepV.lieDen (hv : RepV V (packV v)) (hg : RepM G (packM g)) :
    RepM ((coord x).lieDen V G) (packM (lieDen v g)) :=
  (rel x).lieDen_pi (p := 0) hv hv.dv hg hg.dm

private theorem Frame.christ (hg : Frame G g) (i j k : ι) :
    Rep ((coord x).christ G i j k)
      (fun y => EE.christ (packM (upper g) y) (packDM g y) i j k) :=
  (rel x).christ_pi (p := 0) hg.inv hg.rep.dm i j k

theorem Frame.lagr (hg : Frame G g) (Λ : Series σ E) (hμ : Rep M (pack μ)) :
    Rep ((coord x).lagr (C x Λ) M G) (pack (lagr Λ μ g)) :=
  (rel x).lagr_pi (p := 0) (rep_C x Λ) hμ hg.inv hg.rep.dm hg.rep.ddm

theorem Frame.linDensity (hg : Frame G g) (Λ : Series σ E)
    (hμ : Rep M (pack μ)) (hh : RepM H (packM h)) :
    RepM ((coord x).linDensity (C x Λ) M G H) (packM (linDensity Λ μ g h)) :=
  (rel x).linDensity_pi (p := 0) (rep_C x Λ) hμ hg.rep hg.inv hg.rep.dm hg.rep.ddm
    hh hh.dm hh.ddm

theorem Frame.linLagr (hg : Frame G g) (Λ : Series σ E)
    (hμ : Rep M (pack μ)) (hh : RepM H (packM h)) :
    Rep ((coord x).linLagr (C x Λ) M G H) (pack (linLagr Λ μ g h)) :=
  (rel x).linLagr_pi (p := 0) (rep_C x Λ) hμ hg.inv hg.rep.dm hg.rep.ddm hh hh.dm hh.ddm

theorem Frame.ricci (hg : Frame G g) :
    RepM ((coord x).ricci G) (packM (ricci g)) :=
  (rel x).ricci_pi (p := 0) hg.inv hg.rep.dm hg.rep.ddm

theorem Frame.boundary (hg : Frame G g)
    (hμ : Rep M (pack μ)) (hh : RepM H (packM h)) :
    RepV ((coord x).boundary M G H) (packV (boundary μ g h)) :=
  (rel x).boundary_pi (p := 0) hμ hg.inv hg.rep.dm hh hh.dm

theorem Frame.komar (hg : Frame G g)
    (hμ : Rep M (pack μ)) (hv : RepV V (packV v)) :
    RepM ((coord x).komar M G V) (packM (komar μ g v)) :=
  (rel x).komar_pi (p := 0) hμ hg.inv
    ((rel x).nablaVec_pi (p := 0) hg.christ hv hv.dv)

theorem Frame.divDen (hg : Frame G g)
    (hh : RepM H (packM h)) :
    RepV ((coord x).divDen G H) (packV (divDen g h)) :=
  (rel x).divDen_pi (p := 0) hg.christ hh hh.dm

omit [LinearOrder F] [IsStrictOrderedRing F] [City F] in
theorem Frame.linVol (hg : Frame G g)
    (hμ : Rep M (pack μ)) (hh : RepM H (packM h)) :
    Rep (EE.linVol M G⁻¹ H) (pack (linVol μ g h)) :=
  (rel x).linVol_pi (p := 0) hμ hg.inv hh

end Witness

/-! ## Regularity and symmetry -/

theorem nice_lieCov (hv : ∀ n, niceV (v n) x) (hh : ∀ n, niceM (h n) x) (n) :
    niceM (lieCov v h n) x :=
  ((repV hv).lieCov (repM hh)).nice n

theorem nice_lieDen (hv : ∀ n, niceV (v n) x) (hh : ∀ n, niceM (h n) x) (n) :
    niceM (lieDen v h n) x :=
  ((repV hv).lieDen (repM hh)).nice n

theorem nice_div (hv : ∀ n, niceV (v n) x) (n) : nice (div v n) x :=
  (repV hv).div.nice n

omit [DecidableEq ι] in
private theorem lie_symm {R : Type} [CommRing R] [Algebra ℚ R]
    (D : CoordD ι R) {g : Matrix ι ι R} (hg : g.IsSymm) (V) :
    (D.lieCov V g).IsSymm := by
  ext i j
  simp only [CoordD.lieCov, EE.lieCov, Matrix.transpose_apply, Matrix.of_apply, CoordD.dm_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hg.apply i j, hg.apply i a, hg.apply a j, add_right_comm]

theorem IsSymmAt.lieCov (hh : IsSymmAt h x) (hv : ∀ n, niceV (v n) x) :
    IsSymmAt (lieCov v h) x :=
  ((repV hv).lieCov hh.rep).isSymm_iff.mp (lie_symm _ hh.germSymm _)

namespace IsMetricAt

variable (hg : IsMetricAt g x) (Λ : Series σ E)
include hg

section
variable (hμ : ∀ n, Cal.nice (μ n) x) (hh : ∀ n, niceM (h n) x)

variable (hv : ∀ n, niceV (v n) x)

include hμ in
theorem nice_density (n) : niceM (density Λ μ g n) x :=
  (hg.frame.density Λ (rep hμ)).nice n

include hμ in
theorem nice_lagr (n) : Cal.nice (lagr Λ μ g n) x :=
  (hg.frame.lagr Λ (rep hμ)).nice n

include hμ hh in
theorem nice_linDensity (n) : niceM (linDensity Λ μ g h n) x :=
  (hg.frame.linDensity Λ (rep hμ) (repM hh)).nice n

include hμ hh in
theorem nice_linLagr (n) : Cal.nice (linLagr Λ μ g h n) x :=
  (hg.frame.linLagr Λ (rep hμ) (repM hh)).nice n

theorem nice_ricci (n) : niceM (ricci g n) x :=
  hg.frame.ricci.nice n

include hμ hh in
theorem nice_boundary (n) : niceV (boundary μ g h n) x :=
  (hg.frame.boundary (rep hμ) (repM hh)).nice n

include hμ hv in
theorem nice_komar (n) : niceM (komar μ g v n) x :=
  (hg.frame.komar (rep hμ) (repV hv)).nice n

include hh in
theorem nice_divDen (n) : niceV (divDen g h n) x :=
  (hg.frame.divDen (repM hh)).nice n

include hμ hh in
omit [LinearOrder F] [IsStrictOrderedRing F] [City F] in
theorem nice_linVol (n) : Cal.nice (linVol μ g h n) x :=
  (hg.frame.linVol (rep hμ) (repM hh)).nice n

include hμ

theorem density_isSymmAt : IsSymmAt (density Λ μ g) x :=
  (hg.frame.density Λ (rep hμ)).isSymm_iff.mp
    (((coord x).isMetricJet hg.germMetric).density_isSymm hg.germMetric.inv_isSymm _ _)

theorem linDensity_isSymmAt (hs : IsSymmAt h x) : IsSymmAt (linDensity Λ μ g h) x :=
  (hg.frame.linDensity Λ (rep hμ) hs.rep).isSymm_iff.mp
    (((coord x).isMetricJet hg.germMetric).linDensity_isSymm hg.germMetric.inv_isSymm
      ((coord x).isSymmJet hs.germSymm) _ _)

end
end IsMetricAt

/-! ## Ward identities -/

theorem IsVolumeAt.germVolume (hμ : IsVolumeAt g μ x) (hg : IsMetricAt g x) :
    (coord x).IsVolume (germM x g) (germ x μ) :=
  (coord x).isVolume_of_sq_neg hg.germMetric
    ((hμ.rep.sq.iff hg.frame.rep.det.neg).mpr hμ.sq)

namespace IsMetricAt
variable [Theory]
variable (hg : IsMetricAt g x)
include hg

private theorem facts : CoordD.Facts (coord x) (germM x g) :=
  (coord x).facts hg.germMetric

variable (Λ : Series σ E) (hμ : IsVolumeAt g μ x)
include hμ

theorem divDen_density : packV (divDen g (density Λ μ g)) x = 0 :=
  (hg.frame.divDen (hg.frame.density Λ hμ.rep)).eq RepV.zero
    (hg.facts.divDen_density (isConst_C x Λ) (hμ.germVolume hg))

theorem first_variation (hh : IsSymmAt h x) :
    pack (linLagr Λ μ g h) x =
      EE.pair (packM (density Λ μ g) x) (packM h x) + pack (div (boundary μ g h)) x :=
  (hg.frame.linLagr Λ hμ.rep hh.rep).eq
    (((hg.frame.density Λ hμ.rep).pair hh.rep).add (hg.frame.boundary hμ.rep hh.rep).div)
    (hg.facts.first_variation _ (hμ.germVolume hg) hh.germSymm)

variable (hv : ∀ n, niceV (v n) x)
include hv

theorem torque :
    EE.pair (packM (density Λ μ g) x) (packM (lieCov v g) x) =
      2 * pack (div (mv (density Λ μ g) (mv g v))) x := by
  have t := hg.frame.density Λ hμ.rep
  exact (t.pair ((repV hv).lieCov hg.frame.rep)).eq
    (Rep.two.mul (t.mv (hg.frame.rep.mv (repV hv))).div)
    (hg.facts.torque (isConst_C x Λ) (hμ.germVolume hg) _)

theorem linDensity_lie :
    packM (linDensity Λ μ g (lieCov v g)) x =
      packM (lieDen v (density Λ μ g)) x :=
  (hg.frame.linDensity Λ hμ.rep ((repV hv).lieCov hg.frame.rep)).eq
    ((repV hv).lieDen (hg.frame.density Λ hμ.rep))
    (hg.facts.linDensity_lie (isConst_C x Λ) (hμ.germVolume hg) _)

theorem linVol_lie :
    pack (linVol μ g (lieCov v g)) x = pack (div (smv μ v)) x :=
  (hg.frame.linVol hμ.rep ((repV hv).lieCov hg.frame.rep)).eq
    ((repV hv).smv hμ.rep).div
    (hg.facts.linVol_lie (hμ.germVolume hg) _)

theorem linLagr_lie :
    pack (linLagr Λ μ g (lieCov v g)) x =
      pack (div (smv (lagr Λ μ g) v)) x :=
  (hg.frame.linLagr Λ hμ.rep ((repV hv).lieCov hg.frame.rep)).eq
    ((repV hv).smv (hg.frame.lagr Λ hμ.rep)).div
    (hg.facts.linLagr_lie (isConst_C x Λ) (hμ.germVolume hg) _)

theorem boundary_lie (i : ι) :
    packV (boundary μ g (lieCov v g)) x i =
      pack (lagr Λ μ g) x * packV v x i -
      2 * packV (mv (density Λ μ g) (mv g v)) x i +
      ∑ a, packDM (komar μ g v) x a a i := by
  have b := hg.frame.boundary hμ.rep ((repV hv).lieCov hg.frame.rep)
  have t := (hg.frame.density Λ hμ.rep).mv (hg.frame.rep.mv (repV hv))
  have s := Rep.sum (f := fun y a => packDM (komar μ g v) y a a i)
    (fun a => (hg.frame.komar hμ.rep (repV hv)).dm a a i)
  exact (b i).eq
    ((((hg.frame.lagr Λ hμ.rep).mul (repV hv i)).sub (Rep.two.mul (t i))).add s)
    (hg.facts.boundary_lie _ (hμ.germVolume hg) _ i)

end IsMetricAt

/-! ## Constant-matrix variations -/

def onIndices (N : Matrix ι ι (Series σ E)) (g : Tensor σ ι F E) : Tensor σ ι F E :=
  unpackM fun y => EE.onIndices N (packM g y)

omit [Field F] [Streets F] [Spots F F] [Spots F E] [Algebra F E] [Laws F E]
  [Algebra ℚ E] [LinearOrder F] [IsStrictOrderedRing F] [City F] [DecidableEq ι] in
theorem packM_onIndices (N : Matrix ι ι (Series σ E)) :
    packM (onIndices N g) x = EE.onIndices N (packM g x) := rfl

omit [LinearOrder F] [IsStrictOrderedRing F] [City F] [Algebra ℚ E] in
theorem Witness.RepM.onIndices (hg : RepM G (packM g)) (N : Matrix ι ι (Series σ E)) :
    RepM (EE.onIndices (N.map (C x)) G) (packM (onIndices N g)) := by
  have h : RepM (N.map (C x)) (fun _ => N) :=
    fun i j => rep_C x (N i j)
  have ht : RepM (N.map (C x))ᵀ (fun _ => Nᵀ) :=
    fun i j => h j i
  exact (ht.mul hg).add (hg.mul h)

omit [LinearOrder F] [IsStrictOrderedRing F] [City F] [Algebra ℚ E] in
theorem IsSymmAt.onIndices (hg : IsSymmAt g x) (N) : IsSymmAt (onIndices N g) x :=
  (hg.rep.onIndices N).isSymm_iff.mp (onIndices_isSymm _ hg.germSymm)

private theorem const_map_C (x : ι → F) (N : Matrix ι ι (Series σ E)) (i j) :
    (coord x).IsConst (N.map (C x) i j) :=
  isConst_C _ _

theorem packDM_onIndices (hg : ∀ n, niceM (g n) x) (N) :
    packDM (onIndices N g) x = fun i => EE.onIndices N (packDM g x i) :=
  funext fun i =>
    (((repM hg).onIndices N).dm i).eq (((repM hg).dm i).onIndices N)
      (congrFun ((coord x).dm_onIndices (const_map_C x N) _) i)

theorem packDDM_onIndices (hg : ∀ n, niceM (g n) x) (N) :
    packDDM (onIndices N g) x = fun i j => EE.onIndices N (packDDM g x i j) :=
  funext fun i => funext fun j =>
    (((repM hg).onIndices N).ddm i j).eq (((repM hg).ddm i j).onIndices N)
      (congrFun (congrFun ((coord x).ddm_onIndices (const_map_C x N) _) i) j)

namespace IsMetricAt
variable (hg : IsMetricAt g x)
include hg

omit [Algebra F E] [Laws F E] in
theorem pair_density_self (hd : Fintype.card ι = 4) (Λ : Series σ E) (μ : Scalar σ ι F E) :
    EE.pair (packM (density Λ μ g) x) (packM g x) =
      pack (lagr Λ μ g) x + 4 * pack μ x * Λ := by
  rw [packM_density, pack_lagr, upper_eq_inv hg.det_ne]
  exact hg.metric.pair_density_self hd Λ (pack μ x) _ _

theorem trace_stress [Theory] (Λ : Series σ E) (hμ : IsVolumeAt g μ x)
    (N : Matrix ι ι (Series σ E)) :
    2 * (packM (density Λ μ g) x * packM g x * N).trace =
      N.trace * pack (lagr Λ μ g) x - pack (div (boundary μ g (onIndices N g))) x -
      onDerivatives Λ (pack μ x) (packM (upper g) x) (packDM g x) (packDDM g x) N := by
  have e := hg.first_variation Λ hμ (hg.isSymmAt.onIndices N)
  rw [packM_onIndices] at e
  rw [sub_right_comm, eq_sub_iff_add_eq,
    ← pair_onIndices N hg.metric.isSymm (hg.density_isSymmAt Λ hμ.nice).isSymm,
    ← e, eq_sub_iff_add_eq, pack_linLagr, pack_lagr,
    upper_eq_inv hg.det_ne, packM_onIndices, packDM_onIndices hg.nice, packDDM_onIndices hg.nice]
  exact hg.jet.linLagr_onIndices Λ (pack μ x) N

end IsMetricAt
end Formal

/-! Generic calculation with one more commuting derivation. -/

namespace CoordD

variable {ι R : Type} [CommRing R] [Algebra ℚ R]
variable (D : CoordD ι R) (δ : Derivation ℚ R R)
variable (hc : ∀ i z, δ (D i z) = D i (δ z))
include hc

lemma dm_deriv (g : Matrix ι ι R) (i) :
    D.dm (g.map δ) i = (D.dm g i).map δ :=
  Matrix.ext fun _ _ => (hc i _).symm

lemma ddm_deriv (g : Matrix ι ι R) (i j) :
    D.ddm (g.map δ) i j = (D.ddm g i j).map δ := by
  rw [ddm, D.dm_deriv δ hc, D.dm_deriv δ hc]; rfl

variable [Fintype ι] [DecidableEq ι]
variable {Λ μ : R} {g : Matrix ι ι R} (hg : IsUnit g.det) (hΛ : δ Λ = 0)
    (hμ : δ μ = linVol μ g⁻¹ (g.map δ))
include hg hΛ hμ

theorem deriv_density_row :
    (D.density Λ μ g).map δ = D.linDensity Λ μ g (g.map δ) := by
  rw [density, EE.deriv_density δ Λ hg hμ, hΛ, mul_zero, zero_smul, add_zero,
    linDensity, funext (D.dm_deriv δ hc g), funext fun i => funext (D.ddm_deriv δ hc g i)]

theorem deriv_lagr_row :
    δ (D.lagr Λ μ g) = D.linLagr Λ μ g (g.map δ) := by
  rw [lagr, EE.deriv_lagr δ Λ hg hμ, hΛ, mul_zero, add_zero,
    linLagr, funext (D.dm_deriv δ hc g), funext fun i => funext (D.ddm_deriv δ hc g i)]

end CoordD

/-! ## Regular joint families

Here `t` is a parameter in addition to the formal variables. We compute
derivatives with respect to it of the density and Lagrangian, identifying
them with their linearizations (assuming $Λ$ doesn't depend on $t$).
-/

namespace Formal
open Witness Cal Filter

variable {σ ι F E : Type} [Fintype ι] [DecidableEq ι]
variable {g : F → Tensor σ ι F E} {μ : F → Scalar σ ι F E}
variable {t : F} {x : ι → F}

section
variable [Spots F E]

def timeD (μ : F → Scalar σ ι F E) (t : F) : Scalar σ ι F E :=
  ⟨fun n y => dot (fun s => μ s n y) t⟩

def timeDM (g : F → Tensor σ ι F E) (t : F) : Tensor σ ι F E :=
  ⟨fun n y => dotM (fun s => g s n y) t⟩

omit [Fintype ι] [DecidableEq ι] in
theorem timeD_apply (n) : timeD μ t n x = dot (fun s => μ s n x) t := rfl

omit [Fintype ι] [DecidableEq ι] in
theorem timeDM_apply (n) : timeDM g t n x = dotM (fun s => g s n x) t := rfl

variable [Streets F] [Field E]

structure JointMetric (g : F → Tensor σ ι F E) (t : F) (x : ι → F) : Prop where
  nice (n) : niceJointM (fun s => g s n) t x
  symm (n) : ∀ᶠ p in hoodJoint t x, (g p.1 n p.2).IsSymm
  det_ne : (g t 0 x).det ≠ 0

structure JointVolume [Finite σ] (g : F → Tensor σ ι F E) (μ : F → Scalar σ ι F E)
    (t : F) (x : ι → F) : Prop where
  nice (n) : niceJoint (fun s => μ s n) t x
  sq (n) : ∀ᶠ p in hoodJoint t x,
    (pack (μ p.1) p.2 ^ 2) n = (-(packM (g p.1) p.2).det) n

end

variable [Field F] [Field E] [Streets F] [Spots F F] [Spots F E] [Algebra F E] [Laws F E]
variable [LinearOrder F] [IsStrictOrderedRing F] [City F]
variable [Laws F F]

theorem JointMetric.space (hg : JointMetric g t x) : IsMetricAt (g t) x :=
  ⟨fun n => ⟨(hg.nice n).space, hoodJoint_space.eventually (hg.symm n)⟩, hg.det_ne⟩

theorem JointVolume.space [Finite σ] (hμ : JointVolume g μ t x) :
    IsVolumeAt (g t) (μ t) x :=
  ⟨fun n => (hμ.nice n).space, fun n => hoodJoint_space.eventually (hμ.sq n)⟩

namespace JointWitness

open Spot (Fiber)

abbrev JointRing (σ : Type) (E : Type) [Field E] [Algebra F E] [Spots F E] [Laws F E]
    (t : F) (x : ι → F) :=
  Series σ (Fiber (stamp t x) E)

def packed (μ : F → Scalar σ ι F E) (u : Option ι → F) : Series σ E :=
  pack (μ (u none)) (rest u)

def packedM (g : F → Tensor σ ι F E) (u : Option ι → F) : Matrix ι ι (Series σ E) :=
  packM (g (u none)) (rest u)

variable [Finite σ] [Algebra ℚ E]

def spatial (t : F) (x : ι → F) : CoordD ι (JointRing σ E t x) where
  der i := coord (stamp t x) (some i)
  commute _ _ _ := (coord _).commute _ _ _

def temporal (t : F) (x : ι → F) :
    Derivation ℚ (JointRing σ E t x) (JointRing σ E t x) :=
  coord (stamp t x) none

section

variable {a : Fiber (stamp t x) E} {f : F → (ι → F) → E}

theorem rep_space (hf : Fiber.Rep a (joint f)) (i : ι) :
    Fiber.Rep (Fiber.coord (stamp t x) (some i) a) (joint fun s => D i (f s)) := by
  apply (hf.deriv _).congr
  have n : niceJoint f t x := hf.nice
  have h := n.eventually
  rw [hoodJoint, eventually_map] at h
  exact h.mono fun u hu => by
    have e := D_joint hu i
    rw [stamp_rest] at e
    exact e.symm

theorem rep_time (hf : Fiber.Rep a (joint f)) :
    Fiber.Rep (Fiber.coord (stamp t x) none a)
      (joint fun s y => dot (fun r => f r y) s) := by
  apply (hf.deriv _).congr
  have n : niceJoint f t x := hf.nice
  have h := n.eventually
  rw [hoodJoint, eventually_map] at h
  exact h.mono fun u hu => by
    have e := dot_joint hu
    rw [stamp_rest] at e
    exact e.symm

end

variable {G H : Matrix ι ι (JointRing σ E t x)} {M : JointRing σ E t x}

theorem temp (hμ : Rep M (packed μ)) :
    Rep (temporal t x M) (packed (timeD μ)) :=
  fun n => rep_time (f := fun s => μ s n) (hμ n)

theorem tempM (hg : RepM G (packedM g)) :
    RepM (G.map (temporal t x)) (packedM (timeDM g)) :=
  fun i j n => rep_time (f := fun s y => g s n y i j) (hg i j n)

theorem space (hg : RepM G (packedM g)) (i : ι) :
    RepM ((spatial t x).dm G i) (packedM fun s => dm (g s) i) :=
  fun j k n => rep_space (f := fun s y => g s n y j k) (hg j k n) i

theorem space₂ (hg : RepM G (packedM g)) (i j : ι) :
    RepM ((spatial t x).ddm G i j) (packedM fun s => ddm (g s) i j) :=
  space (space hg j) i

end JointWitness

open JointWitness
open Spot (Fiber)

section
omit [LinearOrder F] [IsStrictOrderedRing F] [City F] [Laws F F]

def gem (t : F) (x : ι → F) (μ : F → Scalar σ ι F E) : JointRing σ E t x :=
  ⟨fun n => Fiber.germ (stamp t x) (joint fun s => μ s n)⟩

def gemM (t : F) (x : ι → F) (g : F → Tensor σ ι F E) : Matrix ι ι (JointRing σ E t x) :=
  Matrix.of fun i j => ⟨fun n => Fiber.germ (stamp t x) (joint fun s y => g s n y i j)⟩

theorem JointMetric.rep (hg : JointMetric g t x) :
    RepM (gemM t x g) (packedM g) :=
  fun i j n => Fiber.rep (hg.nice n i j)

private theorem packed_symm {G : Matrix ι ι (JointRing σ E t x)}
    (hg : RepM G (packedM g)) :
    G.IsSymm ↔ ∀ n, ∀ᶠ p in hoodJoint t x, (g p.1 n p.2).IsSymm := by
  have hr (n) : Fiber.RepM (Series.mat G n) (joint fun s => g s n) :=
    fun i j => hg i j n
  constructor
  · intro h n
    exact (hr n).isSymm_iff.mp (Matrix.ext fun i j => congrArg (·.coeff n) (h.apply i j))
  · intro h
    exact Matrix.ext fun i j => Series.ext fun n =>
      ((hr n).isSymm_iff.mpr (h n)).apply i j

theorem JointMetric.gemSymm (hg : JointMetric g t x) : (gemM t x g).IsSymm :=
  (packed_symm hg.rep).mpr hg.symm

variable [Finite σ]

theorem JointVolume.rep (hμ : JointVolume g μ t x) :
    Rep (gem t x μ) (packed μ) :=
  fun n => Fiber.rep (hμ.nice n)

omit [Field F] [Spots F F] [Algebra F E] [Laws F E] in
private theorem JointMetric.packed_ne (hg : JointMetric g t x) :
    (packedM g (stamp t x)).det 0 ≠ 0 := by
  rw [packedM, det_zero]; exact hg.det_ne

variable [Algebra ℚ E]

theorem JointMetric.gemMetric (hg : JointMetric g t x) : IsMetric (gemM t x g) :=
  ⟨hg.gemSymm, hg.rep.isUnit_det hg.packed_ne⟩

private theorem JointMetric.repUpper (hg : JointMetric g t x) :
    RepM (gemM t x g)⁻¹ (packedM fun s => upper (g s)) := by
  have e := hg.rep.inv hg.packed_ne
  simp only [packedM, det_zero] at e
  exact e

theorem JointVolume.gem_sq (hμ : JointVolume g μ t x) (hg : JointMetric g t x) :
    gem t x μ ^ 2 = -(gemM t x g).det :=
  (hμ.rep.sq.iff hg.rep.det.neg).mpr hμ.sq

end

variable [Finite σ] [Algebra ℚ E]

namespace JointMetric
variable (hg : JointMetric g t x) (Λ : Series σ E)
include hg

theorem timeDM_symm : IsSymmAt (timeDM g t) x := by
  have e := (packed_symm (tempM hg.rep)).mp (hg.gemSymm.map _)
  exact fun n => ⟨(hg.nice n).diffTime.space, hoodJoint_space.eventually (e n)⟩

omit [Laws F F] [LinearOrder F] [IsStrictOrderedRing F] [City F] in
theorem jointVolume {b : F → (ι → F) → E} (hb : niceJoint b t x)
    (e : ∀ᶠ p in hoodJoint t x, b p.1 p.2 ^ 2 = -(g p.1 0 p.2).det) :
    JointVolume g (fun s => vol (g s) (b s)) t x where
  nice n := by
    have h := hg.rep.nice_vol hg.packed_ne hb.toNice n
    simp only [packedM, det_zero] at h
    exact h
  sq n := by
    have h := hg.rep.det.nice 0
    simp only [packedM, det_zero] at h
    have q : ∀ᶠ p in hoodJoint t x, (g p.1 0 p.2).det ≠ 0 :=
      h.eventually_ne hg.det_ne
    filter_upwards [e, q] with p ep hp
    rw [pack_vol_sq hp ep]

section
variable (hμ : JointVolume g μ t x)
include hμ

omit [Laws F F] in
private theorem deriv_gem :
    temporal t x (gem t x μ) =
      EE.linVol (gem t x μ) (gemM t x g)⁻¹ ((gemM t x g).map (temporal t x)) :=
  deriv_vol_of_sq_neg _ hg.gemMetric (hμ.gem_sq hg)

theorem dot_volume :
    pack (timeD μ t) x = pack (linVol (μ t) (g t) (timeDM g t)) x := by
  have r : Rep (EE.linVol (gem t x μ) (gemM t x g)⁻¹ ((gemM t x g).map (temporal t x)))
      (packed fun s => linVol (μ s) (g s) (timeDM g s)) :=
    (rel _).linVol_pi (p := 0) hμ.rep hg.repUpper (tempM hg.rep)
  exact (temp hμ.rep).eq r (hg.deriv_gem hμ)

private theorem rep_density :
    RepM ((spatial t x).density (C (stamp t x) Λ) (gem t x μ) (gemM t x g))
      (packedM fun s => density Λ (μ s) (g s)) :=
  (rel _).density_pi (p := 0) (rep_C _ Λ) hμ.rep hg.rep hg.repUpper
    (JointWitness.space hg.rep) (space₂ hg.rep)

theorem nice_density (n) : niceJointM (fun r => density Λ (μ r) (g r) n) t x :=
  fun i j => (hg.rep_density Λ hμ i j).nice n

theorem dot_density :
    packM (timeDM (fun r => density Λ (μ r) (g r)) t) x =
      packM (linDensity Λ (μ t) (g t) (timeDM g t)) x := by
  have h := tempM hg.rep
  have r :
      RepM ((spatial t x).linDensity (C (stamp t x) Λ) (gem t x μ) (gemM t x g)
          ((gemM t x g).map (temporal t x)))
        (packedM fun s => linDensity Λ (μ s) (g s) (timeDM g s)) :=
    (rel _).linDensity_pi (p := 0) (rep_C _ Λ) hμ.rep hg.rep hg.repUpper
      (JointWitness.space hg.rep) (space₂ hg.rep) h (JointWitness.space h) (space₂ h)
  exact (tempM (hg.rep_density Λ hμ)).eq r
    ((spatial t x).deriv_density_row _ (fun i => (coord _).commute none (some i))
      hg.gemMetric.isUnit_det (isConst_C _ Λ none) (hg.deriv_gem hμ))

private theorem rep_lagr :
    Rep ((spatial t x).lagr (C (stamp t x) Λ) (gem t x μ) (gemM t x g))
      (packed fun s => lagr Λ (μ s) (g s)) :=
  (rel _).lagr_pi (p := 0) (rep_C _ Λ) hμ.rep hg.repUpper
    (JointWitness.space hg.rep) (space₂ hg.rep)

theorem nice_lagr (n) : niceJoint (fun r => lagr Λ (μ r) (g r) n) t x :=
  (hg.rep_lagr Λ hμ).nice n

theorem dot_lagr :
    pack (timeD (fun r => lagr Λ (μ r) (g r)) t) x =
      pack (linLagr Λ (μ t) (g t) (timeDM g t)) x := by
  have h := tempM hg.rep
  have r :
      Rep ((spatial t x).linLagr (C (stamp t x) Λ) (gem t x μ) (gemM t x g)
          ((gemM t x g).map (temporal t x)))
        (packed fun s => linLagr Λ (μ s) (g s) (timeDM g s)) :=
    (rel _).linLagr_pi (p := 0) (rep_C _ Λ) hμ.rep hg.repUpper
      (JointWitness.space hg.rep) (space₂ hg.rep) h (JointWitness.space h) (space₂ h)
  exact (temp (hg.rep_lagr Λ hμ)).eq r
    ((spatial t x).deriv_lagr_row _ (fun i => (coord _).commute none (some i))
      hg.gemMetric.isUnit_det (isConst_C _ Λ none) (hg.deriv_gem hμ))

end
end JointMetric
end Formal

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE
