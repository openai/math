module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Xi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.MFunc.Clear
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.ArtinArch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ArtinRep.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Mult
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.ArtinSigned
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.MFunc.Boundary

/-!
# Artin holomorphy and the Riemann hypothesis

See `artin`, and for a version with our meromorphic-function API,
`artin_entire` and `artin_no_invariants`.

Use `Common.ArtinRep K` for a continuous finite-image representation over the
number field `K`. The definition uses open kernel; see
`Common.ArtinRep.openKer_of_finite_continuous` and conversely
`Common.ArtinRep.finite_range`, `Common.ArtinRep.continuous`.
We use the convention `K : Type` and underlying representation space in
`Type`. For `Places` (number-field place conventions), we work uniformly in
the choices satisfying the conditions there; `OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical`
provides one choice in general.

* `Y` applied after induction (over ℚ, exactly the same as direct `Y` by
  character invariance).
* `Lambda` has **all** local factors; arithmetic Frobenius. It is a meromorphic
  function (see `MFunc`), with zero values assigned at poles. Orders are signed.
* We clear by meromorphic multiplication by `MFunc.poleFactor`, removing
  removable singularities. The result is `xi` of the induction.
* At models from `Common.Irr`, `mult` describes *all* zeros of `Lambda`, with
  multiplicities: see `ord_Lambda_irr`. This is the link for the interpolation
  statements.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
open Common ArtinRep MFunc

variable {K : Type} [Field K] [NumberField K] (A : ArtinRep K)

def Lambda : MFunc := xi (A.coind ℚ) / poleFactor A.invDim

def finiteL [Places K] : MFunc := continuation A.euler.L

private theorem primary (R : ArtinRep ℚ) (s : ℂ) :
    0 ≤ (xi R).ord s ∧ (s.re ≠ 1 / 2 → (xi R).ord s = 0) := by
  obtain ⟨L,m,hm⟩ := R.decompose
  have : IsGalois ℚ L := L.isGalois
  have : NumberField L := @NumberField.mk _ _ (inferInstance) L.finiteDimensional
  have h : Combo R (fun r : Irr Gal(L/ℚ) => r.artin) (fun r => m r) := by
    intro g; simpa using! hm g
  simp_rw [ord_combo h, ← signedOrder_eq]
  by_cases hs : s ∈ Set.range center
  · obtain ⟨y,rfl⟩ := hs
    rw [center_re]
    simp_rw [signedOrder_center]
    exact ⟨Finset.sum_nonneg (fun _ _ => by positivity), fun h => (h rfl).elim⟩
  · simp [fun r : Irr Gal(L/ℚ) => signedOrder_not_center r hs]

theorem pole_mul_Lambda :
    poleFactor A.invDim * Lambda A = xi (A.coind ℚ) := by
  rw [Lambda, mul_div_cancel]

theorem artin_entire [Places K] :
    let f := poleFactor A.invDim * Lambda A
    (∀ s : ℂ, 1 < s.re →
      f s = (s * (s-1)) ^ A.invDim * Y (A.coind ℚ) s * A.euler.L s) ∧
    Differentiable ℂ f ∧ f 0 ≠ 0 ∧ f 1 ≠ 0 ∧
    ∀ s : ℂ, f s = 0 → s.re = 1/2 := by
  let R := A.coind ℚ
  have hn (s : ℂ) (hs : s.re ≠ 1/2) : xi R s ≠ 0 :=
    ord_zero.mp ((primary R s).2 hs)
  rw [pole_mul_Lambda]
  exact ⟨xi_coind_right A, fun s => (ord_nonneg.mp (primary R s).1).differentiableAt,
    hn _ (by norm_num), hn _ (by norm_num), fun s h => not_not.mp fun hs => hn s hs h⟩

theorem finiteL_eq [Places K] :
    finiteL A =
      invArch (A.coind ℚ).dPlus (A.coind ℚ).dMinus (A.coind ℚ).logConductor * Lambda A := by
  rw [Lambda, div_eq_mul_inv, mul_comm (xi _)]
  exact continuation_eq (finite_matches (xi_coind_right A))

theorem Lambda_right [Places K] (s : ℂ) (hs : 1 < s.re) :
    Lambda A s = Y (A.coind ℚ) s * A.euler.L s := by
  apply mul_left_cancel₀ (ord_zero.mp (poleFactor_right A.invDim hs))
  rw [← mul_apply_left (poleFactor_right _ hs), pole_mul_Lambda, xi_coind_right A _ hs,
    poleFactor_apply, mul_assoc]

theorem finiteL_right [Places K] (s : ℂ) (hs : 1 < s.re) :
    finiteL A s = A.euler.L s := by
  rw [finiteL_eq, Lambda, div_eq_mul_inv, mul_comm (xi _)]
  exact finite_matches (xi_coind_right A) s hs

/-- In particular both the L-function itself and its completion are entire
if there are no invariants. -/
theorem artin_no_invariants [Places K] (h : A.invDim = 0) :
    Differentiable ℂ (finiteL A) ∧ Differentiable ℂ (Lambda A) := by
  have hd := (artin_entire A).2.1
  rw [h, poleFactor_zero, one_mul] at hd
  refine ⟨fun s => (ord_nonneg.mp ?_).differentiableAt, hd⟩
  rw [finiteL_eq, ord_mul]
  exact add_nonneg (ord_nonneg.mpr ((differentiable_inv_arch _ _ _).analyticAt s))
    (ord_nonneg.mpr (hd.analyticAt s))

theorem Y_coind_self (R : ArtinRep ℚ) : Y (R.coind ℚ) = Y R := by
  have h : Combo (R.coind ℚ) (fun _ : Unit => R) (fun _ => 1) := by
    intro g; simp [character_coind_self]
  have p := h.dPlus
  have m := h.dMinus
  have l := h.logConductor
  simp at p m l
  rw [Y, Y, p,m,l]

theorem xi_ord_irr [IsGalois ℚ K] (r : Irr Gal(K/ℚ)) (s : ℂ) :
    (xi r.artin).ord s = if s.re = 1/2 then (mult r s.im : ℤ) else 0 := by
  split
  next h => rw [← signedOrder_eq, ← signedOrder_center, center_im_eq h]
  next h => exact (primary _ s).2 h

open scoped Classical in
/-- Exact signed order formula for the completed (uncleared) function. -/
theorem ord_Lambda_irr [IsGalois ℚ K] (r : Irr Gal(K/ℚ)) (s : ℂ) :
    (Lambda r.artin).ord s =
      (if s.re = 1/2 then (mult r s.im : ℤ) else 0) -
        if r = 1 ∧ (s = 0 ∨ s = 1) then 1 else 0 := by
  erw [Lambda, xi_coind_self, ord_div, poleFactor_ord, r.invDim_artin, xi_ord_irr]
  by_cases hr : r = 1
  · by_cases h0 : s = 0
    · simp [hr, h0]
    simp [hr, h0]
  · simp [hr]

theorem zeros_irr [IsGalois ℚ K] (r : Irr Gal(K/ℚ)) (s : ℂ) (m : ℕ) (hm : 0 < m) :
    (Lambda r.artin).ord s = m ↔ ∃ y : ℝ, s = center y ∧ mult r y = m := by
  classical
  have h (y : ℝ) : (Lambda r.artin).ord (center y) = mult r y := by
    have h0 : center y ≠ 0 := fun e => by have := congrArg Complex.re e; norm_num at this
    have h1 : center y ≠ 1 := fun e => by have := congrArg Complex.re e; norm_num at this
    simp [ord_Lambda_irr, h0, h1]
  constructor
  · intro he
    have hs : s.re = 1/2 := by
      by_contra hn
      rw [ord_Lambda_irr, _root_.ite_eq_right hn] at he
      split at he <;> omega
    refine ⟨s.im, (center_im_eq hs).symm, ?_⟩
    exact_mod_cast ((h s.im).symm.trans (by rw [center_im_eq hs]; exact he) :
      (mult r s.im : ℤ) = (m : ℤ))
  · rintro ⟨_,rfl,e⟩; rw [h, e]

private theorem reverse_det {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (f : Module.End ℂ V) {x : ℂ} (hx : x ≠ 0) :
    f.charpoly.reverse.eval x = LinearMap.det (1 - x • f) := by
  let := invertibleOfNonzero (inv_ne_zero hx)
  have h := Polynomial.eval₂_reverse_mul_pow (RingHom.id ℂ) x⁻¹ f.charpoly
  rw [invOf_eq_inv, inv_inv, LinearMap.charpoly_natDegree] at h
  change f.charpoly.reverse.eval x * _ = f.charpoly.eval x⁻¹ at h
  apply mul_right_cancel₀ (pow_ne_zero (Module.finrank ℂ V) (inv_ne_zero hx))
  rw [h, mul_comm, ← LinearMap.det_smul, smul_sub, inv_smul_smul₀ hx, LinearMap.eval_charpoly,
    Algebra.algebraMap_eq_smul_one]

/-- Euler product with arithmetic Frobenius on inertia invariants. -/
theorem finiteL_hasProd [Places K] {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun v : FPlace K =>
      (LinearMap.det (1 - ((v.q : ℂ)^(-s)) • frobOp false A.ρ v))⁻¹) (finiteL A s) := by
  rw [finiteL_right A s hs]
  have h (v : FPlace K) :
      LinearMap.det (1 - ((v.q : ℂ)^(-s)) • frobOp false A.ρ v) = A.euler.D v s := by
    rw [Euler.D, euler, frobPoly_eq, Euler.q_fPlace, reverse_det]
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast v.q_pos.ne')]; exact Complex.exp_ne_zero _
  simp_rw [h]
  exact A.euler_good.hasProd_L (by simpa)

open Complex in
theorem artin (c : ℝ) :
    Nonempty (Places K) ∧ ∀ [Places K],
    ∃ F L : ℂ → ℂ,
      (∀ s : ℂ, 1 < s.re →
        HasProd (fun v : FPlace K =>
          (LinearMap.det (1 - ((v.q : ℂ)^(-s)) • frobOp false A.ρ v))⁻¹) (L s) ∧
        F s = (s * (s-1)) ^ A.invDim * exp (s * c / 2) *
          Gammaℝ s ^ (A.coind ℚ).dPlus * Gammaℝ (s+1) ^ (A.coind ℚ).dMinus * L s) ∧
      Differentiable ℂ F ∧ F 0 ≠ 0 ∧ F 1 ≠ 0 ∧
      (∀ s : ℂ, F s = 0 → s.re = 1/2) ∧
      (A.invDim = 0 → Differentiable ℂ L) := by
  refine ⟨Places.nonempty _, ?_⟩
  intro inst
  let c₀ : ℝ := (A.coind ℚ).logConductor
  have ⟨h, hd, h0, h1, hz⟩ := artin_entire A
  refine ⟨fun s => exp (s * (c - (c₀ : ℂ)) / 2) * (poleFactor A.invDim * Lambda A) s,
    finiteL A, ?_, ?_, mul_ne_zero (exp_ne_zero _) h0, mul_ne_zero (exp_ne_zero _) h1,
    fun s hs => hz s ((mul_eq_zero.mp hs).resolve_left (exp_ne_zero _)),
    fun ha => (artin_no_invariants A ha).1⟩
  · intro s hs
    refine ⟨finiteL_hasProd A hs, ?_⟩
    dsimp only
    rw [finiteL_right A s hs, h s hs, Y, arch]
    have E : exp (s * c / 2) = exp (s * (c - (c₀ : ℂ)) / 2) * exp (s * c₀ / 2) := by
      rw [← exp_add]; congr 1; ring
    rw [E]
    dsimp [c₀]
    ring
  · apply Differentiable.mul _ hd
    fun_prop

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
