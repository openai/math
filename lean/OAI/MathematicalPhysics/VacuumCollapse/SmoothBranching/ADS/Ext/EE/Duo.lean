module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Rel
public import Mathlib.Algebra.DualNumber
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.Ring

/-!
# Dual numbers for curvature variations

Developing the algebra over a $\mathbb Q$-algebra allows use over the dual numbers, even
iterated dual numbers. This simplifies proofs of identities under differentiation.

In particular this file verifies that the linearizations defined in
`Core` are the formal derivatives — see e.g. `density_duo`. This lets us
work with variations not only on actual fields but also on action coefficients
as in F, Sec. A3. For commuting derivations, dual numbers carry the componentwise
extension (`CoordD.dual`), and even the volume condition is preserved by variation.
Another route to varying is to differentiate by an individual derivation:
we account for this by a ring hom to dual numbers (`tangent`); this also verifies
the curvature formulas (derivative of Christoffels).
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE

set_option autoImplicit false

noncomputable section

open scoped Matrix DualNumber

variable {ι κ R : Type}

/-- Constructor for dual numbers, $a+\varepsilon b$. -/
def duo (a b : R) : R[ε] := ⟨a, b⟩

def duoV (x y : ι → R) : ι → R[ε] := fun i => duo (x i) (y i)

def duoM (A B : Matrix ι κ R) : Matrix ι κ R[ε] :=
  Matrix.of fun i j => duo (A i j) (B i j)

@[simp] theorem duo_fst (a b : R) : (duo a b).fst = a := rfl
@[simp] theorem duo_snd (a b : R) : (duo a b).snd = b := rfl
@[simp] theorem duo_fst_snd (x : R[ε]) : duo x.fst x.snd = x := rfl

@[simp] theorem duoV_apply (x y : ι → R) (i : ι) : duoV x y i = duo (x i) (y i) := rfl

@[simp] theorem duoM_apply (A B : Matrix ι κ R) (i : ι) (j : κ) :
    duoM A B i j = duo (A i j) (B i j) := rfl

variable [CommRing R]

section Operations

theorem zero_duo : (0 : R[ε]) = duo 0 0 := rfl
theorem one_duo : (1 : R[ε]) = duo 1 0 := rfl
theorem two_duo : (2 : R[ε]) = duo 2 0 := rfl
theorem half_duo [Algebra ℚ R] : (half : R[ε]) = duo half 0 := rfl

variable (a b c d : R)

theorem duo_add : duo a b + duo c d = duo (a + c) (b + d) := rfl
theorem duo_sub : duo a b - duo c d = duo (a - c) (b - d) := rfl
theorem duo_neg : -duo a b = duo (-a) (-b) := rfl
theorem duo_mul : duo a b * duo c d = duo (a * c) (a * d + b * c) := rfl

theorem sum_duo (s : Finset ι) (x y : ι → R) :
    ∑ i ∈ s, duo (x i) (y i) = duo (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
  ext <;> simp [TrivSqZeroExt.fst_sum, TrivSqZeroExt.snd_sum]

variable (A B C D : Matrix ι κ R)

theorem duoM_add : duoM A B + duoM C D = duoM (A + C) (B + D) := rfl
theorem duoM_sub : duoM A B - duoM C D = duoM (A - C) (B - D) := rfl
theorem duoM_neg : -duoM A B = duoM (-A) (-B) := rfl

theorem duoM_smul : duo a b • duoM A B = duoM (a • A) (a • B + b • A) := rfl

omit [CommRing R] in
theorem duoM_transpose : (duoM A B)ᵀ = duoM Aᵀ Bᵀ := rfl

theorem duoM_mul {σ : Type} [Fintype κ] (C D : Matrix κ σ R) :
    duoM A B * duoM C D = duoM (A * C) (A * D + B * C) := by
  ext i j : 1
  simp only [Matrix.mul_apply, duoM_apply, Matrix.add_apply, duo_mul, sum_duo,
    Finset.sum_add_distrib]

theorem duoM_zero : duoM 0 (0 : Matrix ι κ R) = 0 := rfl

theorem duoM_one [DecidableEq ι] : duoM 1 (0 : Matrix ι ι R) = 1 := by
  ext i j : 1
  by_cases h : i = j <;> simp only [duoM_apply, Matrix.one_apply, h, Matrix.zero_apply] <;> rfl

end Operations

variable [Algebra ℚ R]

/-- Coefficientwise extension of a derivation. -/
def dualDeriv (D : Derivation ℚ R R) : Derivation ℚ R[ε] R[ε] where
  toFun z := duo (D z.fst) (D z.snd)
  map_add' a b := by simp [duo_add]
  map_smul' q a := by ext <;> simp
  map_one_eq_zero' := by change duo (D 1) (D 0) = 0; simp only [D.map_one_eq_zero, map_zero]; rfl
  leibniz' a b := by
    change duo (D (a * b).fst) (D (a * b).snd) =
      a * duo (D b.fst) _ + b * duo (D a.fst) _
    ext
    · simp only [duo_fst, TrivSqZeroExt.fst_mul, D.leibniz, smul_eq_mul, TrivSqZeroExt.fst_add]
    · simp only [duo_snd, DualNumber.snd_mul, map_add, D.leibniz, smul_eq_mul,
        TrivSqZeroExt.snd_add, duo_fst]
      ring

theorem dualDeriv_duo (D : Derivation ℚ R R) (a b : R) :
    dualDeriv D (duo a b) = duo (D a) (D b) := rfl

namespace CoordD

variable (D : CoordD ι R)

/-- Extend the partials to dual numbers (constant $\varepsilon$). -/
def dual : CoordD ι R[ε] where
  der i := dualDeriv (D i)
  commute i j z :=
    congrArg₂ duo (D.commute i j z.fst) (D.commute i j z.snd)

theorem dual_duo (i : ι) (a b : R) : D.dual i (duo a b) = duo (D i a) (D i b) := rfl

theorem dm_duoM (A B : Matrix ι ι R) :
    D.dual.dm (duoM A B) = fun i => duoM (D.dm A i) (D.dm B i) := rfl

theorem ddm_duoM (A B : Matrix ι ι R) :
    D.dual.ddm (duoM A B) = fun i j => duoM (D.ddm A i j) (D.ddm B i j) := rfl

theorem dv_duoV (x y : ι → R) :
    D.dual.dv (duoV x y) = fun i => duoV (D.dv x i) (D.dv y i) := rfl

end CoordD

section Determinant

omit [Algebra ℚ R]

variable [Fintype ι]

theorem trace_duoM (A B : Matrix ι ι R) :
    (duoM A B).trace = duo A.trace B.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, duoM_apply, sum_duo]

variable [DecidableEq ι]

theorem det_duoM_one (B : Matrix ι ι R) :
    (duoM 1 B).det = duo 1 B.trace := by
  have e : (ε : R[ε]) = duo 0 1 := rfl
  have h : duoM 1 B = 1 + (ε : R[ε]) • duoM B 0 := by
    rw [← duoM_one, e, duoM_smul, duoM_add]
    simp
  rw [h, Matrix.det_one_add_smul, DualNumber.eps_pow_two, mul_zero, add_zero, trace_duoM,
    e, one_duo, duo_mul, duo_add]
  simp

theorem det_duoM {A : Matrix ι ι R} (hA : IsUnit A.det) (B : Matrix ι ι R) :
    (duoM A B).det = duo A.det (A.det * (A⁻¹ * B).trace) := by
  have h : duoM A B = duoM A 0 * duoM 1 (A⁻¹ * B) := by
    rw [duoM_mul, ← mul_assoc, A.mul_nonsing_inv hA, one_mul, zero_mul, add_zero, mul_one]
  have h' : (duoM A 0).det = duo A.det 0 :=
    ((algebraMap R R[ε]).map_det A).symm
  rw [h, Matrix.det_mul, h', det_duoM_one, duo_mul, mul_one, zero_mul, add_zero]

theorem isUnit_det_duoM {A : Matrix ι ι R} (hA : IsUnit A.det) (B : Matrix ι ι R) :
    IsUnit (duoM A B).det := by
  rw [det_duoM hA, TrivSqZeroExt.isUnit_iff_isUnit_fst]
  exact hA

theorem inv_duoM {A : Matrix ι ι R} (hA : IsUnit A.det) (B : Matrix ι ι R) :
    (duoM A B)⁻¹ = duoM A⁻¹ (linInv A⁻¹ B) := by
  apply Matrix.inv_eq_right_inv
  rw [duoM_mul, linInv, raise, mul_neg, ← mul_assoc, ← mul_assoc, A.mul_nonsing_inv hA,
    one_mul, neg_add_cancel, duoM_one]

omit [Fintype ι] [DecidableEq ι] [CommRing R] in
theorem duoM_isSymm {g h : Matrix ι ι R} (hg : g.IsSymm) (hh : h.IsSymm) :
    (duoM g h).IsSymm := by
  rw [Matrix.IsSymm, duoM_transpose, hg.eq, hh.eq]

theorem IsMetric.duo {g h : Matrix ι ι R} (hg : IsMetric g) (hh : h.IsSymm) :
    IsMetric (duoM g h) :=
  ⟨duoM_isSymm hg.isSymm hh, isUnit_det_duoM hg.isUnit_det h⟩

end Determinant

section Curvature

variable [Fintype ι]

omit [Algebra ℚ R] in
theorem pair_duo (A B C D : Matrix ι ι R) :
    pair (duoM A B) (duoM C D) = duo (pair A C) (pair A D + pair B C) := by
  simp only [pair, duoM_apply, duo_mul, sum_duo, Finset.sum_add_distrib]

variable (Λ μ : R) (g u : Matrix ι ι R) (dg : ι → Matrix ι ι R)
  (ddg : ι → ι → Matrix ι ι R) (h : Matrix ι ι R) (dh : ι → Matrix ι ι R)
  (ddh : ι → ι → Matrix ι ι R)

omit [Algebra ℚ R] in
theorem raise_duo (t s : Matrix ι ι R) :
    raise (duoM u (linInv u h)) (duoM t s) =
      duoM (raise u t) (linRaise u h t s) := by
  simp only [linRaise, raise, duoM_mul, add_mul]
  rw [add_comm (u * t * linInv u h)]

theorem christ_duo_gen (u v : Matrix ι ι R) (dg dh : ι → Matrix ι ι R) :
    christ (duoM u v) (fun i => duoM (dg i) (dh i)) =
      fun i j k => duo (christ u dg i j k) (christ u dh i j k + christ v dg i j k) := by
  funext i j k
  simp only [christ, duoM_apply, duo_add, duo_sub, duo_mul, sum_duo, half_duo, zero_mul,
    add_zero, Finset.sum_add_distrib]
  rw [mul_add]

theorem christ_duo :
    christ (duoM u (linInv u h)) (fun i => duoM (dg i) (dh i)) =
      fun i j k => duo (christ u dg i j k) (linChrist u dg h dh i j k) :=
  christ_duo_gen _ _ _ _

theorem dChrist_duo :
    dChrist (duoM u (linInv u h)) (fun i => duoM (dg i) (dh i))
      (fun i j => duoM (ddg i j) (ddh i j)) =
      fun p i j k => duo (dChrist u dg ddg p i j k) (linDChrist u dg ddg h dh ddh p i j k) := by
  funext p i j k
  have e : linInv (duoM u (linInv u h)) (duoM (dg p) (dh p)) =
      duoM (linInv u (dg p)) (-linRaise u h (dg p) (dh p)) := by
    rw [linInv, raise_duo, duoM_neg]
    rfl
  simp only [dChrist, linDChrist, linChrist, e, christ_duo_gen, Pi.add_apply, duo_add, add_assoc]

omit [Algebra ℚ R] in
theorem wedge_duo (a b c d : ι → ι → ι → R) :
    wedge (fun i j k => duo (a i j k) (b i j k)) (fun i j k => duo (c i j k) (d i j k)) =
      fun i j k l => duo (wedge a c i j k l) (wedge a d i j k l + wedge b c i j k l) := by
  funext i j k l
  simp only [wedge, duo_mul, duo_sub, sum_duo, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [add_sub_add_comm]

theorem riemannUp_duo :
    riemannUp (duoM u (linInv u h)) (fun i => duoM (dg i) (dh i))
      (fun i j => duoM (ddg i j) (ddh i j)) =
      fun i j k l => duo (riemannUp u dg ddg i j k l) (linRiemannUp u dg ddg h dh ddh i j k l) := by
  rw [riemannUp, dChrist_duo, christ_duo, wedge_duo]
  funext i j k l
  simp only [riemannUp, linRiemannUp, Pi.add_apply, curl, duo_sub, duo_add, add_assoc]
  rw [add_comm (wedge (christ u dg) (linChrist u dg h dh) i j k l)]

theorem ricci_duo :
    ricci (duoM u (linInv u h)) (fun i => duoM (dg i) (dh i))
      (fun i j => duoM (ddg i j) (ddh i j)) =
      duoM (ricci u dg ddg) (linRicci u dg ddg h dh ddh) := by
  rw [ricci, riemannUp_duo]
  ext i j : 1
  exact sum_duo _ _ _

theorem scalar_duo :
    scalar (duoM u (linInv u h)) (fun i => duoM (dg i) (dh i))
      (fun i j => duoM (ddg i j) (ddh i j)) =
      duo (scalar u dg ddg) (linScalar u dg ddg h dh ddh) := by
  rw [scalar, ricci_duo, pair_duo]
  rfl

theorem einstein_duo :
    einstein (duo Λ 0) (duoM g h) (duoM u (linInv u h)) (fun i => duoM (dg i) (dh i))
      (fun i j => duoM (ddg i j) (ddh i j)) =
      duoM (einstein Λ g u dg ddg) (linEinstein Λ g u dg ddg h dh ddh) := by
  rw [einstein, ricci_duo, scalar_duo, half_duo, duo_mul, zero_mul, add_zero, duo_sub,
    duoM_smul, zero_sub, neg_smul, duoM_add, ← add_assoc, ← sub_eq_add_neg]
  rfl

theorem density_duo :
    density (duo Λ 0) (duo μ (linVol μ u h)) (duoM g h) (duoM u (linInv u h))
      (fun i => duoM (dg i) (dh i)) (fun i j => duoM (ddg i j) (ddh i j)) =
      duoM (density Λ μ g u dg ddg) (linDensity Λ μ g u dg ddg h dh ddh) := by
  rw [density, einstein_duo, raise_duo, two_duo, duo_mul, zero_mul, add_zero, duoM_smul]
  rfl

theorem lagr_duo :
    lagr (duo Λ 0) (duo μ (linVol μ u h)) (duoM u (linInv u h))
      (fun i => duoM (dg i) (dh i)) (fun i j => duoM (ddg i j) (ddh i j)) =
      duo (lagr Λ μ u dg ddg) (linLagr Λ μ u dg ddg h dh ddh) := by
  rw [lagr, scalar_duo, two_duo]
  simp only [duo_neg, neg_zero, duo_mul, mul_zero, zero_mul, add_zero, duo_sub, sub_zero]
  rfl

end Curvature

namespace CoordD

variable [Fintype ι] [DecidableEq ι]
variable (D : CoordD ι R) (Λ μ : R) {g : Matrix ι ι R}

theorem christ_duo (hg : IsUnit g.det) (h : Matrix ι ι R) :
    D.dual.christ (duoM g h) =
      fun i j k => duo (D.christ g i j k) (D.linChrist g h i j k) := by
  rw [christ, inv_duoM hg, dm_duoM, EE.christ_duo]
  rfl

theorem dChrist_duo (hg : IsUnit g.det) (h : Matrix ι ι R) :
    D.dual.dChrist (duoM g h) =
      fun i j k l => duo (D.dChrist g i j k l) (D.linDChrist g h i j k l) := by
  rw [dChrist, inv_duoM hg, dm_duoM, ddm_duoM, EE.dChrist_duo]
  rfl

theorem riemannUp_duo (hg : IsUnit g.det) (h : Matrix ι ι R) :
    D.dual.riemannUp (duoM g h) =
      fun i j k l => duo (D.riemannUp g i j k l) (D.linRiemannUp g h i j k l) := by
  rw [riemannUp, inv_duoM hg, dm_duoM, ddm_duoM, EE.riemannUp_duo]
  rfl

theorem ricci_duo (hg : IsUnit g.det) (h : Matrix ι ι R) :
    D.dual.ricci (duoM g h) =
      duoM (D.ricci g) (D.linRicci g h) := by
  rw [ricci, inv_duoM hg, dm_duoM, ddm_duoM, EE.ricci_duo]
  rfl

theorem scalar_duo (hg : IsUnit g.det) (h : Matrix ι ι R) :
    D.dual.scalar (duoM g h) =
      duo (D.scalar g) (D.linScalar g h) := by
  rw [scalar, inv_duoM hg, dm_duoM, ddm_duoM, EE.scalar_duo]
  rfl

theorem einstein_duo (hg : IsUnit g.det) (h : Matrix ι ι R) :
    D.dual.einstein (duo Λ 0) (duoM g h) =
      duoM (D.einstein Λ g) (D.linEinstein Λ g h) := by
  rw [einstein, inv_duoM hg, dm_duoM, ddm_duoM, EE.einstein_duo]
  rfl

theorem density_duo (hg : IsUnit g.det) (h : Matrix ι ι R) :
    D.dual.density (duo Λ 0) (duo μ (linVol μ g⁻¹ h)) (duoM g h) =
      duoM (D.density Λ μ g) (D.linDensity Λ μ g h) := by
  rw [density, inv_duoM hg, dm_duoM, ddm_duoM, EE.density_duo]
  rfl

theorem lagr_duo (hg : IsUnit g.det) (h : Matrix ι ι R) :
    D.dual.lagr (duo Λ 0) (duo μ (linVol μ g⁻¹ h)) (duoM g h) =
      duo (D.lagr Λ μ g) (D.linLagr Λ μ g h) := by
  rw [lagr, inv_duoM hg, dm_duoM, ddm_duoM, EE.lagr_duo]
  rfl

end CoordD

/-! ## Ring and matrix lemmas -/

theorem two_mul_half : 2 * (half : R) = 1 := by
  unfold half
  rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul,
    mul_inv_cancel₀ (by decide : (2 : ℚ) ≠ 0), map_one]

theorem half_mul_two : (half : R) * 2 = 1 :=
  (mul_comm ..).trans two_mul_half

theorem half_add_half : (half : R) + half = 1 :=
  (two_mul _).symm.trans two_mul_half

theorem isUnit_two : IsUnit (2 : R) :=
  isUnit_iff_exists_inv.mpr ⟨half, two_mul_half⟩

theorem isUnit_half : IsUnit (half : R) :=
  isUnit_iff_exists_inv.mpr ⟨2, half_mul_two⟩

variable [Fintype ι]

section Matrix

omit [Algebra ℚ R]

theorem pair_eq_trace (A B : Matrix ι ι R) : pair A B = (Aᵀ * B).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

theorem pair_eq_trace_of_isSymm {A : Matrix ι ι R} (hA : A.IsSymm) (B : Matrix ι ι R) :
    pair A B = (A * B).trace := by
  rw [pair_eq_trace, hA.eq]

theorem pair_comm (A B : Matrix ι ι R) : pair A B = pair B A :=
  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

variable [DecidableEq ι]
variable {S F : Type} [CommRing S] [FunLike F R S] [RingHomClass F R S]

theorem inv_map (f : F) {A : Matrix ι ι R} (hA : IsUnit A.det) :
    (A.map f)⁻¹ = (A⁻¹).map f := by
  apply Matrix.inv_eq_right_inv
  rw [← Matrix.map_mul, A.mul_nonsing_inv hA, Matrix.map_one _ (map_zero f) (map_one f)]

namespace IsMetric

variable {g : Matrix ι ι R}

theorem inv_isSymm (hg : IsMetric g) : (g⁻¹).IsSymm := hg.isSymm.inv

theorem map (hg : IsMetric g) (f : F) : IsMetric (g.map f) := by
  let φ := RingHomClass.toRingHom f
  refine ⟨hg.isSymm.map f, ?_⟩
  have h := hg.isUnit_det.map φ
  rw [φ.map_det] at h
  exact h

theorem pair_inv (hg : IsMetric g) (B : Matrix ι ι R) :
    pair g⁻¹ B = (g⁻¹ * B).trace :=
  pair_eq_trace_of_isSymm hg.inv_isSymm B

end IsMetric

end Matrix

/-! ## Differentiating via dual numbers -/

variable (δ : Derivation ℚ R R)

/-- Taking $a$ to $a + ε δ a$ as a ring hom. -/
def tangent : R →+* R[ε] where
  toFun a := duo a (δ a)
  map_zero' := by rw [map_zero]; rfl
  map_one' := by rw [δ.map_one_eq_zero]; rfl
  map_add' a b := by rw [map_add]; rfl
  map_mul' a b := by rw [δ.leibniz, duo_mul, smul_eq_mul, smul_eq_mul, mul_comm b]

theorem tangent_apply (a : R) : tangent δ a = duo a (δ a) := rfl

omit [Fintype ι] in
theorem map_tangent (A : Matrix ι κ R) : A.map (tangent δ) = duoM A (A.map δ) := rfl

theorem deriv_half : δ half = 0 := by
  have h := map_half (tangent δ)
  exact congrArg TrivSqZeroExt.snd h

variable [DecidableEq ι]

theorem deriv_det {A : Matrix ι ι R} (hA : IsUnit A.det) :
    δ A.det = A.det * (A⁻¹ * A.map δ).trace := by
  have h : tangent δ A.det = (duoM A (A.map δ)).det := (tangent δ).map_det A
  rw [det_duoM hA] at h
  exact congrArg TrivSqZeroExt.snd h

theorem deriv_inv {A : Matrix ι ι R} (hA : IsUnit A.det) :
    (A⁻¹).map δ = linInv A⁻¹ (A.map δ) := by
  have h := (inv_map (tangent δ) hA).symm
  rw [map_tangent, map_tangent, inv_duoM hA] at h
  exact congrArg (Matrix.map · TrivSqZeroExt.snd) h

namespace CoordD

variable (D : CoordD ι R)

omit [Fintype ι] [DecidableEq ι] in
theorem dm_apply (A : Matrix ι ι R) (i j k : ι) : D.dm A i j k = D i (A j k) := rfl

omit [Fintype ι] [DecidableEq ι] in
theorem ddm_apply (A : Matrix ι ι R) (i j k l : ι) :
    D.ddm A i j k l = D i (D j (A k l)) := rfl

omit [Fintype ι] [DecidableEq ι] in
theorem dv_apply (v : ι → R) (i j : ι) : D.dv v i j = D i (v j) := rfl

omit [Fintype ι] [DecidableEq ι] in
theorem ddm_comm (A : Matrix ι ι R) (i j : ι) : D.ddm A i j = D.ddm A j i :=
  Matrix.ext fun _ _ => D.commute i j _

theorem dm_inv {A : Matrix ι ι R} (hA : IsUnit A.det) (i : ι) :
    D.dm A⁻¹ i = linInv A⁻¹ (D.dm A i) :=
  deriv_inv (D i) hA

variable {g : Matrix ι ι R}

theorem deriv_christ (hg : IsUnit g.det) (p i j k : ι) :
    D p (D.christ g i j k) = D.dChrist g p i j k := by
  have h := map_christ (tangent (D p)) g⁻¹ (D.dm g) i j k
  simp only [map_tangent, deriv_inv (D p) hg, EE.christ_duo] at h
  exact congrArg TrivSqZeroExt.snd h

theorem deriv_linChrist (hg : IsUnit g.det) (h : Matrix ι ι R) (p i j k : ι) :
    D p (D.linChrist g h i j k) = D.linDChrist g h p i j k := by
  have e := D.dual.deriv_christ (isUnit_det_duoM hg h) p i j k
  rw [christ_duo D hg, dChrist_duo D hg] at e
  exact congrArg TrivSqZeroExt.snd e

end CoordD

omit [Algebra ℚ R] [DecidableEq ι] in
theorem pair_linInv {u : Matrix ι ι R} (hu : u.IsSymm) (h k : Matrix ι ι R) :
    pair (linInv u h) k = pair (linInv u k) h := by
  rw [pair_comm (linInv u k)]
  simp only [pair_eq_trace, linInv, raise, Matrix.transpose_neg, Matrix.transpose_mul, hu.eq,
    Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg, Matrix.trace_neg]
  rw [Matrix.trace_mul_comm u]
  simp only [Matrix.mul_assoc]

omit [DecidableEq ι] in
theorem snd_linVol_symm (μ : R) {u : Matrix ι ι R} (hu : u.IsSymm) (h k b : Matrix ι ι R) :
    (linVol (duo μ (linVol μ u h)) (duoM u (linInv u h)) (duoM k b)).snd =
    (linVol (duo μ (linVol μ u k)) (duoM u (linInv u k)) (duoM h b)).snd := by
  simp only [linVol, half_duo, duo_mul, pair_duo, duo_snd, zero_mul, add_zero]
  rw [pair_linInv hu h k]
  ring

namespace CoordD

variable {D : CoordD ι R} {g : Matrix ι ι R} {μ : R}

theorem IsVolume.dual (hμ : D.IsVolume g μ) (hg : IsMetric g) (h : Matrix ι ι R) :
    D.dual.IsVolume (duoM g h) (duo μ (linVol μ g⁻¹ h)) := by
  intro i
  rw [dual_duo, dm_duoM, inv_duoM hg.isUnit_det]
  ext
  · simp only [duo_fst, linVol, half_duo, duo_mul, pair_duo]
    exact hμ i
  · rw [duo_snd, snd_linVol_symm μ hg.inv_isSymm h]
    have H := map_linVol (tangent (D i)) μ g⁻¹ h
    simp only [map_tangent, tangent_apply, hμ i, deriv_inv (D i) hg.isUnit_det] at H
    exact congrArg TrivSqZeroExt.snd H

end CoordD

/-! Differentiating a square root of (a multiple of) the determinant. -/

variable {g : Matrix ι ι R} {μ c : R}

theorem duo_sq_eq (hg : IsMetric g) (hμ : μ ^ 2 = c * g.det) (h : Matrix ι ι R) :
    duo μ (linVol μ g⁻¹ h) ^ 2 = duo c 0 * (duoM g h).det := by
  rw [det_duoM hg.isUnit_det, linVol, hg.pair_inv, pow_two, duo_mul, duo_mul, zero_mul, add_zero,
    ← pow_two, ← hμ, ← mul_assoc c, ← hμ]
  congr 1
  calc
    _ = (2 * half) * (μ ^ 2 * (g⁻¹ * h).trace) := by ring
    _ = _ := by rw [two_mul_half, one_mul]

theorem eq_linVol_of_duo_sq {ν : R} {h : Matrix ι ι R}
    (hg : IsMetric g) (hμ : IsUnit μ)
    (he : duo μ ν ^ 2 = duo c 0 * (duoM g h).det) :
    ν = linVol μ g⁻¹ h := by
  have h0 := he
  rw [pow_two, duo_mul, det_duoM hg.isUnit_det, duo_mul] at h0
  have e : μ ^ 2 = c * g.det := by
    rw [pow_two]
    exact congrArg TrivSqZeroExt.fst h0
  rw [← duo_sq_eq hg e h, pow_two, pow_two, duo_mul, duo_mul, mul_comm ν, mul_comm (linVol ..),
    ← two_mul, ← two_mul] at he
  exact hμ.mul_right_inj.mp (isUnit_two.mul_right_inj.mp (congrArg TrivSqZeroExt.snd he))

theorem deriv_eq_linVol_of_sq (hg : IsMetric g) (hc : δ c = 0)
    (hμ : IsUnit μ) (he : μ ^ 2 = c * g.det) :
    δ μ = linVol μ g⁻¹ (g.map δ) := by
  have hdet : tangent δ g.det = (duoM g (g.map δ)).det := (tangent δ).map_det g
  have h := congrArg (tangent δ) he
  rw [map_pow, map_mul, hdet, tangent_apply, tangent_apply, hc] at h
  exact eq_linVol_of_duo_sq hg hμ h

namespace CoordD

variable (D : CoordD ι R)

theorem isVolume_of_sq_mul (hg : IsMetric g) (hc : ∀ i, D i c = 0)
    (hc' : IsUnit c) (he : μ ^ 2 = c * g.det) : D.IsVolume g μ := by
  have hμ : IsUnit μ := by
    apply isUnit_of_mul_isUnit_left (y := μ)
    rw [← pow_two, he]
    exact hc'.mul hg.isUnit_det
  intro i
  exact deriv_eq_linVol_of_sq _ hg (hc i) hμ he

theorem isVolume_of_sq (hg : IsMetric g) (he : μ ^ 2 = g.det) : D.IsVolume g μ :=
  D.isVolume_of_sq_mul hg (fun i => (D i).map_one_eq_zero) isUnit_one (by rw [he, one_mul])

theorem isVolume_of_sq_neg (hg : IsMetric g) (he : μ ^ 2 = -g.det) : D.IsVolume g μ := by
  apply D.isVolume_of_sq_mul hg _ isUnit_one.neg (by rw [he, neg_one_mul])
  intro i
  rw [map_neg, (D i).map_one_eq_zero, neg_zero]

end CoordD

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE
