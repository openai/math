module

public import OAI.AlgebraicGeometry.ZilberPink.AdjointTensor.WeightedBasis
public import OAI.NumberTheory.Transcendence.Groups.ClassNumber.TriangularCorrection

/-!
# Invariant tensors and weights

We consider change-of-coordinate matrices q with integer weights d,
having the property that the distinguished invariant tensors
in ClassNumber.OrbitPresentation are adapted to nonnegative weights. A priori
this property is weaker than q truly giving a cocharacter of the group.
But the OrbitPresentation correction upgrades one to the other, preserving filtration.

Conversely, given a true cocharacter, any change-of-coordinate and
weights defining that same filtration also have nonnegative support of
the invariant tensors. This follows by the extension criterion.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AdjointTensor.U

open Matrix
open OAI.NumberTheory.Transcendence Groups
open ClassNumber

variable {n : Type} [DecidableEq n] [Fintype n]
variable {d c : n → ℤ} {q r : GL n ℂ}

lemma closed_fill (p : ℂ → Prop) (hp : ZClosed {x | p x})
    (h : ∀ u : ℂˣ, p u) (x : ℂ) : p x := by
  have e : zClosure (Set.range (Units.val : ℂˣ → ℂ)) = Set.univ :=
    zClosure_eq_univ_of_infinite ((Set.finite_singleton (0 : ℂ)).infinite_compl.mono
      (fun y hy => ⟨Units.mk0 y hy, rfl⟩))
  exact zClosure_minimal (Set.range_subset_iff.mpr h) hp
    (show x ∈ zClosure _ from e.symm ▸ Set.mem_univ x)

/-- When filtrations match, the comparison between
weight-scaled coordinates extends across zero in GL. -/
lemma compare_path (h : flag d q = flag c r) :
    ∃ f : ℂ → GL n ℂ, Regular f ∧
      ∀ t : ℂˣ, f t = weightDiag c t * (r * q⁻¹) * (weightDiag d t)⁻¹ := by
  let A := r * q⁻¹
  let B (t : ℂ) : Matrix n n ℂ :=
    Matrix.of fun i j => t ^ (c i - d j).toNat * A.val i j
  have reg : Regular B := regular_matrix_iff.mpr
    fun _ _ => (regular_id'.pow _).mul regular_const
  have eq (t : ℂˣ) :
      B t = (weightDiag c t * A * (weightDiag d t)⁻¹).val := by
    ext i j
    rw [← map_inv, Units.val_mul, weightDiag_val, mul_diagonal,
        Units.val_mul, weightDiag_val, diagonal_mul]
    change _ ^ _ * A.val i j = _
    by_cases s : c i < d j
    · have z : A.val i j = 0 := flag_le_iff.mp h.le _ _ s
      simp [z]
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_sub₀ t.ne_zero,
      Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val,
      Units.val_inv_eq_inv_val, _root_.inv_zpow]
    ring
  have det : ∀ t, (B t).det = A.val.det := by
    apply closed_fill _ (reg.matrix_det.zClosed_eq regular_const)
    intro t
    rw [eq]
    change (weightDiag c t * A * (weightDiag d t)⁻¹).det.val = A.det.val
    rw [map_mul, map_mul, map_inv, det_weightDiag, det_weightDiag, flag_sum h]
    rw [mul_comm _ A.det, mul_inv_cancel_right]
  exact ⟨fun t => GeneralLinearGroup.mkOfDetNeZero (B t) (by rw [det]; exact A.det.ne_zero),
    regular_GL_iff_val.mpr reg, fun t => Units.ext (eq t)⟩

variable {G : Subgroup (GL n ℂ)} (P : OrbitPresentation G)

/-- Nonnegative-weight support for the two invariant tensors. -/
structure Clean (d : n → ℤ) (q : GL n ℂ) : Prop where
  vec : ∀ i, weight P.e i d < 0 → P.orbitVector q i = 0
  mat : ∀ i a b, P.splittingWeight i a b d < 0 → P.transportedSplitting q (Pi.single i 1) a b = 0

/-- A true grading. -/
def TrueGrade (G : Subgroup (GL n ℂ)) (d : n → ℤ) (q : GL n ℂ) : Prop :=
  ∀ t : ℂˣ, q⁻¹ * weightDiag d t * q ∈ G

private lemma TrueGrade.zero (grade : TrueGrade G d q)
    (h : flag d q = flag c r) {w : Weight n} {f : GL n ℂ → ℂ}
    (hf : IsHomogeneousInvariant G w f) (neg : w c < 0) :
    f r = 0 := by
  obtain ⟨g, reg, eq⟩ := compare_path h
  let N := (-w c).toNat
  have ident : ∀ t : ℂ, t ^ N * f (g t * q) = f r := by
    apply closed_fill _ (((regular_id'.pow N).mul
      (hf.regular.comp (reg.mul regular_const))).zClosed_eq regular_const)
    intro t
    rw [Function.comp_apply, ← hf.right (g t * q) ⟨_, grade t⟩]
    change _ * f (g t * q * (q⁻¹ * weightDiag d t * q)) = _
    rw [show g t * q * (q⁻¹ * weightDiag d t * q) =
        weightDiag c t * r by rw [eq]; group,
      hf.scale, ← mul_assoc, ← zpow_natCast, ← zpow_add₀ t.ne_zero,
      show (N:ℤ) + w c = 0 by unfold N; omega, zpow_zero, one_mul]
  rw [← ident 0, zero_pow (by unfold N; omega), zero_mul]

lemma TrueGrade.clean (grade : TrueGrade G d q)
    (h : flag d q = flag c r) :
    Clean P c r where
  vec i := grade.zero h (P.orbitVector_invariant i)
  mat i a b := grade.zero h (P.transportedSplitting_invariant i a b)

lemma flag_corr (d : n → ℤ) (q : GL n ℂ) :
    flag d (P.correction d q * q) = flag d q := by
  symm
  apply flag_eq
  intro i j h
  rw [mul_inv_cancel_right]
  exact P.correctionEntry_eq_zero_of_lt d q h

variable {P}

lemma Clean.grade (h : Clean P d q) :
    TrueGrade G d (P.correction d q * q) := by
  intro t
  rw [mul_assoc, ← P.orbitVector_eq_iff]
  funext i
  rw [(P.orbitVector_invariant i).scale]
  by_cases he : weight P.e i d = 0
  · rw [he, zpow_zero, one_mul]
  rw [P.correctedOrbitVector_eq_zero d q h.vec h.mat i he, mul_zero]

lemma Clean.congr (h : Clean P d q) (hf : flag d q = flag c r) :
    Clean P c r :=
  h.grade.clean P ((flag_corr ..).trans hf)

lemma Clean.right (h : Clean P d q) (g : G) : Clean P d (q * g.val) where
  vec i hi := ((P.orbitVector_invariant i).right q g).trans (h.vec i hi)
  mat i a b hi := ((P.transportedSplitting_invariant i a b).right q g).trans (h.mat i a b hi)

lemma Clean.twisted (h : Clean P d q) (σ : GalC) : Clean P d (twist σ q) where
  vec i hi := by rw [← (P.orbitVector_invariant i).twist_eval, h.vec i hi, twist_zero]
  mat i a b hi := by rw [← (P.transportedSplitting_invariant i a b).twist_eval, h.mat i a b hi, twist_zero]

end OAI.AlgebraicGeometry.ZilberPink.AdjointTensor.U
