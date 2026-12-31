module

public import OAI.Analysis.AsymptoticField.MatrixJet
public import OAI.Analysis.AsymptoticField.Piola
public import OAI.Analysis.AsymptoticField.VectorOps

/-!
# Skew matrices: estimates and completion from tangential data

* `axial` (vector decoding the skew difference) and `crossHat` (producing
  a skew matrix): jet bounds.
* `VacuumStrain`: data up to a rank-one error (i.e., data on a hyperplane)
  is enough to reconstruct symmetric trace-free strains. `column` gives
  the correction from trace and skew.
  We give a jet estimate, also package as an explicit bounded linear reader.
  With this basis-free reconstruction, no regularity or norm bounds on
  tangent basis choices are needed.
-/

open OAI.LinearAlgebra.CrossProduct
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section

namespace AsymptoticField

open Filter Matrix
open scoped FastCol FastMatrix Matrix.Norms.Elementwise

/-! ## Axial vectors and skew matrices -/

section

def crossHatL [Scale] : AsymptoticVector3 →L[𝓡] AsymptoticMatrix3 :=
    crossHatLinear.mkContinuous 1 fun v => by
  rw [one_mul]
  exact (norm_crossHat v).le

variable [Scale] {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] {f : X → AsymptoticVector3} {x : X}

@[fun_prop] lemma RegularOn.crossHat {S : Set X} (h : RegularOn f S) :
    RegularOn (fun t => crossHat (f t)) S :=
  h.clm crossHatL

lemma HasRegularDerivAlongAt.crossHat {v : X} {df} (h : HasRegularDerivAlongAt x v f df) :
    HasRegularDerivAlongAt x v (fun t => crossHat (f t)) (crossHat df) :=
  h.clm crossHatL

lemma JetBound.crossHat {P : Set X} {a} (h : JetBound P f x a) :
    JetBound P (fun t => crossHat (f t)) x a := by
  refine (h.clm crossHatL).mono ?_
  exact mul_le_of_le_one_left h.nonneg (LinearMap.mkContinuous_norm_le _ zero_le_one _)

theorem JetBound.axial {A : ℝ} {P : Set X} {x} {f : X → AsymptoticMatrix3} (h : JetBound P f x A) :
    JetBound P (fun y => axial (f y)) x A := by
  refine JetBound.pi h.nonneg fun i => ?_
  simp_rw [axial_apply]
  exact ((h.entry _ _).sub (h.entry _ _)).mono (max_le le_rfl le_rfl)

end

/-! ## Completing vacuum strains -/

variable [Scale]

/-- Strain type in vacuum: symmetric and trace free. -/
structure VacuumStrain (A : AsymptoticMatrix3) : Prop where
  symm : Aᵀ = A
  trace : A.trace = 0

namespace VacuumStrain

variable {A B : AsymptoticMatrix3}

lemma sub (h : VacuumStrain A) (k : VacuumStrain B) : VacuumStrain (A - B) where
  symm := by rw [transpose_sub, h.symm, k.symm]
  trace := by rw [trace_sub, h.trace, k.trace, sub_zero]

/-- Missing column, from trace and skew. -/
def column (G : AsymptoticMatrix3) (n : AsymptoticVector3) :=
  (n ⬝ᵥ n)⁻¹ • ((Gᵀ - G) *ᵥ n - G.trace • n)

/-- Reconstruct the strain. -/
def recover (G : AsymptoticMatrix3) (n : AsymptoticVector3) :=
  G + vecMulVec (column G n) n

def reader (n : AsymptoticVector3) : AsymptoticMatrix3 →ₗ[𝓡] AsymptoticMatrix3 where
  toFun G := recover G n
  map_add' G H := by
    simp only [recover, column, transpose_add, trace_add, add_sub_add_comm, add_mulVec,
      add_smul, smul_add, add_vecMulVec]
    rw [add_add_add_comm]
  map_smul' s G := by
    change _ = s • recover G n
    rw [recover, recover, column, column, transpose_smul, trace_smul, ← smul_sub,
      smul_mulVec, smul_assoc, ← smul_sub, smul_comm _ s, smul_vecMulVec, smul_add]

lemma recover_rank (b n : AsymptoticVector3) : recover (vecMulVec b n) n = 0 := by
  by_cases h : n = 0
  · simp [recover, h]
  have nz := (asymptoticVector_dot_self_pos h).ne'
  have e : column (vecMulVec b n) n = -b := by
    rw [column, transpose_vecMulVec, sub_mulVec, trace_vecMulVec,
      outer_mulVec, outer_mulVec, sub_right_comm, sub_self,
      zero_sub, smul_neg, inv_smul_smul₀ nz]
  rw [recover, e, neg_vecMulVec, add_neg_cancel]

lemma recover_sub_rank (G : AsymptoticMatrix3) (b n : AsymptoticVector3) :
    recover (G - vecMulVec b n) n = recover G n := by
  change reader n _ = _
  rw [map_sub, show reader n (vecMulVec b n) = _ from recover_rank .., sub_zero]
  rfl

/-- Agreement up to a normal column suffices. -/
lemma recovered {J : AsymptoticMatrix3} (sym : Jᵀ = J)
    (free : J.trace = 0) (b n : AsymptoticVector3) :
    recover (J - vecMulVec b n) n = J := by
  rw [recover_sub_rank]
  simp [recover, column, sym, free]

variable {x : AsymptoticVector3} {P : Set AsymptoticVector3} {C r : ℝ}
variable {G : AsymptoticVector3 → AsymptoticMatrix3} {n : AsymptoticVector3 → AsymptoticVector3}

/-- No cost in jet width if normal tame and nondegenerate at its scale `r`. -/
lemma reader_jetNorm (g : JetBound P G x C) (v : JetBound P n x r) (hr : 0 < r) (ok : ‖n x‖ = r) :
    JetBound P (fun y => recover (G y) (n y)) x C := by
  have e : ‖n x ⬝ᵥ n x‖ = r * r := by rw [norm_dotProduct_self, ok, sq]
  have nz := norm_pos_iff.mp ((mul_pos hr hr).trans_eq e.symm)
  have skew := (g.transpose.sub g).mono (max_le le_rfl le_rfl)
  have col := ((v.dot v).inv nz e.ge).smul ((skew.mulVec v).sub (g.trace.smul v))
  refine (g.add (col.vecMulVec v)).mono (max_le le_rfl ?_)
  rw [max_self, mul_assoc, mul_assoc, mul_left_comm _ C, inv_mul_cancel₀ (mul_pos hr hr).ne',
    mul_one]

/-- Reconstruct a strain jet from data known on the tangent planes. -/
lemma recover_jetNorm {J : AsymptoticVector3 → AsymptoticMatrix3}
    (g : JetBound P G x C) (v : JetBound P n x 1) (one : ‖n x‖ = 1)
    (h : ∀ᶠ y in nhds x, VacuumStrain (J y) ∧
      ∃ b, G y = J y - vecMulVec b (n y)) :
    JetBound P J x C := by
  apply (reader_jetNorm g v one_pos one).congr
  filter_upwards [h]
  rintro y ⟨s, b, e⟩
  rw [e, recovered s.symm s.trace]

lemma norm_recover (G : AsymptoticMatrix3) (n : AsymptoticVector3) : ‖recover G n‖ ≤ ‖G‖ := by
  by_cases h : n = 0
  · simp [h, recover]
  -- Jet estimate on constant data.
  exact (reader_jetNorm (P := ∅) (x := 0) (.const G) (.const n) (norm_pos_iff.mpr h) rfl).norm

end VacuumStrain

end AsymptoticField

end

end OAI.Analysis
