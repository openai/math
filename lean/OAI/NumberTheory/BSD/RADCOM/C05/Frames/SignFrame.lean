module

public import OAI.NumberTheory.BSD.RADCOM.C05.Frames.Defs
public import OAI.NumberTheory.BSD.RADCOM.C05.Gauss.Signs

/-!
# Diagonal sign coupling for the jump argument
-/

noncomputable section
open MeasureTheory Filter
open scoped BigOperators ENNReal NNReal RealInnerProductSpace
open Topology
open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.BSD.RADCOM.Gauss

namespace OAI.NumberTheory.BSD.RADCOM.Frames
public section

open PermCharge
open scoped Gauss.SignMetric

abbrev Sign (m : ℕ) := Fin m → ZMod 2

abbrev signLaw (m : ℕ) := uniform (Sign m)

variable {m : ℕ}

@[expose] def signDiag (q : Sign m) : Param m :=
  (signVec q, signVec q)

def signInput (q : Sign m) (z : Param m) : Param m :=
  ((Real.sqrt 2)⁻¹ • (signed q z.1 + z.2), (Real.sqrt 2)⁻¹ • (signed q z.1 - z.2))

@[expose] def signCoeff : ℝ := meanAbs^2 / 2

theorem signCoeff_pos : 0 < signCoeff := by
  unfold signCoeff
  have := meanAbs_pos
  positivity

@[fun_prop] theorem pleasant_signDiag : Pleasant (signDiag (m := m)) :=
  Pleasant.finite _

@[fun_prop] theorem pleasant_signInput :
    Pleasant (fun x : Sign m × Param m ↦ signInput x.1 x.2) := by
  unfold signInput; fun_prop

theorem sign_snd (i j : Fin m) :
    avg (signLaw m) (fun q ↦ signVec q i * signVec q j) = if i = j then 1 else 0 :=
  avg_signVec_mul i j

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem avg_signInput (f : Param m → V) (hf : Pleasant f := by fun_prop) :
    avg (signLaw m) (fun q ↦ avg (gauss (Param m)) (fun z ↦ f (signInput q z))) =
      avg (gauss (Param m)) f := by
  rw [avg_congr (fun q ↦ gauss_fubini (f := fun z ↦ f (signInput q z)) (by fun_prop))]
  let g (p : Param m) :=
    f ((Real.sqrt 2)⁻¹ • (p.1 + p.2), (Real.sqrt 2)⁻¹ • (p.1 - p.2))
  have hg : Pleasant g := by unfold g; fun_prop
  exact (avg_signed_comp (hg.avg_param (gauss (Half m)))).trans
    ((gauss_fubini hg).symm.trans (avg_comp preserving_hadamard f hf))

private theorem signQuad_aux (Q : QuadraticMap ℝ (Param m) V) :
    ∃ c, ∀ q : Sign m,
      avg (gauss (Param m)) (fun z ↦ Q (signInput q z)) =
        signCoeff • Q (signDiag q) + c := by
  let D : Half m →ₗ[ℝ] Param m := LinearMap.id.prod LinearMap.id
  let K := avg (gauss (Half m)) (fun y ↦ Q (y,-y))
  refine ⟨(2 : ℝ)⁻¹ • ((1 - meanAbs^2) •
    avg (gauss (Half m)) (fun x ↦ Q.comp D x) + K), fun q ↦ ?_⟩
  have h (x y) :
      Q (signInput q (x,y)) =
        (2 : ℝ)⁻¹ • (Q.comp D (signed q x) + Q (y,-y) +
          (2 : ℝ) • Q.associated (D (signed q x)) (y,-y)) := by
    rw [show signInput q (x,y) =
        (Real.sqrt 2)⁻¹ • (D (signed q x) + (y,-y)) from by
          rw [signInput, sub_eq_add_neg]; rfl,
      Q.map_smul, ← sq, inv_pow, Real.sq_sqrt (by positivity), quad_add]
    rfl
  have hz : avg (gauss (Half m)) (fun y ↦ (y,-y)) = 0 := by
    rw [avg_pair, avg_neg_id, avg_id, neg_zero]; rfl
  rw [gauss_fubini (by fun_prop)]
  have h' (x) :
      avg (gauss (Half m)) (fun y ↦ Q (signInput q (x,y))) =
        (2 : ℝ)⁻¹ • (Q.comp D (signed q x) + K) := by
    rw [avg_congr (h x), avg_smul, avg_add, avg_add, avg_const, avg_smul,
      avg_linear, hz, map_zero, smul_zero, add_zero]
  rw [avg_congr h', avg_smul, avg_add, avg_const,
    avg_signed_quad (Q.comp D) q,
    show Q.comp D (signVec q) = Q (signDiag q) from rfl, signCoeff]
  module

theorem signQuad (q : Sign m) (Q : QuadraticMap ℝ (Param m) V) :
    avg (gauss (Param m)) (fun z ↦ Q (signInput q z)) =
      avg (gauss (Param m)) (fun z ↦ Q z) +
      signCoeff • (Q (signDiag q) - avg (signLaw m) (fun p ↦ Q (signDiag p))) := by
  obtain ⟨c,h⟩ := signQuad_aux Q
  rw [← avg_signInput (fun z ↦ Q z) (Pleasant.quadratic Q), avg_congr h,
    avg_add, avg_smul, avg_const, h q, smul_sub]
  abel

end
end OAI.NumberTheory.BSD.RADCOM.Frames
