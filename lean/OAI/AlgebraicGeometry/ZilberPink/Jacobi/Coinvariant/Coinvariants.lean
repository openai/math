module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Coinvariant.Rates
public import OAI.NumberTheory.Transcendence.Groups.RSys.Stable
import Mathlib.LinearAlgebra.Matrix.Bilinear

/-!
# Double-rate coinvariant

Quotient by the logarithm of the double-rate stream, descended
action of the Jacobi group. Built on RSys rectangular matrix
machinery (and adapting `MumfordTate.HigherPeriods.General`).
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open OAI.NumberTheory.Transcendence Groups Matrix Set Filter _root_.Topology
open scoped Matrix.Norms.Operator

open Pink

variable {J S B : PointedDomain} (d : Score J S B)

/-- Coordinates on output representation. -/
structure RateQuotient where
  t : FI
  β : Matrix t (space B) ℂ
  α : Matrix (space B) t ℂ
  rat : IsRationalPoint ℚ β
  split : β * α = 1
  ker : β.mulVecLin.ker = d.U.N.mulVecLin.range
  T : J.P.Rep t
  act (g) : β * (d.diag.rep g).val = (T.rep g).val * β

lemma Score.stable (g) : MatStable (d.diag.rep g).val d.U.N.mulVecLin.range := by
  apply matStable_range (A:=(d.m g).val • (d.diag.rep g).val)
  rw [Matrix.mul_smul,d.diag_scale,Matrix.smul_mul]

lemma Score.desc {t : Type} [Fintype t] [DecidableEq t]
    (β : Matrix t (space B) ℂ) (rat : IsRationalPoint ℚ β)
    (hs : Function.Surjective β.mulVec)
    (ker : β.mulVecLin.ker = d.U.N.mulVecLin.range) :
    ∃ T : J.P.Rep t, ∀ g, β * (d.diag.rep g).val = (T.rep g).val * β := by
  obtain ⟨r,hr⟩ := exists_desc_gl d.diag.rep hs (fun g => ker.symm ▸ d.stable g)
  refine ⟨QGrp.ofRep r (regular_units_hom _ ?_) ?_,hr⟩
  · obtain ⟨α,e⟩ := mulVec_surjective_iff_exists_right_inverse.mp hs
    have reg : Regular (fun g => β * (d.diag.rep g).val * α) :=
      (regular_const.matrix_mul d.diag.regular_rep.units_val).matrix_mul regular_const
    exact reg.congr fun g => by rw [hr,Matrix.mul_assoc,e,Matrix.mul_one]
  · intro σ hσ g hg _
    let x : J.P := ⟨g,hg⟩
    apply Units.ext
    apply mat_cancel_right hs
    change twist σ (r x).val * β = (r (J.P.gal σ x)).val * β
    have h := congrArg (twist σ) (hr x)
    rw [twist_matrix_mul,twist_matrix_mul,rat σ hσ] at h
    rw [← hr,← h,← twisted]
    rfl

namespace RateQuotient
variable {d} (c : RateQuotient d)

lemma surj : Function.Surjective c.β.mulVec :=
  mulVec_surjective_iff_exists_right_inverse.mpr ⟨_,c.split⟩

lemma zero : c.β * d.U.N = 0 := (mat_range_le_ker ..).mp c.ker.ge

lemma still (z) : c.β * (d.U.f z).val = c.β := d.U.collapse c.zero z

lemma formula (g) :
    (c.T.rep g).val = c.β * (d.diag.rep g).val * c.α := by
  rw [c.act,Matrix.mul_assoc,c.split,Matrix.mul_one]

/-- Tate vector (in End). -/
abbrev N := (d.flow c.T).N

/-- Unit vector. -/
def unit := c.β *ᵥ ((1 : Matrix B.P.n B.P.n ℂ).vec)

lemma fixed (g) : (c.T.rep g).val *ᵥ c.unit = c.unit := by
  rw [unit,mulVec_mulVec,← c.act,← mulVec_mulVec,d.diag_eq,boat_vec,mul_one,Units.mul_inv]

end RateQuotient

section
variable {l m n : Type} [Fintype l] [Fintype m] [Fintype n] {f : ℂ → Matrix m n ℂ} {f' t}

lemma deriv_left (A : Matrix l m ℂ) (h : HasDerivAt f f' t) :
    HasDerivAt (fun z => A * f z) (A * f') t :=
  (mulLeftLinearMap n ℂ A).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h

lemma deriv_right (A : Matrix n l ℂ) (h : HasDerivAt f f' t) :
    HasDerivAt (fun z => f z * A) (f' * A) t :=
  (mulRightLinearMap m ℂ A).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h

end

variable {d}

lemma RateQuotient.act_N (c : RateQuotient d) :
    c.β * paddle d.E.N d.E.N = c.N * c.β := by
  rw [← d.flow_diag]
  have h := deriv_left c.β (d.flow d.diag).deriv_zero
  exact h.unique ((deriv_right c.β (d.flow c.T).deriv_zero).congr_of_eventuallyEq
    (.of_forall fun z => c.act (d.n z)))

lemma RateQuotient.unit_Q (c : RateQuotient d) : IsRationalPoint ℚ c.unit := by
  intro σ hσ
  rw [RateQuotient.unit,twist_matrix_mulVec,c.rat σ hσ]
  change _ *ᵥ (twist σ (1 : Matrix B.P.n B.P.n ℂ)).vec = _
  rw [twist_one]

end OAI.AlgebraicGeometry.ZilberPink.Jacobi
