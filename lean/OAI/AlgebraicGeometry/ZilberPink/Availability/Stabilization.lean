module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.CaseChange
public import OAI.AlgebraicGeometry.ZilberPink.Availability.CaseBlock
public import OAI.AlgebraicGeometry.ZilberPink.Availability.DeterminantCost
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Stabilization

Preparation for residue along arbitrary short integral matrices.
To reduce a mono to the coordinate case, stabilize the target by
adding a copy of the source in front being hit via the zero map.
This lets us complete the matrix to a short square integer matrix
of nonzero (short) determinant. Dually for epis.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix
open scoped Kronecker
open Nonstandard PeriodBounds MarkedSystems FormalFlags FlagInterpolation

variable [M : World] [Arith M]
variable {i j t : Type} [DecidableEq i] [Fintype i] [DecidableEq j] [Fintype j]
  [DecidableEq t] [Fintype t]
variable {k β : ★ℝ}
variable {X : Case i} {Y : Case j} {Z : Case t} {m n v : ℕ}

lemma unit_integer {x : ★ℤ} (hx : x ≠ 0) : 1 ≤ |zReal x| := by
  have h := (NumFacts.discZ _ _).mp (abs_pos.mpr hx)
  rw [zero_add] at h
  let f : ★ℤ →+*o ★ℝ := ⟨zReal,NumFacts.monoZR.monotone⟩
  change 1 ≤ |f x|
  simpa only [map_one,map_abs] using (show f _ ≤ f _ from NumFacts.monoZR.monotone h)

omit [DecidableEq j] in
private lemma gram {A : Matrix j i (★ℝ)} (h : Function.Injective A.mulVec) :
    IsUnit (Aᵀ * A).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  change Function.Injective ⇑(Aᵀ * A).mulVecLin
  rw [← LinearMap.ker_eq_bot, ker_mulVecLin_transpose_mul_self,LinearMap.ker_eq_bot]
  exact h

namespace Case

/-- A change of coordinates reversible up to a nonzero subpower integer. -/
def Token (k : ★ℝ) (X Y : Case i) (f : Matrix i i (★ℤ)) : Prop :=
  X.Carries k Y (f.map zReal) ∧ ∃ (d : ★ℤ) (g : Matrix i i (★ℤ)),
    d ≠ 0 ∧ Holds (Subpower k) (zReal d) ∧ Y.Carries k X (g.map zReal) ∧
      f * g = d • (1 : Matrix i i (★ℤ)) ∧ g * f = d • (1 : Matrix i i (★ℤ))

variable [Giant k]

lemma token (X : Case i) {f : Matrix i i (★ℤ)} {g : GL i (★ℝ)}
    (e : f.map zReal = g.val) (c : MaxEntry (Subpower k) (f.map zReal)) :
    Both (Subpower k) g ∧ Token k X (X.changeBy g) f := by
  have eq : zReal f.det = g.val.det := by rw [← e]; exact zReal.map_det _
  have hu : g.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit).ne_zero
  have hd : f.det ≠ 0 := fun z => hu (by rw [← eq,z,map_zero])
  rw [e] at c
  have cd : Holds (Subpower k) (zReal f.det) := eq.symm ▸ c.det
  refine ⟨⟨c,?_⟩,e.symm ▸ carries_change X g,_,_,hd,cd,?_,
    Matrix.mul_adjugate _,Matrix.adjugate_mul _⟩

  · rw [Matrix.coe_units_inv]
    refine c.inv (Holds.of_le (OneCut.one (p := Subpower k)) ?_)
    rw [abv_self,abs_inv,← eq]
    exact inv_le_one_of_one_le₀ (unit_integer hd)
  · have m : f.adjugate.map zReal = zReal f.det • g⁻¹.val := by
      rw [← Matrix.one_mul (f.adjugate.map zReal), ← g.inv_mul, ← e,
        Matrix.mul_assoc, ← Matrix.map_mul, mul_adjugate, show (f.det • (1 : Matrix i i (★ℤ))).map zReal = zReal f.det • (1 : Matrix i i (★ℤ)).map zReal from
          Matrix.ext fun _ _ => _root_.map_mul zReal _ _,
        Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_smul, Matrix.mul_one]
    rw [m]
    exact (carries_back X g).smul _ cd

variable [Giant (swell k β)]

lemma Into.boost {m : ℕ} {f : Matrix j i (★ℤ)}
    (h : X.Into k β Y (f.map zReal)) (gap : Gap k (swell k β))
    (a : X.Costs k m) (b : Y.Costs k m) :
    ∃ H : Case (i ⊕ j), H.Costs k m ∧ X.Into k β H (matInl i j _) ∧
      ∃ R, Token k H (X.sum Y) R ∧
        R * matInl i j _ = matInr i j _ * f := by
  let R := fromBlocks 0 (-fᵀ) f 1
  have spec : R.map zReal = fromBlocks 0 (-(f.map zReal)ᵀ) (f.map zReal) 1 := by
    unfold R
    rw [fromBlocks_map, Matrix.map_neg, Matrix.map_zero _ (map_zero _),
      Matrix.map_one _ (map_zero _) (map_one _)]
    rfl
    exact _root_.map_neg _
  have u : IsUnit (R.map zReal) := by
    rw [spec, Matrix.isUnit_iff_isUnit_det, det_fromBlocks_one₂₂, Matrix.neg_mul,
      zero_sub, neg_neg]
    exact gram h.gauge.inj
  have c : MaxEntry (Subpower k) (R.map zReal) := by
    rw [spec]
    exact MaxEntry.zero.fromBlocks h.small.transpose.neg h.small MaxEntry.one

  have i : R * matInl i j _ = matInr i j _ * f := by
    rw [mul_matInl,matInr,fromRows_mul,Matrix.zero_mul,Matrix.one_mul]
    ext (x|x) <;> rfl
  let g := u.unit
  let H := (X.sum Y).changeBy g⁻¹
  have eq : H.changeBy g = X.sum Y := inv_inv g ▸ change_back _ g⁻¹
  obtain ⟨d,s⟩ := token H (show R.map zReal = g.val from rfl) c
  rw [eq] at s
  refine ⟨H,(a.sum b).changeBy d.inv,?_,R,s,i⟩
  have r := congrArg (fun M => M.map zReal) i
  simp only [Matrix.map_mul,map_matInl,map_matInr] at r
  refine (show g⁻¹.val * (matInr _ _ _ * f.map zReal) = matInl _ _ _ by
    rw [← r, ← Matrix.mul_assoc,show R.map zReal = g.val from rfl,Units.inv_mul, Matrix.one_mul]) ▸
    (into_change _ gap d.inv).mul ((into_inr ..).mul h)

lemma Onto.boost {m : ℕ} {f : Matrix j i (★ℤ)}
    (h : X.Onto k β Y (f.map zReal)) (gap : Gap k (swell k β))
    (a : X.Costs k m) (b : Y.Costs k m) :
    ∃ H : Case (i ⊕ j), H.Costs k m ∧ H.Onto k β Y (matSnd i j _) ∧
      ∃ R, Token k (X.sum Y) H R ∧
        matSnd i j _ * R = f * matFst i j _ := by
  let R := fromBlocks 1 (-fᵀ) f 0
  have spec : R.map zReal = fromBlocks 1 (-(f.map zReal)ᵀ) (f.map zReal) 0 := by
    unfold R
    rw [fromBlocks_map, Matrix.map_neg, Matrix.map_zero _ (map_zero _),
      Matrix.map_one _ (map_zero _) (map_one _)]
    rfl
    exact _root_.map_neg _
  have u : IsUnit (R.map zReal) := by
    rw [spec, Matrix.isUnit_iff_isUnit_det, det_fromBlocks_one₁₁, Matrix.mul_neg,
      zero_sub, neg_neg]
    simpa only [transpose_transpose] using gram (A := (f.map zReal)ᵀ)
      ((minj_transpose (A := f.map zReal)).mpr h.gauge.surj)
  have c : MaxEntry (Subpower k) (R.map zReal) := by
    rw [spec]
    exact MaxEntry.one.fromBlocks h.small.transpose.neg h.small MaxEntry.zero

  have i : matSnd i j _ * R = f * matFst i j _ := by
    rw [matSnd_mul,matFst,mul_fromCols,Matrix.mul_one,Matrix.mul_zero]
    ext x (y|y) <;> rfl
  let g := u.unit
  obtain ⟨d,s⟩ := token (X.sum Y) (show R.map zReal = g.val from rfl) c
  refine ⟨_,(a.sum b).changeBy d,?_,R,s,i⟩
  have r := congrArg (fun M => M.map zReal) i
  simp only [Matrix.map_mul,map_matSnd,map_matFst] at r
  refine (show (f.map zReal * matFst _ _ _) * g⁻¹.val = matSnd _ _ _ by
    rw [← r,Matrix.mul_assoc,show R.map zReal = g.val from rfl,Units.mul_inv,Matrix.mul_one]) ▸
    (h.mul (onto_fst ..)).mul (onto_back _ gap d)

end Case
end OAI.AlgebraicGeometry.ZilberPink.Availability
