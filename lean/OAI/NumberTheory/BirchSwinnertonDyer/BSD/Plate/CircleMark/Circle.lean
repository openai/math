module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Winding
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Homotopy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Lift

/-!
Cohomology of a marked circle.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.CircleMark
open Sing Function

public noncomputable section

variable {X : Type} [TopologicalSpace X] (c : CircleMark X)
  {M : Type} [AddCommGroup M] {R : Type} [CommRing R]

include c in
lemma betti_le (M : Type) [AddCommGroup M] : (Betti X M).LE 1 := by
  let e := puncturedPlane.equiv.symm.trans c.equiv
  have h : PlaneLike {z : ℂ // z ≠ 0} := by
    exact ⟨{0},Set.finite_singleton _,⟨.refl _⟩⟩
  exact (h.betti_le M).of_injective (bPull e.continuous M)
    (pull_qi_homotopyEquiv e M).bijective.injective


lemma part_one (a : Betti X M) :
    (Betti X M).part 1 a = c.wind (evalLoop c.loop a) := by
  simpa using (c.wind_evalLoop ((Betti X M).deg_part 1 a)).symm

lemma ext {a b : Betti X M} (h₀ : bAtPt c.base a = bAtPt c.base b)
    (h₁ : evalLoop c.loop a = evalLoop c.loop b) : a = b := by
  have := c.pathConnectedSpace
  refine DG.part_ext fun i ↦ ?_
  obtain h | rfl | rfl | h : i < 0 ∨ i = 0 ∨ i = 1 ∨ 1 < i := by omega
  · simp [(Betti_GE X M h).part]
  · rw [bAtPt_const c.base, bAtPt_const c.base, h₀]
  · rw [c.part_one, c.part_one, h₁]
  · simp [(c.betti_le M h).part]

lemma bAtPt_wind (x : X) (m : M) : bAtPt x (c.wind m) = 0 := by
  rw [← (c.deg_wind m).eq, bAtPt_part]
  rfl

lemma bAtPt_winding (x : X) : bAtPt x (c.winding R) = 0 :=
  by rw [← c.deg_winding.eq, bAtPt_part]; rfl

lemma decomp (a : Betti X M) :
    bCnst X M (bAtPt c.base a) + c.wind (evalLoop c.loop a) = a := by
  apply c.ext
  · simp [bAtPt_wind]
  · simp [evalLoop_wind]

lemma decomp_smul (a : Betti X R) :
    bAtPt c.base a • bOne X R + evalLoop c.loop a • c.winding R = a := by
  rw [← bCnst_eq_smul, smul_winding]
  exact c.decomp a


def coords (M : Type) [AddCommGroup M] : Betti X M ≃+ (M × M) where
  toFun a := (bAtPt c.base a, evalLoop c.loop a)
  invFun p := bCnst X M p.1 + c.wind p.2
  left_inv := c.decomp
  right_inv := by intro p; simp [bAtPt_wind, evalLoop_wind]
  map_add' := by intros; simp

lemma coords_apply (a : Betti X M) :
    c.coords M a = (bAtPt c.base a, evalLoop c.loop a) := by rfl

lemma coords_smul [Module R M] (r : R) (a : Betti X M) :
    c.coords M (r • a) = r • c.coords M a := by
  simp [coords_apply]


private def vec (R : Type) [CommRing R] : Betti X R ≃ₗ[R] (Bool → R) where
  toFun a i := if i then evalLoop c.loop a else bAtPt c.base a
  invFun p := bCnst X R (p false) + c.wind (p true)
  left_inv := c.decomp
  right_inv := by intro p; ext i; cases i <;> simp [bAtPt_wind, evalLoop_wind]
  map_add' := by intros; ext i; cases i <;> simp
  map_smul' := by intros; ext i; cases i <;> simp

def basis (R : Type) [CommRing R] : Module.Basis Bool R (Betti X R) :=
  .ofEquivFun (vec c R)


lemma basis_repr (a : Betti X R) (i : Bool) :
    (c.basis R).repr a i = if i then evalLoop c.loop a else bAtPt c.base a := by
  change (c.basis R).equivFun a i = _
  rw [basis, Module.Basis.equivFun_ofEquivFun]
  rfl

lemma basis_false : c.basis R false = bOne X R := by
  apply (c.basis R).repr.injective
  ext i
  rw [Module.Basis.repr_self, basis_repr]
  cases i <;> simp

lemma basis_true : c.basis R true = c.winding R := by
  apply (c.basis R).repr.injective
  ext i
  rw [Module.Basis.repr_self, basis_repr]
  cases i <;> simp [evalLoop_winding,bAtPt_winding]

include c in
lemma free (R : Type) [CommRing R] : Module.Free R (Betti X R) :=
  .of_basis (c.basis R)


lemma exists_basis_of_isUnit {a : Betti X R} (ha : (Betti X R).Deg 1 a)
    (hu : IsUnit (evalLoop c.loop a)) :
    ∃ b : Module.Basis Bool R (Betti X R), b false = bOne X R ∧ b true = a := by
  have h (i : Bool) : IsUnit (if i then evalLoop c.loop a else 1) := by
    split
    · exact hu
    · exact isUnit_one
  refine ⟨(c.basis R).isUnitSMul h, ?_, ?_⟩
  · rw [Module.Basis.isUnitSMul_apply, basis_false]; exact one_smul _ _
  · rw [Module.Basis.isUnitSMul_apply, basis_true]
    exact c.evalLoop_smul_winding ha

lemma evalLoop_ne_zero {a : Betti X R} (ha : (Betti X R).Deg 1 a) (hne : a ≠ 0) :
    evalLoop c.loop a ≠ 0 := by
  intro e
  apply hne
  rw [← c.wind_evalLoop ha,e,map_zero]

include c in
lemma exists_basis {K : Type} [Field K] {a : Betti X K} (ha : (Betti X K).Deg 1 a) (hne : a ≠ 0) :
    ∃ b : Module.Basis Bool K (Betti X K), b false = bOne X K ∧ b true = a :=
  c.exists_basis_of_isUnit ha (c.evalLoop_ne_zero ha hne).isUnit


variable {Y : Type} [TopologicalSpace Y]

/-- Pullbacks out of a marked circle's cohomology determined by winding. -/
lemma bPull_ext {f g : Y → X} (hf : Continuous f) (hg : Continuous g)
    (h : bPull hf R (c.winding R) = bPull hg R (c.winding R)) (a : Betti X R) :
    bPull hf R a = bPull hg R a := by
  rw [← c.decomp_smul a, map_add, map_add,
    bPull_linear hf R R, bPull_linear hf R R,
    bPull_linear hg R R, bPull_linear hg R R, h,
    bPull_bOne, bPull_bOne]

lemma bPull_circle_pow (m : ℕ) (hm : (m:R) = 0)
    (z : Circle) (a : Betti Circle R) :
    bPull (continuous_id'.pow m) R a =
      bPull (f := fun _ ↦ z) continuous_const R a := by
  apply circle.bPull_ext
  rw [circle_pow_winding, ← Nat.cast_smul_eq_nsmul R, hm, zero_smul,
    bPull_const,bAtPt_winding,map_zero]

lemma winding_sq : bCup X R (c.winding R) (c.winding R) = 0 :=
  c.betti_le R (by decide : (1:ℤ) < 1+1)
    ((bCup X R).deg c.deg_winding c.deg_winding)

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.CircleMark
