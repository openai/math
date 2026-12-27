module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.HeightFactsAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Duality

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory

variable {K L M : Type} [Field K] [Field L] [NumberField L] [Places L]
  [Field M] [NumberField M] [Places M]

namespace Biext

variable {A B : GS K} [A.IsAV] [B.IsAV]
variable (P : Biext A B) (i : K →+* L)

theorem height_add_right (x y z) :
    P.height i x (y+z) = P.height i x y + P.height i x z := by
  simpa only [(P.heightFacts i).flip] using (P.flip.heightFacts i).add y z x

def heightHom : A.pt i →+ B.pt i →+ ℝ :=
  AddMonoidHom.mk'
    (fun x => AddMonoidHom.mk' (P.height i x) (P.height_add_right i x))
    (fun x y => AddMonoidHom.ext (fun z => (P.heightFacts i).add x y z))

theorem height_ringEquiv {j : K →+* M} (σ : L ≃+* M)
    (e : σ.toRingHom.comp i = j) (x y) :
    P.height j (A.map _ e x) (B.map _ e y) = P.height i x y := by
  let := σ.toRingHom.toAlgebra
  have h : Module.finrank L M = 1 := by
    rw [finrank_eq_one_iff_of_nonzero (1 : M) one_ne_zero, eq_top_iff]
    rintro z -
    rw [Submodule.mem_span_singleton]
    exact ⟨σ.symm z, by rw [Algebra.smul_def, mul_one]; exact σ.apply_symm_apply _⟩
  exact ((P.heightFacts i).map (M:=M) e x y).trans (by rw [h, one_smul])

end Biext

namespace AV

variable (A : AV K) (i : K →+* L)

@[simp] theorem height_add_left (x y z) :
    A.height i (x+y) z = A.height i x z + A.height i y z :=
  (A.poincare.heightFacts i).add x y z

@[simp] theorem height_add_right (x y z) :
    A.height i x (y+z) = A.height i x y + A.height i x z :=
  A.poincare.height_add_right i x y z

def heightHom : A.pt i →+ A.dual.pt i →+ ℝ :=
  A.poincare.heightHom i

@[simp] theorem height_zero_left (z) :
    A.height i 0 z = 0 :=
  map_zero ((A.heightHom i).flip z)

@[simp] theorem height_neg_left (x z) :
    A.height i (-x) z = -A.height i x z :=
  map_neg ((A.heightHom i).flip z) x

@[simp] theorem height_sub_left (x y z) :
    A.height i (x-y) z = A.height i x z - A.height i y z :=
  map_sub ((A.heightHom i).flip z) x y

@[simp] theorem height_nsmul_left (n : ℕ) (x z) :
    A.height i (n • x) z = n • A.height i x z :=
  map_nsmul ((A.heightHom i).flip z) n x

@[simp] theorem height_zsmul_left (n : ℤ) (x z) :
    A.height i (n • x) z = n • A.height i x z :=
  map_zsmul ((A.heightHom i).flip z) n x

@[simp] theorem height_sum_left {ι : Type*} (s : Finset ι) (x : ι → A.pt i) (z) :
    A.height i (∑ j ∈ s, x j) z = ∑ j ∈ s, A.height i (x j) z :=
  map_sum ((A.heightHom i).flip z) x s

@[simp] theorem height_zero_right (z) :
    A.height i z 0 = 0 :=
  map_zero (A.heightHom i z)

@[simp] theorem height_neg_right (z x) :
    A.height i z (-x) = -A.height i z x :=
  map_neg (A.heightHom i z) x

@[simp] theorem height_sub_right (z x y) :
    A.height i z (x-y) = A.height i z x - A.height i z y :=
  map_sub (A.heightHom i z) x y

@[simp] theorem height_nsmul_right (n : ℕ) (z x) :
    A.height i z (n • x) = n • A.height i z x :=
  map_nsmul (A.heightHom i z) n x

@[simp] theorem height_zsmul_right (n : ℤ) (z x) :
    A.height i z (n • x) = n • A.height i z x :=
  map_zsmul (A.heightHom i z) n x

@[simp] theorem height_sum_right {ι : Type*} (s : Finset ι) (x : ι → A.dual.pt i) (z) :
    A.height i z (∑ j ∈ s, x j) = ∑ j ∈ s, A.height i z (x j) :=
  map_sum (A.heightHom i z) x s

theorem height_map [Algebra L M] {j : K →+* M}
    (e : (algebraMap L M).comp i = j) (x y) :
    A.height j (A.map _ e x) (A.dual.map _ e y) =
      Module.finrank L M • A.height i x y :=
  (A.poincare.heightFacts i).map e x y

theorem height_ringEquiv {j : K →+* M} (σ : L ≃+* M)
    (e : σ.toRingHom.comp i = j) (x y) :
    A.height j (A.map _ e x) (A.dual.map _ e y) = A.height i x y :=
  A.poincare.height_ringEquiv i σ e x y

theorem height_extend [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
    (x : A.pts L) (y : A.dual.pts L) :
    A.height (algebraMap K M) (A.extend L M x) (A.dual.extend L M y) =
      Module.finrank L M • A.height (algebraMap K L) x y :=
  A.height_map _ (IsScalarTower.algebraMap_eq K L M).symm x y

theorem height_galois [Algebra K L] (σ : L ≃ₐ[K] L) (x : A.pts L) (y : A.dual.pts L) :
    A.height (algebraMap K L) (σ • x) (σ • y) = A.height (algebraMap K L) x y :=
  A.height_ringEquiv _ σ.toRingEquiv σ.toAlgHom.comp_algebraMap x y

theorem height_bidual (x y) :
    A.dual.height i y (A.bidual.hom.app i x) = A.height i x y :=
  ((A.dual.poincare.heightFacts i).adjoint A.bidual_isAdjoint y x).symm.trans
    ((A.poincare.heightFacts i).flip x y)

theorem height_bc {E : Type} [Field E] (j : K →+* E) (k : E →+* L) (x y) :
    (A.bc j).height k x ((A.dualBC j).hom.app k y) = A.height (k.comp j) x y :=
  (((A.bc j).poincare.heightFacts k).adjoint (A.dualBC_isAdjoint j) x y).symm

theorem height_bc_inv {E : Type} [Field E] (j : K →+* E) (k : E →+* L) (x y) :
    A.height (k.comp j) x ((A.dualBC j).inv.app k y) = (A.bc j).height k x y :=
  (((A.poincare.bc j).heightFacts k).adjoint (A.dualBC_inv_isAdjoint j) x y).symm

variable {A} {B : AV K}

theorem height_adj (f : A.Hom B) (x y) :
    B.height i (f.app i x) y = A.height i x ((dualHom f).app i y) :=
  (A.poincare.heightFacts i).adjoint (dualHom_isAdjoint f) x y

namespace IsPolarization
variable {f : A.Hom A.dual}

-- Param order!
theorem height_symm (h : IsPolarization f) (x y) :
    A.height i x (f.app i y) = A.height i y (f.app i x) :=
  ((A.poincare.heightFacts i).adjoint h.symmetric x y).symm.trans
    ((A.poincare.heightFacts i).flip y (f.app i x))

theorem finite_height_le (h : IsPolarization f) (j : K →+* L) (c : ℝ) :
    {x | A.height j x (f.app j x) ≤ c}.Finite :=
  (A.poincare.heightFacts j).northcott f h.ample c

end IsPolarization
end AV
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
