module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyTTATF
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WCart.Flux

/-!
# Scalar extension compatibility of the ATF projection and Weyl packing
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward

set_option autoImplicit false

@[expose] public section
noncomputable section

lemma atf_map {F E L : Type} [Field F] [Field E] [Field L] [Algebra F E] [Algebra F L]
    {φ : E →+* L} (h : ∀ a, φ (algebraMap F E a) = algebraMap F L a)
    (n : Fin 3 → F) (A : Matrix (Fin 3) (Fin 3) E) :
    atf n (A.map φ) = (atf n A).map φ := by
  have tang : ATF.tang (algebraMap F L ∘ n) = (ATF.tang (algebraMap F E ∘ n)).map φ := by
    ext
    simp [ATF.tang, Matrix.one_apply, h, apply_ite φ, Matrix.vecMulVec_apply]
  ext
  simp [atf, tang, Matrix.mul_apply, Matrix.trace, map_ofNat]

open WCart
variable {E F : Type} [Field E] [Field F] {φ : F →+* E}

lemma map_biv {a b : V3 F} {c d : V3 E} (e : ∀ i, φ (a i) = c i) (f : ∀ i, φ (b i) = d i)
    (i j) : φ (biv a b i j) = biv c d i j := by
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [biv,Fin.cases_zero,Fin.cases_succ,map_zero,map_neg,e]
  split_ifs <;> simp only [map_neg,f,map_zero]

lemma map_pack {a b : M3 F} {c d : M3 E}
    (e : ∀ i j, φ (a i j) = c i j) (f : ∀ i j, φ (b i j) = d i j)
    (i j k l) : φ (pack a b i j k l) = pack c d i j k l :=
  map_biv (fun p => map_biv (e p) (f p) k l)
    (fun p => map_biv (f p) (fun q => by rw [Pi.neg_apply,map_neg,e,Pi.neg_apply]) k l) i j

lemma disk_base [Algebra F E] (y : Collar.V4 F) {u : R4 E} {v : R4 F}
    (e : ∀ i j k l, u i j k l = algebraMap F E (v i j k l)) (i j k l) :
    disk y u i j k l = algebraMap F E (disk y v i j k l) := by
  unfold disk pull
  simp only [map_sum,map_mul,e]
  rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward
