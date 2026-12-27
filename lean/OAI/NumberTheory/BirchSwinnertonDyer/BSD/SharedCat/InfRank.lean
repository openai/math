module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LenRank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfBasic

/-!
# Ranks and defects in the standard extended length

Many wrappers for `LenRank`.
-/

@[expose] public section

noncomputable section

universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open scoped ENNReal

variable {C : Type u} [Category.{v} C] [Abelian C] [LengthInf C]
variable {X Y Z : C}

/-- Directed gap in the extended-length case. -/
def edefect (S T : Subobject X) : ℝ≥0∞ := (LengthInf.std C).defect S T

theorem elen_grade (S T : Subobject X) : elen (S.grade T) = edefect T S :=
  (LengthInf.std C).len_grade S T

theorem edefect_eq_erk (S T : Subobject X) :
    edefect S T = erk (S.arrow ≫ T.proj) :=
  (LengthInf.std C).defect_eq_rk S T

theorem edefect_eq_esize_push (S T : Subobject X) :
    edefect S T = esize (S.push T.proj) :=
  (LengthInf.std C).defect_eq_size_push S T

theorem edefect_nonneg (S T : Subobject X) : 0 ≤ edefect S T :=
  (LengthInf.std C).defect_nonneg S T

theorem esize_push_eq_erk (f : X ⟶ Y) (S : Subobject X) :
    esize (S.push f) = erk (S.arrow ≫ f) :=
  (LengthInf.std C).size_push_eq_rk f S

theorem esize_push_of_mono (f : X ⟶ Y) [Mono f] (S : Subobject X) :
    esize (S.push f) = esize S :=
  (LengthInf.std C).size_push_of_mono f S

theorem esize_push_eq_edefect (f : X ⟶ Y) (S : Subobject X) :
    esize (S.push f) = edefect S (kernelSubobject f) :=
  (LengthInf.std C).size_push_eq_defect f S

theorem edefect_push (f : X ⟶ Y) (S : Subobject X) (T : Subobject Y) :
    edefect (S.push f) T = edefect S (T.pull f) :=
  (LengthInf.std C).defect_push f S T

theorem edefect_of_le {S T : Subobject X} (h : S ≤ T) : edefect S T = 0 :=
  (LengthInf.std C).defect_of_le h

@[simp] theorem edefect_self (S : Subobject X) : edefect S S = 0 :=
  (LengthInf.std C).defect_self S

@[simp] theorem edefect_bot (S : Subobject X) : edefect S ⊥ = esize S :=
  (LengthInf.std C).defect_bot S

@[simp] theorem edefect_top_left (S : Subobject X) : edefect ⊤ S = elen S.quot :=
  (LengthInf.std C).defect_top_left S

theorem edefect_sup_of_le (S : Subobject X) {T U : Subobject X} (h : T ≤ U) :
    edefect (S ⊔ T) U = edefect S U :=
  (LengthInf.std C).defect_sup_of_le S h

theorem edefect_inf_of_le (T : Subobject X) {S U : Subobject X} (h : S ≤ U) :
    edefect S (U ⊓ T) = edefect S T :=
  (LengthInf.std C).defect_inf_of_le T h

theorem esize_pull_arrow (S T : Subobject X) :
    esize (T.pull S.arrow) = esize (S ⊓ T) :=
  (LengthInf.std C).size_pull_arrow S T

theorem esize_inf_add_edefect (S T : Subobject X) :
    esize (S ⊓ T) + edefect S T = esize S :=
  (LengthInf.std C).size_inf_add_defect S T

theorem esize_add_edefect (S T : Subobject X) :
    esize T + edefect S T = esize (S ⊔ T) :=
  (LengthInf.std C).size_add_defect S T

theorem esize_inf_add_esize_sup (S T : Subobject X) :
    esize (S ⊓ T) + esize (S ⊔ T) = esize S + esize T :=
  (LengthInf.std C).size_inf_add_size_sup S T

theorem edefect_sup (S T U : Subobject X) :
    edefect (S ⊔ T) U = edefect T U + edefect S (U ⊔ T) :=
  (LengthInf.std C).defect_sup S T U

theorem edefect_add_edefect {S T U : Subobject X} (h : T ≤ S) (k : U ≤ T) :
    edefect S T + edefect T U = edefect S U :=
  (LengthInf.std C).defect_add_defect h k

theorem edefect_inf (S T U : Subobject X) :
    edefect S (T ⊓ U) = edefect S T + edefect (S ⊓ T) U :=
  (LengthInf.std C).defect_inf S T U

theorem esize_inf_add_esize_push (f : X ⟶ Y) (S : Subobject X) :
    esize (S ⊓ kernelSubobject f) + esize (S.push f) = esize S :=
  (LengthInf.std C).size_inf_add_size_push f S

theorem esize_pull (f : X ⟶ Y) (T : Subobject Y) :
    esize (T.pull f) =
      esize (kernelSubobject f) + esize (imageSubobject f ⊓ T) :=
  (LengthInf.std C).size_pull f T

theorem edefect_push_of_le (f : X ⟶ Y) (S : Subobject X) {T : Subobject X}
    (h : kernelSubobject f ≤ T) :
    edefect (S.push f) (T.push f) = edefect S T :=
  (LengthInf.std C).defect_push_of_le f S h

theorem edefect_pull_of_le (f : X ⟶ Y) (T : Subobject Y) {S : Subobject Y}
    (h : S ≤ imageSubobject f) :
    edefect (S.pull f) (T.pull f) = edefect S T :=
  (LengthInf.std C).defect_pull_of_le f T h

theorem edefect_push_of_mono (f : X ⟶ Y) [Mono f] (S T : Subobject X) :
    edefect (S.push f) (T.push f) = edefect S T :=
  (LengthInf.std C).defect_push_of_mono f S T

theorem edefect_pull_of_epi (f : X ⟶ Y) [Epi f] (S T : Subobject Y) :
    edefect (S.pull f) (T.pull f) = edefect S T :=
  (LengthInf.std C).defect_pull_of_epi f S T

theorem erk_comp_eq_edefect (f : X ⟶ Y) (g : Y ⟶ Z) :
    erk (f ≫ g) = edefect (imageSubobject f) (kernelSubobject g) :=
  (LengthInf.std C).rk_comp_eq_defect f g

theorem esize_inf_add_erk_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    esize (imageSubobject f ⊓ kernelSubobject g) + erk (f ≫ g) = erk f :=
  (LengthInf.std C).size_inf_add_rk_comp f g

theorem erk_comp_mono (f : X ⟶ Y) (g : Y ⟶ Z) [Mono g] :
    erk (f ≫ g) = erk f :=
  (LengthInf.std C).rk_comp_mono f g

theorem erk_epi_comp (f : X ⟶ Y) (g : Y ⟶ Z) [Epi f] :
    erk (f ≫ g) = erk g :=
  (LengthInf.std C).rk_epi_comp f g

@[simp] theorem erk_neg (f : X ⟶ Y) : erk (-f) = erk f :=
  (LengthInf.std C).rk_neg f

theorem erk_sub_comm (f g : X ⟶ Y) : erk (f - g) = erk (g - f) :=
  (LengthInf.std C).rk_sub_comm f g

@[simp] theorem edefect_eq_zero (S T : Subobject X) : edefect S T = 0 ↔ S ≤ T :=
  (LengthInf.std C).defect_eq_zero LengthInf.faithful S T

theorem edefect_mono_left {S T : Subobject X} (h : S ≤ T) (U : Subobject X) :
    edefect S U ≤ edefect T U :=
  (LengthInf.std C).defect_mono_left h U

theorem edefect_antitone_right {T U : Subobject X} (S : Subobject X) (h : T ≤ U) :
    edefect S U ≤ edefect S T :=
  (LengthInf.std C).defect_antitone_right S h

theorem edefect_mono {S S' T T' : Subobject X} (hS : S ≤ S') (hT : T' ≤ T) :
    edefect S T ≤ edefect S' T' :=
  (LengthInf.std C).defect_mono hS hT

theorem edefect_triangle (S T U : Subobject X) :
    edefect S U ≤ edefect S T + edefect T U :=
  (LengthInf.std C).defect_triangle S T U

theorem edefect_le_esize (S T : Subobject X) : edefect S T ≤ esize S :=
  (LengthInf.std C).defect_le_size S T

theorem esize_le_edefect_add_esize (S T : Subobject X) :
    esize S ≤ edefect S T + esize T :=
  (LengthInf.std C).size_le_defect_add_size S T

theorem esize_sup_le (S T : Subobject X) :
    esize (S ⊔ T) ≤ esize S + esize T :=
  (LengthInf.std C).size_sup_le S T

theorem edefect_sup_le (S T U V : Subobject X) :
    edefect (S ⊔ T) (U ⊔ V) ≤ edefect S U + edefect T V :=
  (LengthInf.std C).defect_sup_le S T U V

theorem edefect_inf_le (S T U V : Subobject X) :
    edefect (S ⊓ T) (U ⊓ V) ≤ edefect S U + edefect T V :=
  (LengthInf.std C).defect_inf_le S T U V

theorem edefect_push_le (f : X ⟶ Y) (S T : Subobject X) :
    edefect (S.push f) (T.push f) ≤ edefect S T :=
  (LengthInf.std C).defect_push_le f S T

theorem edefect_pull_le (f : X ⟶ Y) (S T : Subobject Y) :
    edefect (S.pull f) (T.pull f) ≤ edefect S T :=
  (LengthInf.std C).defect_pull_le f S T

theorem esize_push_le (f : X ⟶ Y) (S : Subobject X) :
    esize (S.push f) ≤ esize S :=
  (LengthInf.std C).size_push_le f S

theorem esize_push_le_erk (f : X ⟶ Y) (S : Subobject X) :
    esize (S.push f) ≤ erk f :=
  (LengthInf.std C).size_push_le_rk f S

theorem esize_pull_le (f : X ⟶ Y) (T : Subobject Y) :
    esize (T.pull f) ≤ esize (kernelSubobject f) + esize T :=
  (LengthInf.std C).size_pull_le f T

theorem erk_comp_le_left (f : X ⟶ Y) (g : Y ⟶ Z) :
    erk (f ≫ g) ≤ erk f :=
  (LengthInf.std C).rk_comp_le_left f g

theorem erk_comp_le_right (f : X ⟶ Y) (g : Y ⟶ Z) :
    erk (f ≫ g) ≤ erk g :=
  (LengthInf.std C).rk_comp_le_right f g

theorem erk_add_le (f g : X ⟶ Y) : erk (f + g) ≤ erk f + erk g :=
  (LengthInf.std C).rk_add_le f g

theorem erk_sub_le (f g : X ⟶ Y) : erk (f - g) ≤ erk f + erk g :=
  (LengthInf.std C).rk_sub_le f g

theorem erk_le_erk_comp_add_elen_kernel (f : X ⟶ Y) (g : Y ⟶ Z) :
    erk f ≤ erk (f ≫ g) + elen (kernel g) :=
  (LengthInf.std C).rk_le_rk_comp_add_len_kernel f g

theorem erk_le_erk_comp_add_elen_cokernel (f : X ⟶ Y) (g : Y ⟶ Z) :
    erk g ≤ erk (f ≫ g) + elen (cokernel f) :=
  (LengthInf.std C).rk_le_rk_comp_add_len_cokernel f g

theorem erk_add_erk_le_erk_comp_add_elen (f : X ⟶ Y) (g : Y ⟶ Z) :
    erk f + erk g ≤ erk (f ≫ g) + elen Y :=
  (LengthInf.std C).rk_add_rk_le_rk_comp_add_len f g

theorem erk_le_erk_sub_add_erk (f g : X ⟶ Y) : erk f ≤ erk (f - g) + erk g :=
  (LengthInf.std C).rk_le_rk_sub_add_rk f g

theorem erk_sub_triangle (f g h : X ⟶ Y) :
    erk (f - h) ≤ erk (f - g) + erk (g - h) :=
  (LengthInf.std C).rk_sub_triangle f g h

theorem erk_comp_sub_comp_le (f f' : X ⟶ Y) (g g' : Y ⟶ Z) :
    erk (f ≫ g - f' ≫ g') ≤ erk (f - f') + erk (g - g') :=
  (LengthInf.std C).rk_comp_sub_comp_le f f' g g'

theorem edefect_push_mixed_le (f g : X ⟶ Y) (S T : Subobject X) :
    edefect (S.push f) (T.push g) ≤ erk (f - g) + edefect S T :=
  (LengthInf.std C).defect_push_mixed_le f g S T

theorem edefect_pull_mixed_le (f g : X ⟶ Y) (S T : Subobject Y) :
    edefect (S.pull f) (T.pull g) ≤ erk (f - g) + edefect S T :=
  (LengthInf.std C).defect_pull_mixed_le f g S T

theorem edefect_imageSubobject_le (f g : X ⟶ Y) :
    edefect (imageSubobject f) (imageSubobject g) ≤ erk (f - g) :=
  (LengthInf.std C).defect_imageSubobject_le f g

theorem edefect_kernelSubobject_le (f g : X ⟶ Y) :
    edefect (kernelSubobject f) (kernelSubobject g) ≤ erk (f - g) :=
  (LengthInf.std C).defect_kernelSubobject_le f g

theorem erk_sum_le {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    erk (∑ i ∈ s, f i) ≤ ∑ i ∈ s, erk (f i) :=
  (LengthInf.std C).rk_sum_le s f

theorem esize_finset_sup_le {ι : Type*} (s : Finset ι) (S : ι → Subobject X) :
    esize (s.sup S) ≤ ∑ i ∈ s, esize (S i) :=
  (LengthInf.std C).size_finset_sup_le s S

theorem edefect_finset_sup_le {ι : Type*} (s : Finset ι) (S T : ι → Subobject X) :
    edefect (s.sup S) (s.sup T) ≤ ∑ i ∈ s, edefect (S i) (T i) :=
  (LengthInf.std C).defect_finset_sup_le s S T

theorem edefect_finset_inf_le {ι : Type*} (s : Finset ι) (S T : ι → Subobject X) :
    edefect (s.inf S) (s.inf T) ≤ ∑ i ∈ s, edefect (S i) (T i) :=
  (LengthInf.std C).defect_finset_inf_le s S T

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
