module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Len.Len
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.GradeDefs

/-!
# Ranks, images, directional gap

Shared proofs for real, extended, and other lengths. See `Rank` and `InfRank`
for the standard-length wrappers.

A useful observation is that `size (S.push f)` equals the defect of S w.r.t.
`ker f` and push-pull adjunction extends exactly to defects:
`defect (S.push f) T = defect S (T.pull f)`. No cancellation is needed.
-/

@[expose] public section

noncomputable section

universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.SharedCat.Len

open _root_.CategoryTheory CategoryTheory Limits

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {M : Type*} [AddCommMonoid M] [PartialOrder M]
variable (L : Len C M)
variable {X Y Z : C}

/-- Directed gap from S to T: length of S modulo T. -/
def defect (S T : Subobject X) : M :=
  L (T.grade S)

theorem len_grade (S T : Subobject X) : L (S.grade T) = L.defect T S := rfl

theorem defect_eq_rk (S T : Subobject X) :
    L.defect S T = L.rk (S.arrow ≫ T.proj) := rfl

theorem defect_eq_size_push (S T : Subobject X) :
    L.defect S T = L.size (S.push T.proj) := rfl

theorem defect_nonneg (S T : Subobject X) : 0 ≤ L.defect S T := L.len_nonneg _

open _root_.CategoryTheory.Subobject CategoryTheory.Subobject

theorem size_push_eq_rk (f : X ⟶ Y) (S : Subobject X) :
    L.size (S.push f) = L.rk (S.arrow ≫ f) := rfl

theorem size_push_of_mono (f : X ⟶ Y) [Mono f] (S : Subobject X) :
    L.size (S.push f) = L.size S :=
  L.rk_of_mono (S.arrow ≫ f)

theorem size_push_eq_defect (f : X ⟶ Y) (S : Subobject X) :
    L.size (S.push f) = L.defect S (kernelSubobject f) := by
  let K := kernelSubobject f
  let g : K.quot ⟶ Y := cokernel.desc _ f (le_kernel_iff.mp le_rfl)
  have hg : K.proj ≫ g = f := cokernel.π_desc _ _ _
  have : Mono g := by
    rw [← kernel_eq_bot_iff]
    apply pull_injective K.proj
    rw [← kernel_comp, hg, pull_proj_bot]
  calc
    _ = L.size (S.push (K.proj ≫ g)) := by rw [hg]
    _ = L.size (S.push K.proj) := by rw [push_comp, L.size_push_of_mono]
    _ = _ := rfl

theorem defect_push (f : X ⟶ Y) (S : Subobject X) (T : Subobject Y) :
    L.defect (S.push f) T = L.defect S (T.pull f) := by
  rw [L.defect_eq_size_push, ← push_comp, L.size_push_eq_defect,
    kernel_comp, ← pull_bot, pull_proj_bot]

theorem defect_of_le {S T : Subobject X} (h : S ≤ T) : L.defect S T = 0 := by
  have : S.push T.proj = ⊥ := by rwa [push_eq_bot_iff, ← pull_bot, pull_proj_bot]
  rw [L.defect_eq_size_push, this, L.size_bot]

@[simp] theorem defect_self (S : Subobject X) : L.defect S S = 0 := L.defect_of_le le_rfl

@[simp] theorem defect_bot (S : Subobject X) : L.defect S ⊥ = L.size S := by
  let B : Subobject X := ⊥
  have : Mono B.proj := kernel_eq_bot_iff.mp (by rw [← pull_bot, pull_proj_bot])
  exact L.size_push_of_mono B.proj S

@[simp] theorem defect_top_left (S : Subobject X) : L.defect ⊤ S = L S.quot := by
  rw [L.defect_eq_size_push, push_top, L.size_imageSubobject, L.rk_of_epi]

theorem defect_sup_of_le (S : Subobject X) {T U : Subobject X} (h : T ≤ U) :
    L.defect (S ⊔ T) U = L.defect S U := by
  have : T.push U.proj = ⊥ := by rwa [push_eq_bot_iff, ← pull_bot, pull_proj_bot]
  rw [L.defect_eq_size_push, push_sup, this, sup_bot_eq, ← L.defect_eq_size_push]

theorem defect_inf_of_le (T : Subobject X) {S U : Subobject X} (h : S ≤ U) :
    L.defect S (U ⊓ T) = L.defect S T := by
  have : U.pull S.arrow = ⊤ := by rwa [pull_eq_top_iff, ← push_top, push_arrow_top]
  have h₁ := L.defect_push S.arrow ⊤ (U ⊓ T)
  have h₂ := L.defect_push S.arrow ⊤ T
  rw [push_arrow_top, pull_inf, this, top_inf_eq] at h₁
  rw [push_arrow_top] at h₂
  exact h₁.trans h₂.symm

theorem size_pull_arrow (S T : Subobject X) :
    L.size (T.pull S.arrow) = L.size (S ⊓ T) := by
  rw [← L.size_push_of_mono S.arrow, push_pull, ← push_top, push_arrow_top]

theorem size_inf_add_defect (S T : Subobject X) :
    L.size (S ⊓ T) + L.defect S T = L.size S := by
  have h := L.defect_push S.arrow ⊤ T
  rw [push_arrow_top, L.defect_top_left] at h
  rw [h, ← L.size_pull_arrow]
  exact L.size_add_len_quot _

theorem size_add_defect (S T : Subobject X) :
    L.size T + L.defect S T = L.size (S ⊔ T) := by
  simpa only [inf_eq_right.mpr (le_sup_right : T ≤ S ⊔ T), L.defect_sup_of_le S le_rfl]
    using L.size_inf_add_defect (S ⊔ T) T

theorem size_inf_add_size_sup (S T : Subobject X) :
    L.size (S ⊓ T) + L.size (S ⊔ T) = L.size S + L.size T := by
  rw [← L.size_add_defect, add_comm (L.size T), ← add_assoc, L.size_inf_add_defect]

theorem defect_sup (S T U : Subobject X) :
    L.defect (S ⊔ T) U = L.defect T U + L.defect S (U ⊔ T) := by
  rw [L.defect_eq_size_push, push_sup, ← L.size_add_defect, L.defect_push,
    pull_push, ← pull_bot, pull_proj_bot, ← L.defect_eq_size_push]

theorem defect_add_defect {S T U : Subobject X} (h : T ≤ S) (k : U ≤ T) :
    L.defect S T + L.defect T U = L.defect S U := by
  rw [add_comm]
  simpa only [sup_eq_left.mpr h, sup_eq_right.mpr k] using (L.defect_sup S T U).symm

theorem defect_inf (S T U : Subobject X) :
    L.defect S (T ⊓ U) = L.defect S T + L.defect (S ⊓ T) U := by
  calc
    _ = L.defect S (S ⊓ T ⊓ U) := by rw [inf_assoc, L.defect_inf_of_le _ le_rfl]
    _ = L.defect S (S ⊓ T) + L.defect (S ⊓ T) (S ⊓ T ⊓ U) :=
      (L.defect_add_defect inf_le_left inf_le_left).symm
    _ = _ := by rw [L.defect_inf_of_le _ le_rfl, L.defect_inf_of_le _ le_rfl]

theorem size_inf_add_size_push (f : X ⟶ Y) (S : Subobject X) :
    L.size (S ⊓ kernelSubobject f) + L.size (S.push f) = L.size S := by
  rw [L.size_push_eq_defect, L.size_inf_add_defect]

theorem size_pull (f : X ⟶ Y) (T : Subobject Y) :
    L.size (T.pull f) =
      L.size (kernelSubobject f) + L.size (imageSubobject f ⊓ T) := by
  rw [← L.size_inf_add_size_push f, push_pull,
    inf_eq_right.mpr (kernel_le_pull f T)]

theorem defect_push_of_le (f : X ⟶ Y) (S : Subobject X) {T : Subobject X}
    (h : kernelSubobject f ≤ T) :
    L.defect (S.push f) (T.push f) = L.defect S T := by
  rw [L.defect_push, pull_push_of_le h]

theorem defect_pull_of_le (f : X ⟶ Y) (T : Subobject Y) {S : Subobject Y}
    (h : S ≤ imageSubobject f) :
    L.defect (S.pull f) (T.pull f) = L.defect S T := by
  rw [← L.defect_push, push_pull_of_le h]

theorem defect_push_of_mono (f : X ⟶ Y) [Mono f] (S T : Subobject X) :
    L.defect (S.push f) (T.push f) = L.defect S T := by
  rw [L.defect_push, pull_push_of_mono]

theorem defect_pull_of_epi (f : X ⟶ Y) [Epi f] (S T : Subobject Y) :
    L.defect (S.pull f) (T.pull f) = L.defect S T := by
  rw [← L.defect_push, push_pull_of_epi]

theorem rk_comp_eq_defect (f : X ⟶ Y) (g : Y ⟶ Z) :
    L.rk (f ≫ g) = L.defect (imageSubobject f) (kernelSubobject g) := by
  rw [← L.size_imageSubobject, image_comp, L.size_push_eq_defect]

theorem size_inf_add_rk_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    L.size (imageSubobject f ⊓ kernelSubobject g) + L.rk (f ≫ g) = L.rk f := by
  rw [L.rk_comp_eq_defect, L.size_inf_add_defect, L.size_imageSubobject]

theorem rk_comp_mono (f : X ⟶ Y) (g : Y ⟶ Z) [Mono g] :
    L.rk (f ≫ g) = L.rk f := by
  rw [← L.size_imageSubobject, image_comp, L.size_push_of_mono, L.size_imageSubobject]

theorem rk_epi_comp (f : X ⟶ Y) (g : Y ⟶ Z) [Epi f] :
    L.rk (f ≫ g) = L.rk g := by
  rw [← L.size_imageSubobject, image_comp,
    image_eq_top_iff.mpr inferInstance, push_top, L.size_imageSubobject]

@[simp] theorem rk_neg (f : X ⟶ Y) : L.rk (-f) = L.rk f := by
  rw [← L.size_imageSubobject, ← push_top, push_neg, push_top, L.size_imageSubobject]

theorem rk_sub_comm (f g : X ⟶ Y) : L.rk (f - g) = L.rk (g - f) := by
  rw [← L.rk_neg, neg_sub]

section Faithful
variable (hL : L.Faithful)
include hL

theorem defect_eq_zero (S T : Subobject X) : L.defect S T = 0 ↔ S ≤ T := by
  rw [L.defect_eq_size_push, L.size_eq_zero hL, push_eq_bot_iff, ← pull_bot, pull_proj_bot]

end Faithful

section Ordered
variable [IsOrderedAddMonoid M]

theorem defect_mono_left {S T : Subobject X} (h : S ≤ T) (U : Subobject X) :
    L.defect S U ≤ L.defect T U :=
  L.size_mono (push_mono U.proj h)

theorem defect_antitone_right {T U : Subobject X} (S : Subobject X) (h : T ≤ U) :
    L.defect S U ≤ L.defect S T :=
  calc
    _ ≤ L.defect S (U ⊓ T) := by
        rw [L.defect_inf]
        exact le_add_of_nonneg_right (L.defect_nonneg _ _)
    _ = _ := by rw [inf_eq_right.mpr h]

theorem defect_mono {S S' T T' : Subobject X} (hS : S ≤ S') (hT : T' ≤ T) :
    L.defect S T ≤ L.defect S' T' :=
  (L.defect_mono_left hS _).trans (L.defect_antitone_right _ hT)

theorem defect_triangle (S T U : Subobject X) :
    L.defect S U ≤ L.defect S T + L.defect T U :=
  calc
    _ ≤ L.defect S (T ⊓ U) := L.defect_antitone_right _ inf_le_right
    _ ≤ _ := by rw [L.defect_inf]; exact add_le_add le_rfl (L.defect_mono_left inf_le_right _)

theorem defect_le_size (S T : Subobject X) : L.defect S T ≤ L.size S :=
  (L.defect_antitone_right _ bot_le).trans_eq (L.defect_bot _)

theorem size_le_defect_add_size (S T : Subobject X) :
    L.size S ≤ L.defect S T + L.size T := by
  rw [add_comm, L.size_add_defect]
  exact L.size_mono le_sup_left

theorem size_sup_le (S T : Subobject X) :
    L.size (S ⊔ T) ≤ L.size S + L.size T := by
  rw [← L.size_inf_add_size_sup]
  exact le_add_of_nonneg_left (L.size_nonneg _)

theorem defect_sup_le (S T U V : Subobject X) :
    L.defect (S ⊔ T) (U ⊔ V) ≤ L.defect S U + L.defect T V := by
  rw [L.defect_sup, add_comm]
  exact add_le_add (L.defect_antitone_right _ (le_sup_left.trans le_sup_left))
    (L.defect_antitone_right _ le_sup_right)

theorem defect_inf_le (S T U V : Subobject X) :
    L.defect (S ⊓ T) (U ⊓ V) ≤ L.defect S U + L.defect T V := by
  rw [L.defect_inf]
  exact add_le_add (L.defect_mono_left inf_le_left _)
    (L.defect_mono_left (inf_le_left.trans inf_le_right) _)

theorem defect_push_le (f : X ⟶ Y) (S T : Subobject X) :
    L.defect (S.push f) (T.push f) ≤ L.defect S T := by
  rw [L.defect_push]
  exact L.defect_antitone_right _ (le_pull_push ..)

theorem defect_pull_le (f : X ⟶ Y) (S T : Subobject Y) :
    L.defect (S.pull f) (T.pull f) ≤ L.defect S T := by
  rw [← L.defect_push]
  exact L.defect_mono_left (push_pull_le ..) _

theorem size_push_le (f : X ⟶ Y) (S : Subobject X) :
    L.size (S.push f) ≤ L.size S :=
  L.rk_le_len_source (S.arrow ≫ f)

theorem size_push_le_rk (f : X ⟶ Y) (S : Subobject X) :
    L.size (S.push f) ≤ L.rk f :=
  L.size_mono (push_le_image ..)

theorem size_pull_le (f : X ⟶ Y) (T : Subobject Y) :
    L.size (T.pull f) ≤ L.size (kernelSubobject f) + L.size T := by
  rw [L.size_pull]
  exact add_le_add le_rfl (L.size_mono inf_le_right)

theorem rk_comp_le_left (f : X ⟶ Y) (g : Y ⟶ Z) :
    L.rk (f ≫ g) ≤ L.rk f := by
  rw [← L.size_imageSubobject, image_comp]
  exact L.size_push_le ..

theorem rk_comp_le_right (f : X ⟶ Y) (g : Y ⟶ Z) :
    L.rk (f ≫ g) ≤ L.rk g := by
  rw [← L.size_imageSubobject, image_comp]
  exact L.size_push_le_rk ..

theorem rk_add_le (f g : X ⟶ Y) : L.rk (f + g) ≤ L.rk f + L.rk g := by
  simp only [← L.size_imageSubobject, ← push_top]
  exact (L.size_mono (push_add_le ..)).trans (L.size_sup_le ..)

theorem rk_sub_le (f g : X ⟶ Y) : L.rk (f - g) ≤ L.rk f + L.rk g := by
  rw [sub_eq_add_neg]
  simpa only [L.rk_neg] using L.rk_add_le f (-g)

theorem rk_le_rk_comp_add_len_kernel (f : X ⟶ Y) (g : Y ⟶ Z) :
    L.rk f ≤ L.rk (f ≫ g) + L (kernel g) := by
  rw [L.rk_comp_eq_defect, ← L.size_kernelSubobject]
  exact L.size_le_defect_add_size ..

theorem rk_le_rk_comp_add_len_cokernel (f : X ⟶ Y) (g : Y ⟶ Z) :
    L.rk g ≤ L.rk (f ≫ g) + L (cokernel f) := by
  have e : kernelSubobject (cokernel.π f) = imageSubobject f :=
    ((ShortComplex.exact_iff_image_eq_kernel _).mp (ShortComplex.exact_cokernel f)).symm
  have a := L.size_push_eq_defect g ⊤
  have b := L.size_push_eq_defect (cokernel.π f) ⊤
  rw [push_top, L.size_imageSubobject] at a
  rw [push_top, L.size_imageSubobject, L.rk_of_epi, e] at b
  rw [L.rk_comp_eq_defect, a, b, add_comm]
  exact L.defect_triangle ..

theorem rk_add_rk_le_rk_comp_add_len (f : X ⟶ Y) (g : Y ⟶ Z) :
    L.rk f + L.rk g ≤ L.rk (f ≫ g) + L Y := by
  rw [← L.len_kernel_add_rk g, ← add_assoc]
  exact add_le_add (L.rk_le_rk_comp_add_len_kernel ..) le_rfl

theorem rk_le_rk_sub_add_rk (f g : X ⟶ Y) : L.rk f ≤ L.rk (f - g) + L.rk g := by
  simpa only [sub_add_cancel] using L.rk_add_le (f - g) g

theorem rk_sub_triangle (f g h : X ⟶ Y) :
    L.rk (f - h) ≤ L.rk (f - g) + L.rk (g - h) := by
  simpa only [sub_add_sub_cancel] using L.rk_add_le (f - g) (g - h)

theorem rk_comp_sub_comp_le (f f' : X ⟶ Y) (g g' : Y ⟶ Z) :
    L.rk (f ≫ g - f' ≫ g') ≤ L.rk (f - f') + L.rk (g - g') := by
  refine (L.rk_sub_triangle _ (f' ≫ g) _).trans ?_
  rw [← Preadditive.sub_comp, ← Preadditive.comp_sub]
  exact add_le_add (L.rk_comp_le_left ..) (L.rk_comp_le_right ..)

theorem defect_push_mixed_le (f g : X ⟶ Y) (S T : Subobject X) :
    L.defect (S.push f) (T.push g) ≤ L.rk (f - g) + L.defect S T := by
  let U := T.push g
  have h : S.push f ≤ S.push g ⊔ S.push (f - g) := by
    simpa only [add_sub_cancel] using push_add_le g (f - g) S
  refine (L.defect_mono_left h U).trans ?_
  rw [L.defect_sup]
  exact add_le_add
    ((L.defect_le_size ..).trans (L.size_push_le_rk ..))
    ((L.defect_antitone_right _ le_sup_left).trans (L.defect_push_le ..))

theorem defect_pull_mixed_le (f g : X ⟶ Y) (S T : Subobject Y) :
    L.defect (S.pull f) (T.pull g) ≤ L.rk (f - g) + L.defect S T := by
  rw [← L.defect_push]
  refine (L.defect_triangle _ ((S.pull f).push f) _).trans ?_
  refine add_le_add ?_ (L.defect_mono_left (push_pull_le ..) _)
  rw [L.rk_sub_comm f]
  simpa only [L.defect_self, add_zero] using L.defect_push_mixed_le g f (S.pull f) (S.pull f)

theorem defect_imageSubobject_le (f g : X ⟶ Y) :
    L.defect (imageSubobject f) (imageSubobject g) ≤ L.rk (f - g) := by
  simpa only [push_top, L.defect_self, add_zero] using L.defect_push_mixed_le f g ⊤ ⊤

theorem defect_kernelSubobject_le (f g : X ⟶ Y) :
    L.defect (kernelSubobject f) (kernelSubobject g) ≤ L.rk (f - g) := by
  simpa only [pull_bot, L.defect_self, add_zero] using L.defect_pull_mixed_le f g ⊥ ⊥

theorem rk_sum_le {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    L.rk (∑ i ∈ s, f i) ≤ ∑ i ∈ s, L.rk (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s h ih =>
      rw [Finset.sum_insert h, Finset.sum_insert h]
      exact (L.rk_add_le ..).trans (add_le_add le_rfl ih)

theorem size_finset_sup_le {ι : Type*} (s : Finset ι) (S : ι → Subobject X) :
    L.size (s.sup S) ≤ ∑ i ∈ s, L.size (S i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s h ih =>
      rw [Finset.sup_insert, Finset.sum_insert h]
      exact (L.size_sup_le ..).trans (add_le_add le_rfl ih)

theorem defect_finset_sup_le {ι : Type*} (s : Finset ι) (S T : ι → Subobject X) :
    L.defect (s.sup S) (s.sup T) ≤ ∑ i ∈ s, L.defect (S i) (T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s h ih =>
      rw [Finset.sup_insert, Finset.sup_insert, Finset.sum_insert h]
      exact (L.defect_sup_le ..).trans (add_le_add le_rfl ih)

theorem defect_finset_inf_le {ι : Type*} (s : Finset ι) (S T : ι → Subobject X) :
    L.defect (s.inf S) (s.inf T) ≤ ∑ i ∈ s, L.defect (S i) (T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s h ih =>
      rw [Finset.inf_insert, Finset.inf_insert, Finset.sum_insert h]
      exact (L.defect_inf_le ..).trans (add_le_add le_rfl ih)

end Ordered

end BSD.SharedCat.Len

namespace BSD.SharedCat

open _root_.CategoryTheory CategoryTheory

variable {C : Type u} [Category.{v} C] [Abelian C]

theorem Len.isSize (L : Len C ℝ) (hL : L.Faithful) (X : C) :
    IsSize (L.size : Subobject X → ℝ) where
  bot := L.size_bot _
  strictMono := fun _ _ h => lt_of_not_ge fun k =>
    h.ne (L.eq_of_le_of_size_le hL h.le k Contravariant.AddLECancellable)
  modular := L.size_inf_add_size_sup

/-- Equip with the standard length, given a faithful real length. -/
@[instance_reducible]
def Length.ofLen (L : Len C ℝ) (hL : L.Faithful) : Length C where
  chosen := L
  faithful := hL
  isSize := L.isSize hL

end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
