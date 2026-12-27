module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LenRank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LatticeGap

/-!
# Ranks and defects in the standard length

Many wrappers for `LenRank`.
-/

@[expose] public section

noncomputable section

universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

variable {C : Type u} [Category.{v} C] [Abelian C] [Length C]
variable {X Y Z : C}

theorem dirDist_eq_defect (S T : Subobject X) :
    dirDist S T = (Length.std C).defect S T :=
  sub_eq_of_eq_add' ((Length.std C).size_inf_add_defect S T).symm

theorem dirDist_top_eq (S : Subobject X) : dirDist ⊤ S = len S.quot := by
  rw [dirDist_top_left, size_top, len_quot]

theorem len_grade (S T : Subobject X) : len (S.grade T) = dirDist T S := by
  simp only [dirDist_eq_defect]
  exact (Length.std C).len_grade S T

theorem dirDist_eq_rk (S T : Subobject X) :
    dirDist S T = rk (S.arrow ≫ T.proj) := by
  simp only [dirDist_eq_defect]
  exact (Length.std C).defect_eq_rk S T

theorem dirDist_eq_size_push (S T : Subobject X) :
    dirDist S T = size (S.push T.proj) := by
  simp only [dirDist_eq_defect]
  exact (Length.std C).defect_eq_size_push S T

theorem size_push_eq_rk (f : X ⟶ Y) (S : Subobject X) :
    size (S.push f) = rk (S.arrow ≫ f) :=
  (Length.std C).size_push_eq_rk f S

theorem size_push_of_mono (f : X ⟶ Y) [Mono f] (S : Subobject X) :
    size (S.push f) = size S :=
  (Length.std C).size_push_of_mono f S

theorem size_push_eq_dirDist (f : X ⟶ Y) (S : Subobject X) :
    size (S.push f) = dirDist S (kernelSubobject f) := by
  simp only [dirDist_eq_defect]
  exact (Length.std C).size_push_eq_defect f S

theorem dirDist_push (f : X ⟶ Y) (S : Subobject X) (T : Subobject Y) :
    dirDist (S.push f) T = dirDist S (T.pull f) := by
  simp only [dirDist_eq_defect]
  exact (Length.std C).defect_push f S T

theorem size_pull_arrow (S T : Subobject X) :
    size (T.pull S.arrow) = size (S ⊓ T) :=
  (Length.std C).size_pull_arrow S T

theorem size_inf_add_size_push (f : X ⟶ Y) (S : Subobject X) :
    size (S ⊓ kernelSubobject f) + size (S.push f) = size S :=
  (Length.std C).size_inf_add_size_push f S

theorem size_pull (f : X ⟶ Y) (T : Subobject Y) :
    size (T.pull f) =
      size (kernelSubobject f) + size (imageSubobject f ⊓ T) :=
  (Length.std C).size_pull f T

theorem dirDist_push_of_le (f : X ⟶ Y) (S : Subobject X) {T : Subobject X}
    (h : kernelSubobject f ≤ T) :
    dirDist (S.push f) (T.push f) = dirDist S T := by
  simp only [dirDist_eq_defect]
  exact (Length.std C).defect_push_of_le f S h

theorem dirDist_pull_of_le (f : X ⟶ Y) (T : Subobject Y) {S : Subobject Y}
    (h : S ≤ imageSubobject f) :
    dirDist (S.pull f) (T.pull f) = dirDist S T := by
  simp only [dirDist_eq_defect]
  exact (Length.std C).defect_pull_of_le f T h

theorem dirDist_push_of_mono (f : X ⟶ Y) [Mono f] (S T : Subobject X) :
    dirDist (S.push f) (T.push f) = dirDist S T := by
  simp only [dirDist_eq_defect]
  exact (Length.std C).defect_push_of_mono f S T

theorem dirDist_pull_of_epi (f : X ⟶ Y) [Epi f] (S T : Subobject Y) :
    dirDist (S.pull f) (T.pull f) = dirDist S T := by
  simp only [dirDist_eq_defect]
  exact (Length.std C).defect_pull_of_epi f S T

theorem rk_comp_eq_dirDist (f : X ⟶ Y) (g : Y ⟶ Z) :
    rk (f ≫ g) = dirDist (imageSubobject f) (kernelSubobject g) := by
  simp only [dirDist_eq_defect]
  exact (Length.std C).rk_comp_eq_defect f g

theorem size_inf_add_rk_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    size (imageSubobject f ⊓ kernelSubobject g) + rk (f ≫ g) = rk f :=
  (Length.std C).size_inf_add_rk_comp f g

theorem rk_comp_mono (f : X ⟶ Y) (g : Y ⟶ Z) [Mono g] :
    rk (f ≫ g) = rk f :=
  (Length.std C).rk_comp_mono f g

theorem rk_epi_comp (f : X ⟶ Y) (g : Y ⟶ Z) [Epi f] :
    rk (f ≫ g) = rk g :=
  (Length.std C).rk_epi_comp f g

@[simp] theorem rk_neg (f : X ⟶ Y) : rk (-f) = rk f :=
  (Length.std C).rk_neg f

theorem rk_sub_comm (f g : X ⟶ Y) : rk (f - g) = rk (g - f) :=
  (Length.std C).rk_sub_comm f g

theorem dirDist_push_le (f : X ⟶ Y) (S T : Subobject X) :
    dirDist (S.push f) (T.push f) ≤ dirDist S T := by
  simp only [dirDist_eq_defect]
  exact (Length.std C).defect_push_le f S T

theorem dirDist_pull_le (f : X ⟶ Y) (S T : Subobject Y) :
    dirDist (S.pull f) (T.pull f) ≤ dirDist S T := by
  simp only [dirDist_eq_defect]
  exact (Length.std C).defect_pull_le f S T

theorem size_push_le (f : X ⟶ Y) (S : Subobject X) :
    size (S.push f) ≤ size S :=
  (Length.std C).size_push_le f S

theorem size_push_le_rk (f : X ⟶ Y) (S : Subobject X) :
    size (S.push f) ≤ rk f :=
  (Length.std C).size_push_le_rk f S

theorem size_pull_le (f : X ⟶ Y) (T : Subobject Y) :
    size (T.pull f) ≤ size (kernelSubobject f) + size T :=
  (Length.std C).size_pull_le f T

theorem rk_comp_le_left (f : X ⟶ Y) (g : Y ⟶ Z) :
    rk (f ≫ g) ≤ rk f :=
  (Length.std C).rk_comp_le_left f g

theorem rk_comp_le_right (f : X ⟶ Y) (g : Y ⟶ Z) :
    rk (f ≫ g) ≤ rk g :=
  (Length.std C).rk_comp_le_right f g

theorem rk_add_le (f g : X ⟶ Y) : rk (f + g) ≤ rk f + rk g :=
  (Length.std C).rk_add_le f g

theorem rk_sub_le (f g : X ⟶ Y) : rk (f - g) ≤ rk f + rk g :=
  (Length.std C).rk_sub_le f g

theorem rk_le_rk_comp_add_len_kernel (f : X ⟶ Y) (g : Y ⟶ Z) :
    rk f ≤ rk (f ≫ g) + len (kernel g) :=
  (Length.std C).rk_le_rk_comp_add_len_kernel f g

theorem rk_le_rk_comp_add_len_cokernel (f : X ⟶ Y) (g : Y ⟶ Z) :
    rk g ≤ rk (f ≫ g) + len (cokernel f) :=
  (Length.std C).rk_le_rk_comp_add_len_cokernel f g

theorem rk_add_rk_le_rk_comp_add_len (f : X ⟶ Y) (g : Y ⟶ Z) :
    rk f + rk g ≤ rk (f ≫ g) + len Y :=
  (Length.std C).rk_add_rk_le_rk_comp_add_len f g

theorem rk_le_rk_sub_add_rk (f g : X ⟶ Y) : rk f ≤ rk (f - g) + rk g :=
  (Length.std C).rk_le_rk_sub_add_rk f g

theorem rk_sub_triangle (f g h : X ⟶ Y) :
    rk (f - h) ≤ rk (f - g) + rk (g - h) :=
  (Length.std C).rk_sub_triangle f g h

theorem rk_comp_sub_comp_le (f f' : X ⟶ Y) (g g' : Y ⟶ Z) :
    rk (f ≫ g - f' ≫ g') ≤ rk (f - f') + rk (g - g') :=
  (Length.std C).rk_comp_sub_comp_le f f' g g'

theorem dirDist_push_mixed_le (f g : X ⟶ Y) (S T : Subobject X) :
    dirDist (S.push f) (T.push g) ≤ rk (f - g) + dirDist S T := by
  simp only [dirDist_eq_defect]
  exact (Length.std C).defect_push_mixed_le f g S T

theorem dirDist_pull_mixed_le (f g : X ⟶ Y) (S T : Subobject Y) :
    dirDist (S.pull f) (T.pull g) ≤ rk (f - g) + dirDist S T := by
  simp only [dirDist_eq_defect]
  exact (Length.std C).defect_pull_mixed_le f g S T

theorem dirDist_imageSubobject_le (f g : X ⟶ Y) :
    dirDist (imageSubobject f) (imageSubobject g) ≤ rk (f - g) := by
  simp only [dirDist_eq_defect]
  exact (Length.std C).defect_imageSubobject_le f g

theorem dirDist_kernelSubobject_le (f g : X ⟶ Y) :
    dirDist (kernelSubobject f) (kernelSubobject g) ≤ rk (f - g) := by
  simp only [dirDist_eq_defect]
  exact (Length.std C).defect_kernelSubobject_le f g

theorem rk_sum_le {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    rk (∑ i ∈ s, f i) ≤ ∑ i ∈ s, rk (f i) :=
  (Length.std C).rk_sum_le s f

theorem abs_rk_sub_le (f g : X ⟶ Y) : |rk f - rk g| ≤ rk (f - g) := by
  rw [abs_sub_le_iff]
  exact ⟨sub_le_iff_le_add.mpr (rk_le_rk_sub_add_rk f g),
    (sub_le_iff_le_add.mpr (rk_le_rk_sub_add_rk g f)).trans_eq (rk_sub_comm ..)⟩

theorem dist_push_le (f : X ⟶ Y) (S T : Subobject X) :
    dist (S.push f) (T.push f) ≤ dist S T := by
  rw [dist_eq_dirDist_add, dist_eq_dirDist_add]
  exact add_le_add (dirDist_push_le ..) (dirDist_push_le ..)

theorem dist_pull_le (f : X ⟶ Y) (S T : Subobject Y) :
    dist (S.pull f) (T.pull f) ≤ dist S T := by
  rw [dist_eq_dirDist_add, dist_eq_dirDist_add]
  exact add_le_add (dirDist_pull_le ..) (dirDist_pull_le ..)

theorem dist_push_of_mono (f : X ⟶ Y) [Mono f] (S T : Subobject X) :
    dist (S.push f) (T.push f) = dist S T := by
  rw [dist_eq_dirDist_add, dist_eq_dirDist_add,
    dirDist_push_of_mono, dirDist_push_of_mono]

theorem dist_pull_of_epi (f : X ⟶ Y) [Epi f] (S T : Subobject Y) :
    dist (S.pull f) (T.pull f) = dist S T := by
  rw [dist_eq_dirDist_add, dist_eq_dirDist_add,
    dirDist_pull_of_epi, dirDist_pull_of_epi]

theorem lipschitzWith_push (f : X ⟶ Y) : LipschitzWith 1 (Subobject.push f) :=
  .of_dist_le_mul fun S T => by simpa using dist_push_le f S T

theorem lipschitzWith_pull (f : X ⟶ Y) : LipschitzWith 1 (Subobject.pull f) :=
  .of_dist_le_mul fun S T => by simpa using dist_pull_le f S T

@[fun_prop] theorem continuous_push (f : X ⟶ Y) : Continuous (Subobject.push f) :=
  (lipschitzWith_push f).continuous

@[fun_prop] theorem continuous_pull (f : X ⟶ Y) : Continuous (Subobject.pull f) :=
  (lipschitzWith_pull f).continuous

theorem dist_push_mixed_le (f g : X ⟶ Y) (S T : Subobject X) :
    dist (S.push f) (T.push g) ≤ 2 * rk (f - g) + dist S T := by
  rw [dist_eq_dirDist_add, dist_eq_dirDist_add, two_mul,
    add_add_add_comm (rk _)]
  exact add_le_add (dirDist_push_mixed_le ..)
    (by rw [rk_sub_comm]; exact dirDist_push_mixed_le ..)

theorem dist_pull_mixed_le (f g : X ⟶ Y) (S T : Subobject Y) :
    dist (S.pull f) (T.pull g) ≤ 2 * rk (f - g) + dist S T := by
  rw [dist_eq_dirDist_add, dist_eq_dirDist_add, two_mul,
    add_add_add_comm (rk _)]
  exact add_le_add (dirDist_pull_mixed_le ..)
    (by rw [rk_sub_comm]; exact dirDist_pull_mixed_le ..)

theorem dist_imageSubobject_le (f g : X ⟶ Y) :
    dist (imageSubobject f) (imageSubobject g) ≤ 2 * rk (f - g) := by
  simpa only [Subobject.push_top, dist_self, add_zero] using dist_push_mixed_le f g ⊤ ⊤

theorem dist_kernelSubobject_le (f g : X ⟶ Y) :
    dist (kernelSubobject f) (kernelSubobject g) ≤ 2 * rk (f - g) := by
  simpa only [Subobject.pull_bot, dist_self, add_zero] using dist_pull_mixed_le f g ⊥ ⊥

variable [Length.Complete C] {ι : Type*} [Nonempty ι]

theorem push_iInf_directed (f : X ⟶ Y) {S : ι → Subobject X} (h : Directed (· ≥ ·) S) :
    Subobject.push f (⨅ i, S i) = ⨅ i, (S i).push f :=
  map_iInf_directed (fun _ _ k => Subobject.push_mono f k) (continuous_push f) h

theorem pull_iSup_directed (f : X ⟶ Y) {S : ι → Subobject Y} (h : Directed (· ≤ ·) S) :
    Subobject.pull f (⨆ i, S i) = ⨆ i, (S i).pull f :=
  map_iSup_directed (fun _ _ k => Subobject.pull_mono f k) (continuous_pull f) h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
