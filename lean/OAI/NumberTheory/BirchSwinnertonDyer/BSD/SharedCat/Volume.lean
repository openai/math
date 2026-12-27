module
public import OAI.NumberTheory.BirchSwinnertonDyer.Multi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Mul
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Metric

/-! Tensor products with multiplicative length.

Length/rank formulas and continuity, including finite products. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C]
variable [Length C] [Length.Multiplicative C]
variable {ι : Type*}

lemma len_tensorList (X : ι → C) (s : List ι) :
    len (tensorList X s) = (s.map fun i => len (X i)).prod := by
  induction s with
  | nil => exact Length.Multiplicative.len_unit
  | cons i s ih => simp only [tensorList, len_tensor_obj, ih, List.map_cons, List.prod_cons]

lemma len_tensorPi [Fintype ι] (X : ι → C) : len (tensorPi X) = ∏ i, len (X i) := by
  classical
  rw [tensorPi, len_tensorList, ← List.prod_toFinset _ tensorPi.indices_nodup]
  rw [show (tensorPi.indices ι).toFinset = Finset.univ by ext; simp]

variable [TensorExact C]

section

variable {X Y : ι → C} [Fintype ι]

lemma size_tensorAll (A : ∀ i, Subobject (X i)) :
    size (Subobject.tensorAll A) = ∏ i, size (A i) :=
  (len_iso (asIso (Subobject.tensorAllπ A))).symm.trans (len_tensorPi _)

lemma rk_tensorPi_map (f : ∀ i, X i ⟶ Y i) : rk (tensorPi.map f) = ∏ i, rk (f i) := by
  rw [← size_imageSubobject, ← Subobject.tensorAll_image]
  exact size_tensorAll _

lemma rk_tensorAllπ (A : ∀ i, Subobject (X i)) :
    rk (Subobject.tensorAllπ A) = ∏ i, size (A i) := by
  rw [rk_of_mono]
  exact len_tensorPi _

lemma dirDist_tensorAll (A B : ∀ i, Subobject (X i)) :
    dirDist (Subobject.tensorAll A) (Subobject.tensorAll B) =
      (∏ i, size (A i)) - ∏ i, size (A i ⊓ B i) := by
  rw [dirDist, ← Subobject.tensorAll_inf, size_tensorAll, size_tensorAll]

lemma dist_tensorAll (A B : ∀ i, Subobject (X i)) :
    dist (Subobject.tensorAll A) (Subobject.tensorAll B) =
      (∏ i, size (A i)) + (∏ i, size (B i)) - 2 * ∏ i, size (A i ⊓ B i) := by
  rw [dist_eq_dirDist_add, dirDist_tensorAll, dirDist_tensorAll]
  simp_rw [fun i => inf_comm (B i) (A i)]
  ring

end

lemma continuous_tensorAll [Finite ι] (X : ι → C) :
    Continuous (fun A : ∀ i, Subobject (X i) => Subobject.tensorAll A) := by
  cases nonempty_fintype ι
  refine continuous_iff_continuousAt.mpr fun A => tendsto_iff_dist_tendsto_zero.mpr ?_
  rw [← dist_self (Subobject.tensorAll A)]
  apply Continuous.tendsto (f := fun B => dist (Subobject.tensorAll B) (Subobject.tensorAll A))
  simp_rw [dist_tensorAll]
  fun_prop

section Binary
variable {X Y Z W : C}

lemma rk_tensorπ (A : Subobject X) (B : Subobject Y) :
    rk (A.tensorπ B) = size A * size B := by
  rw [rk_of_mono]; exact len_tensor_obj _ _

lemma dirDist_tensor (A A' : Subobject X) (B B' : Subobject Y) :
    dirDist (A.tensor B) (A'.tensor B') = size A * size B - size (A ⊓ A') * size (B ⊓ B') := by
  rw [dirDist, ← Subobject.tensor_inf_inf, size_tensor, size_tensor]

lemma dirDist_tensor_right (A A' : Subobject X) (B : Subobject Y) :
    dirDist (A.tensor B) (A'.tensor B) = dirDist A A' * size B := by
  rw [dirDist_tensor, inf_idem, dirDist, sub_mul]

lemma dirDist_tensor_left (A : Subobject X) (B B' : Subobject Y) :
    dirDist (A.tensor B) (A.tensor B') = size A * dirDist B B' := by
  rw [dirDist_tensor, inf_idem, dirDist, mul_sub]

lemma dist_tensor_right (A A' : Subobject X) (B : Subobject Y) :
    dist (A.tensor B) (A'.tensor B) = dist A A' * size B := by
  rw [dist_eq_dirDist_add, dirDist_tensor_right, dirDist_tensor_right, ← add_mul,
    ← dist_eq_dirDist_add]

lemma dist_tensor_left (A : Subobject X) (B B' : Subobject Y) :
    dist (A.tensor B) (A.tensor B') = size A * dist B B' := by
  rw [dist_eq_dirDist_add, dirDist_tensor_left, dirDist_tensor_left, ← mul_add,
    ← dist_eq_dirDist_add]

lemma dist_tensor_le (A A' : Subobject X) (B B' : Subobject Y) :
    dist (A.tensor B) (A'.tensor B') ≤ dist A A' * size B + size A' * dist B B' := by
  rw [← dist_tensor_right, ← dist_tensor_left]
  exact dist_triangle ..

lemma lipschitzWith_tensor (X Y : C) :
    LipschitzWith (⟨len Y,len_nonneg _⟩ + ⟨len X,len_nonneg _⟩)
      (fun p : Subobject X × Subobject Y => p.1.tensor p.2) := by
  apply LipschitzWith.uncurry (f := Subobject.tensor)
  · intro B
    refine .of_dist_le_mul fun A A' => ?_
    rw [dist_tensor_right, mul_comm]
    exact mul_le_mul_of_nonneg_right (size_le_len B) dist_nonneg
  · intro A
    refine .of_dist_le_mul fun B B' => ?_
    rw [dist_tensor_left]
    exact mul_le_mul_of_nonneg_right (size_le_len A) dist_nonneg

lemma continuous_tensor (X Y : C) :
    Continuous (fun p : Subobject X × Subobject Y => p.1.tensor p.2) :=
  (lipschitzWith_tensor X Y).continuous

open scoped RankMetric

lemma dist_tensorHom_right (f f' : X ⟶ Y) (g : Z ⟶ W) :
    dist (f ⊗ₘ g) (f' ⊗ₘ g) = dist f f' * rk g := by
  have h : (f-f') ▷ Z = f ▷ Z - f' ▷ Z := (tensorRight Z).map_sub
  rw [dist_eq_rk, dist_eq_rk, ← rk_tensorHom, tensorHom_def, tensorHom_def,
    tensorHom_def, h, Preadditive.sub_comp]

lemma dist_tensorHom_left (f : X ⟶ Y) (g g' : Z ⟶ W) :
    dist (f ⊗ₘ g) (f ⊗ₘ g') = rk f * dist g g' := by
  have h : Y ◁ (g-g') = Y ◁ g - Y ◁ g' := (tensorLeft Y).map_sub
  rw [dist_eq_rk, dist_eq_rk, ← rk_tensorHom, tensorHom_def, tensorHom_def,
    tensorHom_def, h, Preadditive.comp_sub]

lemma dist_tensorHom_le (f f' : X ⟶ Y) (g g' : Z ⟶ W) :
    dist (f ⊗ₘ g) (f' ⊗ₘ g') ≤ dist f f' * rk g + rk f' * dist g g' := by
  rw [← dist_tensorHom_right, ← dist_tensorHom_left]
  exact dist_triangle ..

lemma lipschitzWith_tensorHom :
    LipschitzWith (⟨len Z,len_nonneg _⟩ + ⟨len X,len_nonneg _⟩)
      (fun p : (X ⟶ Y) × (Z ⟶ W) => p.1 ⊗ₘ p.2) := by
  apply LipschitzWith.uncurry (f := tensorHom)
  · intro g
    refine .of_dist_le_mul fun f f' => ?_
    rw [dist_tensorHom_right, mul_comm]
    exact mul_le_mul_of_nonneg_right (rk_le_len_source g) dist_nonneg
  · intro f
    refine .of_dist_le_mul fun g g' => ?_
    rw [dist_tensorHom_left]
    exact mul_le_mul_of_nonneg_right (rk_le_len_source f) dist_nonneg

lemma continuous_tensorHom :
    Continuous (fun p : (X ⟶ Y) × (Z ⟶ W) => p.1 ⊗ₘ p.2) :=
  lipschitzWith_tensorHom.continuous

end Binary

section
open scoped RankMetric
variable {X Y : ι → C}

lemma continuous_tensorList_map (s : List ι) :
    Continuous (fun f : ∀ i, X i ⟶ Y i => tensorList.map f s) := by
  induction s with
  | nil => exact continuous_const
  | cons i s ih =>
    exact continuous_tensorHom.comp ((continuous_apply i).prodMk ih)

lemma continuous_tensorPi_map [Finite ι] : Continuous (tensorPi.map (X := X) (Y := Y)) :=
  continuous_tensorList_map _

end

section Cylinder
variable [SymmetricCategory C] [Finite ι] {X : ι → C}

lemma size_cylinder (i : ι) (A : Subobject (X i)) :
    size (Subobject.cylinder X i A) = size A * len (tensorPi (fun j : {j // j ≠ i} => X j.1)) := by
  rw [← size_push_of_mono (tensorPi.extract i X).hom, Subobject.push_cylinder_extract,
    size_tensor, size_top]

lemma dirDist_cylinder (i : ι) (A B : Subobject (X i)) :
    dirDist (Subobject.cylinder X i A) (Subobject.cylinder X i B) =
      dirDist A B * len (tensorPi (fun j : {j // j ≠ i} => X j.1)) := by
  rw [dirDist, ← Subobject.cylinder_inf, size_cylinder, size_cylinder, dirDist, sub_mul]

lemma dist_cylinder (i : ι) (A B : Subobject (X i)) :
    dist (Subobject.cylinder X i A) (Subobject.cylinder X i B) =
      dist A B * len (tensorPi (fun j : {j // j ≠ i} => X j.1)) := by
  rw [dist_eq_dirDist_add, dirDist_cylinder, dirDist_cylinder, ← add_mul,
    ← dist_eq_dirDist_add]

lemma lipschitzWith_cylinder (X : ι → C) (i : ι) :
    LipschitzWith ⟨len (tensorPi (fun j : {j // j ≠ i} => X j.1)),len_nonneg _⟩
      (Subobject.cylinder X i) :=
  .of_dist_le_mul fun A B => by rw [dist_cylinder, mul_comm]; rfl

end Cylinder

variable [SymmetricCategory C] [Fintype ι] {X Y : ι → C}

lemma dirDist_tensorAll_le (A B : ∀ i, Subobject (X i)) :
    dirDist (Subobject.tensorAll A) (Subobject.tensorAll B) ≤
      ∑ i, dirDist (A i) (B i) * len (tensorPi (fun j : {j // j ≠ i} => X j.1)) := by
  rw [Subobject.tensorAll_eq_inf, Subobject.tensorAll_eq_inf]
  simp_rw [← dirDist_cylinder]
  exact dirDist_finset_inf_le ..

lemma dist_tensorAll_le (A B : ∀ i, Subobject (X i)) :
    dist (Subobject.tensorAll A) (Subobject.tensorAll B) ≤
      ∑ i, dist (A i) (B i) * len (tensorPi (fun j : {j // j ≠ i} => X j.1)) := by
  rw [Subobject.tensorAll_eq_inf, Subobject.tensorAll_eq_inf]
  simp_rw [← dist_cylinder]
  exact dist_finset_inf_le ..

lemma rk_tensorPi_sub_le (f g : ∀ i, X i ⟶ Y i) :
    rk (tensorPi.map f - tensorPi.map g) ≤
      ∑ i, rk (f i - g i) * len (tensorPi (fun j : {j // j ≠ i} => X j.1)) := by
  let K i := kernelSubobject (f i - g i)
  have he i : (K i).arrow ≫ f i = (K i).arrow ≫ g i := by
    rw [← sub_eq_zero, ← Preadditive.comp_sub, kernelSubobject_arrow_comp]
  have hk : Subobject.tensorAll K ≤ kernelSubobject (tensorPi.map f - tensorPi.map g) := by
    rw [Subobject.le_kernel_iff, ← cancel_epi (Subobject.tensorAllπ K),
      Subobject.tensorAllπ_arrow_assoc, comp_zero, Preadditive.comp_sub, sub_eq_zero,
      tensorPi.map_map, tensorPi.map_map]
    simp_rw [he]
  have eqn {A B : C} (m : A ⟶ B) : rk m = dirDist ⊤ (kernelSubobject m) := by
    rw [dirDist_top_left, size_top]
    exact eq_sub_of_add_eq' (size_kernel_add_rk _)
  simp_rw [eqn]
  refine (dirDist_mono le_rfl hk).trans ?_
  rw [← Subobject.tensorAll_top X]
  exact dirDist_tensorAll_le ..

open scoped RankMetric in
lemma dist_tensorPi_map_le (f g : ∀ i, X i ⟶ Y i) :
    dist (tensorPi.map f) (tensorPi.map g) ≤
      ∑ i, dist (f i) (g i) * len (tensorPi (fun j : {j // j ≠ i} => X j.1)) :=
  rk_tensorPi_sub_le f g

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
