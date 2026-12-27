module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfMetric

/-! # The cost of a kernel inclusion

For f,g out of X, use `kerCost f g`, rank of g on the kernel of f.
This measures kernel inclusion; also the defect between the two kernels,
with triangle inequality. We record elementary inequalities useful for
transferring tests of cost zero (or cost tending to zero).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter Topology
open scoped ENNReal

namespace BSD.SharedCat

variable {C : Type*} [Category* C] {X Y Z A B D : C}

/-- Kernel inclusion. -/
def KerLE [HasZeroMorphisms C] (f : X ⟶ Y) (g : X ⟶ Z) : Prop :=
  ∀ T (x : T ⟶ X), x ≫ f = 0 → x ≫ g = 0

section
variable [HasZeroMorphisms C]

lemma KerLE.refl (f : X ⟶ Y) : KerLE f f := fun _ _ h => h

lemma KerLE.trans {f : X ⟶ Y} {g : X ⟶ Z} {h : X ⟶ A} (a : KerLE f g) (b : KerLE g h) :
    KerLE f h :=
  fun _ _ e => b _ _ (a _ _ e)

lemma KerLE.pre {f : X ⟶ Y} {g : X ⟶ Z} (h : KerLE f g) (t : A ⟶ X) :
    KerLE (t ≫ f) (t ≫ g) := by
  intro T x
  rw [← Category.assoc,← Category.assoc]
  exact h T _

lemma kerLE_comp (f : X ⟶ Y) (g : Y ⟶ Z) : KerLE f (f ≫ g) :=
  fun _ _ h => by rw [← Category.assoc,h,zero_comp]

@[simp] lemma kerLE_zero (f : X ⟶ Y) : KerLE f (0 : X ⟶ Z) := fun _ _ _ => comp_zero

@[simp] lemma zero_kerLE (g : X ⟶ Z) : KerLE (0 : X ⟶ Y) g ↔ g = 0 :=
  ⟨fun h => (Category.id_comp _).symm.trans (h _ _ comp_zero), fun h => h ▸ kerLE_zero _⟩

lemma kerLE_iff (f : X ⟶ Y) (g : X ⟶ Z) [HasKernel f] :
    KerLE f g ↔ kernel.ι f ≫ g = 0 :=
  ⟨fun h => h _ _ (kernel.condition f), fun h _ x hx => by
    rw [← kernel.lift_ι f x hx,Category.assoc,h,comp_zero]⟩

end

variable [Abelian C] [LengthInf C]

/-- Cost of putting ker(f) into ker(g). -/
def kerCost (f : X ⟶ Y) (g : X ⟶ Z) : ℝ≥0∞ :=
  erk (kernel.ι f ≫ g)

variable (f : X ⟶ Y) (g : X ⟶ Z)


lemma kerCost_edefect :
    kerCost f g = edefect (kernelSubobject f) (kernelSubobject g) := by
  rw [kerCost, erk_comp_eq_edefect, imageSubobject_mono]

lemma kerCost_eq_zero : kerCost f g = 0 ↔ KerLE f g :=
  (erk_eq_zero _).trans (kerLE_iff f g).symm

lemma kerCost_le_erk : kerCost f g ≤ erk g :=
  erk_comp_le_right _ _

lemma kerCost_triangle (h : X ⟶ A) :
    kerCost f h ≤ kerCost f g + kerCost g h := by
  simp only [kerCost_edefect]
  exact edefect_triangle ..

lemma erk_le_kerCost {x : A ⟶ X} (hx : x ≫ f = 0) :
    erk (x ≫ g) ≤ kerCost f g := by
  rw [← kernel.lift_ι f x hx,Category.assoc]
  exact erk_comp_le_right _ _

@[simp] lemma kerCost_zero : kerCost f (0 : X ⟶ Z) = 0 :=
  (kerCost_eq_zero _ _).mpr (kerLE_zero f)

@[simp] lemma zero_kerCost : kerCost (0 : X ⟶ Y) g = erk g := by
  refine (kerCost_le_erk _ _).antisymm ?_
  simpa using erk_le_kerCost (0 : X ⟶ Y) g (x := 𝟙 _) comp_zero

lemma erk_le_add_kerCost : erk g ≤ erk f + kerCost f g := by
  simpa using kerCost_triangle (0 : X ⟶ X) f g

lemma kerCost_le_iff (r : ℝ≥0∞) :
    kerCost f g ≤ r ↔ ∀ T (x : T ⟶ X), x ≫ f = 0 → erk (x ≫ g) ≤ r :=
  ⟨fun h _ _ hx => (erk_le_kerCost f g hx).trans h,
    fun h => h _ _ (kernel.condition f)⟩


lemma kerCost_pre (t : A ⟶ X) :
    kerCost (t ≫ f) (t ≫ g) ≤ kerCost f g := by
  refine (kerCost_le_iff ..).mpr fun _ x => ?_
  rw [← Category.assoc,← Category.assoc]
  exact erk_le_kerCost f g

lemma erk_comp_le_add_kerCost (t : A ⟶ X) :
    erk (t ≫ g) ≤ erk (t ≫ f) + kerCost f g :=
  (erk_le_add_kerCost _ _).trans (by gcongr; exact kerCost_pre _ _ _)

lemma kerCost_post (t : Z ⟶ A) : kerCost f (g ≫ t) ≤ kerCost f g := by
  unfold kerCost
  rw [← Category.assoc]
  exact erk_comp_le_left _ _

lemma kerCost_le_sub {f g : X ⟶ Y} :
    kerCost f g ≤ erk (f - g) := by
  rw [kerCost_edefect]
  exact edefect_kernelSubobject_le _ _

open scoped ERankMetric

lemma continuous_kerCost :
    Continuous (fun w : (X ⟶ Y) × (X ⟶ Z) => kerCost w.1 w.2) := by
  simp only [kerCost_edefect]
  fun_prop

lemma isClosed_kerLE : IsClosed {w : (X ⟶ Y) × (X ⟶ Z) | KerLE w.1 w.2} := by
  simp only [← kerCost_eq_zero]
  exact isClosed_eq continuous_kerCost continuous_const


section
variable {ι : Type} [Fintype ι] {W : ι → C} (u : ∀ i, X ⟶ W i)
attribute [local instance] Abelian.hasFiniteBiproducts

lemma erk_biproduct_le (f : X ⟶ ⨁ W) :
    erk f ≤ ∑ i, erk (f ≫ biproduct.π W i) :=
  calc
    _ = erk (∑ i, f ≫ biproduct.π W i ≫ biproduct.ι W i) := by
      rw [← Preadditive.comp_sum,biproduct.total,Category.comp_id]
    _ ≤ _ := (erk_sum_le ..).trans (Finset.sum_le_sum fun i _ => by
      rw [← Category.assoc]; exact erk_comp_le_left ..)

lemma erk_le_sum_of_kernel
    (h : ∀ T (x : T ⟶ X), (∀ i, x ≫ u i = 0) → x ≫ f = 0) :
    erk f ≤ ∑ i, erk (u i) := by
  have hk : KerLE (biproduct.lift u) f :=
    fun T x hx => h T x fun i => by
      rw [← biproduct.lift_π u i,← Category.assoc,hx,zero_comp]
  have hle := erk_le_add_kerCost (biproduct.lift u) f
  rw [(kerCost_eq_zero ..).mpr hk,add_zero] at hle
  exact hle.trans (by simpa using erk_biproduct_le (biproduct.lift u))

lemma kerCost_le_sum
    (h : ∀ T (x : T ⟶ X), x ≫ f = 0 → (∀ i, x ≫ u i = 0) → x ≫ g = 0) :
    kerCost f g ≤ ∑ i, kerCost f (u i) := by
  apply erk_le_sum_of_kernel
  intro T x
  simp only [← Category.assoc]
  exact h _ _ (by simp)

end

variable {f g}

lemma kerCost_compare {f' : A ⟶ B} {g' : A ⟶ D}
    (s : X ⟶ A) (hf : KerLE f (s ≫ f')) (hg : KerLE (s ≫ g') g) :
    kerCost f g ≤ kerCost f' g' := by
  calc
    _ ≤ kerCost f (s ≫ f') + (kerCost (s ≫ f') (s ≫ g') + kerCost (s ≫ g') g) :=
      (kerCost_triangle ..).trans (add_le_add le_rfl (kerCost_triangle ..))
    _ ≤ _ := by
      rw [(kerCost_eq_zero ..).mpr hf,(kerCost_eq_zero ..).mpr hg,zero_add,add_zero]
      exact kerCost_pre ..

lemma kerCost_compare_many {ι : Type} [Fintype ι]
    {A B D : ι → C} {f' : ∀ i, A i ⟶ B i} {g' : ∀ i, A i ⟶ D i}
    (s : ∀ i, X ⟶ A i)
    (hf : ∀ i, KerLE f (s i ≫ f' i))
    (hg : ∀ T (x : T ⟶ X), (∀ i, x ≫ s i ≫ g' i = 0) → x ≫ g = 0) :
    kerCost f g ≤ ∑ i, kerCost (f' i) (g' i) :=
  (kerCost_le_sum f g (fun i => s i ≫ g' i) (fun T x _ => hg T x)).trans
    (Finset.sum_le_sum fun i _ => kerCost_compare (s i) (hf i) (.refl _))

lemma kerCost_compare_error {f' : A ⟶ B} {g' : A ⟶ D}
    (s : X ⟶ A) (hf : KerLE f (s ≫ f')) :
    kerCost f g ≤ kerCost f' g' + kerCost (s ≫ g') g := by
  exact (kerCost_triangle ..).trans (add_le_add (kerCost_compare s hf (.refl _)) le_rfl)

lemma kerCost_le_add_elen_kernel (f : X ⟶ Y) (g : X ⟶ Z) (t : Z ⟶ A) :
    kerCost f g ≤ kerCost f (g ≫ t) + elen (kernel t) := by
  unfold kerCost
  rw [← Category.assoc]
  exact erk_le_erk_comp_add_elen_kernel ..

lemma kerCost_post_mono (f : X ⟶ Y) (g : X ⟶ Z) (t : Z ⟶ A) [Mono t] :
    kerCost f (g ≫ t) = kerCost f g := by
  rw [kerCost,← Category.assoc,erk_comp_mono]
  rfl

lemma kerCost_square {f' : A ⟶ B} {g' : A ⟶ D}
    {s : X ⟶ A} {t : Y ⟶ B} {v : Z ⟶ D}
    (hf : f ≫ t = s ≫ f') (hg : g ≫ v = s ≫ g') :
    kerCost f g ≤ kerCost f' g' + elen (kernel v) := by
  apply (kerCost_le_add_elen_kernel f g v).trans
  rw [hg]
  exact add_le_add (kerCost_compare s (hf ▸ kerLE_comp f t) (.refl _)) le_rfl

end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
