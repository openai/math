module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Parts
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.Algebra.Category.Grp.Abelian

/-!
# Kernels of matrices of morphisms

Loose presentation of a subobject of a finite biproduct by simultaneous equations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.SharedCat CategoryTheory CategoryTheory.Limits Function

namespace BSD.P3.Patch

universe u
variable {C D : Type*} [Category* C] [Category* D]
variable {s t : Type} [Fintype s]
variable {A : C} {X : s → C} {Y : t → C}

/-- The column f identifies A with the kernel of R. -/
structure MatrixKernel [Preadditive C] (f : ∀ i, A ⟶ X i) (R : ∀ j i, X i ⟶ Y j) : Prop where
  ext {B} {g h : B ⟶ A} : (∀ i, g ≫ f i = h ≫ f i) → g = h
  zero (j) : ∑ i, f i ≫ R j i = 0
  lift {B} (g : ∀ i, B ⟶ X i) : (∀ j, ∑ i, g i ≫ R j i = 0) →
    ∃ h, ∀ i, h ≫ f i = g i

namespace MatrixKernel

variable {f : ∀ i, A ⟶ X i} {R : ∀ j i, X i ⟶ Y j}

section
variable [Preadditive C]

theorem comp_zero (k : MatrixKernel f R) {B} (h : B ⟶ A) (j) :
    ∑ i, (h ≫ f i) ≫ R j i = 0 := by simp [← Preadditive.comp_sum, k.zero]

theorem iso {A' : C} {f' : ∀ i, A' ⟶ X i}
    (k : MatrixKernel f R) (k' : MatrixKernel f' R) :
    ∃ e : A ≅ A', ∀ i, e.hom ≫ f' i = f i := by
  obtain ⟨g, hg⟩ := k'.lift f k.zero
  obtain ⟨h, hh⟩ := k.lift f' k'.zero
  exact ⟨⟨g,h, k.ext (by simp [hh,hg]), k'.ext (by simp [hg,hh])⟩, hg⟩

theorem change_rhs {t' : Type} {Y' : t' → C} {R' : ∀ j i, X i ⟶ Y' j}
    (k : MatrixKernel f R)
    (h : ∀ {B} (g : ∀ i, B ⟶ X i),
      (∀ j, ∑ i, g i ≫ R j i = 0) ↔ ∀ j, ∑ i, g i ≫ R' j i = 0) :
    MatrixKernel f R' :=
  ⟨fun w => k.ext w, (h f).mp k.zero, fun g w => k.lift g ((h g).mpr w)⟩

theorem of_mono {Y' : t → C} {R' : ∀ j i, X i ⟶ Y' j}
    (k : MatrixKernel f R) (g : ∀ j, Y' j ⟶ Y j) [∀ j, Mono (g j)]
    (h : ∀ j i, R' j i ≫ g j = R j i) :
    MatrixKernel f R' := by
  refine k.change_rhs fun a => forall_congr' fun j => ?_
  symm
  rw [← cancel_mono (g j), Preadditive.sum_comp]
  simp [h]

theorem of_iso {Y' : t → C} {R' : ∀ j i, X i ⟶ Y' j}
    (k : MatrixKernel f R) (g : ∀ j, Y' j ≅ Y j)
    (h : ∀ j i, R' j i ≫ (g j).hom = R j i) :
    MatrixKernel f R' :=
  k.of_mono _ h

variable {U V : C} (p : Parts X U) (q : Parts Y V)
variable (r : U ⟶ V) (hr : ∀ j i, p.ι i ≫ r ≫ q.π j = R j i)

include hr

theorem block_zero_iff (a : A ⟶ U) :
    a ≫ r = 0 ↔ ∀ j, ∑ i, (a ≫ p.π i) ≫ R j i = 0 := by
  simp only [← hr]
  have e j : ∑ i, (a ≫ p.π i) ≫ p.ι i ≫ r ≫ q.π j = (a ≫ r) ≫ q.π j := by
    calc
      _ = a ≫ (∑ i, p.π i ≫ p.ι i) ≫ r ≫ q.π j := by
        simp [Preadditive.sum_comp, Preadditive.comp_sum]
      _ = _ := by rw [p.total (by simp)]; simp
  simp only [e]
  refine ⟨fun h j => by rw [h, zero_comp], fun h => q.π_ext fun j => ?_⟩
  rw [h, zero_comp]

theorem iff_isKernel (a : A ⟶ U) (ha : ∀ i, a ≫ p.π i = f i) :
    MatrixKernel f R ↔ ∃ w : a ≫ r = 0, Nonempty (IsLimit (KernelFork.ofι a w)) := by
  constructor
  · intro k
    have : Mono a :=
      ⟨fun b c h => k.ext fun i => by rw [← ha, ← Category.assoc, h, Category.assoc]⟩
    have w : a ≫ r = 0 := (block_zero_iff p q r hr a).mpr fun j => by simpa [ha] using k.zero j
    refine ⟨w, ⟨KernelFork.IsLimit.ofι' _ _ fun b h => ?_⟩⟩
    have hh := k.lift _ ((block_zero_iff p q r hr b).mp h)
    exact ⟨hh.choose, p.π_ext fun i => by rw [Category.assoc, ha, hh.choose_spec]⟩
  · rintro ⟨w, ⟨hw⟩⟩
    have : Mono a := Fork.IsLimit.mono hw
    refine ⟨fun h => (cancel_mono a).mp (p.π_ext fun i => by simp [ha, h]), ?_, ?_⟩
    · simpa [ha] using (block_zero_iff p q r hr a).mp w
    · intro B g h
      obtain ⟨c,hc⟩ := KernelFork.IsLimit.lift' hw (p.lift g)
        ((block_zero_iff p q r hr _).mpr (by simpa using h))
      change B ⟶ A at c
      change c ≫ a = _ at hc
      exact ⟨c, fun i => by rw [← ha, ← Category.assoc, hc, Parts.lift_π]⟩

end

section

variable [Finite t] [Abelian C]

theorem as_block (R : ∀ j i, X i ⟶ Y j) :
    ∃ (U V : C) (p : Parts X U) (q : Parts Y V) (r : U ⟶ V),
      ∀ j i, p.ι i ≫ r ≫ q.π j = R j i := by
  classical
  let p := Parts.coproduct (X := X) .finite
  let q := Parts.coproduct (X := Y) .finite
  exact ⟨_,_,p,q,q.lift (fun j => p.desc (R j)), by simp⟩

theorem exists_matrixKernel (R : ∀ j i, X i ⟶ Y j) :
    ∃ (A : C) (f : ∀ i, A ⟶ X i), MatrixKernel f R := by
  obtain ⟨U,V,p,q,r,hr⟩ := as_block R
  exact ⟨_, _, (iff_isKernel p q r hr (kernel.ι r) (fun _ => rfl)).mpr
    ⟨kernel.condition _, ⟨kernelIsKernel r⟩⟩⟩

theorem map [Preadditive D] (k : MatrixKernel f R) (F : C ⥤ D)
    [F.Additive] [PreservesFiniteLimits F] :
    MatrixKernel (fun i => F.map (f i)) (fun j i => F.map (R j i)) := by
  obtain ⟨U,V,p,q,r,hr⟩ := as_block R
  obtain ⟨w,⟨h⟩⟩ := (iff_isKernel p q r hr (p.lift f) (p.lift_π f)).mp k
  refine (iff_isKernel (p.map F) (q.map F) (F.map r) ?_
    (F.map (p.lift f)) ?_).mpr ⟨?_, ⟨isLimitForkMapOfIsLimit' F w h⟩⟩
  all_goals intros; simp only [Parts.map_ι, Parts.map_π, ← F.map_comp, hr, Parts.lift_π, w, F.map_zero]


theorem of_maps [Preadditive D] {J : Type*} (F : J → C ⥤ D)
    [∀ j, (F j).Additive] [∀ j, PreservesFiniteLimits (F j)]
    (he : ∀ {a b : C} {g h : a ⟶ b}, (∀ j, (F j).map g = (F j).map h) → g = h)
    (hi : ∀ {a b : C} {g : a ⟶ b}, (∀ j, IsIso ((F j).map g)) → IsIso g)
    (k : ∀ j, MatrixKernel (fun i => (F j).map (f i)) (fun l i => (F j).map (R l i))) :
    MatrixKernel f R := by
  obtain ⟨B,g,h⟩ := exists_matrixKernel R
  have w l : ∑ i, f i ≫ R l i = 0 := he fun j => by
    simpa [Functor.map_sum] using (k j).zero l
  obtain ⟨a,ha⟩ := h.lift f w
  have : IsIso a := hi fun j => by
    obtain ⟨e, h'⟩ := (k j).iso (h.map (F j))
    have : (F j).map a = e.hom := (h.map (F j)).ext fun i => by
      rw [h', ← Functor.map_comp, ha]
    rw [this]; infer_instance
  refine ⟨?_, w, ?_⟩
  · exact fun p => (cancel_mono a).mp (h.ext (by simp [ha, p]))
  · intro W v hv
    obtain ⟨b,hb⟩ := h.lift v hv
    exact ⟨b ≫ inv a, fun i => by rw [← ha]; simp [hb]⟩

end

end MatrixKernel
end BSD.P3.Patch

namespace BSD.P3.Patch.MatrixKernel
universe u
variable {s t : Type} [Fintype s]

section

variable {C D : Type*} [Category* C] [Category* D] [Abelian D] [Finite t]
variable {A : C ⥤ D} {X : s → C ⥤ D} {Y : t → C ⥤ D}
variable {f : ∀ i, A ⟶ X i} {R : ∀ j i, X i ⟶ Y j}

theorem app (k : MatrixKernel f R) (c) :
    MatrixKernel (fun i => (f i).app c) (fun j i => (R j i).app c) :=
  k.map ((evaluation _ _).obj c)

theorem of_app
    (h : ∀ c, MatrixKernel (fun i => (f i).app c) (fun j i => (R j i).app c)) :
    MatrixKernel f R :=
  of_maps (evaluation _ _).obj (fun w => NatTrans.ext (funext w))
    (fun w => (NatTrans.isIso_iff_isIso_app _).mpr w) h

end

section

variable {A : AddCommGrpCat.{u}} {X : s → AddCommGrpCat.{u}} {Y : t → AddCommGrpCat.{u}}
variable {f : ∀ i, A ⟶ X i} {R : ∀ j i, X i ⟶ Y j}

local notation "ε" => AddCommGrpCat.uliftZMultiplesAddEquiv

theorem sum_apply {B : AddCommGrpCat.{u}} (f : s → (A ⟶ B)) (x) :
    (∑ i, f i) x = ∑ i, f i x :=
  map_sum (⟨⟨fun g => g x, rfl⟩, fun _ _ => rfl⟩ : (A ⟶ B) →+ B) _ _

theorem ext_elem (k : MatrixKernel f R) {x y : A}
    (h : ∀ i, f i x = f i y) : x = y := by
  obtain ⟨a,rfl⟩ := (ε _).surjective x
  obtain ⟨b,rfl⟩ := (ε _).surjective y
  exact congrArg _ (k.ext fun i => (ε _).injective (h i))

theorem zero_elem (k : MatrixKernel f R) (x : A) (j) :
    ∑ i, R j i (f i x) = 0 := by
  simpa [sum_apply] using ConcreteCategory.congr_hom (k.zero j) x

theorem lift_elem (k : MatrixKernel f R) (x : ∀ i, X i)
    (h : ∀ j, ∑ i, R j i (x i) = 0) :
    ∃ a, ∀ i, f i a = x i := by
  choose v hv using fun i => (ε _).surjective (x i)
  have w j : ∑ i, v i ≫ R j i = 0 := (ε _).injective (by
    rw [map_sum, map_zero]
    change ∑ i, R j i (ε _ (v i)) = 0
    simp [hv, h])
  obtain ⟨a,ha⟩ := k.lift v w
  exact ⟨ε _ a, fun i => by change ε _ (a ≫ f i) = _; rw [ha,hv]⟩

theorem of_elem (he : ∀ {x y : A}, (∀ i, f i x = f i y) → x = y)
    (hw : ∀ (x : A) j, ∑ i, R j i (f i x) = 0)
    (hl : ∀ (x : ∀ i, X i), (∀ j, ∑ i, R j i (x i) = 0) → ∃ a, ∀ i, f i a = x i) :
    MatrixKernel f R where
  ext h := by ext x; exact he fun i => ConcreteCategory.congr_hom (h i) x
  zero j := by ext x; simp [sum_apply, hw]
  lift {B} g h := by
    choose a ha using fun x : B => hl (fun i => g i x) (fun j => by
      simpa [sum_apply] using ConcreteCategory.congr_hom (h j) x)
    let b : B →+ A := ⟨⟨a,he (by simp [ha])⟩, fun x y => he (by simp [ha])⟩
    exact ⟨AddCommGrpCat.ofHom b, fun i => by ext x; exact ha x i⟩

end
end BSD.P3.Patch.MatrixKernel

end OAI.NumberTheory.BirchSwinnertonDyer
