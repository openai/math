module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.MatSystem
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Fiber
public import Mathlib.CategoryTheory.Preadditive.Biproducts

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open BSD.Bound

universe v u₀

namespace BSD.Depth

/-! ## Finite sums of depth sequences -/

variable {I : Type}

namespace Shape
variable (S : I → Shape)

abbrev sigmaDepth (x : Σ i, (S i).ι) := (S x.1).d x.2

def sigmaBallEquiv (r : ℕ) :
    {x // (sigmaDepth S x).natAbs ≤ r} ≃ (Σ i, (S i).Ball r) where
  toFun x := ⟨x.1.1, x.1.2, x.2⟩
  invFun x := ⟨⟨x.1,x.2.1⟩,x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

abbrev sigma [Finite I] : Shape where
  ι := Σ i, (S i).ι
  d := sigmaDepth S
  finite r := Finite.of_injective _ (sigmaBallEquiv S r).injective
  moderate := by
    simp_rw [Nat.card_congr (sigmaBallEquiv S _)]
    apply Moderate.fiberCardSigma _ (Moderate.const _ _)
    exact Moderate.fiberCover (fun i r => ⟨r,i⟩) (fun i => (S i).moderate) (fun p => ⟨_, _, rfl⟩)

theorem Nonneg.sigma {S : I → Shape} [Finite I] (h : ∀ i, (S i).Nonneg) :
    (sigma S).Nonneg :=
  fun x => h x.1 x.2

end Shape

theorem Format.sigma {A : Type*} {u : A → ℝ} {J : A → Type} [∀ i, Finite (J i)]
    {S : ∀ i, J i → Shape}
    (h : Format (fun p : Sigma J => u p.1) (fun p => S p.1 p.2))
    (hc : Moderate u fun i => Nat.card (J i)) :
    Format u (fun i => Shape.sigma (S i)) := by
  unfold Format at h ⊢
  simp only [Nat.card_congr (Shape.sigmaBallEquiv _ _)]
  apply Moderate.fiberCardSigma
  · exact (h.comp (fun p : Σ x : A × ℕ, J x.1 => (⟨p.1.1,p.2⟩,p.1.2)) :)
  · apply (hc.comp Prod.fst).mono
    apply (Poly.refl _).of_le'
    exact fun _ => le_add_of_nonneg_right (ell_nonneg _)

variable {C : Type u₀}

abbrev DSeq.sigma [Finite I] (X : I → DSeq C) : DSeq C :=
  ⟨Shape.sigma (fun i => (X i).toShape), fun x => (X x.1).obj x.2⟩

variable [Category.{v} C] [Preadditive C]

namespace Mat

/-- Each entry is zero or an identity between coordinates at the same depth. -/
def LevelId {X Y : DSeq C} (F : Mat X Y) : Prop :=
  ∀ y x, F y x = 0 ∨ X.d x = Y.d y ∧ ∃ e, F y x = eqToHom e

theorem levelId_id (X : DSeq C) : LevelId (Mat.id X) := by
  intro y x
  by_cases e : y = x
  · subst y
    exact Or.inr ⟨rfl,rfl,id_self x⟩
  · exact Or.inl (id_ne e)

variable (X : I → DSeq C)
section
variable [Finite I]

def inj (i : I) : Mat (X i) (DSeq.sigma X) :=
  of fun y x => Mat.id (DSeq.sigma X) y ⟨i,x⟩

def proj (i : I) : Mat (DSeq.sigma X) (X i) :=
  of fun y x => Mat.id (DSeq.sigma X) ⟨i,y⟩ x

theorem levelId_inj (i : I) : LevelId (inj X i) :=
  fun y x => levelId_id (DSeq.sigma X) y ⟨i,x⟩

theorem levelId_proj (i : I) : LevelId (proj X i) :=
  fun y x => levelId_id (DSeq.sigma X) ⟨i,y⟩ x

@[simp] theorem inj_self (i x) : inj X i ⟨i,x⟩ x = 𝟙 _ :=
  id_self (X:=DSeq.sigma X) ⟨i,x⟩

@[simp] theorem proj_self (i x) : proj X i x ⟨i,x⟩ = 𝟙 _ :=
  id_self (X:=DSeq.sigma X) ⟨i,x⟩

theorem inj_ne (i) {y x} (h : y ≠ (⟨i,x⟩ : (DSeq.sigma X).ι)) :
    inj X i y x = 0 := id_ne (X:=DSeq.sigma X) h

theorem proj_ne (i) {y x} (h : x ≠ (⟨i,y⟩ : (DSeq.sigma X).ι)) :
    proj X i y x = 0 := id_ne (X:=DSeq.sigma X) h.symm

end

variable [∀ a b : C, TopologicalSpace (a ⟶ b)]

section
variable [Finite I] {X} {Y : DSeq C}

@[simp] theorem inj_comp_apply (i) (G : Mat (DSeq.sigma X) Y) (y x) :
    (inj X i).comp G y x = G y ⟨i,x⟩ := by
  rw [comp_apply, tsum_eq_single ⟨i,x⟩, inj_self, Category.id_comp]
  intro z h
  rw [inj_ne _ _ h, Limits.zero_comp]

@[simp] theorem comp_proj_apply (F : Mat Y (DSeq.sigma X)) (i y x) :
    F.comp (proj X i) y x = F ⟨i,y⟩ x := by
  rw [comp_apply, tsum_eq_single ⟨i,y⟩, proj_self, Category.comp_id]
  intro z h
  rw [proj_ne _ _ h, Limits.comp_zero]

@[simp] theorem proj_comp_apply (X : I → DSeq C) (i) (G : Mat (X i) Y) (y x) :
    (proj X i).comp G y ⟨i,x⟩ = G y x := by
  rw [comp_apply, tsum_eq_single x, proj_self, Category.id_comp]
  intro z h
  rw [proj_ne, Limits.zero_comp]
  simpa using h.symm

@[simp] theorem comp_inj_apply (X : I → DSeq C) (i) (F : Mat Y (X i)) (y x) :
    F.comp (inj X i) ⟨i,y⟩ x = F y x := by
  rw [comp_apply, tsum_eq_single y, inj_self, Category.comp_id]
  intro z h
  rw [inj_ne, Limits.comp_zero]
  simpa using h.symm

variable (X)

theorem proj_comp_apply_ne {i} (G : Mat (X i) Y) (y x) (h : x.1 ≠ i) :
    (proj X i).comp G y x = 0 := by
  simp [comp_apply, proj_ne _ _ (fun e => h (congrArg Sigma.fst e))]

theorem comp_inj_apply_ne {i} (F : Mat Y (X i)) (y x) (h : y.1 ≠ i) :
    F.comp (inj X i) y x = 0 := by
  simp [comp_apply, inj_ne _ _ (fun e => h (congrArg Sigma.fst e))]

@[simp] theorem inj_proj_self (i) : (inj X i).comp (proj X i) = Mat.id _ := by
  ext y x
  rw [inj_comp_apply]
  by_cases h : y = x
  · subst y; simp
  rw [id_ne h, proj_ne]
  simpa using Ne.symm h

@[simp] theorem inj_proj_ne {i j} (h : i ≠ j) : (inj X i).comp (proj X j) = 0 := by
  ext y x
  rw [inj_comp_apply, zero_apply, proj_ne]
  exact fun e => h (congrArg Sigma.fst e)

end

theorem proj_inj_sum [Fintype I] :
    ∑ i, (proj X i).comp (inj X i) = Mat.id _ := by
  ext y x
  obtain ⟨i,x⟩ := x
  rw [sum_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ i), proj_comp_apply]
  · rfl
  exact fun j _ h => proj_comp_apply_ne X _ _ _ h.symm

section
variable [Finite I] {Z : DSeq C} (h : Z = DSeq.sigma X)

abbrev inj' (h : Z = DSeq.sigma X) (i) : Mat (X i) Z := h ▸ inj X i
abbrev proj' (h : Z = DSeq.sigma X) (i) : Mat Z (X i) := h ▸ proj X i

omit [∀ a b : C, TopologicalSpace (a ⟶ b)] in
theorem levelId_inj' (i) : LevelId (inj' X h i) := by
  subst Z; exact levelId_inj X i

omit [∀ a b : C, TopologicalSpace (a ⟶ b)] in
theorem levelId_proj' (i) : LevelId (proj' X h i) := by
  subst Z; exact levelId_proj X i

theorem inj_proj_self' (i) :
    (inj' X h i).comp (proj' X h i) = Mat.id _ := by
  subst Z; exact inj_proj_self X i

theorem inj_proj_ne' {i j} (e : i ≠ j) :
    (inj' X h i).comp (proj' X h j) = 0 := by
  subst Z; exact inj_proj_ne X e

end

theorem proj_inj_sum' [Fintype I] {Z : DSeq C} (h : Z = DSeq.sigma X) :
    ∑ i, (proj' X h i).comp (inj' X h i) = Mat.id _ := by
  subst Z; exact proj_inj_sum X

end Mat

namespace MatSystem
open Limits

variable [∀ a b : C, TopologicalSpace (a ⟶ b)] {O : Type*}
    {S : MatSystem C O} [S.Law]

/-- All matrices of level identities are good. -/
def GoodLevelId (S : MatSystem C O) : Prop :=
  ∀ {A B : O} {F : Mat (S.seq A) (S.seq B)}, F.LevelId → S.good F

section
variable [Finite I] (X : I → S.Cat) (Z : S.Cat)
    (h : Z.seq = DSeq.sigma (fun i => (X i).seq))
    (hg : S.GoodLevelId)

abbrev bicone : Bicone X where
  pt := Z
  π i := ⟨Mat.proj' _ h i, hg (Mat.levelId_proj' _ h i)⟩
  ι i := ⟨Mat.inj' _ h i, hg (Mat.levelId_inj' _ h i)⟩
  ι_π i j := by
    split
    · subst j
      exact hom_ext (Mat.inj_proj_self' _ h i)
    · next e => exact hom_ext (Mat.inj_proj_ne' _ h e)

def biconeIsBilimit : (bicone X Z h hg).IsBilimit := by
  letI := Fintype.ofFinite I
  apply isBilimitOfTotal
  apply hom_ext
  rw [mat_sum]
  exact Mat.proj_inj_sum' _ h

end

theorem hasFiniteBiproductsOfLevelId (hg : S.GoodLevelId)
    (h : ∀ {n : ℕ} (X : Fin n → S.Cat),
      ∃ Z : S.Cat, Z.seq = DSeq.sigma (fun i => (X i).seq)) :
    HasFiniteBiproducts S.Cat :=
  ⟨fun _ => ⟨fun X => by
    obtain ⟨Z,H⟩ := h X
    exact ⟨⟨⟨_, biconeIsBilimit X Z H hg⟩⟩⟩⟩⟩

end MatSystem
end BSD.Depth

end OAI.NumberTheory.BirchSwinnertonDyer
