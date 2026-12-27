module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.UltraDefs

/-!
# Rank ultralimits: all families

Arrows and cuts in the unrestricted limit.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Ultra

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Filter
open scoped ENNReal Topology

universe w v u

variable {I : Type w} {C : I → Type u}
variable [∀ i, Category.{v} (C i)] [∀ i, Abelian (C i)]
variable (U : Ultra C)

variable (X Y Z : U.Raw)

lemma rawQ_map (X Y : ∀ i, C i) (f : X ⟶ Y) :
    U.rawQ.map f = U.rawArrow _ _ f := rfl

lemma rawArrow_def (f : ∀ i, X.rep i ⟶ Y.rep i) :
    U.rawArrow X Y f = U.rawQ.map f := rfl

@[simp] lemma rawArrow_id : U.rawArrow X X (fun i => 𝟙 (X.rep i)) = 𝟙 X :=
  U.rawQ.map_id X.rep

@[reassoc] lemma rawArrow_comp_rawArrow (f : ∀ i, X.rep i ⟶ Y.rep i)
    (g : ∀ i, Y.rep i ⟶ Z.rep i) :
    U.rawArrow X Y f ≫ U.rawArrow Y Z g = U.rawArrow X Z (fun i => f i ≫ g i) :=
  (U.rawQ.map_comp f g).symm

@[simp] lemma rawArrow_zero : U.rawArrow X Y (fun _ => 0) = 0 :=
  U.rawQ.map_zero X.rep Y.rep

lemma rawArrow_add (f g : ∀ i, X.rep i ⟶ Y.rep i) :
    U.rawArrow X Y (fun i => f i + g i) = U.rawArrow X Y f + U.rawArrow X Y g :=
  U.rawQ.map_add

/-- Arrow assembly is additive. -/
def rawArrowAdd : (∀ i, X.rep i ⟶ Y.rep i) →+ (X ⟶ Y) where
  toFun := U.rawArrow X Y
  map_zero' := U.rawArrow_zero X Y
  map_add' := U.rawArrow_add X Y

lemma rawArrow_sub (f g : ∀ i, X.rep i ⟶ Y.rep i) :
    U.rawArrow X Y (fun i => f i - g i) = U.rawArrow X Y f - U.rawArrow X Y g :=
  map_sub (U.rawArrowAdd X Y) f g

lemma rawArrow_neg (f : ∀ i, X.rep i ⟶ Y.rep i) :
    U.rawArrow X Y (fun i => -f i) = -U.rawArrow X Y f :=
  map_neg (U.rawArrowAdd X Y) f

lemma rawArrow_nsmul (n : ℕ) (f : ∀ i, X.rep i ⟶ Y.rep i) :
    U.rawArrow X Y (fun i => n • f i) = n • U.rawArrow X Y f :=
  map_nsmul (U.rawArrowAdd X Y) n f

lemma rawArrow_zsmul (n : ℤ) (f : ∀ i, X.rep i ⟶ Y.rep i) :
    U.rawArrow X Y (fun i => n • f i) = n • U.rawArrow X Y f :=
  map_zsmul (U.rawArrowAdd X Y) n f

lemma rawArrow_sum {J : Type*} (s : Finset J) (f : J → ∀ i, X.rep i ⟶ Y.rep i) :
    U.rawArrow X Y (fun i => ∑ j ∈ s, f j i) = ∑ j ∈ s, U.rawArrow X Y (f j) := by
  have h : (fun i => ∑ j ∈ s, f j i) = ∑ j ∈ s, f j :=
    funext fun i => (Finset.sum_apply ..).symm
  rw [h]
  exact map_sum (U.rawArrowAdd X Y) f s

/-! ### Cuts -/

open Subobject

lemma rawCut_evalPi (S : Subobject X.rep) :
    U.rawCut X S.evalPi = S.fmap U.rawQ := by
  rw [rawCut_def, pi_evalPi]

lemma rawCut_surjective : Function.Surjective (U.rawCut X) := by
  intro S
  obtain ⟨T, h⟩ := U.rawQ_subobjectSurjective X.rep S
  exact ⟨T.evalPi, (U.rawCut_evalPi X T).trans h⟩

private lemma rawCut_eq {S : ∀ i, Subobject (X.rep i)} {T : Subobject X.rep}
    (h : ∀ i, T.evalPi i = S i) : U.rawCut X S = T.fmap U.rawQ := by
  rw [← funext h, rawCut_evalPi]

@[simp] lemma rawCut_top : U.rawCut X (fun _ => ⊤) = ⊤ :=
  (rawCut_eq U X evalPi_top).trans (fmap_top _)

@[simp] lemma rawCut_bot : U.rawCut X (fun _ => ⊥) = ⊥ :=
  (rawCut_eq U X evalPi_bot).trans (fmap_bot _)

lemma rawCut_sup (S T : ∀ i, Subobject (X.rep i)) :
    U.rawCut X (fun i => S i ⊔ T i) = U.rawCut X S ⊔ U.rawCut X T := by
  rw [rawCut_def U X S, rawCut_def U X T, ← fmap_sup]
  exact rawCut_eq U X (by simp)

lemma rawCut_inf (S T : ∀ i, Subobject (X.rep i)) :
    U.rawCut X (fun i => S i ⊓ T i) = U.rawCut X S ⊓ U.rawCut X T := by
  rw [rawCut_def U X S, rawCut_def U X T, ← fmap_inf]
  exact rawCut_eq U X (by simp)

lemma rawCut_image (f : ∀ i, X.rep i ⟶ Y.rep i) :
    U.rawCut Y (fun i => imageSubobject (f i)) = imageSubobject (U.rawArrow X Y f) := by
  rw [rawArrow_def, ← fmap_image]
  exact rawCut_eq U Y (evalPi_image f)

lemma rawCut_kernel (f : ∀ i, X.rep i ⟶ Y.rep i) :
    U.rawCut X (fun i => kernelSubobject (f i)) = kernelSubobject (U.rawArrow X Y f) := by
  rw [rawArrow_def, ← fmap_kernel]
  exact rawCut_eq U X (evalPi_kernel f)

lemma rawCut_push (f : ∀ i, X.rep i ⟶ Y.rep i) (S : ∀ i, Subobject (X.rep i)) :
    U.rawCut Y (fun i => (S i).push (f i)) =
      (U.rawCut X S).push (U.rawArrow X Y f) := by
  rw [rawCut_def U X, rawArrow_def, ← fmap_push]
  exact rawCut_eq U Y (by simp)

lemma rawCut_pull (f : ∀ i, X.rep i ⟶ Y.rep i) (S : ∀ i, Subobject (Y.rep i)) :
    U.rawCut X (fun i => (S i).pull (f i)) =
      (U.rawCut Y S).pull (U.rawArrow X Y f) := by
  rw [rawCut_def U Y, rawArrow_def, ← fmap_pull]
  exact rawCut_eq U X (by simp)

/-- A bounded lattice hom. -/
def rawCutHom : BoundedLatticeHom (∀ i, Subobject (X.rep i)) (Subobject X) where
  toFun := U.rawCut X
  map_top' := U.rawCut_top X
  map_bot' := U.rawCut_bot X
  map_sup' := U.rawCut_sup X
  map_inf' := U.rawCut_inf X

lemma rawCut_finset_sup {J : Type*} (s : Finset J) (S : J → ∀ i, Subobject (X.rep i)) :
    U.rawCut X (fun i => s.sup fun j => S j i) = s.sup fun j => U.rawCut X (S j) := by
  have e : (fun i => s.sup fun j => S j i) = s.sup S :=
    funext fun i => (Finset.sup_apply ..).symm
  rw [e]
  exact map_finset_sup (U.rawCutHom X) s S

lemma rawCut_finset_inf {J : Type*} (s : Finset J) (S : J → ∀ i, Subobject (X.rep i)) :
    U.rawCut X (fun i => s.inf fun j => S j i) = s.inf fun j => U.rawCut X (S j) := by
  have e : (fun i => s.inf fun j => S j i) = s.inf S :=
    funext fun i => (Finset.inf_apply ..).symm
  rw [e]
  exact map_finset_inf (U.rawCutHom X) s S

/-! ### Length convergence -/

lemma tendsto_esize (S : ∀ i, Subobject (X.rep i)) :
    Tendsto (fun i => (U.L i).size (S i)) U.u (𝓝 (esize (U.rawCut X S))) := by
  rw [rawCut_def, Subobject.pi, fmap_mk, imageSubobject_mono, esize_mk]
  exact U.tendsto_raw (U.rawQ.obj (fun i => S i))

lemma tendsto_erk (f : ∀ i, X.rep i ⟶ Y.rep i) :
    Tendsto (fun i => (U.L i).rk (f i)) U.u (𝓝 (erk (U.rawArrow X Y f))) := by
  rw [← esize_imageSubobject, ← rawCut_image]
  exact U.tendsto_esize Y _

lemma tendsto_edefect (S T : ∀ i, Subobject (X.rep i)) :
    Tendsto (fun i => (U.L i).defect (S i) (T i)) U.u
      (𝓝 (edefect (U.rawCut X S) (U.rawCut X T))) := by
  let Y : U.Raw := ⟨fun i => (T i).quot⟩
  let f : ∀ i, X.rep i ⟶ Y.rep i := fun i => (T i).proj
  have e : U.rawCut X T = kernelSubobject (U.rawArrow X Y f) := by
    rw [← rawCut_kernel]
    apply congrArg
    funext i
    rw [← pull_bot]
    exact (pull_proj_bot (T i)).symm
  rw [e, ← esize_push_eq_edefect, ← rawCut_push]
  exact (U.tendsto_esize Y (fun i => (S i).push (f i))).congr fun i => ((U.L i).defect_eq_size_push (S i) (T i)).symm

lemma raw_isZero_iff :
    IsZero X ↔ Tendsto (fun i => U.L i (X.rep i)) U.u (𝓝 0) := by
  rw [← elen_eq_zero]
  exact ⟨fun h => h ▸ U.tendsto_raw X, tendsto_nhds_unique (U.tendsto_raw X)⟩

lemma rawCut_le_iff (S T : ∀ i, Subobject (X.rep i)) :
    U.rawCut X S ≤ U.rawCut X T ↔
      Tendsto (fun i => (U.L i).defect (S i) (T i)) U.u (𝓝 0) := by
  rw [← edefect_eq_zero]
  exact ⟨fun h => h ▸ U.tendsto_edefect X S T, tendsto_nhds_unique (U.tendsto_edefect X S T)⟩

lemma rawArrow_eq_zero_iff (f : ∀ i, X.rep i ⟶ Y.rep i) :
    U.rawArrow X Y f = 0 ↔ Tendsto (fun i => (U.L i).rk (f i)) U.u (𝓝 0) := by
  rw [← erk_eq_zero]
  exact ⟨fun h => h ▸ U.tendsto_erk X Y f, tendsto_nhds_unique (U.tendsto_erk X Y f)⟩

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Len.defect_top_image {D : Type*} [Category* D] [Abelian D]
    {M : Type*} [AddCommMonoid M] [PartialOrder M] (L : Len D M) {A B : D} (f : A ⟶ B) :
    L.defect ⊤ (imageSubobject f) = L (cokernel f) := by
  have e : imageSubobject f = kernelSubobject (cokernel.π f) :=
    (ShortComplex.exact_iff_image_eq_kernel _).mp (ShortComplex.cokernelSequence_exact f)
  rw [e, ← L.size_push_eq_defect, push_top, (image_eq_top_iff.mpr inferInstance), Len.size_top]

/-! ### Recognition criteria -/

lemma rawArrow_eq_iff (f g : ∀ i, X.rep i ⟶ Y.rep i) :
    U.rawArrow X Y f = U.rawArrow X Y g ↔
      Tendsto (fun i => (U.L i).rk (f i - g i)) U.u (𝓝 0) := by
  rw [← sub_eq_zero, ← rawArrow_sub, rawArrow_eq_zero_iff]

lemma rawCut_eq_iff (S T : ∀ i, Subobject (X.rep i)) :
    U.rawCut X S = U.rawCut X T ↔
      Tendsto (fun i => (U.L i).defect (S i) (T i)) U.u (𝓝 0) ∧
      Tendsto (fun i => (U.L i).defect (T i) (S i)) U.u (𝓝 0) := by
  rw [le_antisymm_iff, rawCut_le_iff, rawCut_le_iff]

lemma rawCut_eq_bot_iff (S : ∀ i, Subobject (X.rep i)) :
    U.rawCut X S = ⊥ ↔ Tendsto (fun i => (U.L i).size (S i)) U.u (𝓝 0) := by
  rw [← le_bot_iff, ← U.rawCut_bot X, rawCut_le_iff]
  simp only [Len.defect_bot]

lemma rawCut_eq_top_iff (S : ∀ i, Subobject (X.rep i)) :
    U.rawCut X S = ⊤ ↔ Tendsto (fun i => U.L i (S i).quot) U.u (𝓝 0) := by
  rw [← top_le_iff, ← U.rawCut_top X, rawCut_le_iff]
  simp only [Len.defect_top_left]

lemma mono_rawArrow_iff (f : ∀ i, X.rep i ⟶ Y.rep i) :
    Mono (U.rawArrow X Y f) ↔ Tendsto (fun i => U.L i (kernel (f i))) U.u (𝓝 0) := by
  rw [← kernel_eq_bot_iff, ← rawCut_kernel, rawCut_eq_bot_iff]
  simp only [Len.size_kernelSubobject]

lemma epi_rawArrow_iff (f : ∀ i, X.rep i ⟶ Y.rep i) :
    Epi (U.rawArrow X Y f) ↔ Tendsto (fun i => U.L i (cokernel (f i))) U.u (𝓝 0) := by
  rw [← image_eq_top_iff, ← rawCut_image, ← top_le_iff, ← U.rawCut_top Y, rawCut_le_iff]
  simp only [Len.defect_top_image]

lemma isIso_rawArrow_iff (f : ∀ i, X.rep i ⟶ Y.rep i) :
    IsIso (U.rawArrow X Y f) ↔
      Tendsto (fun i => U.L i (kernel (f i))) U.u (𝓝 0) ∧
      Tendsto (fun i => U.L i (cokernel (f i))) U.u (𝓝 0) := by
  rw [isIso_iff_mono_and_epi, mono_rawArrow_iff, epi_rawArrow_iff]

/-! ### Eventual relations -/

lemma raw_isZero (h : ∀ᶠ i in U.u, IsZero (X.rep i)) : IsZero X :=
  (U.raw_isZero_iff X).mpr <|
    tendsto_const_nhds.congr' (h.mono fun i hi => ((U.L i).len_of_isZero hi).symm)

lemma rawCut_le {S T : ∀ i, Subobject (X.rep i)}
    (h : ∀ᶠ i in U.u, S i ≤ T i) : U.rawCut X S ≤ U.rawCut X T :=
  (U.rawCut_le_iff X S T).mpr <|
    tendsto_const_nhds.congr' (h.mono fun i hi => ((U.L i).defect_of_le hi).symm)

lemma rawCut_mono : Monotone (U.rawCut X) :=
  fun _ _ h => U.rawCut_le X (Eventually.of_forall h)

lemma rawCut_congr {S T : ∀ i, Subobject (X.rep i)}
    (h : ∀ᶠ i in U.u, S i = T i) : U.rawCut X S = U.rawCut X T :=
  le_antisymm (U.rawCut_le X (h.mono fun _ hi => hi.le))
    (U.rawCut_le X (h.mono fun _ hi => hi.ge))

lemma rawArrow_congr {f g : ∀ i, X.rep i ⟶ Y.rep i}
    (h : ∀ᶠ i in U.u, f i = g i) : U.rawArrow X Y f = U.rawArrow X Y g := by
  rw [rawArrow_eq_iff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h] with i hi
  rw [hi, sub_self, Len.rk_zero]

lemma rawArrow_eq_zero {f : ∀ i, X.rep i ⟶ Y.rep i} (h : ∀ᶠ i in U.u, f i = 0) :
    U.rawArrow X Y f = 0 :=
  (U.rawArrow_congr X Y (g := fun _ => 0) h).trans (U.rawArrow_zero X Y)

lemma mono_rawArrow {f : ∀ i, X.rep i ⟶ Y.rep i} (h : ∀ᶠ i in U.u, Mono (f i)) :
    Mono (U.rawArrow X Y f) := by
  rw [← kernel_eq_bot_iff, ← rawCut_kernel, ← U.rawCut_bot X]
  exact U.rawCut_congr X (h.mono fun _ hi => kernel_eq_bot_iff.mpr hi)

lemma epi_rawArrow {f : ∀ i, X.rep i ⟶ Y.rep i} (h : ∀ᶠ i in U.u, Epi (f i)) :
    Epi (U.rawArrow X Y f) := by
  rw [← image_eq_top_iff, ← rawCut_image, ← U.rawCut_top Y]
  exact U.rawCut_congr Y (h.mono fun _ hi => image_eq_top_iff.mpr hi)

lemma isIso_rawArrow {f : ∀ i, X.rep i ⟶ Y.rep i} (h : ∀ᶠ i in U.u, IsIso (f i)) :
    IsIso (U.rawArrow X Y f) :=
  (isIso_iff_mono_and_epi _).mpr
    ⟨U.mono_rawArrow X Y (by filter_upwards [h]; intros; infer_instance),
     U.epi_rawArrow X Y (by filter_upwards [h]; intros; infer_instance)⟩

instance (f : ∀ i, X.rep i ⟶ Y.rep i) [h : ∀ i, Mono (f i)] :
    Mono (U.rawArrow X Y f) :=
  U.mono_rawArrow X Y (Eventually.of_forall h)

instance (f : ∀ i, X.rep i ⟶ Y.rep i) [h : ∀ i, Epi (f i)] :
    Epi (U.rawArrow X Y f) :=
  U.epi_rawArrow X Y (Eventually.of_forall h)

instance (f : ∀ i, X.rep i ⟶ Y.rep i) [h : ∀ i, IsIso (f i)] :
    IsIso (U.rawArrow X Y f) :=
  U.isIso_rawArrow X Y (Eventually.of_forall h)

lemma rawCut_mk (f : ∀ i, X.rep i ⟶ Y.rep i) [∀ i, Mono (f i)] :
    U.rawCut Y (fun i => Subobject.mk (f i)) = Subobject.mk (U.rawArrow X Y f) := by
  simpa only [imageSubobject_mono] using U.rawCut_image X Y f

lemma disjoint_rawCut {S T : ∀ i, Subobject (X.rep i)} (h : ∀ᶠ i in U.u, Disjoint (S i) (T i)) :
    Disjoint (U.rawCut X S) (U.rawCut X T) := by
  rw [_root_.disjoint_iff, ← rawCut_inf, ← U.rawCut_bot X]
  exact U.rawCut_congr X (h.mono fun _ hi => hi.eq_bot)

lemma codisjoint_rawCut {S T : ∀ i, Subobject (X.rep i)}
    (h : ∀ᶠ i in U.u, Codisjoint (S i) (T i)) :
    Codisjoint (U.rawCut X S) (U.rawCut X T) := by
  rw [codisjoint_iff, ← rawCut_sup, ← U.rawCut_top X]
  exact U.rawCut_congr X (h.mono fun _ hi => hi.eq_top)

lemma isCompl_rawCut {S T : ∀ i, Subobject (X.rep i)}
    (h : ∀ᶠ i in U.u, IsCompl (S i) (T i)) :
    IsCompl (U.rawCut X S) (U.rawCut X T) :=
  ⟨U.disjoint_rawCut X (h.mono fun _ hi => hi.disjoint),
    U.codisjoint_rawCut X (h.mono fun _ hi => hi.codisjoint)⟩

/-! ### Isomorphisms -/

/-- Assembly of isomorphisms. -/
@[simps]
def rawIso (e : ∀ i, X.rep i ≅ Y.rep i) : X ≅ Y where
  hom := U.rawArrow X Y fun i => (e i).hom
  inv := U.rawArrow Y X fun i => (e i).inv
  hom_inv_id := by rw [rawArrow_comp_rawArrow]; simp
  inv_hom_id := by rw [rawArrow_comp_rawArrow]; simp

/-- Assembly of a partial family. -/
def rawArrowOn {p : I → Prop} (_h : ∀ᶠ i in U.u, p i)
    (f : ∀ i, p i → (X.rep i ⟶ Y.rep i)) : X ⟶ Y := by
  classical
  exact U.rawArrow X Y fun i => if hi : p i then f i hi else 0

section
variable {p : I → Prop} (h : ∀ᶠ i in U.u, p i)

lemma rawArrowOn_exists (f : ∀ i, p i → (X.rep i ⟶ Y.rep i)) :
    ∃ g : ∀ i, X.rep i ⟶ Y.rep i,
      U.rawArrowOn X Y h f = U.rawArrow X Y g ∧ ∀ i hi, f i hi = g i := by
  unfold rawArrowOn
  exact ⟨_, rfl, fun i hi => (_root_.dite_eq_left hi).symm⟩

lemma rawArrowOn_eq {f : ∀ i, p i → (X.rep i ⟶ Y.rep i)} {g : ∀ i, X.rep i ⟶ Y.rep i}
    (hg : ∀ᶠ i in U.u, ∀ hi, f i hi = g i) :
    U.rawArrowOn X Y h f = U.rawArrow X Y g := by
  obtain ⟨_, e, k⟩ := U.rawArrowOn_exists X Y h f
  exact e.trans (U.rawArrow_congr X Y
    ((h.and hg).mono fun i hi => (k i hi.1).symm.trans (hi.2 hi.1)))

lemma isIso_rawArrowOn {f : ∀ i, p i → (X.rep i ⟶ Y.rep i)}
    (hf : ∀ᶠ i in U.u, ∀ hi, IsIso (f i hi)) :
    IsIso (U.rawArrowOn X Y h f) := by
  obtain ⟨_, e, k⟩ := U.rawArrowOn_exists X Y h f
  rw [e]
  apply U.isIso_rawArrow X Y
  filter_upwards [h, hf] with i hi kf
  rw [← k i hi]
  exact kf hi

lemma rawArrowOn_comp_rawArrowOn
    (f : ∀ i, p i → (X.rep i ⟶ Y.rep i)) (g : ∀ i, p i → (Y.rep i ⟶ Z.rep i)) :
    U.rawArrowOn X Y h f ≫ U.rawArrowOn Y Z h g =
      U.rawArrowOn X Z h (fun i hi => f i hi ≫ g i hi) := by
  obtain ⟨_, e, k⟩ := U.rawArrowOn_exists X Y h f
  obtain ⟨_, d, l⟩ := U.rawArrowOn_exists Y Z h g
  rw [e, d, rawArrow_comp_rawArrow]
  exact (U.rawArrowOn_eq X Z h (Eventually.of_forall fun i hi => by rw [k, l])).symm

@[simp] lemma rawArrowOn_id :
    U.rawArrowOn X X h (fun _ _ => 𝟙 _) = 𝟙 X := by
  rw [← U.rawArrow_id X]
  exact U.rawArrowOn_eq X X h (Eventually.of_forall fun _ _ => rfl)

/-- Assembly of a partial family of isomorphisms. -/
@[simps]
def rawIsoOn (e : ∀ i, p i → (X.rep i ≅ Y.rep i)) : X ≅ Y where
  hom := U.rawArrowOn X Y h fun i hi => (e i hi).hom
  inv := U.rawArrowOn Y X h fun i hi => (e i hi).inv
  hom_inv_id := by rw [rawArrowOn_comp_rawArrowOn]; simp
  inv_hom_id := by rw [rawArrowOn_comp_rawArrowOn]; simp

end

lemma raw_nonempty_iso (h : ∀ᶠ i in U.u, Nonempty (X.rep i ≅ Y.rep i)) :
    Nonempty (X ≅ Y) :=
  ⟨U.rawIsoOn X Y h fun _ hi => Classical.choice hi⟩

/-- Identification along eventual equality of representatives. -/
def rawIdentify (h : ∀ᶠ i in U.u, X.rep i = Y.rep i) : X ≅ Y :=
  U.rawIsoOn X Y h fun _ hi => eqToIso hi

lemma rawArrow_eqToHom (h : X = Y) :
    U.rawArrow X Y (fun _ => eqToHom (by cases h; rfl)) = eqToHom h := by
  subst h
  exact U.rawArrow_id X

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Ultra
