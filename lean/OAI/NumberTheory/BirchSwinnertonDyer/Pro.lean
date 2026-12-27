module
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Directed
public import OAI.NumberTheory.BirchSwinnertonDyer.Extension
public import OAI.NumberTheory.BirchSwinnertonDyer.FMSubobject
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair
public import OAI.NumberTheory.BirchSwinnertonDyer.IndBasic

/-!
# Elements in the pro category, also on constants

This convenience API allows element chases mixing the base and pro categories.
On a base object use `PEl X`, compatible with `El` applied to the corresponding
constant pro object (not `El X`).

As usual for FM, don't assume compatibility with infinitary constructions.
`OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FM.pro_preserve` in [ProLimits](BSD/SharedCat/FM/ProLimits.lean) gives an
exception for limits in the Hom universe *in Pro*. So in particular the
elements *are* determined by their images at each stage (in a limit
presentation in Pro of that size).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FM

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits

variable {C : Type*} [Category* C] [Abelian C] {X Y Z W : C}

abbrev PEl (X : C) := El (Pro.const.obj X)

def pap (f : X ⟶ Y) : PEl X →ₗ[R (Pro C)] PEl Y :=
  ap (Pro.const.map f)

/-- Normalization rule (not registered simp, to give users choice). -/
theorem ap_const (f : X ⟶ Y) (x) : ap (Pro.const.map f) x = pap f x := rfl

theorem pap_ext {f g : X ⟶ Y} (h : ∀ x, pap f x = pap g x) : f = g :=
  Pro.const.map_injective (ap_ext h)

theorem pap_congr {f g : X ⟶ Y} (h : f = g) (x) : pap f x = pap g x := h ▸ rfl

@[simp] theorem pap_id (x : PEl X) : pap (𝟙 X) x = x := by simp [pap]

@[simp] theorem pap_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x) :
    pap (f ≫ g) x = pap g (pap f x) := by simp [pap]

@[simp] theorem pap_zero (x) : pap (0 : X ⟶ Y) x = 0 := by simp [pap]

@[simp] theorem pap_add (f g : X ⟶ Y) (x) :
    pap (f + g) x = pap f x + pap g x := by simp [pap]

@[simp] theorem pap_neg (f : X ⟶ Y) (x) :
    pap (-f) x = -pap f x := by simp [pap]

@[simp] theorem pap_sub (f g : X ⟶ Y) (x) :
    pap (f - g) x = pap f x - pap g x := by simp [pap]

@[simp] theorem pap_sum {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) (x) :
    pap (∑ i ∈ s, f i) x = ∑ i ∈ s, pap (f i) x := by
  simp [pap,Functor.map_sum]

@[simp] theorem pap_hom_inv (e : X ≅ Y) (x) :
    pap e.inv (pap e.hom x) = x := by rw [← pap_comp]; simp

@[simp] theorem pap_inv_hom (e : X ≅ Y) (x) :
    pap e.hom (pap e.inv x) = x := by rw [← pap_comp]; simp

theorem mono_iff_pel (f : X ⟶ Y) : Mono f ↔ Function.Injective (pap f) :=
  (Pro.const.mono_map_iff_mono f).symm.trans (mono_iff_injective _)

theorem epi_iff_pel (f : X ⟶ Y) : Epi f ↔ Function.Surjective (pap f) :=
  (Pro.const.epi_map_iff_epi f).symm.trans (epi_iff_surjective _)

theorem injective_pap (f : X ⟶ Y) [Mono f] : Function.Injective (pap f) :=
  (mono_iff_pel f).mp inferInstance

theorem surjective_pap (f : X ⟶ Y) [Epi f] : Function.Surjective (pap f) :=
  (epi_iff_pel f).mp inferInstance

@[simp] theorem pap_eq_zero (f : X ⟶ Y) [Mono f] (x) : pap f x = 0 ↔ x = 0 :=
  (by rw [← (pap f).map_zero]; exact (injective_pap f).eq_iff)

theorem isZero_iff_pel : IsZero X ↔ ∀ x : PEl X, x = 0 := by
  rw [IsZero.iff_id_eq_zero]
  exact ⟨fun h x => by simpa using pap_congr h x, fun h => pap_ext (by simpa)⟩

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.IsPullback.ex_pel
    {t : W ⟶ X} {l : W ⟶ Y} {r : X ⟶ Z} {b : Y ⟶ Z}
    (h : IsPullback t l r b) (x : PEl X) (y : PEl Y) (e : pap r x = pap b y) :
    ∃ w, pap t w = x ∧ pap l w = y :=
  (h.map Pro.const).ex_el x y e

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair.pel
    {f : X ⟶ Y} {g : Y ⟶ Z} (h : ExactPair f g) (y : PEl Y) :
    pap g y = 0 ↔ ∃ x, pap f x = y := by
  refine ⟨?_, ?_⟩
  · exact (exact_mk_iff ..).mp (h.map Pro.const).exact y
  · rintro ⟨x,rfl⟩
    rw [← pap_comp,h.zero,pap_zero]

/-- A base-category subobject as a submodule on p-elements. -/
def asP (S : Subobject X) : Submodule (R (Pro C)) (PEl X) :=
  (pap S.arrow).range

variable {S T : Subobject X} {x : PEl X}

theorem mem_asP : x ∈ asP S ↔ ∃ s, pap S.arrow s = x := Iff.rfl

@[simp] theorem arrow_asP (s : PEl (S : C)) : pap S.arrow s ∈ asP S := ⟨_,rfl⟩

theorem pap_proj_zero : pap S.proj x = 0 ↔ x ∈ asP S :=
  (ExactPair.cokernel _).pel x

theorem factors_iff_pel (S : Subobject Y) (f : X ⟶ Y) :
    S.Factors f ↔ ∀ x, pap f x ∈ asP S := by
  simp_rw [← pap_proj_zero,← pap_comp]
  have hd : S.Factors f ↔ f ≫ S.proj = 0 := by
    rw [FM.factors_iff,ap_ext_iff]
    simp [ap_proj_eq_zero]
  rw [hd]
  exact ⟨fun h x => by simp [h], fun h => pap_ext (by simpa using h)⟩

theorem asP_le : asP S ≤ asP T ↔ S ≤ T := by
  have hd : T.Factors S.arrow ↔ S ≤ T :=
    ⟨Subobject.le_of_factors, fun h => (T.factors_iff _).mpr ⟨S.ofLE T h, by simp⟩⟩
  rw [← hd,factors_iff_pel]
  exact ⟨fun h s => h (arrow_asP _), fun h _ ⟨s,e⟩ => e ▸ h s⟩

@[simp] theorem asP_mk (f : X ⟶ Y) [Mono f] (y) :
    y ∈ asP (Subobject.mk f) ↔ ∃ x, pap f x = y := by
  constructor
  · rintro ⟨s,rfl⟩
    exact ⟨pap (Subobject.underlyingIso f).hom s,
      by rw [← pap_comp,Subobject.underlyingIso_hom_comp_eq_mk]⟩
  · rintro ⟨x,rfl⟩
    exact ⟨pap (Subobject.underlyingIso f).inv x,
      by rw [← pap_comp,Subobject.underlyingIso_arrow]⟩

@[simp] theorem asP_ker (f : X ⟶ Y) (x) :
    x ∈ asP (kernelSubobject f) ↔ pap f x = 0 :=
  (asP_mk _ _).trans ((ExactPair.kernel _).pel _).symm

@[simp] theorem asP_image (f : X ⟶ Y) (y) :
    y ∈ asP (imageSubobject f) ↔ ∃ x, pap f x = y := by
  rw [imageSubobject, asP_mk]
  constructor
  · rintro ⟨i,rfl⟩
    obtain ⟨x,rfl⟩ := surjective_pap (factorThruImage f) i
    exact ⟨x,by rw [← pap_comp,image.fac]⟩
  · rintro ⟨x,rfl⟩
    exact ⟨pap (factorThruImage f) x,by rw [← pap_comp,image.fac]⟩

@[simp] theorem asP_pull (f : X ⟶ Y) (S : Subobject Y) (x) :
    x ∈ asP (S.pull f) ↔ pap f x ∈ asP S := by
  have pb := Subobject.isPullback f S
  change x ∈ asP ((Subobject.pullback f).obj S) ↔ _
  constructor
  · rintro ⟨p,rfl⟩
    rw [← pap_comp,← pb.w,pap_comp]
    exact arrow_asP _
  · rintro ⟨s,h⟩
    obtain ⟨p,_,hp⟩ := pb.ex_pel s x h
    exact ⟨p,hp⟩

@[simp] theorem asP_push (f : X ⟶ Y) (S : Subobject X) (y) :
    y ∈ asP (S.push f) ↔ ∃ x ∈ asP S, pap f x = y := by
  rw [Subobject.push,asP_image]
  simp [mem_asP]

@[simp] theorem asP_inf (S T : Subobject X) :
    asP (S ⊓ T) = asP S ⊓ asP T := by
  rw [Subobject.inf_eq_map_pullback,Subobject.map_obj_eq_push]
  ext x
  rw [asP_push]
  change (∃ s ∈ asP (T.pull _), _) ↔ x ∈ asP S ∧ x ∈ asP T
  constructor
  · rintro ⟨s,h,rfl⟩
    exact ⟨arrow_asP _, (asP_pull ..).mp h⟩
  · rintro ⟨⟨s,rfl⟩,h⟩
    exact ⟨s,(asP_pull ..).mpr h,rfl⟩

@[simp] theorem asP_top : asP (⊤ : Subobject X) = ⊤ := by
  ext x
  rw [Subobject.top_eq_id,asP_mk]; simp

@[simp] theorem asP_bot : asP (⊥ : Subobject X) = ⊥ := by
  ext x
  rw [mem_asP,Subobject.bot_arrow]
  simp [eq_comm]

@[simp] theorem asP_fin_inf {ι : Type*} (s : Finset ι) (S : ι → Subobject X) (x) :
    x ∈ asP (s.inf S) ↔ ∀ i ∈ s, x ∈ asP (S i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s _ ih => simp [ih]


/-! ## Restricting to bounded parts

To show a pro morphism on a constant source is zero, we may test on
subobjects of the source (in the base category) jointly covering it,
then on elements of those subobjects. For example, we can cut down
by requiring that some map to another constant land in a bounded part
(stage), provided stages exhaust the target in the base category and
this persists under pullback (e.g. by AB5).
-/

theorem zero_test_const {A B : Pro C} (f : A ⟶ B) (h : Pro.const.essImage A)
    (test : ∀ (T : C) (x : Pro.const.obj T ⟶ A), x ≫ f = 0) : f = 0 := by
  obtain ⟨T,⟨e⟩⟩ := h
  rw [← cancel_epi e.hom,comp_zero,test]

variable [SubobjectComplete C]

theorem zero_test_cover {A : Pro C} {I : Sort*} {s : I → Subobject X}
    (f : Pro.const.obj X ⟶ A) (hs : ⨆ i, s i = ⊤)
    (test : ∀ i, Pro.const.map (s i).arrow ≫ f = 0) : f = 0 := by
  apply Pro.obj_hom_ext (𝟭 (Pro C))
  intro B b
  change f ≫ b = 0 ≫ b
  obtain ⟨g,h⟩ := Pro.const.map_surjective (f ≫ b)
  have : (⊤ : Subobject X) ≤ kernelSubobject g := by
    rw [← hs]
    apply iSup_le
    intro i
    have z : (s i).arrow ≫ g = 0 := by
      apply Pro.const.map_injective
      simp [h, ← Category.assoc,test]
    simpa [imageSubobject_mono] using Subobject.image_le_kernel_iff.mpr z
  have z : g = 0 := pap_ext (fun x => by
    simpa only [asP_ker,pap_zero] using asP_le.mpr this (show x ∈ asP ⊤ by simp))
  rw [← h,z,Functor.map_zero,zero_comp]

variable {J : Type*} [Preorder J] [IsFiltered J]
variable [HasColimitsOfShape J C] [HasExactColimitsOfShape J C]

theorem cover_inf {p q : J → Subobject X} (mp : Monotone p) (mq : Monotone q)
    (hp : ⨆ j, p j = ⊤) (hq : ⨆ j, q j = ⊤) :
    ⨆ j, p j ⊓ q j = ⊤ := by
  apply top_unique
  rw [← hp]
  apply iSup_le
  intro i
  rw [← inf_top_eq (p i),← hq,Subobject.inf_iSup_of_monotone mq]
  exact iSup_le fun j => le_iSup_of_le (IsFiltered.max i j)
    (inf_le_inf (mp (IsFiltered.leftToMax i j).le) (mq (IsFiltered.rightToMax i j).le))

theorem cover_fin {I : Type*} (F : I → J → Subobject X)
    (m : ∀ i, Monotone (F i)) (top : ∀ i, ⨆ j, F i j = ⊤) (s : Finset I) :
    ⨆ j, s.inf (fun i => F i j) = ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => have : Nonempty J := IsFiltered.nonempty; simp
  | insert i s _ ih =>
    simp_rw [Finset.inf_insert]
    exact cover_inf (m i) (fun _ _ h => Finset.inf_mono_fun fun i _ => m i h) (top i) ih

/-- Refine the test element by precomposing r, so finitely many probes
are bounded on its p-elements. Can be used iteratively. -/
theorem zero_test_bounded {A : Pro C} {I : Type*} [Finite I] {V : I → C}
    (v : ∀ i, Pro.const.obj X ⟶ Pro.const.obj (V i))
    (s : ∀ i, J → Subobject (V i))
    (m : ∀ i, Monotone (s i)) (top : ∀ i, ⨆ j, s i j = ⊤)
    {f : Pro.const.obj X ⟶ A}
    (test : ∀ (T : C) (r : T ⟶ X) (j : J),
      (∀ i x, ap (v i) (pap r x) ∈ asP (s i j)) →
      Pro.const.map r ≫ f = 0) :
    f = 0 := by
  choose g h using fun i => Pro.const.map_surjective (v i)
  let F i j := (s i j).pull (g i)
  have mf i : Monotone (F i) := fun _ _ h => Subobject.pull_mono _ (m i h)
  have tf i : ⨆ j, F i j = ⊤ := by
    rw [show F i = fun j => (s i j).pull (g i) from rfl,
      ← Subobject.pull_iSup_of_monotone (m i), top, Subobject.pull_top]
  let := Fintype.ofFinite I
  apply zero_test_cover _ (cover_fin F mf tf Finset.univ)
  intro j
  apply test _ _ j
  intro i x
  rw [← h,ap_const,← asP_pull]
  exact asP_le.mpr (Finset.inf_le (Finset.mem_univ i)) (arrow_asP _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FM
