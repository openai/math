module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Series.Fresh
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Bank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FM.Biproduct
public import OAI.NumberTheory.BirchSwinnertonDyer.FMSubobject


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

namespace BSD.P3.Global

open SharedCat Filter SharedCat.FM
attribute [local instance] Abelian.hasFiniteBiproducts

variable {I : Type} {R : Type*} [Ring R] {σ : Supports I R}
variable {C : Type*} [Category* C] [Abelian C]
variable {X Y Z : C} {A : Act σ X} {B : Act σ Y}
variable {S : Series σ} {a b : Block I} {t : Stats C}
variable {ι : Type} [Fintype ι]
variable {m i j k : ℤ}

namespace Factor

/-- Projection at a coordinate. -/
def pr (i : ι) : El (arr X ι) →+ El X :=
  (ap (biproduct.π _ i)).toAddMonoidHom

lemma pr_ext {x y : El (arr X ι)} (h : ∀ i, pr i x = pr i y) : x = y :=
  biproduct_ext h

def tp : (ι → El X) →+ El (arr X ι) :=
  (tuple _).toLinearMap.toAddMonoidHom

@[simp] lemma pr_tp (i : ι) (x : ι → El X) : pr i (tp x) = x i :=
  ap_π_tuple ..

@[simp] lemma pr_amap (f : X ⟶ Y) (x : El (arr X ι)) (i : ι) :
    pr i (ap (amap _ f) x) = ap f (pr i x) :=
  ap_π_map (fun _ => f) x i

lemma pr_matrix {κ : Type} [Fintype κ] (f : ι → κ → (X ⟶ Y)) (x : El (arr X ι)) (k : κ) :
    pr k (ap (biproduct.matrix f) x) = ∑ i, ap (f i k) (pr i x) :=
  ap_π_matrix ..

lemma turn {x : El (arr Y ι)} (f : X ⟶ Y)
    (h : ∀ l, ∃ y, ap f y = pr l x) :
    ∃ z, ap (amap _ f) z = x := by
  choose y e using h
  exact ⟨tp y, pr_ext fun l => by simp [e]⟩

lemma compose (f : X ⟶ Y) (g : Y ⟶ Z) (x : El (arr X ι)) :
    ap (amap _ (f ≫ g)) x = ap (amap _ g) (ap (amap _ f) x) :=
  pr_ext fun l => by simp

lemma natural {f : X ⟶ Y} (h : A.Eqv B b.s f) (i j : ℤ) (x) :
    ap (amap _ f) (ap (S.d b A i j) x) =
      ap (S.d b B i j) (ap (amap _ f) x) := by
  rw [← ap_comp, ← ap_comp]
  exact ap_congr (h.natural _) x

lemma square (h : A.Valid b.s) (i j k : ℤ) (x) :
    ap (S.d b A j k) (ap (S.d b A i j) x) = 0 := by
  rw [← ap_comp, S.d_d h, ap_zero]

lemma low (h : i < S.lo b) (x : El (S.term b X i)) : x = 0 := by
  have : IsEmpty (S.index b i) := S.below _ _ h
  exact pr_ext isEmptyElim

lemma through_image (T : Subobject Y) (f : X ⟶ Y) (h : ∀ x, ap f x ∈ T) :
    ∃ g, g ≫ T.arrow = f :=
  ⟨T.factorThru f ((factors_iff _ _).mpr h), by simp⟩

lemma descend (f : X ⟶ Y) [Epi f] (g : X ⟶ Z)
    (h : ∀ x, ap f x = 0 → ap g x = 0) : ∃ i, f ≫ i = g := by
  refine ⟨_, Abelian.comp_epiDesc _ _ ?_⟩
  refine ap_ext fun x => ?_
  rw [ap_comp, ap_zero]
  exact h _ (by rw [← ap_comp, kernel.condition, ap_zero])


/-! ### Signs -/

section
variable {M N : Type*} [AddCommGroup M] [AddCommGroup N]

def alt (i : ℤ) : M →+ M :=
  if i%2 = 0 then .id _ else -AddMonoidHom.id _

lemma alt_eq (i) (x : M) : alt i x = if i%2 = 0 then x else -x := by
  unfold alt; split <;> rfl

@[simp] lemma alt_alt (i) (x : M) : alt i (alt i x) = x := by
  simp only [alt_eq]; split <;> simp

lemma alt_step (h : i+1=j) (x : M) : alt j x = -alt i x := by
  simp only [alt_eq]; split_ifs <;> first | omega | simp

lemma map_alt {F : Type*} [FunLike F M N] [AddMonoidHomClass F M N]
    (f : F) (i : ℤ) (x : M) :
    f (alt i x) = alt i (f x) := by
  simp only [alt_eq]; split <;> simp

lemma ap_alt (i) (f : X ⟶ Y) (x) :
    ap (alt i f) x = alt i (ap f x) := by
  simp only [alt_eq]; split <;> simp

end

end Factor

open Factor
namespace Stats

/-- Torsion-free objects for the torsion class of objects of finite entropy. -/
def Solid (t : Stats C) (Y : C) : Prop :=
  ∀ ⦃X⦄, t.e.Finite X → ∀ f : X ⟶ Y, f = 0

/-- Each object has a finite-entropy subobject with torsion-free quotient. -/
def HasTorsion (t : Stats C) : Prop :=
  ∀ Y, ∃ T : Subobject Y, t.e.Finite T ∧ t.Solid T.quot

lemma Solid.kill (s : t.Solid Z) (h : t.e.Finite Y) (f : X ⟶ Y) [Epi f] (g : X ⟶ Z)
    (ker : ∀ x, ap f x = 0 → ap g x = 0) : g = 0 := by
  obtain ⟨i,e⟩ := descend f g ker
  rw [← e, s h i, comp_zero]

lemma Solid.power (s : t.Solid Y) : t.Solid (arr Y ι) := by
  intro X h f
  exact biproduct.hom_ext _ _ fun i => by rw [zero_comp]; exact s h _

lemma Solid.inv (T : Subobject X) (h : t.e.Finite T) (s : t.Solid T.quot)
    (A : Act σ X) (u) : A.Inv u T :=
  ⟨Eventually.of_forall fun _ => Subobject.mapsTo_iff_zero.mpr (s h _)⟩

lemma Solid.mono (s : t.Solid X) (f : X ⟶ Y) [Mono f]
    (T : Subobject Y) (h : t.e.Finite T) : Mono (f ≫ T.proj) := by
  let U := kernelSubobject (f ≫ T.proj)
  obtain ⟨g,e⟩ := through_image T (U.arrow ≫ f) (fun x => ap_proj_eq_zero.mp (by
    rw [ap_comp, ← ap_comp]
    exact (mem_kernelSubobject ..).mp (arrow_mem U x)))
  have : Mono (g ≫ T.arrow) := by rw [e]; infer_instance
  have : Mono g := mono_of_mono g T.arrow
  rw [FM.mono_iff_injective, injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨z,rfl⟩ := mem_iff.mp (show x ∈ U from (mem_kernelSubobject ..).mpr hx)
  rw [s (h.mono g) U.arrow, ap_zero]

end Stats

namespace Series.Exact

variable [Uncountable I] [S.Bond C]

lemma primitive (ex : S.Exact t.e A) (h : A.Valid b.s)
    (hi : i+1=j) (hk : j+1=k) (x) (hx : ap (S.d b A j k) x = 0) :
    ∃ y, ap (S.d b A i j) y = x := by
  let K := (S.eval b).obj h.obj
  have van : IsZero (K.homology j) :=
    (t.faithful (ex.van j)).of_iso (S.cohIso h j).symm
  rw [← K.exactAt_iff_isZero_homology,
    exactAt_iff_el K i j k (by rw [← hi]; simp) (by rw [← hk]; simp)] at van
  exact van x hx

/-- Descent across a map with acyclic cokernel. -/
lemma split {f : X ⟶ Y} (hf : A.Eqv B b.s f) (h : B.Valid b.s)
    (ex : S.Exact t.e (B.quot (imageSubobject f))) (hk : k+1=i)
    (hi : i+1=j) (x y)
    (hy : ap (S.d b B i j) y = ap (amap _ f) x) :
    ∃ w z, y - ap (S.d b B k i) w = ap (amap _ f) z := by
  let T := imageSubobject f
  have p := hf.image.proj
  obtain ⟨v,hv⟩ := ex.primitive (h.quot hf.image) hk hi
    (ap (amap _ T.proj) y) (by
      rw [← natural p, hy]
      exact pr_ext fun _ => by
        rw [pr_amap, pr_amap, map_zero, ap_proj_eq_zero]
        exact (mem_imageSubobject ..).mpr ⟨_,rfl⟩)
  obtain ⟨w,rfl⟩ := surjective_ap (amap _ T.proj) v
  rw [← natural p] at hv
  have hv' : ap (amap _ T.proj) (y - ap (S.d b B _ _) w) = 0 := by
    rw [map_sub, hv, sub_self]
  obtain ⟨z,hz⟩ := turn (x := y - ap (S.d b B _ _) w) f (fun l =>
    (mem_imageSubobject ..).mp (ap_proj_eq_zero.mp (by rw [← pr_amap, hv', map_zero])))
  exact ⟨w,z,hz.symm⟩

/-- An epi killing the kernel of another epi. -/
lemma descend {D : Act σ Z} {f : X ⟶ Y} [Epi f] (hf : A.Eqv B ∅ f)
    {g : X ⟶ Z} (hg : A.Eqv D ∅ g)
    (ker : ∀ x, ap f x = 0 → ap g x = 0) (surj : Function.Surjective (ap g))
    {μ : Mass C} (ex : S.Exact μ B) : S.Exact μ D := by
  obtain ⟨i,e⟩ := Factor.descend f g ker
  have : Epi (f ≫ i) := by rw [e, FM.epi_iff_surjective]; exact surj
  have : Epi i := epi_of_epi f i
  exact ex.epi (hf.cancel_left (by rw [e]; exact hg))

end Series.Exact

end BSD.P3.Global

end OAI.NumberTheory.BirchSwinnertonDyer
