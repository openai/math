module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Parts
public import Mathlib.Algebra.Homology.TotalComplex
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Data.Int.Interval

/-!
# Total of a bounded below bicomplex
Wrappers specialized to cochain indexing around mathlib's `HomologicalComplex₂.total`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Category Limits Preadditive

namespace BSD.SharedCat

abbrev Bichain (C : Type*) [Category* C] [Preadditive C] :=
  HomologicalComplex₂ C (.up ℤ) (.up ℤ)

/-- A bounded below cochain complex. -/
class CochainLower {C : Type*} [Category* C] [HasZeroMorphisms C]
    (X : CochainComplex C ℤ) : Prop where
  bound : ∃ n : ℤ, X.IsStrictlyGE n

/-- A bounded above cochain complex. -/
class CochainUpper {C : Type*} [Category* C] [HasZeroMorphisms C]
    (X : CochainComplex C ℤ) : Prop where
  bound : ∃ n : ℤ, X.IsStrictlyLE n

namespace Bichain

variable {C : Type*} [Category* C] [Preadditive C] (K : Bichain C)

abbrev Ind (n : ℤ) := {x : ℤ × ℤ // x.1 + x.2 = n}

/-- A bicomplex is bounded below if supported in the product of two rays [a,∞), [b,∞). -/
class Lower : Prop where
  bound : ∃ a b : ℤ, ∀ i j, i < a ∨ j < b → IsZero ((K.X i).X j)

class Upper : Prop where
  bound : ∃ a b : ℤ, ∀ i j, a < i ∨ b < j → IsZero ((K.X i).X j)

abbrev family (n : ℤ) (x : Ind n) := (K.X x.1.1).X x.1.2

variable [K.Lower]

lemma sparse (n : ℤ) : Parts.Sparse (K.family n) := by
  obtain ⟨a,b,h⟩ := Lower.bound (K := K)
  refine ⟨(Finset.Icc a (n-b)).image (fun i ↦ ⟨(i,n-i), by dsimp; omega⟩), ?_⟩
  rintro ⟨⟨i,j⟩, h'⟩ hx
  apply h i j
  by_contra! H
  apply hx
  change i+j = n at h'
  exact Finset.mem_image.mpr ⟨i, Finset.mem_Icc.mpr (by omega), Subtype.ext (Prod.ext rfl (show n-i=j by omega))⟩

variable [HasFiniteBiproducts C]

instance : K.HasTotal (.up ℤ) :=
  fun n ↦ (K.sparse n).hasCoproduct

def tot : CochainComplex C ℤ := K.total (.up ℤ)

def parts (n : ℤ) : Parts (K.family n) (K.tot.X n) :=
  letI := (K.sparse n).hasCoproduct
  Parts.coproduct (K.sparse n)

section
variable (i j n : ℤ) (h : i+j=n)

def ι (h : i+j=n) : (K.X i).X j ⟶ K.tot.X n := (K.parts n).ι ⟨(i,j), h⟩

def π (h : i+j=n) : K.tot.X n ⟶ (K.X i).X j := (K.parts n).π ⟨(i,j), h⟩

lemma ι_eq : K.ι i j n h = K.ιTotal (.up ℤ) i j n h := rfl

@[reassoc (attr := simp)]
lemma ι_π : K.ι i j n h ≫ K.π i j n h = 𝟙 _ := (K.parts n).ι_π _

@[reassoc]
lemma ι_π_ne {i' j'} (h' : i'+j'=n) (hne : i ≠ i') :
    K.ι i j n h ≫ K.π i' j' n h' = 0 :=
  (K.parts n).ι_π_ne (fun H ↦ hne (congrArg (fun x ↦ x.1.1) H))

-- Desired ι_d lemma customizable i' j' via facts.
set_option backward.isDefEq.respectTransparency false in
@[reassoc]
lemma ι_d' {i' j' m : ℤ} (hi : i+1=i') (hj : j+1=j') (hm : n+1=m) :
    K.ι i j n h ≫ K.tot.d n m =
      (K.d i i').f j ≫ K.ι i' j m (by omega) +
      (i.negOnePow : ℤ) • ((K.X i).d j j' ≫ K.ι i j' m (by omega)) := by
  unfold tot
  rw [ι_eq, HomologicalComplex₂.total_d, comp_add,
    HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂,
    K.d₁_eq (.up ℤ) hi j m (show i'+j=m by omega),
    K.d₂_eq (.up ℤ) i hj m (show i+j'=m by omega)]
  simp [ι_eq]
  rfl

@[reassoc]
lemma ι_d :
    K.ι i j n h ≫ K.tot.d n (n+1) =
      (K.d i (i+1)).f j ≫ K.ι (i+1) j (n+1) (by omega) +
      (i.negOnePow : ℤ) • ((K.X i).d j (j+1) ≫ K.ι i (j+1) (n+1) (by omega)) :=
  K.ι_d' _ _ _ h rfl rfl rfl

end

lemma ι_ext {A : C} {n : ℤ} {f g : K.tot.X n ⟶ A}
    (h : ∀ i j h, K.ι i j n h ≫ f = K.ι i j n h ≫ g) : f=g :=
  (K.parts n).ι_ext (fun _ ↦ h ..)

lemma π_ext {A : C} {n : ℤ} {f g : A ⟶ K.tot.X n}
    (h : ∀ i j h, f ≫ K.π i j n h = g ≫ K.π i j n h) : f=g :=
  (K.parts n).π_ext (fun _ ↦ h ..)

@[reassoc]
lemma d_π' (i j n : ℤ) (h : i+j=n) {i' j' m : ℤ} (hi : i'+1=i) (hj : j'+1=j) (hm : m+1=n) :
    K.tot.d m n ≫ K.π i j n h =
      K.π i' j m (by omega) ≫ (K.d i' i).f j +
      (i.negOnePow : ℤ) • (K.π i j' m (by omega) ≫ (K.X i).d j' j) := by
  apply ι_ext
  intro x y hxy
  rw [K.ι_d'_assoc _ _ _ hxy rfl rfl hm,add_comp,zsmul_comp,comp_add,comp_zsmul]
  congr 1
  · by_cases hx : x=i'
    · have : y=j := by omega
      subst x y i
      simp
    rw [assoc, K.ι_π_ne _ _ _ _ _ (show x+1≠i by omega), comp_zero, K.ι_π_ne_assoc _ _ _ _ _ hx, zero_comp]
  · by_cases hx : x=i
    · have : y=j' := by omega
      subst x y j
      simp
    rw [assoc, K.ι_π_ne _ _ _ _ _ hx, comp_zero, K.ι_π_ne_assoc _ _ _ _ _ hx, zero_comp,
      smul_zero, smul_zero]

@[reassoc]
lemma d_π (i j n : ℤ) (h : i+j=n) :
    K.tot.d (n-1) n ≫ K.π i j n h =
      K.π (i-1) j (n-1) (by omega) ≫ (K.d (i-1) i).f j +
      (i.negOnePow : ℤ) • (K.π i (j-1) (n-1) (by omega) ≫ (K.X i).d (j-1) j) :=
  K.d_π' _ _ _ h (by omega) (by omega) (by omega)

section
variable {A : C} {n : ℤ}
variable (f : ∀ i j, i+j=n → ((K.X i).X j ⟶ A)) (g : ∀ i j, i+j=n → (A ⟶ (K.X i).X j))

def desc : K.tot.X n ⟶ A := (K.parts n).desc fun x ↦ f _ _ x.2

def lift : A ⟶ K.tot.X n := (K.parts n).lift fun x ↦ g _ _ x.2

@[reassoc (attr := simp)]
lemma ι_desc (i j h) : K.ι i j n h ≫ K.desc f = f i j h := (K.parts n).ι_desc ..

@[reassoc (attr := simp)]
lemma lift_π (i j h) : K.lift g ≫ K.π i j n h = g i j h := (K.parts n).lift_π ..

end

section
variable {K} {L M : Bichain C} [L.Lower] [M.Lower] (f : K ⟶ L) (g : L ⟶ M)

def map : K.tot ⟶ L.tot := HomologicalComplex₂.total.map f (.up ℤ)

@[simp]
lemma map_id : map (𝟙 K) = 𝟙 _ := HomologicalComplex₂.total.map_id ..

@[simp, reassoc]
lemma map_comp : map (f ≫ g) = map f ≫ map g := HomologicalComplex₂.total.map_comp ..

@[simps]
def mapIso (e : K ≅ L) : K.tot ≅ L.tot where
  hom := map e.hom
  inv := map e.inv
  hom_inv_id := by rw [← map_comp, e.hom_inv_id, map_id]
  inv_hom_id := by rw [← map_comp, e.inv_hom_id, map_id]

@[reassoc (attr := simp)]
lemma ι_map (i j n h) :
    K.ι i j n h ≫ (map f).f n = (f.f i).f j ≫ L.ι i j n h :=
  HomologicalComplex₂.ιTotal_map K L f (.up ℤ) i j n h

@[reassoc]
lemma map_π (i j n h) :
    (map f).f n ≫ L.π i j n h = K.π i j n h ≫ (f.f i).f j := by
  apply ι_ext
  intro x y hxy
  by_cases hx : x=i
  · have : y=j := by omega
    subst x y; simp
  rw [ι_map_assoc,L.ι_π_ne _ _ _ _ _ hx,K.ι_π_ne_assoc _ _ _ _ _ hx,comp_zero,zero_comp]

end

instance : CochainLower K.tot := by
  obtain ⟨a,b,h⟩ := Lower.bound (K := K)
  refine ⟨⟨a+b, (CochainComplex.isStrictlyGE_iff ..).mpr (fun n hn ↦ (K.parts n).isZero_iff.mpr ?_)⟩⟩
  rintro ⟨⟨i,j⟩,hij⟩
  exact h i j (by change i+j=n at hij; omega)

instance [K.Upper] : CochainUpper K.tot := by
  obtain ⟨a,b,h⟩ := Upper.bound (K := K)
  refine ⟨⟨a+b, (CochainComplex.isStrictlyLE_iff ..).mpr (fun n hn ↦ (K.parts n).isZero_iff.mpr ?_)⟩⟩
  rintro ⟨⟨i,j⟩,hij⟩
  exact h i j (by change i+j=n at hij; omega)

end Bichain

namespace Bichain

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  (F : C ⥤ D) [F.Additive] (K : Bichain C)

abbrev mapBi : Bichain C ⥤ Bichain D :=
  (F.mapHomologicalComplex _).mapHomologicalComplex _

instance [K.Lower] : Lower ((mapBi F).obj K) := by
  obtain ⟨a,b,h⟩ := Lower.bound (K := K)
  exact ⟨⟨a,b,fun i j hij ↦ F.map_isZero (h i j hij)⟩⟩

instance [K.Upper] : Upper ((mapBi F).obj K) := by
  obtain ⟨a,b,h⟩ := Upper.bound (K := K)
  exact ⟨⟨a,b,fun i j hij ↦ F.map_isZero (h i j hij)⟩⟩

variable [HasFiniteBiproducts C] [HasFiniteBiproducts D] [K.Lower]

def mapTotXIso (n) : ((mapBi F).obj K).tot.X n ≅ F.obj (K.tot.X n) :=
  (((mapBi F).obj K).parts n).diagIso ((K.parts n).map F) (fun _ ↦ Iso.refl _)

set_option backward.isDefEq.respectTransparency false
@[reassoc]
lemma ι_mapTotXIso_hom (i j n h) :
    ((mapBi F).obj K).ι i j n h ≫ (mapTotXIso F K n).hom = F.map (K.ι i j n h) := by
  simp [ι,mapTotXIso]

def mapTotIso : ((mapBi F).obj K).tot ≅ (F.mapHomologicalComplex _).obj K.tot :=
  HomologicalComplex.Hom.isoOfComponents (mapTotXIso F K) (by
    rintro n _ rfl
    apply ι_ext
    intro i j h
    rw [ι_mapTotXIso_hom_assoc, Functor.mapHomologicalComplex_obj_d,
      ← F.map_comp, ι_d, ι_d_assoc, F.map_add, F.map_zsmul, add_comp, zsmul_comp]
    simp only [F.map_comp, assoc, ι_mapTotXIso_hom]
    rfl)

@[reassoc]
lemma ι_mapTotIso_hom (i j n h) :
    ((mapBi F).obj K).ι i j n h ≫ (mapTotIso F K).hom.f n = F.map (K.ι i j n h) :=
  ι_mapTotXIso_hom ..

@[reassoc]
lemma map_ι_mapTotIso_inv (i j n h) :
    F.map (K.ι i j n h) ≫ (mapTotIso F K).inv.f n = ((mapBi F).obj K).ι i j n h := by
  rw [← ι_mapTotIso_hom, assoc]
  rw [← HomologicalComplex.comp_f, Iso.hom_inv_id, HomologicalComplex.id_f, comp_id]

@[reassoc]
lemma mapTotIso_naturality {K L : Bichain C} [K.Lower] [L.Lower] (f : K ⟶ L) :
    map ((mapBi F).map f) ≫ (mapTotIso F L).hom =
      (mapTotIso F K).hom ≫ (F.mapHomologicalComplex _).map (map f) := by
  ext n
  apply ι_ext
  intro i j h
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ι_map_assoc, ι_mapTotIso_hom,
    ι_mapTotIso_hom_assoc]
  change F.map _ ≫ F.map _ = F.map _ ≫ F.map _
  simp only [← F.map_comp, ι_map]

end Bichain

end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
