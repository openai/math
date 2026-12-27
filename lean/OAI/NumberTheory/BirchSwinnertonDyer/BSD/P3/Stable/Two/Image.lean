module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Span.SpanExtend
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Coast
public import OAI.NumberTheory.BirchSwinnertonDyer.MapIso
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.CellParts

/-!
# Closure properties of the essential image
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Two

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits SharedCat _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex

attribute [local instance] Abelian.hasFiniteBiproducts

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
variable (F : A ⥤ B) [F.Additive]

lemma parts_image {ι : Type} [Finite ι] {X : ι → B} {Y : B} (P : Parts X Y)
    (h : ∀ i, F.essImage (X i)) : F.essImage Y := by
  choose Z e using h
  exact ⟨_,⟨((Parts.pi Z).map F).diagIso P (fun i => (e i).some)⟩⟩

lemma cell_image {ι : Type} [Preorder ι] [Finite ι] (c : Cell ι)
    (X : ι ⥤ B) (h : ∀ i, F.essImage (X.obj i)) (k : ℤ) :
    F.essImage ((c.cochain X).X k) :=
  parts_image F (c.parts X k) (fun i => h i.val)

lemma binary_image {X Y : B} (h : F.essImage X) (k : F.essImage Y) :
    F.essImage (X ⊞ Y) := by
  obtain ⟨U,⟨e⟩⟩ := h
  obtain ⟨V,⟨i⟩⟩ := k
  have := preservesBinaryBiproducts_of_preservesBinaryProducts F
  exact ⟨_,⟨F.mapBiprod U V ≪≫ biprod.mapIso e i⟩⟩

variable [F.Full] [F.Faithful]

-- Explicit lift by fullness.
lemma complex_image (X : CochainComplex B ℤ) (h : ∀ n, F.essImage (X.X n)) :
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).essImage X := by
  choose Y e using h
  let i (n) := (e n).some
  let db (m n) := F.preimage ((i m).hom ≫ X.d m n ≫ (i n).inv)
  refine ⟨{ X := Y
            d := db
            shape := fun m n r => F.map_injective (by simp [db,X.shape m n r])
            d_comp_d' := fun _ _ _ _ _ => F.map_injective (by simp [db]) },
    ⟨Hom.isoOfComponents i (fun m n _ => ?_)⟩⟩
  change (i m).hom ≫ _ = F.map (db m n) ≫ _
  simp [db]

variable [PreservesFiniteLimits F] [PreservesFiniteColimits F]

lemma homology_image (X : CochainComplex B ℤ) (h : ∀ n, F.essImage (X.X n)) (k) :
    F.essImage (X.homology k) := by
  obtain ⟨Y,⟨i⟩⟩ := complex_image F X h
  exact ⟨_,⟨(Y.mapHomologyIso F k).symm ≪≫ homologyMapIso i k⟩⟩

lemma fiber_image {ι : Type} [Preorder ι] [Finite ι] (c : Cell ι)
    {X Y : ι ⥤ B} (f : X ⟶ Y) (hx : ∀ i, F.essImage (X.obj i))
    (hy : ∀ i, F.essImage (Y.obj i)) (k) :
    F.essImage ((mappingFiber (c.cochainFunctor.map f)).homology k) :=
  homology_image F _ (fun n =>
    binary_image F (cell_image F c X hx n) (cell_image F c Y hy (n-1))) k

open Stars

omit [Abelian B] [F.Additive] [PreservesFiniteColimits F] in
lemma subdivision_image {ι G : Type} [Group G] {p q : Aster ι G → Prop}
    {b : Base ι G} {ℓ} (h : Stars.Span b p q ℓ)
    {Y : Subtype q ⥤ B} (s : Subdivision Y)
    (start : ∀ a, F.essImage (Y.obj (Stars.widen h.incl a))) :
    ∀ a, F.essImage (Y.obj a) :=
  h.induction _ start fun c k l r m =>
    F.essImage.prop_of_isLimit (s.pullback c k).isLimit (by
      rintro (_|(_|_))
      · exact m
      · exact l
      · exact r)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Two
