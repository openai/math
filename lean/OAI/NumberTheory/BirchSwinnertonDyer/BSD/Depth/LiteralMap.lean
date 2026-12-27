module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.LiteralSigma
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Mat.Map

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound
namespace BSD.Depth

universe v u₀
variable {C : Type u₀} [Category.{v} C] [Preadditive C]
  {X Y Z W : DSeq C} {A B D : C}
variable [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]



variable {C' : Type*} [Category* C'] [Preadditive C']
  [∀ a b : C', TopologicalSpace (a ⟶ b)] [IsTopCat C']
  (P : C ⥤ C') [P.Additive]
  {F : Mat X Y} {G : Mat Y Z} {k l : ℤ} {d : ℝ}

namespace Mat

theorem Allows.map {C : Type u₀} [Category.{v} C] [Preadditive C] {X Y : DSeq C}
    [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]
    {C' : Type*} [Category* C'] [Preadditive C']
    [∀ a b : C', TopologicalSpace (a ⟶ b)] [IsTopCat C'] (P : C ⥤ C') [P.Additive]
    {F : Mat X Y} {k l : ℤ} (h : F.Allows k l) : (F.map P).Allows k l :=
  fun y x g => h (y:=y) (x:=x) fun e => g (by simp [e])

theorem Drop.map {C : Type u₀} [Category.{v} C] [Preadditive C] {X Y : DSeq C}
    [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]
    {C' : Type*} [Category* C'] [Preadditive C']
    [∀ a b : C', TopologicalSpace (a ⟶ b)] [IsTopCat C'] (P : C ⥤ C') [P.Additive]
    {F : Mat X Y} {d : ℝ} (h : F.Drop d) : (F.map P).Drop d :=
  fun y x g => h (y:=y) (x:=x) fun e => g (by simp [e])

theorem Literal.map (h : F.Literal) : (F.map P).Literal :=
  ⟨fun k => (h.fwd k).imp fun _ => Allows.map P,
   fun l => (h.bwd l).imp fun _ => Allows.map P⟩

theorem Literal.map_comp {C : Type u₀} [Category.{v} C] [Preadditive C] {X Y Z : DSeq C}
    [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]
    {C' : Type*} [Category* C'] [Preadditive C']
    [∀ a b : C', TopologicalSpace (a ⟶ b)] [IsTopCat C'] (P : C ⥤ C') [P.Additive]
    {F : Mat X Y} {G : Mat Y Z} (h : F.Literal) (h' : G.Literal) :
    (F.comp G).map P = (F.map P).comp (G.map P) := by
  ext i j
  obtain ⟨s,a⟩ := h.vanish h' i j
  simp only [map_apply, comp_apply, ← P.map_comp]
  rw [tsum_eq_sum a, P.map_sum, tsum_eq_sum (s:=s)]
  intro k g
  rw [a k g, P.map_zero]

end Mat

namespace DSeq

def Hom.map (f : X ⟶ Y) : X.map P.obj ⟶ Y.map P.obj :=
  ⟨_, f.literal.map P⟩

abbrev mapFunctor : DSeq C ⥤ DSeq C' where
  obj X := X.map P.obj
  map := Hom.map P
  map_id _ := hom_ext (Mat.map_id P)
  map_comp f g := hom_ext (f.literal.map_comp P g.literal)

instance : (mapFunctor P).Additive where
  map_add := hom_ext (Mat.map_add P _ _)

namespace Hom

@[simp] theorem map_apply (f : X ⟶ Y) (y x) : f.map P y x = P.map (f y x) := rfl

theorem map_injective [P.Faithful] : Function.Injective (map P : (X ⟶ Y) → _) :=
  fun _ _ h => hom_ext' fun y x => P.map_injective (ent_congr h y x)

instance [P.Faithful] : (mapFunctor P).Faithful :=
  ⟨fun h => map_injective P h⟩

@[simp] theorem map_id : map P (𝟙 X) = 𝟙 _ := (mapFunctor P).map_id X

@[simp] theorem map_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).map P = f.map P ≫ g.map P :=
  (mapFunctor P).map_comp f g

@[simp] theorem map_zero : (0 : X ⟶ Y).map P = 0 :=
  (mapFunctor P).map_zero X Y

@[simp] theorem map_add (f g : X ⟶ Y) : (f + g).map P = f.map P + g.map P :=
  (mapFunctor P).map_add

@[simp] theorem map_neg (f : X ⟶ Y) : (-f).map P = -f.map P :=
  (mapFunctor P).map_neg

@[simp] theorem map_sub (f g : X ⟶ Y) : (f - g).map P = f.map P - g.map P :=
  (mapFunctor P).map_sub

@[simp] theorem map_sum {I : Type*} (s : Finset I) (f : I → (X ⟶ Y)) :
    (∑ i ∈ s, f i).map P = ∑ i ∈ s, (f i).map P :=
  _root_.map_sum (mapFunctor P).mapAddHom _ _

theorem Allows.map {f : X ⟶ Y} (h : f.Allows k l) : (f.map P).Allows k l :=
  Mat.Allows.map P h

theorem Drop.map {f : X ⟶ Y} (h : f.Drop d) : (f.map P).Drop d :=
  Mat.Drop.map P h

@[simp] theorem map_coreMap (f : A ⟶ B) : (coreMap f).map P = coreMap (P.map f) := rfl

private theorem map_id_apply {C : Type u₀} [Category.{v} C] [Preadditive C] {X : DSeq C}
    [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]
    {C' : Type*} [Category* C'] [Preadditive C']
    [∀ a b : C', TopologicalSpace (a ⟶ b)] [IsTopCat C'] (P : C ⥤ C') [P.Additive]
    (y x : X.ι) :
    P.map (Mat.id X y x) = Mat.id (X.map P.obj) y x := by
  rw [← Mat.map_apply, Mat.map_id]

@[simp] theorem map_ιCore (x) : (X.ιCore x).map P = (X.map P.obj).ιCore x :=
  by apply hom_ext'; exact fun y _ => map_id_apply P (X:=X) y x

@[simp] theorem map_πCore (y) : (X.πCore y).map P = (X.map P.obj).πCore y :=
  by apply hom_ext'; exact fun _ x => map_id_apply P (X:=X) y x

@[simp] theorem map_diag {S : Shape} {a b : S.ι → C} (f : ∀ i, a i ⟶ b i) :
    (diag f).map P = diag (fun i => P.map (f i)) :=
  hom_ext (Mat.map_diag P f)

@[simp] theorem map_incl (p) : (X.incl p).map P = (X.map P.obj).incl p := by
  apply hom_ext'
  exact fun y x => map_id_apply P (X:=X) y x.1

@[simp] theorem map_proj (p) : (X.proj p).map P = (X.map P.obj).proj p := by
  apply hom_ext'
  exact fun y x => map_id_apply P (X:=X) y.1 x

@[simp] theorem map_mask (p) : (X.mask p).map P = (X.map P.obj).mask p := by
  rw [mask, map_comp, map_incl, map_proj]
  rfl

variable {I : Type} [Finite I] (U : I → DSeq C)

@[simp] theorem map_σι (i) :
    (σι U i).map P = σι (fun j => (U j).map P.obj) i := by
  apply hom_ext'
  exact fun y x => map_id_apply P (X:=sigma U) y ⟨i,x⟩

@[simp] theorem map_σπ (i) :
    (σπ U i).map P = σπ (fun j => (U j).map P.obj) i := by
  apply hom_ext'
  exact fun y x => map_id_apply P (X:=sigma U) ⟨i,y⟩ x

variable {U}

@[simp] theorem map_σdesc (f : ∀ i, U i ⟶ Y) :
    (σdesc f).map P = σdesc (fun i => (f i).map P) := rfl

@[simp] theorem map_σlift (f : ∀ i, X ⟶ U i) :
    (σlift f).map P = σlift (fun i => (f i).map P) := rfl

@[simp] theorem map_sigmaMap {V : I → DSeq C} (f : ∀ i, U i ⟶ V i) :
    (sigmaMap f).map P = sigmaMap (fun i => (f i).map P) := by
  simp [sigmaMap]

end Hom
end DSeq
end BSD.Depth

end OAI.NumberTheory.BirchSwinnertonDyer
