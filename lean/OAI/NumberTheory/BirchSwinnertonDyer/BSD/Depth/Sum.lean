module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Biproduct
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.DelayBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Concrete

/-!
# Delay filtration and sums in propagator categories

The whole propagator category has an additive delay filtration. This
is particularly convenient on the full subcategory `DNCat S` with
nonnegative depths (e.g., `EntNCat`), as there is just one endpoint
to keep track of there.

Finite sums can be taken by disjoint union of depth sequences; these
sums are fast and compatible with uniform bounds.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits
open BSD.SharedCat

namespace BSD.Depth
universe w v u₀

variable {C : Type u₀} [Category.{v} C] {R : Type} [AddCommMonoid R] [SemilatticeSup R]
  [Preadditive C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {S : WSys.{w} C R} [S.Law]

lemma DWt.levelId {I : Type w} {u : I → ℝ} {X Y : I → DSeq C} {F : ∀ i, Mat (X i) (Y i)}
    (hX : Format u fun i => (X i).toShape) (hY : Format u fun i => (Y i).toShape)
    (h : ∀ i, (F i).LevelId) :
    DWt S u (fun _ => .basic) (fun _ => 0) (fun _ => 0) F :=
  DWt.of_partial_id hX hY (.const ..) fun i y x =>
    (h i y x).imp_right fun ⟨hd, he⟩ => ⟨by simp [hd], he⟩

namespace DWt

variable {I : Type w} {J : I → Type} [∀ i, Finite (J i)] {X : ∀ i, J i → DSeq C}
  {Y : I → DSeq C} {u w : I → ℝ} {l : I → Label} {r : I → R}

lemma of_inj {F : ∀ i, Mat (DSeq.sigma (X i)) (Y i)}
    (hX : Format u fun i => (DSeq.sigma (X i)).toShape)
    (hY : Format u fun i => (Y i).toShape)
    (hl : Regular u l)
    (h : DWt S (fun p : Sigma J => u p.1) (fun p => l p.1) (fun p => r p.1)
      (fun p => w p.1) (fun p => (Mat.inj (X p.1) p.2).comp (F p.1))) :
    DWt S u l r w F :=
  ⟨hX, hY, hl, (h.entries.reindex fun e : MEntry (fun i => DSeq.sigma (X i)) Y =>
    ⟨⟨e.i,e.x.1⟩,e.x.2,e.y⟩).congr fun _ => Mat.inj_comp_apply ..⟩

lemma of_proj {F : ∀ i, Mat (Y i) (DSeq.sigma (X i))}
    (hY : Format u fun i => (Y i).toShape)
    (hX : Format u fun i => (DSeq.sigma (X i)).toShape)
    (hl : Regular u l)
    (h : DWt S (fun p : Sigma J => u p.1) (fun p => l p.1) (fun p => r p.1)
      (fun p => w p.1) (fun p => (F p.1).comp (Mat.proj (X p.1) p.2))) :
    DWt S u l r w F :=
  ⟨hY, hX, hl, (h.entries.reindex fun e : MEntry Y (fun i => DSeq.sigma (X i)) =>
    ⟨⟨e.i,e.y.1⟩,e.x,e.y.2⟩).congr fun _ => Mat.comp_proj_apply ..⟩

end DWt

lemma Mat.LevelId.dbound {X Y : DSeq C} {F : Mat X Y} (h : F.LevelId) :
    DBound S .basic 0 F :=
  DWt.levelId (.const ..) (.const ..) fun _ => h

lemma WSys.goodLevelId : S.dmat.GoodLevelId :=
  fun h => ⟨_, _, h.dbound⟩

lemma Delayed.levelId {X Y : DCat S} {f : X ⟶ Y} (h : f.mat.LevelId) :
    Delayed 0 f :=
  ⟨_, _, le_rfl, h.dbound⟩

section
variable [IsTopCat C]

namespace DCat

instance : FDel (DCat S) where
  del := Delayed
  mono := Delayed.mono
  zero := Delayed.zero
  neg := Delayed.neg
  add := Delayed.add
  id _ := Delayed.id
  comp := Delayed.comp
  exists_del := MatSystem.Hom.exists_delay

lemma del_iff {X Y : DCat S} {a : ℝ} {f : X ⟶ Y} :
    Del a f ↔ Delayed a f := Iff.rfl

variable {I : Type} [Finite I] (X : I → DCat S)

/-- A fast sum implemented by disjoint union. -/
abbrev sum : FastSum X where
  obj := ⟨DSeq.sigma fun i => (X i).seq⟩
  ι i := ⟨_, WSys.goodLevelId (Mat.levelId_inj (fun j => (X j).seq) i)⟩
  π i := ⟨_, WSys.goodLevelId (Mat.levelId_proj (fun j => (X j).seq) i)⟩
  ι_π_self i := MatSystem.hom_ext (Mat.inj_proj_self (fun j => (X j).seq) i)
  ι_π_ne h := MatSystem.hom_ext (Mat.inj_proj_ne (fun j => (X j).seq) h)
  total := by
    intro _
    apply MatSystem.hom_ext
    rw [MatSystem.mat_sum]
    exact Mat.proj_inj_sum (fun j => (X j).seq)
  ι_del i := Delayed.levelId (Mat.levelId_inj (fun j => (X j).seq) i)
  π_del i := Delayed.levelId (Mat.levelId_proj (fun j => (X j).seq) i)

lemma sum_obj : (sum X).obj.seq = DSeq.sigma (fun i => (X i).seq) := rfl

lemma sum_ι_mat (i) : ((sum X).ι i).mat = Mat.inj (fun j => (X j).seq) i := rfl

lemma sum_π_mat (i) : ((sum X).π i).mat = Mat.proj (fun j => (X j).seq) i := rfl

instance : HasFastSums (DCat S) where
  exists_sum X := ⟨sum X⟩

instance : HasFiniteBiproducts (DCat S) :=
  HasFastSums.hasFiniteBiproducts

/-- Nonnegative depths. -/
def nonneg (S : WSys.{w} C R) [S.Law] : ObjectProperty (DCat S) :=
  fun X => X.toShape.Nonneg

end DCat

/-- The propagator category on nonnegative depths. -/
abbrev DNCat (S : WSys.{w} C R) [S.Law] :=
  (DCat.nonneg S).FullSubcategory

namespace DNCat

lemma nonneg (X : DNCat S) : X.obj.toShape.Nonneg :=
  X.property

instance : FDel (DNCat S) where
  del a f := Del a f.hom
  mono := Del.mono
  zero := Del.zero
  neg := Del.neg
  add := Del.add
  id X := Del.id X.obj
  comp := Del.comp
  exists_del f := exists_del f.hom

lemma del_iff {X Y : DNCat S} {a : ℝ} {f : X ⟶ Y} :
    Del a f ↔ Delayed a f.hom := Iff.rfl

abbrev ι (S : WSys.{w} C R) [S.Law] : DNCat S ⥤ DCat S :=
  (DCat.nonneg S).ι

instance : PreservesDel (ι S) where
  map_del h := h

instance {A : Type*} [Category* A] [Preadditive A] [FDel A]
    (F : A ⥤ DCat S) [PreservesDel F] (hF : ∀ X, DCat.nonneg S (F.obj X)) :
    PreservesDel ((DCat.nonneg S).lift F hF) where
  map_del h := h.map F

variable {I : Type} [Finite I] (X : I → DNCat S)

/-- The same fast sum. -/
abbrev sum : FastSum X :=
  let T := DCat.sum (fun i => (X i).obj)
  { obj := ⟨T.obj, Shape.Nonneg.sigma (fun i => (X i).nonneg)⟩
    ι i := ⟨T.ι i⟩
    π i := ⟨T.π i⟩
    ι_π_self i := ObjectProperty.hom_ext _ (T.ι_π_self i)
    ι_π_ne h := ObjectProperty.hom_ext _ (T.ι_π_ne h)
    total := by
      intro _
      apply (ι S).map_injective
      rw [Functor.map_sum]
      exact T.total
    ι_del := T.ι_del
    π_del := T.π_del }

lemma sum_obj : (sum X).obj.obj = (DCat.sum (fun i => (X i).obj)).obj := rfl

lemma sum_ι_hom (i) : ((sum X).ι i).hom = (DCat.sum (fun i => (X i).obj)).ι i := rfl

lemma sum_π_hom (i) : ((sum X).π i).hom = (DCat.sum (fun i => (X i).obj)).π i := rfl

instance : HasFastSums (DNCat S) where
  exists_sum X := ⟨sum X⟩

instance : HasFiniteBiproducts (DNCat S) :=
  HasFastSums.hasFiniteBiproducts

end DNCat
end

open BSD.P3.Vol in
/-- The entire propagator category on nonnegative depths. -/
abbrev EntNCat (C : Type u₀) [Category.{v} C] [Preadditive C] [CostCat C] :=
  DNCat (entireSys.{0} C)

end BSD.Depth

end OAI.NumberTheory.BirchSwinnertonDyer
