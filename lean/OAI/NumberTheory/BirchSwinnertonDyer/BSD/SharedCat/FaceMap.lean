module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Cochain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cube
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Total

/-!
# Face restrictions

A map of cells bijective on each set of faces (including itself)
induces a restriction map of cochains.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD.SharedCat

namespace Cell

variable {ι κ L : Type*} [Preorder ι] [Preorder κ] [Preorder L]

@[ext]
structure FaceMap (c : Cell ι) (d : Cell κ) where
  toFun : ι → κ
  mono : Monotone toFun
  bij : ∀ j, Set.BijOn toFun (Set.Iic j) (Set.Iic (toFun j))
  deg : ∀ i, c.deg i = d.deg (toFun i)
  inc {i j} : i ≤ j → c.inc i j = d.inc (toFun i) (toFun j)

namespace FaceMap

variable {c : Cell ι} {d : Cell κ} {e : Cell L}

instance : CoeFun (FaceMap c d) (fun _ => ι → κ) := ⟨toFun⟩

def id (c : Cell ι) : FaceMap c c where
  toFun i := i
  mono := monotone_id
  bij _ := Set.bijOn_id _
  deg _ := rfl
  inc _ := rfl

def trans (f : FaceMap c d) (g : FaceMap d e) : FaceMap c e where
  toFun i := g (f i)
  mono := g.mono.comp f.mono
  bij i := (g.bij _).comp (f.bij i)
  deg i := (f.deg i).trans (g.deg _)
  inc h := (f.inc h).trans (g.inc (f.mono h))

@[simp] lemma id_apply (c : Cell ι) (i) : id c i = i := rfl
@[simp] lemma trans_apply (f : FaceMap c d) (g : FaceMap d e) (i) :
    (f.trans g) i = g (f i) := rfl

def lower (c : Cell ι) (s : Set ι) (h : IsLowerSet s) :
    FaceMap (c.restrict s h.ordConnected) c where
  toFun := Subtype.val
  mono := fun _ _ hij => hij
  deg _ := rfl
  inc _ := rfl
  bij j := by
    refine ⟨fun i hi => hi, Subtype.val_injective.injOn, ?_⟩
    intro i hi
    exact ⟨⟨i,h hi j.property⟩, hi, rfl⟩

lemma bijOn_Icc (g : ι → κ) (bij : ∀ j, Set.BijOn g (Set.Iic j) (Set.Iic (g j)))
    (i k) (hik : i ≤ k) : Set.BijOn g (Set.Icc i k) (Set.Icc (g i) (g k)) := by
  refine ⟨fun j h => ⟨(bij j).mapsTo h.1,(bij k).mapsTo h.2⟩,
    (bij k).injOn.mono Set.Icc_subset_Iic_self,?_⟩
  intro y hy
  obtain ⟨j, hj, rfl⟩ := (bij k).surjOn hy.2
  obtain ⟨z, hz, eq⟩ := (bij j).surjOn hy.1
  have zLE : z ≤ k := le_trans hz hj
  obtain rfl : z = i := (bij k).injOn zLE hik eq
  exact ⟨j, ⟨hz,hj⟩, rfl⟩

def ofBij [Finite ι] (d : Cell κ) (g : ι → κ)
    (bij : ∀ j, Set.BijOn g (Set.Iic j) (Set.Iic (g j))) :
    FaceMap (d.localPull g (bijOn_Icc g bij)) d where
  toFun := g
  mono := fun _ _ h => (bij _).mapsTo h
  bij := bij
  deg _ := rfl
  inc h := _root_.ite_eq_left h

variable (f : FaceMap c d)

def offset (k : ℤ) : FaceMap (c.offset k) (d.offset k) where
  toFun := f
  mono := f.mono
  bij := f.bij
  deg i := congrArg (· + k) (f.deg i)
  inc := f.inc

lemma bij_faces (j) : Set.BijOn f (c.faces j) (d.faces (f j)) := by
  have hx (i) (h : i ∈ c.faces j) : i ≤ j := c.le (c.mem_faces.mp h)
  refine ⟨fun i hi => ?_, (f.bij j).injOn.mono (fun i => hx i), ?_⟩
  · exact d.mem_faces.mpr (by rw [←f.inc (hx i hi)]; exact c.mem_faces.mp hi)
  · intro y hy
    have hn := d.mem_faces.mp hy
    obtain ⟨i, hi, rfl⟩ := (f.bij j).surjOn (d.le hn)
    exact ⟨i, c.mem_faces.mpr (by rw [f.inc hi]; exact hn), rfl⟩

def functor : ι ⥤ κ := f.mono.functor

lemma functor_obj (i) : f.functor.obj i = f i := rfl

variable {C : Type*} [Category* C] [Preadditive C]

section
variable (X : κ ⥤ C)

lemma edge {i j} (h : i ≤ j) :
    c.edge (f.functor ⋙ X) i j = d.edge X (f i) (f j) := by
  rw [edge_of_le _ _ h, edge_of_le _ _ (f.mono h), f.inc h]
  rfl

lemma δ {A : C} (x : ∀ i, A ⟶ X.obj i) (j) :
    c.δ (f.functor ⋙ X) (fun i => x (f i)) j = d.δ X x (f j) := by
  obtain ⟨maps,inj,surj⟩ := f.bij_faces j
  refine Finset.sum_bij (fun i hi => f i) (fun i hi => maps hi)
    (fun i hi k hk => inj hi hk) ?_ ?_
  · intro y hy
    obtain ⟨i, hi, rfl⟩ := surj hy
    exact ⟨i,hi,rfl⟩
  · intro i hi
    rw [f.edge X (c.le (c.mem_faces.mp hi))]

variable [c.HasCochain C] [d.HasCochain C]

def resTerm (n : ℤ) : (d.cochain X).X n ⟶ (c.cochain (f.functor ⋙ X)).X n :=
  c.lift _ _ (fun i _ => d.π X n (f i))

lemma resTerm_π (n i) : f.resTerm X n ≫ c.π _ n i = d.π X n (f i) := by
  by_cases h : c.deg i = n
  · exact c.lift_π _ _ _ h
  · rw [π_zero _ _ h, comp_zero, π_zero _ _ (by rwa [← f.deg])]

def res : d.cochain X ⟶ c.cochain (f.functor ⋙ X) where
  f := f.resTerm X
  comm' := by
    rintro n _ rfl
    apply π_ext
    intro i hi
    rw [Category.assoc, d_π, comp_δ, Category.assoc, resTerm_π]
    simp only [resTerm_π]
    exact (f.δ X (d.π X n) i).trans (d.d_π X n (f i)).symm

@[reassoc]
lemma res_π (n i) : (f.res X).f n ≫ c.π _ n i = d.π X n (f i) := f.resTerm_π X n i

lemma res_naturality {X Y : κ ⥤ C} (a : X ⟶ Y) :
    d.cochainMap a ≫ f.res Y =
      f.res X ≫ c.cochainMap (Functor.whiskerLeft f.functor a) := by
  ext n
  apply π_ext
  intro i hi
  simp only [HomologicalComplex.comp_f, Category.assoc, res_π, cochainMap_π,
    res_π_assoc]
  rfl

lemma res_id : (id d).res X = 𝟙 (d.cochain X) := by
  ext n
  apply π_ext
  intro i hi
  rw [res_π]
  exact (Category.id_comp _).symm

lemma res_trans [e.HasCochain C] (g : FaceMap d e) (Y : L ⥤ C) :
    (f.trans g).res Y = g.res Y ≫ f.res (g.functor ⋙ Y) := by
  ext n
  apply π_ext
  intro i hi
  erw [res_π, HomologicalComplex.comp_f, Category.assoc]
  erw [f.res_π, g.res_π]
  rfl

end

section
variable (X : ChDiagram κ C)

lemma Δ {A : C} (x : ∀ q i, A ⟶ (X.obj i).X q) (q j) :
    c.Δ (f.functor ⋙ X) (fun q i => x q (f i)) q j = d.Δ X x q (f j) := by
  unfold Cell.Δ
  rw [f.deg]
  exact congrArg (· + _) (f.δ (X ⋙ HomologicalComplex.eval C _ q) (x q) j)

variable [HasLimitsOfShape (Discrete ι) C] [HasLimitsOfShape (Discrete κ) C]

def totalResTerm (n : ℤ) : (d.total X).X n ⟶ (c.total (f.functor ⋙ X)).X n :=
  c.totalLift _ _ (fun q i _ => d.totalπ X n q (f i))

lemma totalResTerm_totalπ (n q i) :
    f.totalResTerm X n ≫ c.totalπ _ n q i = d.totalπ X n q (f i) := by
  by_cases h : n - c.deg i = q
  · exact c.totalLift_totalπ _ _ _ _ h
  · rw [totalπ_zero _ _ h, comp_zero, totalπ_zero _ _ (by rwa [← f.deg])]

def totalRes : d.total X ⟶ c.total (f.functor ⋙ X) where
  f := f.totalResTerm X
  comm' := by
    rintro n _ rfl
    apply totalπ_ext
    intro q i hi
    rw [Category.assoc, d_totalπ, comp_Δ, Category.assoc, totalResTerm_totalπ]
    simp only [totalResTerm_totalπ]
    exact (f.Δ X (d.totalπ X n) q i).trans (d.d_totalπ X n q (f i)).symm

@[reassoc]
lemma totalRes_totalπ (n q i) :
    (f.totalRes X).f n ≫ c.totalπ _ n q i = d.totalπ X n q (f i) :=
  f.totalResTerm_totalπ X n q i

lemma totalRes_naturality {X Y : ChDiagram κ C} (a : X ⟶ Y) :
    d.totalMap a ≫ f.totalRes Y =
      f.totalRes X ≫ c.totalMap (Functor.whiskerLeft f.functor a) := by
  ext n
  apply totalπ_ext
  intro q i hi
  simp only [HomologicalComplex.comp_f, Category.assoc, totalRes_totalπ, totalMap_totalπ,
    totalRes_totalπ_assoc]
  rfl

lemma totalRes_id : (id d).totalRes X = 𝟙 (d.total X) := by
  ext n
  apply totalπ_ext
  intro q i hi
  rw [totalRes_totalπ]
  exact (Category.id_comp _).symm

lemma totalRes_trans [HasLimitsOfShape (Discrete L) C] (g : FaceMap d e) (Y : ChDiagram L C) :
    (f.trans g).totalRes Y = g.totalRes Y ≫ f.totalRes (g.functor ⋙ Y) := by
  ext n
  apply totalπ_ext
  intro q i hi
  erw [totalRes_totalπ, HomologicalComplex.comp_f, Category.assoc, f.totalRes_totalπ,
    g.totalRes_totalπ]
  rfl

end

end FaceMap
end Cell

section
variable {ι : Type*} [LinearOrder ι] {s t u : Finset ι}

def simplexFaceMap (h : s ⊆ t) : Cell.FaceMap (simplex s) (simplex t) where
  toFun i := ⟨i.val, i.property.1.trans h, i.property.2⟩
  mono := fun _ _ le => le
  deg _ := rfl
  inc _ := rfl
  bij j := by
    refine ⟨fun i hi => hi,
      fun i _ k _ eq => Subtype.ext (congrArg (fun z : Faces t => z.1) eq), ?_⟩
    intro i hi
    exact ⟨⟨i.val, le_trans hi j.property.1, i.property.2⟩, hi, rfl⟩

@[simp] lemma simplexFaceMap_val (h : s ⊆ t) (i) :
    ((simplexFaceMap h) i).val = i.val := rfl

lemma simplexFaceMap_id :
    simplexFaceMap (s := s) Finset.Subset.rfl = Cell.FaceMap.id (simplex s) := rfl

lemma simplexFaceMap_trans (h : s ⊆ t) (k : t ⊆ u) :
    simplexFaceMap (h.trans k) = (simplexFaceMap h).trans (simplexFaceMap k) := rfl

end

end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
