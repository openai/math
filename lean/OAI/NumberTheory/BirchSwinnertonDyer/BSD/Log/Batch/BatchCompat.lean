module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Batch.BatchAdjunction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Relabel

/-! Reindexing compatibility and projection formulas for batch. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Log.Batch

open Proj
variable {I : Type*} {R : I → Type*} [∀ i, Ring (R i)]
  {β : I → Type} [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
variable {C : Control R} {D : Control (spread β R)} (B : Batch β C D)

def inclRep (X : Proj D) := B.colsRep (Rep.id (B.total.obj X))
def projRep (X : Proj D) := B.rowsRep (Rep.id (B.total.obj X))

theorem inclRep_arrow (X : Proj D) : (B.inclRep X).arrow = B.incl X :=
  (B.cols_arrow (Rep.id _)).symm

theorem projRep_arrow (X : Proj D) : (B.projRep X).arrow = B.proj X :=
  (B.rows_arrow (Rep.id _)).symm

section
variable {J : Type*} {p : J → I}
  {C' : Control (fun j => R (p j))}
  {D' : Control (fun q : Σ j, β (p j) => R (p q.1))}
  (B' : Batch (fun j => β (p j)) C' D')
  (r : Reindex C p C') (s : Reindex D (fun q : Σ j, β (p j) => ⟨p q.1,q.2⟩) D')

theorem reindex_total {X Y : Proj D} (f : X ⟶ Y) :
    r.functor.map (B.total.map f) = B'.total.map (s.functor.map f) := by
  induction f using Hom.induction
  rw [total_arrow, Reindex.map_arrow, Reindex.map_arrow, total_arrow]
  rfl

theorem reindex_incl (X : Proj D) :
    s.functor.map (B.incl X) = B'.incl (s.functor.obj X) := by
  rw [← inclRep_arrow, Reindex.map_arrow, ← B'.inclRep_arrow]
  rfl

theorem reindex_proj (X : Proj D) :
    s.functor.map (B.proj X) = B'.proj (s.functor.obj X) := by
  rw [← projRep_arrow, Reindex.map_arrow, ← B'.projRep_arrow]
  rfl

set_option backward.isDefEq.respectTransparency false in
def reindexHom : B.adj.Hom B'.adj r.functor s.functor where
  pull _ := .refl _
  total _ := .refl _
  pull_nat f := by
    erw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp,
      B.reindex.map_map, r.map_map]
  total_nat f := by
    erw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
    exact B.reindex_total B' r s f
  incl X := by
    erw [Iso.refl_hom, Iso.refl_hom, B'.pull.map_id, Category.id_comp, Category.comp_id]
    exact B.reindex_incl B' s X
  proj X := by
    erw [Iso.refl_hom, Iso.refl_hom, B'.pull.map_id, Category.id_comp, Category.id_comp]
    exact (B.reindex_proj B' s X).symm

end

variable {C' A : Control R} {D' A' : Control (spread β R)}
  (B' : Batch β C' D') (r : Reindex A (Sigma.fst (β := β)) A')

section left

variable (K : Kronecker A C C') (L : Kronecker A' D D')

def distribLeft {a : Type} {b : Type} {m : b → Type} :
    (a × (Σ j, m j)) ≃ (Σ j, a × m j) where
  toFun x := ⟨x.2.1,x.1,x.2.2⟩
  invFun y := ⟨y.2.1, y.1, y.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem kron_diag_left {l q : I → Shape} {m n : (Σ i, β i) → Shape}
    (a : MF R l q) (b : MF (spread β R) m n) (i x y) :
    ((a.fan β).kron b).diag R i (distribLeft x) (distribLeft y) =
      a.kron (b.diag R) i x y := by
  rcases x with ⟨_,j,_⟩
  rcases y with ⟨_,k,_⟩
  dsimp [distribLeft]
  by_cases h : j = k
  · subst k
    simp
  · simp [MF.diag_ne _ _ _ _ _ h]

/-- Projection formula moving fixed left tensor factor into a batch. -/
def kronLeft (Y : Proj A) (X : Proj D) :
    Relabel (K.obj Y (B.total.obj X))
      (B'.total.obj (L.obj (r.functor.obj Y) X)) where
  e _ := distribLeft
  natural := kron_diag_left Y.e X.e

@[reassoc] theorem kronLeft_nat {Y Y' : Proj A} {X X' : Proj D}
    (f : Y ⟶ Y') (g : X ⟶ X') :
    K.map f (B.total.map g) ≫ (B.kronLeft B' r K L Y' X').hom =
      (B.kronLeft B' r K L Y X).hom ≫ B'.total.map (L.map (r.functor.map f) g) := by
  induction f using Hom.induction
  induction g using Hom.induction
  rename_i a b
  rw [total_arrow, K.map_arrow, r.map_arrow, L.map_arrow, total_arrow]
  exact Relabel.square _ _ _ _ (kron_diag_left a.mat b.mat)

theorem kronLeft_incl (Y : Proj A) (X : Proj D) :
    L.map (𝟙 (r.functor.obj Y)) (B.incl X) ≫ B'.pull.map (B.kronLeft B' r K L Y X).hom =
      B'.incl (L.obj (r.functor.obj Y) X) := by
  rw [Relabel.pull_hom, ← inclRep_arrow, ← B'.inclRep_arrow, Proj.id_eq, L.map_arrow]
  refine Eq.trans ?_ (Category.id_comp _)
  rw [← Relabel.refl_hom]
  apply Relabel.square
  intro i x y
  exact kron_diag_left Y.e X.e i.1 x ⟨y.1,i.2,y.2⟩

theorem kronLeft_proj (Y : Proj A) (X : Proj D) :
    B'.pull.map (B.kronLeft B' r K L Y X).hom ≫ B'.proj (L.obj (r.functor.obj Y) X) =
      L.map (𝟙 (r.functor.obj Y)) (B.proj X) := by
  rw [Relabel.pull_hom, ← projRep_arrow, ← projRep_arrow, Proj.id_eq, L.map_arrow]
  refine Eq.trans ?_ (Category.comp_id _)
  rw [← Relabel.refl_hom]
  symm
  apply Relabel.square
  intro i x y
  exact kron_diag_left Y.e X.e i.1 ⟨x.1,i.2,x.2⟩ y

set_option backward.isDefEq.respectTransparency false in
def kronLeftHom (Y : Proj A) :
    B.adj.Hom B'.adj (K.functor.obj Y) (L.functor.obj (r.functor.obj Y)) where
  pull _ := .refl _
  total X := (B.kronLeft B' r K L Y X).iso
  pull_nat f := by
    erw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
    simpa only [CategoryTheory.Functor.map_id] using!
      (K.reindex_map L r B.reindex B'.reindex (𝟙 Y) f).symm
  total_nat f := by
    simpa only [CategoryTheory.Functor.map_id] using! B.kronLeft_nat B' r K L (𝟙 Y) f
  incl X := by
    erw [Iso.refl_hom, Category.id_comp]
    exact B.kronLeft_incl B' r K L Y X
  proj X := by
    erw [Iso.refl_hom, Category.id_comp]
    exact B.kronLeft_proj B' r K L Y X

end left

section right

variable (K : Kronecker C A C') (L : Kronecker D A' D')

def distribRight {a : Type} {b : Type} {m : b → Type} :
    ((Σ j, m j) × a) ≃ (Σ j, m j × a) where
  toFun x := ⟨x.1.1,x.1.2,x.2⟩
  invFun y := ⟨⟨y.1,y.2.1⟩, y.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem kron_diag_right {l q : I → Shape} {m n : (Σ i, β i) → Shape}
    (a : MF R l q) (b : MF (spread β R) m n) (i x y) :
    (b.kron (a.fan β)).diag R i (distribRight x) (distribRight y) =
      (b.diag R).kron a i x y := by
  rcases x with ⟨⟨j,_⟩,_⟩
  rcases y with ⟨⟨k,_⟩,_⟩
  dsimp [distribRight]
  by_cases h : j = k
  · subst k
    simp
  · simp [MF.diag_ne _ _ _ _ _ h]

/-- Projection formula moving fixed right tensor factor into a batch. -/
def kronRight (Y : Proj A) (X : Proj D) :
    Relabel (K.obj (B.total.obj X) Y)
      (B'.total.obj (L.obj X (r.functor.obj Y))) where
  e _ := distribRight
  natural := kron_diag_right Y.e X.e

@[reassoc] theorem kronRight_nat {Y Y' : Proj A} {X X' : Proj D}
    (f : Y ⟶ Y') (g : X ⟶ X') :
    K.map (B.total.map g) f ≫ (B.kronRight B' r K L Y' X').hom =
      (B.kronRight B' r K L Y X).hom ≫ B'.total.map (L.map g (r.functor.map f)) := by
  induction f using Hom.induction
  induction g using Hom.induction
  rename_i a b
  rw [total_arrow, K.map_arrow, r.map_arrow, L.map_arrow, total_arrow]
  exact Relabel.square _ _ _ _ (kron_diag_right a.mat b.mat)

theorem kronRight_incl (Y : Proj A) (X : Proj D) :
    L.map (B.incl X) (𝟙 (r.functor.obj Y)) ≫ B'.pull.map (B.kronRight B' r K L Y X).hom =
      B'.incl (L.obj X (r.functor.obj Y)) := by
  rw [Relabel.pull_hom, ← inclRep_arrow, ← B'.inclRep_arrow, Proj.id_eq, L.map_arrow]
  refine Eq.trans ?_ (Category.id_comp _)
  rw [← Relabel.refl_hom]
  apply Relabel.square
  intro i x y
  exact kron_diag_right Y.e X.e i.1 x ⟨⟨i.2,y.1⟩,y.2⟩

theorem kronRight_proj (Y : Proj A) (X : Proj D) :
    B'.pull.map (B.kronRight B' r K L Y X).hom ≫ B'.proj (L.obj X (r.functor.obj Y)) =
      L.map (B.proj X) (𝟙 (r.functor.obj Y)) := by
  rw [Relabel.pull_hom, ← projRep_arrow, ← projRep_arrow, Proj.id_eq, L.map_arrow]
  refine Eq.trans ?_ (Category.comp_id _)
  rw [← Relabel.refl_hom]
  symm
  apply Relabel.square
  intro i x y
  exact kron_diag_right Y.e X.e i.1 ⟨⟨i.2,x.1⟩,x.2⟩ y

set_option backward.isDefEq.respectTransparency false in
def kronRightHom (Y : Proj A) :
    B.adj.Hom B'.adj (K.functor.flip.obj Y) (L.functor.flip.obj (r.functor.obj Y)) where
  pull _ := .refl _
  total X := (B.kronRight B' r K L Y X).iso
  pull_nat f := by
    erw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
    simpa only [CategoryTheory.Functor.map_id] using!
      (K.reindex_map L B.reindex r B'.reindex f (𝟙 Y)).symm
  total_nat f := by
    simpa only [CategoryTheory.Functor.map_id] using! B.kronRight_nat B' r K L (𝟙 Y) f
  incl X := by
    erw [Iso.refl_hom, Category.id_comp]
    exact B.kronRight_incl B' r K L Y X
  proj X := by
    erw [Iso.refl_hom, Category.id_comp]
    exact B.kronRight_proj B' r K L Y X

end right

end BSD.Log.Batch

end OAI.NumberTheory.BirchSwinnertonDyer
