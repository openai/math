import OAI.CategoryTheory.DG.DiagramIndexing
import OAI.CategoryTheory.DG.SubsetProbe

/-!
Complementary projections of indexing diagrams induce maps to tensor products of their realizations.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open VertexString
open _root_.CategoryTheory hiding Arrow
open Category MonoidalCategory

universe v v' v'' u u' u''

variable {J : Type u} [Category.{v} J] [HasProjections J]
  {C : Type u''} [Category.{v''} C] [MonoidalCategory C] [SymmetricCategory C]

namespace SubsetProbe

variable {I : Type} [Finite I] (P : SubsetProbe I J) {s a : Set I}

/-- If a projection of the root factors over `s`, the second leg must be the prescribed
projection. -/
theorem proj_factor_univ (f : P.obj s ⟶ P.obj a)
    (h : P.proj (Set.subset_univ a) =
      P.proj (Set.subset_univ s) ≫ f) :
    ∃ e : a ⊆ s, f = P.proj e := by
  have le : a ⊆ s := by
    intro i hi
    let j : (Set.univ : Set I) := ⟨i, trivial⟩

    have z := (P.proj_live (Set.subset_univ a) j).mpr hi
    rw [h] at z
    apply (P.proj_live (Set.subset_univ s) j).mp
    obtain ⟨k, hk⟩ := z
    rw [slotMap_comp] at hk
    cases he : slotMap (P.proj (Set.subset_univ s)) (P.slot Set.univ j) with
    | none => rw [he] at hk; cases hk
    | some y => exact ⟨y,he⟩
  have epi := HasProjections.proj_epi (P.good (Set.subset_univ s))
  exact ⟨le, (cancel_epi (P.proj (Set.subset_univ s))).mp (by rw [P.proj_comp, h])⟩

end SubsetProbe

namespace SplitDiagram

theorem grid (F : SplitDiagram J C)
    {x ab cd ac bd a b c d : J}
    {i : x ⟶ ab} {j : x ⟶ cd}
    {k : x ⟶ ac} {l : x ⟶ bd}
    {ai : ab ⟶ a} {bi : ab ⟶ b}
    {cj : cd ⟶ c} {dj : cd ⟶ d}
    {ak : ac ⟶ a} {ck : ac ⟶ c}
    {bl : bd ⟶ b} {dl : bd ⟶ d}

    (p : Cuts i j) (u : Cuts ai bi) (w : Cuts cj dj)
    (q : Cuts k l) (r : Cuts ak ck) (s : Cuts bl dl)
    (ea : i ≫ ai = k ≫ ak) (eb : i ≫ bi = l ≫ bl)
    (ec : j ≫ cj = k ≫ ck) (ed : j ≫ dj = l ≫ dl) :
    F.split p ≫ (F.split u ⊗ₘ F.split w) ≫ tensorδ _ _ _ _ =
      F.split q ≫ (F.split r ⊗ₘ F.split s) := by
  induction p using SubsetProbe.cutInduction with
  | step I P p =>
    induction u using P.cutCases with
    | step u =>
      induction w using P.cutCases with
      | step w =>
        induction q using P.cutCases with
        | step q =>
          rw [P.proj_comp] at ea eb ec ed
          obtain ⟨_, rfl⟩ := P.proj_factor_univ _ ea
          obtain ⟨_, rfl⟩ := P.proj_factor_univ _ eb
          obtain ⟨_, rfl⟩ := P.proj_factor_univ _ ec
          obtain ⟨_, rfl⟩ := P.proj_factor_univ _ ed

          have r' := (P.cuts_iff _ _).mp r
          have s' := (P.cuts_iff _ _).mp s
          rw [← P.apart F p, ← P.apart F q,
            ← P.apart F u, ← P.apart F w, ← P.apart F r', ← P.apart F s',
            ← assoc, ← (P.subsetDiagram F).decompose_square q r' s' p u w,
            assoc, assoc]
          erw [tensorμ_tensorδ, comp_id]

/-- The cut on blanks is the canonical unit cut. -/
theorem split_units (F : SplitDiagram J C)
    {x y z : J} {p : x ⟶ y} {q : x ⟶ z} (c : Cuts p q)
    (hx : IsEmpty (Slot x)) (hy : IsEmpty (Slot y)) (hz : IsEmpty (Slot z)) :
    F.split c ≫ ((F.unit hy).hom ⊗ₘ (F.unit hz).hom) ≫ (λ_ _).hom =
      (F.unit hx).hom := by
  have e : live q = live (𝟙 x) := Set.ext fun i => (hx.false i).elim
  obtain ⟨rfl, eq⟩ := HasProjections.proj_unique c.snd (Projects.id_mem x) e
  have hq := (comp_id q).symm.trans eq
  rw [tensorHom_def, assoc, F.cons_assoc c hq hy, ← leftUnitor_inv_naturality_assoc,
    Iso.inv_hom_id, comp_id]

end SplitDiagram

variable {V : Type} {A L R : AlgebraDiagram.Indexing V J}
  {s : AlgebraDiagram.Indexing.Unpair A L R} {X : ModuleDiagram.Indexing A}
  {Y : ModuleDiagram.Indexing L} {Z : ModuleDiagram.Indexing R}

def AlgebraDiagram.Indexing.Unpair.realize (s : AlgebraDiagram.Indexing.Unpair A L R)
    (F : SplitDiagram J C) :
    (A.realize F).Hom ((L.realize F).tensor (R.realize F)) where
  app x := F.split (s.cuts x)
  maps := {
    nat {x y} i := F.natural (s.cuts x) (s.cuts y)
      (A.active i) (L.active i) (R.active i)
      (s.nat i).1 (s.nat i).2
    split {x l r} p :=
      F.grid (s.cuts x) (L.cuts p) (R.cuts p)
        (A.cuts p) (s.cuts l) (s.cuts r)
        (s.grid p).1 (s.grid p).2.1 (s.grid p).2.2.1 (s.grid p).2.2.2
    unit v :=
      F.split_units (s.cuts (one v)) (A.blank v) (L.blank v) (R.blank v)
  }

def ModuleDiagram.Indexing.Unpair.realize (t : ModuleDiagram.Indexing.Unpair s X Y Z)
    (F : SplitDiagram J C) :
    ModuleDiagram.Map (s.realize F) (X.realize F) ((Y.realize F).tensor (Z.realize F)) where
  app x := F.split (t.cuts x)
  maps := {
    nat {x y} i := F.natural (t.cuts x) (t.cuts y)
      (X.active i) (Y.active i) (Z.active i)
      (t.nat i).1 (t.nat i).2
    split {x l r} p :=
      F.grid (t.cuts x) (Y.cuts p) (Z.cuts p)
        (X.cuts p) (s.cuts l) (t.cuts r)
        (t.grid p).1 (t.grid p).2.1 (t.grid p).2.2.1 (t.grid p).2.2.2
  }

variable {F G : SplitDiagram J C}

variable {K : Type u'} [Category.{v'} K] [HasProjections K]
  {P : J ⥤ K}

def AlgebraDiagram.Indexing.Unpair.into (s : AlgebraDiagram.Indexing.Unpair A L R)
    (h : PreservesCuts P) :
    AlgebraDiagram.Indexing.Unpair (A.into h) (L.into h) (R.into h) where
  west x := P.map (s.west x)
  east x := P.map (s.east x)
  cuts x := h.cuts (s.cuts x)
  nat i := by
    dsimp only [AlgebraDiagram.Indexing.into]
    simp only [← P.map_comp]
    exact ⟨congrArg P.map (s.nat i).1, congrArg P.map (s.nat i).2⟩
  grid p := by
    obtain ⟨e, f, g, k⟩ := s.grid p
    dsimp only [AlgebraDiagram.Indexing.into]
    simp only [← P.map_comp, e, f, g, k, and_self]

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor
open VertexString

universe v v' u u'

section
variable {J : Type u} [Category.{v} J] {K : Type u'} [Category.{v'} K]
    {x y z : J} {f : x ⟶ y} {g : y ⟶ z}

def IsEqToHom (f : x ⟶ y) := ∃ e : x = y, f = eqToHom e

namespace IsEqToHom

theorem id (x : J) : IsEqToHom (𝟙 x) := ⟨rfl, rfl⟩

theorem of_eq (e : x = y) : IsEqToHom (eqToHom e) := ⟨_, rfl⟩

theorem comp (h : IsEqToHom f) (k : IsEqToHom g) : IsEqToHom (f ≫ g) := by
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨rfl, rfl⟩ := k
  exact ⟨rfl, id_comp _⟩

theorem map (h : IsEqToHom f) (F : J ⥤ K) : IsEqToHom (F.map f) := by
  obtain ⟨rfl, rfl⟩ := h
  rw [eqToHom_refl, F.map_id]
  exact id _

theorem unique {p : x ⟶ y} (h : IsEqToHom f) (k : IsEqToHom p) : f = p := by
  obtain ⟨_, rfl⟩ := h
  obtain ⟨_, rfl⟩ := k
  rfl

theorem iso (h : IsEqToHom f) : IsIso f := by
  obtain ⟨_, rfl⟩ := h
  infer_instance

theorem equal {F G : J ⥤ K} {α : F ⟶ G} (h : ∀ x, IsEqToHom (α.app x)) :
    F = G := by
  choose e he using h
  refine CategoryTheory.Functor.ext e ?_
  intro i j f
  rw [← he, ← Category.assoc, ← α.naturality, Category.assoc,
    he, eqToHom_trans, eqToHom_refl, comp_id]

variable [HasProjections J]

theorem active (h : IsEqToHom f) : Active f := by
  obtain ⟨rfl, rfl⟩ := h
  exact .id x

theorem of_projects (h : Projects f) (a : Active f) : IsEqToHom f := by
  have e : live (𝟙 x) = live f :=
    Set.ext fun i => iff_of_true (Active.id x i) (a i)
  obtain ⟨p, b⟩ := HasProjections.proj_unique (Projects.id_mem _) h e
  rw [id_comp] at b
  exact ⟨p, b.symm⟩

theorem before (h : IsEqToHom f) {w : J} {k : y ⟶ w} (c : Cuts g k) :
    Cuts (f ≫ g) (f ≫ k) := by
  obtain ⟨rfl, rfl⟩ := h
  simpa only [eqToHom_refl, id_comp]

end IsEqToHom
end

namespace AlgebraDiagram.Indexing

variable {J : Type u} [Category.{v} J] [HasProjections J]
  {K : Type u'} [Category.{v'} K] [HasProjections K]
  {V : Type} {A A' L R : AlgebraDiagram.Indexing V J}

def whisker (A : AlgebraDiagram.Indexing V J) {F G : J ⥤ K} (s : PreservesCuts F)
    (t : PreservesCuts G)
    (α : F ⟶ G) (h : ∀ i, Active (α.app i)) :
    Indexing.Map id (A.into s) (A.into t) where
  app x := α.app (A.obj x)
  active _ := h _
  nat i := α.naturality (A.map i)
  fst p := (α.naturality (A.fst p)).symm
  snd p := (α.naturality (A.snd p)).symm

def Unpair.pre (s : Unpair A L R) (a : Indexing.Map id A' A)
    (h : ∀ x, IsEqToHom (a.app x)) :
    Unpair A' L R where
  west x := a.app x ≫ s.west x
  east x := a.app x ≫ s.east x
  cuts x := (h x).before (s.cuts x)
  nat i := by
    have e : A'.map i ≫ a.app _ = a.app _ ≫ A.map i := a.nat i
    rw [← Category.assoc, ← Category.assoc, e]
    simp only [Category.assoc, (s.nat i).1, (s.nat i).2, and_self]

  grid p := by
    have e : a.app _ ≫ A.fst p = A'.fst p ≫ a.app _ := a.fst p
    have k : a.app _ ≫ A.snd p = A'.snd p ≫ a.app _ := a.snd p
    obtain ⟨i, j, l, m⟩ := s.grid p
    simp only [Category.assoc, i, j, l, m, reassoc_of% e, reassoc_of% k, and_self]

end AlgebraDiagram.Indexing

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor
open VertexString

universe v v' u u'
variable {J : Type u} [Category.{v} J] [HasProjections J]
    {K : Type u'} [Category.{v'} K] [HasProjections K]
    {V W Z : Type} {A A' : AlgebraDiagram.Indexing V J}
    {B : AlgebraDiagram.Indexing W J} {C : AlgebraDiagram.Indexing Z J}
    {i : V → W} {j : W → Z}

namespace IsEqToHom

variable {x y z w : J} {f : x ⟶ y} {g : z ⟶ w}
omit [HasProjections J]

def rev (h : IsEqToHom f) : y ⟶ x :=
  eqToHom h.choose.symm

theorem isEqToHom_rev (h : IsEqToHom f) : IsEqToHom h.rev := of_eq _

theorem flipSq (h : IsEqToHom f) (k : IsEqToHom g)
    {a : x ⟶ z} {b : y ⟶ w} (e : a ≫ g = f ≫ b) :
    b ≫ k.rev = h.rev ≫ a := by
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨rfl, rfl⟩ := k
  simp only [eqToHom_refl, comp_id, id_comp] at e
  simp only [rev, eqToHom_refl, comp_id, id_comp, e]

end IsEqToHom

omit [HasProjections J] in
private theorem comp_square_symm {x y z x' y' z' : J} {f : x ⟶ y} {g : y ⟶ z}
    {f' : x' ⟶ y'} {g' : y' ⟶ z'} {p : x ⟶ x'} {q : y ⟶ y'} {r : z ⟶ z'}
    (u : p ≫ f' = f ≫ q) (v : q ≫ g' = g ≫ r) :
    p ≫ (f' ≫ g') = (f ≫ g) ≫ r := by
  rw [← Category.assoc, u, Category.assoc, v, Category.assoc]

namespace AlgebraDiagram.Indexing

def Map.comp (a : Indexing.Map i A B) (b : Indexing.Map j B C) :
    Indexing.Map (j ∘ i) A C where
  app x := a.app x ≫ b.app (x.relabel i)
  active _ := (a.active _).comp (b.active _)
  nat f := comp_square_symm (a.nat f) (b.nat _)
  fst p := (comp_square_symm (a.fst p).symm (b.fst _).symm).symm
  snd p := (comp_square_symm (a.snd p).symm (b.snd _).symm).symm

def Map.rev (a : Indexing.Map id A A') (ha : ∀ x, IsEqToHom (a.app x)) :
    Indexing.Map id A' A where
  app x := (ha x).rev
  active _ := (ha _).isEqToHom_rev.active
  nat f := (ha _).flipSq (ha _) (a.nat f)
  fst p := ((ha _).flipSq (ha _) (a.fst p).symm).symm
  snd p := ((ha _).flipSq (ha _) (a.snd p).symm).symm

end AlgebraDiagram.Indexing

namespace ModuleDiagram.Indexing

variable {X : ModuleDiagram.Indexing A} {Y : ModuleDiagram.Indexing B}
  {Z' : ModuleDiagram.Indexing C}
    {a : AlgebraDiagram.Indexing.Map i A B} {b : AlgebraDiagram.Indexing.Map j B C}

def whisker (X : ModuleDiagram.Indexing A) {F G : J ⥤ K} (s : PreservesCuts F) (t : PreservesCuts G)
    (α : F ⟶ G) (h : ∀ p, Active (α.app p)) :
    Indexing.Map (A.whisker s t α h) (X.into s) (X.into t) where
  app x := α.app (X.obj x)
  active _ := h _
  nat f := α.naturality (X.map f)
  fst p := (α.naturality (X.fst p)).symm
  snd p := (α.naturality (X.snd p)).symm

def Map.comp (u : Indexing.Map a X Y) (v : Indexing.Map b Y Z') :
    Indexing.Map (a.comp b) X Z' where
  app x := u.app x ≫ v.app (x.relabel i)
  active _ := (u.active _).comp (v.active _)
  nat f := comp_square_symm (u.nat f) (v.nat _)
  fst p := (comp_square_symm (u.fst p).symm (v.fst _).symm).symm
  snd p := (comp_square_symm (u.snd p).symm (v.snd _).symm).symm

def Map.rev {a : AlgebraDiagram.Indexing.Map id A A'} (ha : ∀ x, IsEqToHom (a.app x))
    {Y : ModuleDiagram.Indexing A'}
    (u : Indexing.Map a X Y) (hu : ∀ x, IsEqToHom (u.app x)) :
    Indexing.Map (a.rev ha) Y X where
  app x := (hu x).rev
  active _ := (hu _).isEqToHom_rev.active
  nat f := (hu _).flipSq (hu _) (u.nat f)
  fst p := ((hu _).flipSq (ha _) (u.fst p).symm).symm
  snd p := ((hu _).flipSq (hu _) (u.snd p).symm).symm

def Map.adapt (f : Indexing.Map a X Y) {a' : AlgebraDiagram.Indexing.Map i A B}
    (h : ∀ x, a.app x = a'.app x) :
    Indexing.Map a' X Y where
  app := f.app
  active := f.active
  nat := f.nat
  fst p := by rw [← h]; exact f.fst p
  snd := f.snd

end ModuleDiagram.Indexing

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor
open SubstitutionSystem VertexString
universe v v' u u'
variable {J : Type u} [Category.{v} J] [HasProjections J]
    {K : Type u'} [Category.{v'} K] [HasProjections K]
    {V W Z : Type} {A A' : AlgebraDiagram.Indexing V J}
    {B : AlgebraDiagram.Indexing W J} {C : AlgebraDiagram.Indexing Z J}
    {i : V → W} {j : W → Z}

omit [HasProjections J] in
private theorem comp_square {x y z x' y' z' : J} {f : x ⟶ y} {g : y ⟶ z}
    {f' : x' ⟶ y'} {g' : y' ⟶ z'} {p : x ⟶ x'} {q : y ⟶ y'} {r : z ⟶ z'}
    (u : f ≫ q = p ≫ f') (v : g ≫ r = q ≫ g') :
    (f ≫ g) ≫ r = p ≫ (f' ≫ g') := by
  rw [Category.assoc, v, ← Category.assoc, u, Category.assoc]

namespace AlgebraDiagram.Indexing

structure ComparisonData (i : V → W) (A : AlgebraDiagram.Indexing V J)
    (B : AlgebraDiagram.Indexing W J) where
  app (x : VertexString V) : A.obj x ⟶ B.obj (x.relabel i)
  fst {x l r} (p : CutAt x l r) : app x ≫ B.fst (p.relabel i) = A.fst p ≫ app l
  snd {x l r} (p : CutAt x l r) : app x ≫ B.snd (p.relabel i) = A.snd p ≫ app r

def ComparisonData.comp (a : ComparisonData i A B) (b : ComparisonData j B C) :
    ComparisonData (j ∘ i) A C where
  app x := a.app x ≫ b.app (x.relabel i)
  fst p := comp_square (a.fst p) (b.fst (p.relabel i))
  snd p := comp_square (a.snd p) (b.snd (p.relabel i))

def Map.comparisonData (a : Indexing.Map i A B) : ComparisonData i A B := ⟨a.app, a.fst, a.snd⟩

end AlgebraDiagram.Indexing

namespace ModuleDiagram.Indexing

structure ComparisonData (a : AlgebraDiagram.Indexing.ComparisonData i A B)
    (X : ModuleDiagram.Indexing A) (Y : ModuleDiagram.Indexing B) where
  app (x : VertexString V) : X.obj x ⟶ Y.obj (x.relabel i)
  fst {x l r} (p : CutAt x l r) : app x ≫ Y.fst (p.relabel i) = X.fst p ≫ a.app l
  snd {x l r} (p : CutAt x l r) : app x ≫ Y.snd (p.relabel i) = X.snd p ≫ app r

variable {X : ModuleDiagram.Indexing A} {Y : ModuleDiagram.Indexing B}
  {Z' : ModuleDiagram.Indexing C}

def ComparisonData.comp {a : AlgebraDiagram.Indexing.ComparisonData i A B}
    {b : AlgebraDiagram.Indexing.ComparisonData j B C}
    (u : ComparisonData a X Y) (v : ComparisonData b Y Z') :
    ComparisonData (a.comp b) X Z' where
  app x := u.app x ≫ v.app (x.relabel i)
  fst p := comp_square (u.fst p) (v.fst (p.relabel i))
  snd p := comp_square (u.snd p) (v.snd (p.relabel i))

def Map.comparisonData {a : AlgebraDiagram.Indexing.Map i A B} (f : Indexing.Map a X Y) :
    ComparisonData a.comparisonData X Y := ⟨f.app, f.fst, f.snd⟩

end ModuleDiagram.Indexing

variable {D : Type u} [SubstitutionSystem.{v} D]

namespace TermContext

private theorem terms_of_proj {x y z : TermContext D} {f g : x ⟶ y} {p : y ⟶ z}
    (hp : Projects p) (e : f ≫ p = g ≫ p) {i} (hi : i ∈ live p) :
    f.term i = g.term i := by
  obtain ⟨r, _⟩ := hp
  rw [pick_live] at hi
  obtain ⟨j, rfl⟩ := hi
  have h := congrArg (fun k => k.term j) e
  rwa [term_comp, term_comp, pick_term, var_sub, var_sub] at h

theorem ext_cut {x y z z' : TermContext D} {f g : x ⟶ y} {p : y ⟶ z} {q : y ⟶ z'}
    (c : Cuts p q) (e : f ≫ p = g ≫ p) (h : f ≫ q = g ≫ q) :
    f = g := by
  refine TermContext.hom_ext fun i => ?_
  by_cases a : i ∈ live p
  · exact terms_of_proj c.fst e a
  · exact terms_of_proj c.snd h (c.compl.symm ▸ a)

end TermContext

variable {A : AlgebraDiagram.Indexing V (TermContext D)}
  {B : AlgebraDiagram.Indexing W (TermContext D)}

theorem AlgebraDiagram.Indexing.ComparisonData.check (a b : ComparisonData i A B)
    (h : ∀ p q, a.app tune⟦p, q⟧ = b.app tune⟦p, q⟧) (x : VertexString V) :
    a.app x = b.app x := by
  induction x using snocInduction with
  | one v => exact TermContext.hom_ext (fun i' => ((B.blank (i v)).false i').elim)
  | more x v ih =>
    let p := CutAt.lastEdge x v
    apply TermContext.ext_cut (B.cuts (p.relabel i))
    · rw [a.fst p, b.fst p, ih]
    · rw [a.snd p, b.snd p, h]

theorem ModuleDiagram.Indexing.ComparisonData.check
    {a b : AlgebraDiagram.Indexing.ComparisonData i A B}
    {X : ModuleDiagram.Indexing A} {Y : ModuleDiagram.Indexing B} (u : ComparisonData a X Y)
      (v : ComparisonData b X Y)
    (e : ∀ x, a.app x = b.app x)
    (h : ∀ p, u.app (one p) = v.app (one p)) (x : VertexString V) :
    u.app x = v.app x := by
  let p := CutAt.finish x
  apply TermContext.ext_cut (Y.cuts (p.relabel i))
  · rw [u.fst p, v.fst p, e]
  · rw [u.snd p, v.snd p, h]

end

end OAI.CategoryTheory.DG

/-! `IsEqToHom` reindexing on `SplitDiagram` arrows. -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

open MonoidalCategory

universe v v' u u' u'' v''
variable {J : Type u} [Category.{v} J] [HasProjections J]
  {K : Type u'} [Category.{v'} K] [HasProjections K]
  {C : Type u''} [Category.{v''} C] [MonoidalCategory C] [SymmetricCategory C]

namespace SplitDiagram

def identify {P Q : SplitDiagram J C} (e : P = Q) : P ⟶ Q where
  app x := eqToHom (congrArg (fun X => X.obj x) e)
  natural := by subst e; exact Hom.natural (𝟙 P)
  unit := by subst e; exact Hom.unit (𝟙 P)
  split := by subst e; exact Hom.split (𝟙 P)

theorem identify_app {P Q : SplitDiagram J C} (e : P = Q) (x) :
    IsEqToHom ((identify e).app x) := by subst e; exact .id (P.obj x)

variable (P : SplitDiagram J C)

theorem pull_same {F G : K ⥤ J} {s : PreservesCuts F} {t : PreservesCuts G} (e : F = G) :
    s.pullObj P = t.pullObj P := by subst e; rfl

theorem split_of_identity {x y z x' : J} {p : x ⟶ y} {q : x ⟶ z}
    (c : Cuts p q) {f : x' ⟶ x} (h : IsEqToHom f) :
    P.split (h.before c) =
      eqToHom (congrArg P.obj h.choose) ≫ P.split c := by
  obtain ⟨rfl, rfl⟩ := h
  simp only [eqToHom_refl, id_comp]

end SplitDiagram

end

end OAI.CategoryTheory.DG
