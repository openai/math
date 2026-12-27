module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canvas.Augment
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FaceBig.FaceBig

/-!
# Output layer of the port construction

A face diagram with compatible marking columns indexed by a finite
type. Apply the positive simplex (on a block) and adjoin a copy of the
marking object per column.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Canvas
open SharedCat FaceBig

structure Sketch (I : Type) [LinearOrder I] (M : Type)
    (C : Type*) [Category* C] where
  V : Finset I ⥤ C
  base : C
  mark (m : M) (i : I) : base ⟶ V.obj {i}
  level (m i j) (h : i < j) :
    (mark m i ≫ V.map fst : _ ⟶ V.obj {i, j}) = mark m j ≫ V.map snd

namespace Sketch

variable {I : Type} [LinearOrder I] {M : Type} {s t u : Set I}
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {F : C ⥤ D} {G : D ⥤ E}
variable (X : Sketch I M C) {Y : Sketch I M D} {Z : Sketch I M E}

@[ext]
structure Over (Y : Sketch I M D) (F : C ⥤ D) where
  v : X.V ⋙ F ⟶ Y.V
  b : F.obj X.base ⟶ Y.base
  square (m i) : F.map (X.mark m i) ≫ v.app {i} = b ≫ Y.mark m i

attribute [reassoc] Over.square

@[simps]
def identity : X.Over X (𝟭 C) where
  v := X.V.rightUnitor.hom
  b := 𝟙 _
  square := by simp

@[simps]
def Over.comp {X : Sketch I M C} (f : X.Over Y F) (g : Y.Over Z G) :
    X.Over Z (F ⋙ G) where
  v := Functor.whiskerRight f.v G ≫ g.v
  b := G.map f.b ≫ g.b
  square := by
    intro m i
    simp only [Functor.comp_map, NatTrans.comp_app, Functor.whiskerRight_app]
    erw [← G.map_comp_assoc, f.square, G.map_comp_assoc, g.square,
      ← Category.assoc]

variable [Finite M] [Abelian C] [HasProducts.{0} C]

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

def pad := ⨁ fun _ : M => X.base

def slot (m : M) : X.base ⟶ X.pad :=
  biproduct.ι (fun _ => X.base) m

def markLift (s : Set I) (m : M) : X.base ⟶ (co s X.V).X 1 :=
  vertexLift s X.V (fun i _ => X.mark m i)

omit [Finite M] in
@[reassoc]
lemma markLift_ν (s : Set I) (m : M) (i : I) (hi : i ∈ s) :
    X.markLift s m ≫ ν s X.V i hi = X.mark m i :=
  vertexLift_ν ..

def marked (s : Set I) : Marked C where
  K := co s X.V
  positive := (CochainComplex.isStrictlyGE_iff ..).mpr
    fun n hn => below s X.V n (by omega)
  W := X.pad
  col := biproduct.desc (f := fun _ : M => X.base) (X.markLift s)
  cycle := by
    refine biproduct.hom_ext' _ _ fun m => ?_
    erw [biproduct.ι_desc_assoc, comp_zero]
    exact vertexLift_cycle _ _ _ fun i j _ _ => X.level m i j

@[reassoc]
lemma slot_col (s : Set I) (m : M) :
    X.slot m ≫ (X.marked s).col = X.markLift s m :=
  biproduct.ι_desc (f := fun _ : M => X.base) _ _

abbrev chain (s : Set I) := (X.marked s).plus

variable [Abelian D] [HasProducts.{0} D] [F.Additive]

omit [HasProducts.{0} C] [HasProducts.{0} D] in
lemma map_slot_ext {A : D} {f g : F.obj X.pad ⟶ A}
    (h : ∀ m, F.map (X.slot m) ≫ f = F.map (X.slot m) ≫ g) : f = g := by
  erw [← cancel_epi (F.mapBiproduct (fun _ : M => X.base)).inv]
  refine biproduct.hom_ext' _ _ fun m => ?_
  erw [Functor.mapBiproduct_inv, biproduct.ι_desc_assoc, biproduct.ι_desc_assoc]
  exact h m

variable {X} (f : X.Over Y F)

def Over.pad : F.obj X.pad ⟶ Y.pad :=
  (F.mapBiproduct (fun _ : M => X.base)).hom ≫ biproduct.map (fun _ => f.b)

omit [HasProducts.{0} C] [HasProducts.{0} D] in
@[reassoc]
lemma Over.pad_slot (m : M) :
    F.map (X.slot m) ≫ f.pad = f.b ≫ Y.slot m := by
  have hp : F.map (X.slot m) ≫ (F.mapBiproduct (fun _ : M => X.base)).hom =
      biproduct.ι (fun _ : M => F.obj X.base) m := by
    erw [← Iso.eq_comp_inv, Functor.mapBiproduct_inv, biproduct.ι_desc]
    rfl
  unfold Over.pad
  erw [← Category.assoc, hp, biproduct.ι_map]
  rfl

lemma Over.column (h : t ⊆ s) :
    F.map (X.marked s).col ≫ (over F h f.v).f 1 =
      f.pad ≫ (Y.marked t).col := by
  apply X.map_slot_ext
  intro m
  erw [← F.map_comp_assoc, slot_col, Over.pad_slot_assoc, slot_col]
  apply ν_ext
  intro i hi
  erw [Category.assoc, over_ν, ← F.map_comp_assoc, markLift_ν,
    Category.assoc f.b, markLift_ν]
  exact f.square ..

def Over.chain (h : t ⊆ s) :
    (F.mapHomologicalComplex _).obj (X.chain s) ⟶ Y.chain t :=
  Marked.over F (X := X.marked s) (Y := Y.marked t)
    (over F h f.v) f.pad (f.column h)

@[reassoc]
lemma Over.chain_incl (h : t ⊆ s) :
    (F.mapHomologicalComplex _).map (X.marked s).incl ≫ f.chain h =
      over F h f.v ≫ (Y.marked t).incl :=
  Marked.incl_over ..

@[reassoc]
lemma Over.chain_slot (h : t ⊆ s) (m : M) :
    F.map (X.slot m) ≫ (f.chain h).f 0 = f.b ≫ Y.slot m :=
  f.pad_slot m

lemma Over.chain_identity :
    X.identity.chain (Set.Subset.refl s) = 𝟙 (X.chain s) := by
  refine Marked.ext_over (X := X.marked s) (𝟭 C) ?_ ?_
  · apply X.map_slot_ext (F := 𝟭 C)
    intro m
    erw [Over.chain_slot, HomologicalComplex.id_f]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  · erw [Over.chain_incl]
    have : over (𝟭 C) (Set.Subset.refl s) X.identity.v =
        𝟙 (co s X.V) := by
      refine (over_id _ (𝟙 X.V)).trans ?_
      erw [res_id, (functor s).map_id, Category.id_comp]
    erw [this, Category.id_comp, Category.comp_id]
    rfl

lemma Over.chain_nat {F' : C ⥤ D} [F'.Additive] (α : F ⟶ F')
    (g : X.Over Y F') (h : t ⊆ s)
    (hb : α.app X.base ≫ g.b = f.b)
    (hv : ∀ i, α.app (X.V.obj i) ≫ g.v.app i = f.v.app i) :
    (α.mapHomologicalComplex _).app (X.chain s) ≫ g.chain h = f.chain h := by
  refine Marked.ext_over (X := X.marked s) F ?_ ?_
  · apply X.map_slot_ext (F := F)
    intro m
    erw [HomologicalComplex.comp_f, NatTrans.mapHomologicalComplex_app_f,
      α.naturality_assoc, Over.chain_slot, ← Category.assoc, hb, Over.chain_slot]
  · erw [(α.mapHomologicalComplex _).naturality_assoc, Over.chain_incl,
      Over.chain_incl, ← Category.assoc, over_nat F α h f.v g.v hv]

lemma Over.chain_comp [Abelian E] [HasProducts.{0} E] [G.Additive]
    (g : Y.Over Z G) (a : X.Over Z (F ⋙ G)) (h : t ⊆ s) (k : u ⊆ t)
    (hb : G.map f.b ≫ g.b = a.b)
    (hv : ∀ i, G.map (f.v.app i) ≫ g.v.app i = a.v.app i) :
    (G.mapHomologicalComplex _).map (f.chain h) ≫ g.chain k =
      a.chain (k.trans h) := by
  refine Marked.ext_over (X := X.marked s) (F ⋙ G) ?_ ?_
  · apply X.map_slot_ext (F := F ⋙ G)
    intro m
    erw [a.chain_slot, HomologicalComplex.comp_f,
      Functor.mapHomologicalComplex_map_f, Functor.comp_map, ← G.map_comp_assoc,
      f.chain_slot, G.map_comp_assoc, g.chain_slot, ← Category.assoc, hb]
  · change (G.mapHomologicalComplex _).map
      ((F.mapHomologicalComplex _).map (X.marked s).incl) ≫ _ = _
    erw [← (G.mapHomologicalComplex _).map_comp_assoc, Over.chain_incl,
      (G.mapHomologicalComplex _).map_comp_assoc, Over.chain_incl,
      ← Category.assoc, over_comp F G h k f.v g.v a.v hv, a.chain_incl]

lemma Over.chain_iso [PreservesLimitsOfSize.{0, 0} F] (s : Set I)
    (hb : IsIso f.b) (hv : ∀ i : Face s, IsIso (f.v.app i.val)) :
    IsIso (f.chain (Set.Subset.refl s)) := by
  have hv' := isIso_over F f.v hv
  have : IsIso f.pad :=
    inferInstanceAs (IsIso (F.mapBiproduct (fun _ : M => X.base) ≪≫
      biproduct.mapIso (g := fun _ : M => Y.base) (fun _ => @asIso _ _ _ _ f.b hb)).hom)
  unfold Over.chain
  exact @Marked.isIso_over _ _ _ _ _ _ _ _ _ _ _ _ _ hv' this

/-! ## Restriction -/

variable (X)

def shrink (h : t ⊆ s) : X.chain s ⟶ X.chain t :=
  X.identity.chain h

lemma shrink_incl (h : t ⊆ s) :
    (X.marked s).incl ≫ X.shrink h =
      res X.V h ≫ (X.marked t).incl := by
  refine (X.identity.chain_incl h).trans ?_
  erw [over_id h (𝟙 X.V), (functor t).map_id, Category.comp_id]

lemma shrink_zero (h : t ⊆ s) :
    ((X.shrink h).f 0 : X.pad ⟶ X.pad) = 𝟙 _ := by
  change ((X.identity.chain (Set.Subset.refl s)).f 0 : X.pad ⟶ X.pad) = _
  rw [Over.chain_identity]
  rfl

lemma shrink_quasi (h : t ⊆ s) (n : ℤ)
    (hv : QuasiIsoAt (res X.V h) (max 1 n)) :
    QuasiIsoAt (X.shrink h) n := by
  refine Marked.quasi (X := X.marked s) (Y := X.marked t)
    _ _ (X.shrink_incl h) ?_ n hv
  change IsIso ((X.shrink h).f 0 : X.pad ⟶ X.pad)
  rw [shrink_zero]
  exact inferInstanceAs (IsIso (𝟙 X.pad))

@[reassoc]
lemma shrink_chain (h : t ⊆ s) (k : u ⊆ t) :
    (F.mapHomologicalComplex _).map (X.shrink h) ≫ f.chain k =
      f.chain (k.trans h) :=
  X.identity.chain_comp f f h k
    (by simp)
    (by intro i; simp)

@[reassoc]
lemma chain_shrink (h : t ⊆ s) (k : u ⊆ t) :
    f.chain h ≫ Y.shrink k = f.chain (k.trans h) :=
  f.chain_comp Y.identity f h k
    (by simp)
    (by intro i; simp)

@[reassoc]
lemma shrink_comp (h : t ⊆ s) (k : u ⊆ t) :
    X.shrink h ≫ X.shrink k = X.shrink (k.trans h) :=
  chain_shrink _ _ h k

@[simp]
lemma shrink_id (s : Set I) : X.shrink (Set.Subset.refl s) = 𝟙 (X.chain s) :=
  Over.chain_identity

end Sketch
end BSD.P4.Canvas

end OAI.NumberTheory.BirchSwinnertonDyer
