module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FaceMap

/-!
# Cochains on a block of axes

For a diagram indexed by finite subsets, nonempty faces of a block give
a cochain complex by alternating restrictions. We allow a grading offset.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD.SharedCat

variable {ι : Type*}

/-- The inclusion of nonempty faces. -/
def faceIncl (J : Finset ι) : Faces J ⥤ Finset ι :=
  (show Monotone (fun t : Faces J => t.val) from fun _ _ h => h).functor

variable [LinearOrder ι]
variable {C : Type*} [Category* C] [Preadditive C] [HasFiniteBiproducts C]
variable (d : ℤ) {I J K : Finset ι}

/-- Cochains of `D` on `J` in grading `|s| + d`. Use `d = -1` for vertices
in degree zero; use `d = 0` for vertices in degree one (defeq plain simplex). -/
def faceCochain (J : Finset ι) : (Finset ι ⥤ C) ⥤ CochainComplex C ℤ :=
  (Functor.whiskeringLeft ..).obj (faceIncl J) ⋙ ((simplex J).offset d).cochainFunctor

/-- Projection to a smaller block. -/
def faceRes (h : I ⊆ J) : faceCochain (C := C) d J ⟶ faceCochain d I where
  app X := ((simplexFaceMap h).offset d).res (faceIncl J ⋙ X)
  naturality _ _ f :=
    ((simplexFaceMap h).offset d).res_naturality (Functor.whiskerLeft _ f)

@[simp]
lemma faceRes_id : faceRes (C := C) d (I := I) Finset.Subset.rfl = 𝟙 _ :=
  NatTrans.ext (funext fun X =>
    Cell.FaceMap.res_id (d := (simplex I).offset d) (faceIncl I ⋙ X))

lemma faceRes_trans (h : I ⊆ J) (k : J ⊆ K) :
    faceRes (C := C) d (h.trans k) = faceRes d k ≫ faceRes d h :=
  NatTrans.ext (funext fun X =>
    ((simplexFaceMap h).offset d).res_trans ((simplexFaceMap k).offset d) (faceIncl K ⋙ X))

@[reassoc]
lemma faceRes_app_comp (X : Finset ι ⥤ C) (h : I ⊆ J) (k : J ⊆ K) :
    (faceRes d k).app X ≫ (faceRes d h).app X = (faceRes d (h.trans k)).app X := by
  rw [faceRes_trans d h k]; rfl

def faceTower : (Finset ι)ᵒᵖ ⥤ (Finset ι ⥤ C) ⥤ CochainComplex C ℤ where
  obj I := faceCochain d I.unop
  map f := faceRes d (leOfHom f.unop)
  map_id _ := faceRes_id d
  map_comp _ _ := faceRes_trans d _ _

namespace faceCochain

variable (J) (X : Finset ι ⥤ C)

/-- Projection, zero in other degrees. -/
def π (n : ℤ) (s : Faces J) :
    ((faceCochain d J).obj X).X n ⟶ X.obj s.val :=
  ((simplex J).offset d).π (faceIncl J ⋙ X) n s

lemma π_ext {T : C} {n} {f g : T ⟶ ((faceCochain d J).obj X).X n}
    (h : ∀ s : Faces J, (s.val.card:ℤ) + d = n →
      f ≫ π d J X n s = g ≫ π d J X n s) : f = g :=
  ((simplex J).offset d).π_ext (faceIncl J ⋙ X) h

lemma π_zero (n) (s : Faces J) (h : (s.val.card:ℤ) + d ≠ n) :
    π d J X n s = 0 :=
  ((simplex J).offset d).π_zero (faceIncl J ⋙ X) h

def lift {T : C} (n)
    (f : ∀ s : Faces J, (s.val.card:ℤ) + d = n → (T ⟶ X.obj s.val)) :
    T ⟶ ((faceCochain d J).obj X).X n :=
  ((simplex J).offset d).lift (faceIncl J ⋙ X) n f

@[reassoc]
lemma lift_π {T : C} (n)
    (f : ∀ s : Faces J, (s.val.card:ℤ) + d = n → (T ⟶ X.obj s.val))
    (s) (h) : lift d J X n f ≫ π d J X n s = f s h :=
  ((simplex J).offset d).lift_π (faceIncl J ⋙ X) f s h

lemma d_π (n : ℤ) (s : Faces J) :
    ((faceCochain d J).obj X).d n (n+1) ≫ π d J X (n+1) s =
      (simplex J).δ (faceIncl J ⋙ X) (π d J X n) s :=
  ((simplex J).offset d).d_π (faceIncl J ⋙ X) n s

@[reassoc]
lemma map_π {X Y : Finset ι ⥤ C} (f : X ⟶ Y) (n) (s) :
    ((faceCochain d J).map f).f n ≫ π d J Y n s =
      π d J X n s ≫ f.app s.val :=
  ((simplex J).offset d).cochainMap_π (Functor.whiskerLeft _ f) n s

@[reassoc]
lemma faceRes_π {J} (h : I ⊆ J) (n : ℤ) (s : Faces I) :
    ((faceRes d h).app X).f n ≫ π d I X n s =
      π d J X n (simplexFaceMap h s) :=
  ((simplexFaceMap h).offset d).res_π (faceIncl J ⋙ X) n s

/-- Pointwise isomorphism on the nonempty faces suffices. -/
lemma isIso_map {X Y : Finset ι ⥤ C} (f : X ⟶ Y) (h : ∀ s : Faces J, IsIso (f.app s.val)) :
    IsIso ((faceCochain d J).map f) := by
  have : IsIso (Functor.whiskerLeft (faceIncl J) f) :=
    (NatTrans.isIso_iff_isIso_app _).mpr h
  change IsIso (((simplex J).offset d).cochainFunctor.map
    (Functor.whiskerLeft (faceIncl J) f))
  infer_instance

end faceCochain
end BSD.SharedCat

namespace BSD.SharedCat.Cell.FaceMap

/-! Restriction along bijections of cells is invertible. -/

variable {ι κ : Type*} [Preorder ι] [Preorder κ] {c : Cell ι} {d : Cell κ}
  {C : Type*} [Category* C] [Preadditive C]
  (f : FaceMap c d)

lemma isIso_res [c.HasCochain C] [d.HasCochain C]
    (hf : Function.Bijective f) (X : κ ⥤ C) : IsIso (f.res X) := by
  have : ∀ n, IsIso ((f.res X).f n) := by
    intro n
    refine isIso_of_yoneda_map_bijective _ (fun T => ⟨?_,?_⟩)
    · intro x y h
      apply π_ext
      intro j _
      obtain ⟨i,rfl⟩ := hf.surjective j
      erw [← f.res_π X n i, ← Category.assoc, ← Category.assoc y]
      exact congrArg (fun z => z ≫ _) h
    · intro x
      let a : ∀ j, T ⟶ X.obj j := Equiv.piCongrLeft (fun j => T ⟶ X.obj j)
        (Equiv.ofBijective f hf) (fun i => x ≫ c.π _ _ i)
      refine ⟨d.lift X n (fun j _ => a j), ?_⟩
      dsimp only
      apply π_ext
      intro i hi
      erw [Category.assoc, res_π, lift_π _ _ _ _ (by rwa [← f.deg])]
      exact Equiv.piCongrLeft_apply_apply _ (Equiv.ofBijective f hf) _ i
  exact HomologicalComplex.Hom.isIso_of_components _

lemma isIso_totalRes [HasLimitsOfShape (Discrete ι) C] [HasLimitsOfShape (Discrete κ) C]
    (hf : Function.Bijective f) (X : ChDiagram κ C) : IsIso (f.totalRes X) := by
  have : ∀ n, IsIso ((f.totalRes X).f n) := by
    intro n
    refine isIso_of_yoneda_map_bijective _ (fun T => ⟨?_,?_⟩)
    · intro x y h
      apply totalπ_ext
      intro q j _
      obtain ⟨i,rfl⟩ := hf.surjective j
      erw [← f.totalRes_totalπ X n q i, ← Category.assoc, ← Category.assoc y]
      exact congrArg (fun z => z ≫ _) h
    · intro x
      let a : ∀ q j, T ⟶ (X.obj j).X q := fun q =>
        Equiv.piCongrLeft (fun j => T ⟶ (X.obj j).X q)
          (Equiv.ofBijective f hf) (fun i => x ≫ c.totalπ _ _ q i)
      refine ⟨d.totalLift X n (fun q j _ => a q j), ?_⟩
      dsimp only
      apply totalπ_ext
      intro q i hi
      erw [Category.assoc, totalRes_totalπ, totalLift_totalπ _ _ _ _ _ (by rwa [← f.deg])]
      exact Equiv.piCongrLeft_apply_apply _ (Equiv.ofBijective f hf) _ i
  exact HomologicalComplex.Hom.isIso_of_components _

def ofOrderIso (e : ι ≃o κ) (deg : ∀ i, c.deg i = d.deg (e i))
    (inc : ∀ i j, c.inc i j = d.inc (e i) (e j)) : FaceMap c d where
  toFun := e
  mono := e.monotone
  deg := deg
  inc _ := inc _ _
  bij j := by
    refine ⟨fun _ h => e.monotone h, e.injective.injOn, ?_⟩
    intro k hk
    obtain ⟨i,rfl⟩ := e.surjective k
    exact ⟨i,e.le_iff_le.mp hk,rfl⟩

end BSD.SharedCat.Cell.FaceMap

end OAI.NumberTheory.BirchSwinnertonDyer
