module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Cone

/-!
# More formulas for cones

Row descriptions and compatibility of canonical isomorphisms.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

universe v v' v'' u u' u''

namespace BSD.Plate

namespace Dia

variable {C : Type u} {C' : Type u'} {C'' : Type u''}
  [Category.{v} C] [Category.{v'} C'] [Category.{v''} C'']
variable {D E K L : Dia C} {k l m n : ℤ}
variable {D' E' K' D'' E'' K'' : Dia C}
  {f : D ⟶ᵈ E} {f' : D' ⟶ᵈ E'} {f'' : D'' ⟶ᵈ E''}

section Rows

variable (f : D ⟶ᵈ E)
variable {J : Type} {X : J → C} {X' : J → C'} (F : C ⥤ C')

namespace Hom

lemma view_inl (j) : f.view.inl j = Word.single ⟨.inl j, 𝟙 _⟩ := rfl

lemma view_inl_seq (m : DMat f.cone.X X) (j) :
    (f.view.inl ≫ₘ m) j = m (.inl j) :=
  DMat.left_seq_apply ..

lemma view_map_inl (j) : (f.view.map F).inl j = Word.single ⟨.inl j, 𝟙 _⟩ := by
  change f.view.inl.map F j = _
  simp [DMat.map_apply, view_inl]
  rfl

lemma view_map_inl_seq (m : DMat (f.cone.map F).X X') (j) :
    ((f.view.map F).inl ≫ₘ m) j = m (.inl j) := by
  simp [DMat.seq_apply, view_map_inl]

lemma mapConeIso_hom_inl (j) :
    (f.mapConeIso F).hom.mat (.inl j) = Word.single ⟨.inl j, 𝟙 _⟩ := by
  rw [← view_map_inl_seq f F (f.mapConeIso F).hom.mat]
  simp [mapConeIso, view_inl]
  rfl

lemma view_inr (j) : f.view.inr j = Word.single ⟨.inr j, 𝟙 _⟩ := rfl

lemma view_inr_seq (m : DMat f.cone.X X) (j) :
    (f.view.inr ≫ₘ m) j = m (.inr j) :=
  DMat.right_seq_apply ..

lemma view_map_inr (j) : (f.view.map F).inr j = Word.single ⟨.inr j, 𝟙 _⟩ := by
  change f.view.inr.map F j = _
  simp [DMat.map_apply, view_inr]
  rfl

lemma view_map_inr_seq (m : DMat (f.cone.map F).X X') (j) :
    ((f.view.map F).inr ≫ₘ m) j = m (.inr j) := by
  simp [DMat.seq_apply, view_map_inr]

lemma mapConeIso_hom_inr (j) :
    (f.mapConeIso F).hom.mat (.inr j) = Word.single ⟨.inr j, 𝟙 _⟩ := by
  rw [← view_map_inr_seq f F (f.mapConeIso F).hom.mat]
  simp [mapConeIso, view_inr]
  rfl

lemma mapConeIso_inv_inl (j) :
    (f.mapConeIso F).inv.mat (.inl j) = Word.single ⟨.inl j, 𝟙 _⟩ := by
  rw [← view_inl_seq (f.map F) (f.mapConeIso F).inv.mat]
  simp [mapConeIso, view_map_inl]
  rfl

lemma mapConeIso_inv_inr (j) :
    (f.mapConeIso F).inv.mat (.inr j) = Word.single ⟨.inr j, 𝟙 _⟩ := by
  rw [← view_inr_seq (f.map F) (f.mapConeIso F).inv.mat]
  simp [mapConeIso, view_map_inr]
  rfl


lemma cone_δ_inl (i) :
    f.cone.δ (.inl i) =
      -((D.δ i).map fun a => ⟨.inl a.1, a.2⟩) +
      (f.mat i).map fun a => ⟨.inr a.1, a.2⟩ := by
  rw [← view_inl_seq f f.cone.δ, f.view.inl_δ]
  simp [DMat.seq_apply, view_inl, view_inr]

lemma cone_δ_inr (i) :
    f.cone.δ (.inr i) = (E.δ i).map fun a => ⟨.inr a.1, a.2⟩ := rfl

lemma cone_desc_inl (x : DMat D.X L.X) (y : E.Hom L k) (deg closed) (i) :
    (f.view.desc x y deg closed).mat (.inl i) = x i := by
  rw [← view_inl_seq f (f.view.desc x y deg closed).mat, f.view.inl_desc]

lemma cone_desc_inr (x : DMat D.X L.X) (y : E.Hom L k) (deg closed) (i) :
    (f.view.desc x y deg closed).mat (.inr i) = y.mat i := by
  rw [← view_inr_seq f (f.view.desc x y deg closed).mat, f.view.inr_desc]

end Hom

variable {f : D ⟶ᵈ E}

lemma coneMap_inl (x : D ⟶ᵈ D') (y : E ⟶ᵈ E') (sq : f ≫ᵈ y = x ≫ᵈ f') (j) :
    (coneMap x y sq).mat (.inl j) =
      (x.mat j).map fun a => ⟨.inl a.1, a.2⟩ := rfl

lemma coneMap_view_inl (x : D ⟶ᵈ D') (y : E ⟶ᵈ E') (sq : f ≫ᵈ y = x ≫ᵈ f') :
    f.view.inl ≫ₘ (coneMap x y sq).mat = x.mat ≫ₘ f'.view.inl := by
  rw [coneMap_eq, ConeView.inl_square]

lemma coneMap_inr (x : D ⟶ᵈ D') (y : E ⟶ᵈ E') (sq : f ≫ᵈ y = x ≫ᵈ f') (j) :
    (coneMap x y sq).mat (.inr j) =
      (y.mat j).map fun a => ⟨.inr a.1, a.2⟩ := rfl

lemma coneMap_view_inr (x : D ⟶ᵈ D') (y : E ⟶ᵈ E') (sq : f ≫ᵈ y = x ≫ᵈ f') :
    f.view.inr ≫ₘ (coneMap x y sq).mat = y.mat ≫ₘ f'.view.inr := by
  rw [coneMap_eq, ConeView.inr_square]

end Rows

section Functor

lemma ConeView.map_map (b : ConeView f K) (F : C ⥤ C') (G : C' ⥤ C'') :
    (b.map F).map G = b.map (F ⋙ G) := rfl

lemma ConeView.map_iso (b : ConeView f K) (c : ConeView f L) (F : C ⥤ C') :
    (b.iso c).map F = (b.map F).iso (c.map F) := by
  apply Iso.ext
  change (b.iso c).hom.map F = _
  simp [hom_iso, map_square]

lemma ConeView.iso_trans (b : ConeView f K) (c : ConeView f L) {K' : Dia C} (d : ConeView f K') :
    (b.iso c).trans (c.iso d) = b.iso d := by
  apply Iso.ext
  simp [hom_iso, square_square]

lemma Hom.mapConeIso_comp (f : D ⟶ᵈ E) (F : C ⥤ C') (G : C' ⥤ C'') :
    ((f.mapConeIso F).map G).trans ((f.map F).mapConeIso G) = f.mapConeIso (F ⋙ G) := by
  unfold mapConeIso
  rw [ConeView.map_iso, ConeView.iso_trans]
  rfl

lemma Hom.ι_mapConeIso (f : D ⟶ᵈ E) (F : C ⥤ C') :
    f.ι.map F ≫ᵈ (f.mapConeIso F).hom = (f.map F).ι :=
  (f.view.map F).ι_iso _

lemma Hom.mapConeIso_π (f : D ⟶ᵈ E) (F : C ⥤ C') :
    (f.map F).π.pre (f.mapConeIso F).hom = f.π.map F :=
  (f.view.map F).iso_π _

lemma map_coneMap (x : D ⟶ᵈ D') (y : E ⟶ᵈ E') (sq : f ≫ᵈ y = x ≫ᵈ f')
    (F : C ⥤ C') :
    (coneMap x y sq).map F ≫ᵈ (f'.mapConeIso F).hom =
      (f.mapConeIso F).hom ≫ᵈ coneMap (x.map F) (y.map F)
        (by rw [← Hom.map_post, ← Hom.map_post, sq]) := by
  simp [coneMap_eq, ConeView.map_square, Hom.mapConeIso,
    ConeView.hom_iso, ConeView.square_square]

lemma ConeView.nat_eq (b : ConeView f K) {F G : C ⥤ C'} (η : F ⟶ G) :
    K.nat η = (b.map F).square (b.map G) (D.nat η) (E.nat η) (naturality₀ f η) := by
  apply (b.map F).hom_ext
  · rw [inl_square]
    exact DMat.naturality b.inl η
  · rw [inr_square]
    exact DMat.naturality b.inr η

lemma Hom.nat_cone (f : D ⟶ᵈ E) {F G : C ⥤ C'} (η : F ⟶ G) :
    f.cone.nat η ≫ᵈ (f.mapConeIso G).hom =
      (f.mapConeIso F).hom ≫ᵈ coneMap (D.nat η) (E.nat η) (naturality₀ f η) := by
  rw [f.view.nat_eq]
  simp [coneMap_eq, mapConeIso, ConeView.hom_iso, ConeView.square_square]

end Functor

@[instance_reducible] def coneIso (x : D.Iso D') (y : E.Iso E')
    (sq : f ≫ᵈ y.hom = x.hom ≫ᵈ f') : f.cone.Iso f'.cone :=
  .quick (coneMap _ _ sq) (coneMap _ _ (ConeView.inv_square x y sq))
    (by rw [coneMap_coneMap]; simp [coneMap_id])
    (by rw [coneMap_coneMap]; simp [coneMap_id])

section Pair

variable {X Y X' Y' : C} {u : X ⟶ Y} {u' : X' ⟶ Y'}

abbrev pairIso (x : X ≅ X') (y : Y ≅ Y') (sq : u ≫ y.hom = x.hom ≫ u') :
    (pair u).Iso (pair u') :=
  coneIso (ofIso x) (ofIso y) (congrArg ofHom sq)

lemma map_pairMap (x : X ⟶ X') (y : Y ⟶ Y') (sq : u ≫ y = x ≫ u') (F : C ⥤ C') :
    (pairMap x y sq).map F ≫ᵈ ((ofHom u').mapConeIso F).hom =
      ((ofHom u).mapConeIso F).hom ≫ᵈ pairMap (u := F.map u) (u' := F.map u')
        (F.map x) (F.map y) (by rw [← F.map_comp, sq, F.map_comp]) :=
  map_coneMap ..

lemma nat_pair (u : X ⟶ Y) {F G : C ⥤ C'} (η : F ⟶ G) :
    (pair u).nat η ≫ᵈ ((ofHom u).mapConeIso G).hom =
      ((ofHom u).mapConeIso F).hom ≫ᵈ pairMap (η.app X) (η.app Y) (η.naturality u) :=
  (ofHom u).nat_cone η

end Pair
end Dia
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
