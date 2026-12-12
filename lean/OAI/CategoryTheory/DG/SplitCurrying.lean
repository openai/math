import OAI.CategoryTheory.DG.SplitPrismAction

/-!
Split diagrams on a product with slots in the first factor are diagrams of split diagrams indexed by
the second factor.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

universe v u

namespace ProductIndex

open MonoidalCategory _root_.CategoryTheory.Prod SplitDiagram

universe v' v'' u' u''
variable {J : Type u} [Category.{v} J] [HasProjections J]
  {I : Type u'} [Category.{v'} I]
  {C : Type u''} [Category.{v''} C] [MonoidalCategory C] [SymmetricCategory C]

lemma pair_active {x y : J} {i k : I} {f : x ⟶ y}
    (g : i ⟶ k) (hf : Active f) : Active (f ×ₘ g) := hf

private def rowMap {i k : I} (f : i ⟶ k) :
    (preservesSlots_sectL (J := J) i).pull C ⟶ (preservesSlots_sectL k).pull C :=
  (preservesSlots_sectL i).pullNat C (preservesSlots_sectL k).toPreservesCuts {
    app x := 𝟙 x ×ₘ f
    naturality _ _ g := by
      rw [prod_comp, prod_comp]; simp } (fun x => pair_active f (Active.id x))

def slice (X : SplitDiagram (J × I) C) : I ⥤ SplitDiagram J C where
  obj i := (preservesSlots_sectL i).pullObj X
  map f := (rowMap f).app X
  map_id i := SplitDiagram.Hom.ext (funext fun x => X.map_id (x, i))
  map_comp f g := SplitDiagram.Hom.ext (funext fun x => by
    have := X.map_comp (pair_active f (Active.id x)) (pair_active g (Active.id x))
    have e : (𝟙 x ×ₘ f) ≫ (𝟙 x ×ₘ g) = 𝟙 x ×ₘ (f ≫ g) := by
      rw [prod_comp]; simp
    simp only [e] at this
    exact this)

def curry : SplitDiagram (J × I) C ⥤ I ⥤ SplitDiagram J C where
  obj := slice
  map φ := {
    app i := ((preservesSlots_sectL i).pull C).map φ
    naturality _ _ f := (rowMap f).naturality φ |>.symm }
  map_id _ := rfl
  map_comp _ _ := rfl

variable (F : I ⥤ SplitDiagram J C)

private def split {x a b : J × I} {p : x ⟶ a} {q : x ⟶ b}
    (c : Cuts p q) :
    (F.obj x.2).obj x.1 ⟶ (F.obj a.2).obj a.1 ⊗ (F.obj b.2).obj b.1 :=
  cast (by rw [← second_eq c.fst, ← second_eq c.snd])
    ((F.obj x.2).split (first_cuts c))

private lemma first_active {x y : J × I} {f : x ⟶ y} (hf : Active f) :
    Active f.1 := hf

private def cross {x y : J × I} {f : x ⟶ y} (hf : Active f) :
    (F.obj x.2).obj x.1 ⟶ (F.obj y.2).obj y.1 :=
  (F.obj x.2).map (first_active hf) ≫ (F.map f.2).app y.1

def unslice : SplitDiagram (J × I) C where
  obj x := (F.obj x.2).obj x.1
  map := cross F
  map_id x := by simp [cross]
  map_comp {x y z f g} hf hg := by
    change (F.obj x.2).map ((first_active hf).comp (first_active hg)) ≫
      (F.map (f.2 ≫ g.2)).app z.1 = _
    rw [SplitDiagram.map_comp _ (first_active hf) (first_active hg), Functor.map_comp, cross, cross,
        assoc, assoc]
    rw [← (F.map f.2).natural_assoc]
    rfl
  unit {x} hx := (F.obj x.2).unit hx
  unit_natural {x y f} hf hx hy := by
    rw [cross, assoc, (F.map f.2).unit, SplitDiagram.unit_natural]
  split := split F
  natural {x y a b a' b' f l r p q p' q'} cx cy hf hl hr el er := by
    obtain ⟨i, _⟩ := cx.fst
    cases cx.snd
    obtain ⟨k, _⟩ := cy.fst
    cases cy.snd
    have el' : f.2 = l.2 := by simpa using congrArg (fun h => h.2) el
    have er' : f.2 = r.2 := by simpa using congrArg (fun h => h.2) er
    change cross F hf ≫ (F.obj k).split (first_cuts cy) =
      (F.obj i).split (first_cuts cx) ≫ (cross F hl ⊗ₘ cross F hr)
    rw [cross, assoc, (F.map f.2).split,
      (F.obj i).natural_assoc (first_cuts cx) _ _ (first_active hl) (first_active hr)
        (congrArg (fun h => h.1) el) (congrArg (fun h => h.1) er),
      tensorHom_comp_tensorHom, cross, cross, ← el', ← er']

  flip c := by
    obtain ⟨i, _⟩ := c.fst
    cases c.snd
    exact (F.obj i).flip (first_cuts c)
  cons c eq he := by
    obtain ⟨i, _⟩ := c.fst
    exact (F.obj i).cons (first_cuts c) (congrArg (fun h => h.1) eq) he
  coassoc d e f g e₁ e₂ e₃ := by
    obtain ⟨i, _⟩ := f.fst
    cases f.snd
    cases g.fst
    cases g.snd
    cases d.snd
    exact (F.obj i).coassoc (first_cuts d) (first_cuts e) (first_cuts f) (first_cuts g)
      (congrArg (fun h => h.1) e₁) (congrArg (fun h => h.1) e₂) (congrArg (fun h => h.1) e₃)

def uncurry : (I ⥤ SplitDiagram J C) ⥤ SplitDiagram (J × I) C where
  obj := unslice
  map {F G} φ := {
    app x := (φ.app x.2).app x.1
    natural {x y f} hf := by
      change cross F hf ≫ _ = _ ≫ cross G hf
      have e : (F.map f.2).app y.1 ≫ (φ.app y.2).app y.1 =
          (φ.app x.2).app y.1 ≫ (G.map f.2).app y.1 :=
        congrArg (fun h => h.app y.1) (φ.naturality f.2)
      rw [cross, cross, assoc, e, (φ.app x.2).natural_assoc]
    unit {e} he := (φ.app e.2).unit he
    split c := by
      obtain ⟨i, _⟩ := c.fst
      cases c.snd
      exact (φ.app i).split (first_cuts c) }
  map_id _ := rfl
  map_comp _ _ := rfl

lemma unslice_horizontal (i : I) {x y : J} {f : x ⟶ y} (hf : Active f) :
    (unslice F).map (pair_active (𝟙 i) hf) = (F.obj i).map hf := by
  change _ ≫ (F.map (𝟙 i)).app y = _
  rw [F.map_id]
  exact comp_id _

lemma unslice_vertical {i k : I} (g : i ⟶ k) (x : J) :
    (unslice F).map (pair_active g (Active.id x)) = (F.map g).app x := by
  change (F.obj i).map (Active.id x) ≫ _ = _
  rw [SplitDiagram.map_id]
  exact id_comp _

def sliceUnsliceRow (i : I) : (slice (unslice F)).obj i ≅ F.obj i where
  hom := {
    app _ := 𝟙 _
    natural hf := by erw [comp_id, id_comp]; exact unslice_horizontal F i hf
    unit _ := id_comp _
    split _ := by erw [tensorHom_id, id_whiskerRight, id_comp, comp_id]; rfl }
  inv := {
    app _ := 𝟙 _
    natural hf := by erw [comp_id, id_comp]; exact (unslice_horizontal F i hf).symm
    unit _ := id_comp _
    split _ := by erw [tensorHom_id, id_whiskerRight, id_comp, comp_id]; rfl }
  hom_inv_id := SplitDiagram.Hom.ext (funext fun _ => id_comp _)
  inv_hom_id := SplitDiagram.Hom.ext (funext fun _ => id_comp _)

def sliceUnslice : slice (unslice F) ≅ F :=
  NatIso.ofComponents (sliceUnsliceRow F) (fun g => SplitDiagram.Hom.ext (funext fun x => by
    change (unslice F).map (pair_active g (Active.id x)) ≫ 𝟙 _ =
      𝟙 _ ≫ (F.map g).app x
    erw [comp_id, id_comp]
    exact unslice_vertical F g x))

variable (X : SplitDiagram (J × I) C)

lemma unslice_slice_map {x y : J × I} {f : x ⟶ y} (hf : Active f) :
    (unslice (slice X)).map hf = X.map hf := by
  have := X.map_comp (pair_active (𝟙 x.2) (first_active hf))
    (pair_active f.2 (Active.id y.1))
  have e : (f.1 ×ₘ 𝟙 x.2) ≫ (𝟙 y.1 ×ₘ f.2) = f :=
    Prod.hom_ext (comp_id _) (id_comp _)
  simp only [e] at this
  exact this.symm

lemma unslice_slice_split {x a b : J × I} {p : x ⟶ a} {q : x ⟶ b}
    (c : Cuts p q) :
    (unslice (slice X)).split c = X.split c := by
  cases c.fst
  cases c.snd
  rfl

def unsliceSlice : X ≅ unslice (slice X) where
  hom := {
    app _ := 𝟙 _
    natural _ := by erw [comp_id, id_comp]; exact (unslice_slice_map X _).symm
    unit _ := id_comp _
    split c := by
      erw [tensorHom_id, id_whiskerRight, id_comp, comp_id]
      exact unslice_slice_split X c }
  inv := {
    app _ := 𝟙 _
    natural _ := by erw [comp_id, id_comp]; exact unslice_slice_map X _
    unit _ := id_comp _
    split c := by
      erw [tensorHom_id, id_whiskerRight, id_comp, comp_id]
      exact (unslice_slice_split X c).symm }
  hom_inv_id := SplitDiagram.Hom.ext (funext fun _ => id_comp _)
  inv_hom_id := SplitDiagram.Hom.ext (funext fun _ => id_comp _)

def bundle : SplitDiagram (J × I) C ≌ (I ⥤ SplitDiagram J C) where
  functor := curry
  inverse := uncurry
  unitIso := NatIso.ofComponents unsliceSlice
    (fun φ => SplitDiagram.Hom.ext (funext fun x =>
      (comp_id (φ.app x)).trans (id_comp _).symm))
  counitIso := NatIso.ofComponents sliceUnslice
    (fun φ => NatTrans.ext (funext fun i =>
      SplitDiagram.Hom.ext (funext fun x =>
        (comp_id ((φ.app i).app x)).trans (id_comp _).symm)))
  functor_unitIso_comp _ := NatTrans.ext
    (funext fun _ => SplitDiagram.Hom.ext (funext fun _ => id_comp _))

instance : IsEquivalence (curry (J := J) (I := I) (C := C)) :=
  bundle.isEquivalence_functor

instance : IsEquivalence (uncurry (J := J) (I := I) (C := C)) :=
  bundle.isEquivalence_inverse

variable (I)

lemma slice_fst (Y : SplitDiagram J C) :
    slice ((preservesSlots_fst (I := I)).pullObj Y) = (const I).obj Y :=
  Functor.hext (fun _ => rfl) fun _ _ _ =>
    heq_of_eq (SplitDiagram.Hom.ext (funext fun x => Y.map_id x))

end ProductIndex

end

end OAI.CategoryTheory.DG
