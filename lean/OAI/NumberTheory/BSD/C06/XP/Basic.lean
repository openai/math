module

public import OAI.NumberTheory.BSD.C06.XP.Geometry
public import OAI.NumberTheory.BSD.Cat.Sq
import OAI.NumberTheory.BSD.C06.Lex.Basic
import OAI.NumberTheory.BSD.Cat.NaryBasic

/-!
# Basic external product witness API

No assumptions on geometry.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.LexMod

open ShaFiniteness Stage AG

variable {C : Stage}

private theorem diag_sq {X Y X' Y' : C.Obj} (e : X ≅ₒ X') (d : Y ≅ₒ Y')
    (f : X' ⟶ₒ Y') (g : X ⟶ₒ Y) :
    Sq e.hom d.hom g f ↔ g = d.symm.hom ∘ₒ f ∘ₒ e.hom := by
  constructor
  · intro h
    rw [← h.w]
    exact Obj.Hom.ext fun _ => (d.symm_apply_apply _).symm
  · rintro rfl
    exact Sq.of_apply fun _ => d.apply_symm_apply _

private theorem diag_sq_iso {X Y X' Y' : C.Obj} (h : X ≅ₒ Y) (e : X ≅ₒ X') (f : X' ≅ₒ Y') :
    Sq e.hom (h.symm.trans (e.trans f)).hom h.hom f.hom := by
  refine Sq.of_apply fun a => ?_
  change f (e (h.symm (h a))) = _
  rw [h.symm_apply_apply]
  rfl

variable [C.Tensor]

namespace XP

variable {T : LexChart} {H H' H'' : LexMod T C}
variable {ι : Type} [Finite ι] {S : ι → LexChart} {p : ∀ i, AG.Hom T.X (S i).X}
variable {F F' F'' : ∀ i, LexMod (S i) C}
variable (x : XP p F H) (y : XP p F' H') (z : XP p F'' H'')
variable (f : ∀ i, (F i).Hom (F' i))

theorem naturality_sq (U U' : ∀ i, (S i).Obj)
    (a : ∀ i, (U i).vb ⟶ᵥ (U' i).vb) :
    Sq (x.iso U).hom (x.iso U').hom (H.hom (splitHom p a))
      (Obj.Hom.tensor fun i => (F i).map (U i) (U' i) (a i)) :=
  ⟨x.naturality U U' a⟩

/-- External product of maps, evaluated on a split bundle. -/
def mapApp (U : ∀ i, (S i).Obj) :
    H.on (splitVB p fun i => (U i).vb) ⟶ₒ
      H'.on (splitVB p fun i => (U i).vb) :=
  (y.iso U).symm.hom ∘ₒ (Obj.Hom.tensor fun i => (f i).app (U i)) ∘ₒ (x.iso U).hom

theorem mapApp_sq (U : ∀ i, (S i).Obj) :
    Sq (x.iso U).hom (y.iso U).hom (x.mapApp y f U)
      (Obj.Hom.tensor fun i => (f i).app (U i)) :=
  (diag_sq ..).mpr rfl

theorem isMap_iff (h : H.Hom H') :
    x.IsMap y f h ↔ ∀ U, h.on _ = x.mapApp y f U :=
  ⟨fun w U => (diag_sq ..).mp ⟨w U⟩,
    fun w U => ((diag_sq ..).mpr (w U)).w⟩

theorem mapApp_naturality (U U' : ∀ i, (S i).Obj)
    (a : ∀ i, (U i).vb ⟶ᵥ (U' i).vb) :
    Sq (x.mapApp y f U) (x.mapApp y f U')
      (H.hom (splitHom p a)) (H'.hom (splitHom p a)) :=
  (x.naturality_sq U U' a).vert
    ((Sq.tensor fun i => ⟨(f i).naturality ..⟩).vert (y.naturality_sq U U' a).vinv)

theorem isMap_id : x.IsMap x (fun i => (F i).id) H.id := by
  intro U
  simp only [id_app, Obj.tensor_id]
  rfl

/-- Transport an XP structure along input and output isomorphisms. -/
def congr (e : ∀ i, (F i).Iso (F' i)) (h : H.Iso H') : XP p F' H' where
  iso U :=
    (h.on _).symm.trans ((x.iso U).trans (Obj.Iso.tensor fun i => (e i).app (U i)))
  naturality U U' a := by
    exact ((Sq.vinv ⟨h.naturality_hom _⟩).vert ((x.naturality_sq U U' a).vert
      (Sq.tensor fun i => ⟨(e i).naturality ..⟩))).w

theorem congr_iso (e : ∀ i, (F i).Iso (F' i)) (h : H.Iso H') (U : ∀ i, (S i).Obj) :
    (x.congr e h).iso U =
      (h.on _).symm.trans ((x.iso U).trans (Obj.Iso.tensor fun i => (e i).app (U i))) := rfl

theorem isMap_congr (e : ∀ i, (F i).Iso (F' i)) (h : H.Iso H') :
    x.IsMap (x.congr e h) (fun i => (e i).hom) h.hom :=
  fun U => (diag_sq_iso (h.on _) (x.iso U) (Obj.Iso.tensor fun i => (e i).app (U i))).w

variable {x y z} {f} {h : H.Hom H'}

theorem IsMap.sq (w : x.IsMap y f h) (U : ∀ i, (S i).Obj) :
    Sq (x.iso U).hom (y.iso U).hom (h.on _) (Obj.Hom.tensor fun i => (f i).app (U i)) :=
  ⟨w U⟩

theorem IsMap.app (w : x.IsMap y f h) (U : ∀ i, (S i).Obj) :
    h.on (splitVB p fun i => (U i).vb) = x.mapApp y f U :=
  (isMap_iff ..).mp w U

theorem IsMap.comp {f' : ∀ i, (F' i).Hom (F'' i)} {h' : H'.Hom H''}
    (w' : y.IsMap z f' h') (w : x.IsMap y f h) :
    x.IsMap z (fun i => (f' i).comp (f i)) (h'.comp h) := by
  intro U
  simp only [Hom.comp_app, Obj.Hom.tensor_comp]
  exact ((w.sq U).horiz (w'.sq U)).w

theorem isMap_id_iff {x y : XP p F H} :
    x.IsMap y (fun i => (F i).id) H.id ↔ x = y := by
  refine ⟨fun w => ext ?_, fun h => h ▸ y.isMap_id⟩
  intro U
  have t := w U
  simp only [id_app, Obj.tensor_id] at t
  exact Obj.Iso.ext fun a => DFunLike.congr_fun t.symm a

theorem IsMap.symm {e : ∀ i, (F i).Iso (F' i)} {h : H.Iso H'}
    (w : x.IsMap y (fun i => (e i).hom) h.hom) :
    y.IsMap x (fun i => (e i).symm.hom) h.symm.hom := by
  intro U
  have s : Sq (x.iso U).hom (y.iso U).hom (h.on _).hom (Obj.Iso.tensor fun i => (e i).app (U i)).hom :=
    w.sq U
  have t := s.hinv
  rw [Obj.Iso.tensor_symm] at t
  exact t.w

variable (x y)

theorem congr_eq_iff (e : ∀ i, (F i).Iso (F' i)) (h : H.Iso H') :
    x.congr e h = y ↔ x.IsMap y (fun i => (e i).hom) h.hom := by
  constructor
  · rintro rfl
    exact x.isMap_congr e h
  · intro w
    refine ext fun U => Obj.Iso.ext fun a => ?_
    obtain ⟨b, rfl⟩ := (h.on _).surjective a
    exact DFunLike.congr_fun ((x.isMap_congr e h U).trans (w U).symm) b

end XP

namespace XP₂

variable {T : LexChart} {H H' H'' : LexMod T C}
variable {S R : LexChart} {p : AG.Hom T.X S.X} {q : AG.Hom T.X R.X}
variable {F F' F'' : LexMod S C} {G G' G'' : LexMod R C}
variable (x : XP₂ p q F G H) (y : XP₂ p q F' G' H') (z : XP₂ p q F'' G'' H'')
variable (f : F.Hom F') (g : G.Hom G')

theorem naturality_sq (U U' : S.Obj) (V V' : R.Obj)
    (a : U.vb ⟶ᵥ U'.vb) (b : V.vb ⟶ᵥ V'.vb) :
    Sq (x.iso U V).hom (x.iso U' V').hom (H.hom (splitHom₂ p q a b))
      (F.map U U' a ⊗ₕ G.map V V' b) :=
  ⟨x.naturality U U' V V' a b⟩

/-- External product of maps, evaluated on a split bundle. -/
def mapApp (U : S.Obj) (V : R.Obj) :
    H.on (splitVB₂ p q U.vb V.vb) ⟶ₒ
      H'.on (splitVB₂ p q U.vb V.vb) :=
  (y.iso U V).symm.hom ∘ₒ (f.app U ⊗ₕ g.app V) ∘ₒ (x.iso U V).hom

theorem mapApp_sq (U : S.Obj) (V : R.Obj) :
    Sq (x.iso U V).hom (y.iso U V).hom (x.mapApp y f g U V)
      (f.app U ⊗ₕ g.app V) :=
  (diag_sq ..).mpr rfl

theorem isMap_iff (h : H.Hom H') :
    x.IsMap y f g h ↔ ∀ U V, h.on _ = x.mapApp y f g U V :=
  ⟨fun w U V => (diag_sq ..).mp ⟨w U V⟩,
    fun w U V => ((diag_sq ..).mpr (w U V)).w⟩

theorem mapApp_naturality (U U' : S.Obj) (V V' : R.Obj)
    (a : U.vb ⟶ᵥ U'.vb) (b : V.vb ⟶ᵥ V'.vb) :
    Sq (x.mapApp y f g U V) (x.mapApp y f g U' V')
      (H.hom (splitHom₂ p q a b)) (H'.hom (splitHom₂ p q a b)) :=
  (x.naturality_sq U U' V V' a b).vert
    ((Sq.tens ⟨f.naturality ..⟩ ⟨g.naturality ..⟩).vert (y.naturality_sq U U' V V' a b).vinv)

theorem isMap_id : x.IsMap x F.id G.id H.id := by
  intro U V
  simp only [id_app, Obj.id_tens_id]
  rfl

/-- Transport an XP structure along input and output isomorphisms. -/
def congr (e : F.Iso F') (d : G.Iso G') (h : H.Iso H') : XP₂ p q F' G' H' where
  iso U V :=
    (h.on _).symm.trans ((x.iso U V).trans ((e.app U).tens (d.app V)))
  naturality U U' V V' a b := by
    exact ((Sq.vinv ⟨h.naturality_hom _⟩).vert ((x.naturality_sq U U' V V' a b).vert
      (Sq.tens ⟨e.naturality ..⟩ ⟨d.naturality ..⟩))).w

theorem congr_iso (e : F.Iso F') (d : G.Iso G') (h : H.Iso H') (U : S.Obj) (V : R.Obj) :
    (x.congr e d h).iso U V =
      (h.on _).symm.trans ((x.iso U V).trans ((e.app U).tens (d.app V))) := rfl

theorem isMap_congr (e : F.Iso F') (d : G.Iso G') (h : H.Iso H') :
    x.IsMap (x.congr e d h) e.hom d.hom h.hom :=
  fun U V => (diag_sq_iso (h.on _) (x.iso U V) ((e.app U).tens (d.app V))).w

variable {x y z} {f g} {h : H.Hom H'}

theorem IsMap.sq (w : x.IsMap y f g h) (U : S.Obj) (V : R.Obj) :
    Sq (x.iso U V).hom (y.iso U V).hom (h.on _) (f.app U ⊗ₕ g.app V) :=
  ⟨w U V⟩

theorem IsMap.app (w : x.IsMap y f g h) (U : S.Obj) (V : R.Obj) :
    h.on (splitVB₂ p q U.vb V.vb) = x.mapApp y f g U V :=
  (isMap_iff ..).mp w U V

theorem IsMap.comp {f' : F'.Hom F''} {g' : G'.Hom G''} {h' : H'.Hom H''}
    (w' : y.IsMap z f' g' h') (w : x.IsMap y f g h) :
    x.IsMap z (f'.comp f) (g'.comp g) (h'.comp h) := by
  intro U V
  simp only [Hom.comp_app, Obj.Hom.tens_comp]
  exact ((w.sq U V).horiz (w'.sq U V)).w

theorem isMap_id_iff {x y : XP₂ p q F G H} :
    x.IsMap y F.id G.id H.id ↔ x = y := by
  refine ⟨fun w => ext ?_, fun h => h ▸ y.isMap_id⟩
  intro U V
  have t := w U V
  simp only [id_app, Obj.id_tens_id] at t
  exact Obj.Iso.ext fun a => DFunLike.congr_fun t.symm a

theorem IsMap.symm {e : F.Iso F'} {d : G.Iso G'} {h : H.Iso H'}
    (w : x.IsMap y e.hom d.hom h.hom) :
    y.IsMap x e.symm.hom d.symm.hom h.symm.hom := by
  intro U V
  have s : Sq (x.iso U V).hom (y.iso U V).hom (h.on _).hom ((e.app U).tens (d.app V)).hom :=
    w.sq U V
  have t := s.hinv
  rw [Obj.Iso.tens_symm] at t
  exact t.w

variable (x y)

theorem congr_eq_iff (e : F.Iso F') (d : G.Iso G') (h : H.Iso H') :
    x.congr e d h = y ↔ x.IsMap y e.hom d.hom h.hom := by
  constructor
  · rintro rfl
    exact x.isMap_congr e d h
  · intro w
    refine ext fun U V => Obj.Iso.ext fun a => ?_
    obtain ⟨b, rfl⟩ := (h.on _).surjective a
    exact DFunLike.congr_fun ((x.isMap_congr e d h U V).trans (w U V).symm) b

end XP₂

end OAI.NumberTheory.BSD.LexMod
