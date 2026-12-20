module

public import OAI.NumberTheory.BSD.C06.XP.Basic
public import OAI.NumberTheory.BSD.C06.XP.Base
public import OAI.NumberTheory.BSD.Cat.Nary
import OAI.NumberTheory.BSD.Cat.NaryBasic

/-!
# Basic operations on external product structures

* `XP.boolEquiv`, `XP.bool`, `XP₂.toBool`.
* Reindexing (and inverse), singleton, empty.
* Formulas on `iso`, `via`, `base` and `IsMap`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.LexMod
open ShaFiniteness Stage AG

variable {C : Stage} {T : LexChart}

section
variable {H H' : LexMod T C}

theorem xp_sq (H : LexMod T C)
    {A B A' B' : VB T.X} {e : A ≃ᵥ B} {d : A' ≃ᵥ B'}
    {f : A ⟶ᵥ A'} {g : B ⟶ᵥ B'}
    (h : d.hom.comp f = g.comp e.hom) :
    Sq (H.homIso e).hom (H.homIso d).hom (H.hom f) (H.hom g) := by
  constructor
  rw [homIso_hom, homIso_hom, ← hom_comp, ← hom_comp, h]

theorem Hom.xp_sq (f : H.Hom H') {A B : VB T.X} (e : A ≃ᵥ B) :
    Sq (H.homIso e).hom (H'.homIso e).hom (f.on A) (f.on B) :=
  ⟨(f.naturality_hom _).symm⟩

end

variable [C.Tensor]

section Bool

variable {S : Bool → LexChart} {p : ∀ i, AG.Hom T.X (S i).X}
  {F F' : ∀ i, LexMod (S i) C} {H H' : LexMod T C}

variable (p F H)

namespace XP

/-- Comparison on Bool-indexed split bundles. -/
abbrev splitBool {X : Bool → Space} {Y : Space} (p : ∀ i, AG.Hom Y (X i)) (U : ∀ i, VB (X i)) :
    splitVB p U ≃ᵥ splitVB₂ (p false) (p true) (U false) (U true) :=
  VB.prodTensorBool _

/-- Objectwise comparison of Bool-indexed XP data with binary. -/
def boolIsoEquiv (U : ∀ i, (S i).Obj) :
    (H.on (splitVB p fun i => (U i).vb) ≅ₒ Obj.tensor fun i => (F i).obj (U i)) ≃
    (H.on (splitVB₂ (p false) (p true) (U false).vb (U true).vb) ≅ₒ
      (F false).obj (U false) ⊗ₒ (F true).obj (U true)) :=
  let a := H.homIso (splitBool p fun i => (U i).vb)
  let b := Obj.tensorBool fun i => (F i).obj (U i)
  { toFun := fun e => a.symm.trans (e.trans b)
    invFun := fun e => a.trans (e.trans b.symm)
    left_inv := fun e => Obj.Iso.ext fun _ => by
      simp only [Obj.Iso.trans_apply, Obj.Iso.symm_apply_apply]
    right_inv := fun e => Obj.Iso.ext fun _ => by
      simp only [Obj.Iso.trans_apply, Obj.Iso.apply_symm_apply] }

theorem boolIsoEquiv_sq (U V : ∀ i, (S i).Obj) (f : ∀ i, (U i).vb ⟶ᵥ (V i).vb) (a b) :
    Sq (boolIsoEquiv p F H U a).hom (boolIsoEquiv p F H V b).hom
      (H.hom (splitHom₂ (p false) (p true) (f false) (f true)))
      ((F false).map (U false) (V false) (f false) ⊗ₕ (F true).map (U true) (V true) (f true)) ↔
    Sq a.hom b.hom (H.hom (splitHom p f))
      (Obj.Hom.tensor fun i => (F i).map (U i) (V i) (f i)) := by
  have w := H.xp_sq (VB.prodTensorBool_natural fun i => (f i).pull (p i))
  have z := Obj.tensorBool_sq fun i => (F i).map (U i) (V i) (f i)
  constructor
  · obtain ⟨a, rfl⟩ := (boolIsoEquiv p F H U).symm.surjective a
    obtain ⟨b, rfl⟩ := (boolIsoEquiv p F H V).symm.surjective b
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact fun h => w.vert (h.vert z.vinv)
  · exact fun h => w.vinv.vert (h.vert z)

theorem boolIsoEquiv_map_sq (f : ∀ i, (F i).Hom (F' i)) (g : H.Hom H')
    (U : ∀ i, (S i).Obj) (a b) :
    Sq (boolIsoEquiv p F H U a).hom (boolIsoEquiv p F' H' U b).hom (g.on _)
      ((f false).app (U false) ⊗ₕ (f true).app (U true)) ↔
    Sq a.hom b.hom (g.on _) (Obj.Hom.tensor fun i => (f i).app (U i)) := by
  have w := g.xp_sq (splitBool p fun i => (U i).vb)
  have z := Obj.tensorBool_sq fun i => (f i).app (U i)
  constructor
  · obtain ⟨a, rfl⟩ := (boolIsoEquiv p F H U).symm.surjective a
    obtain ⟨b, rfl⟩ := (boolIsoEquiv p F' H' U).symm.surjective b
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact fun h => w.vert (h.vert z.vinv)
  · exact fun h => w.vinv.vert (h.vert z)

variable {p F H}

/-- From Bool-indexed to binary. -/
def bool (x : XP p F H) : XP₂ (p false) (p true) (F false) (F true) H where
  iso U V := boolIsoEquiv p F H (Bool.rec U V) (x.iso _)
  naturality U U' V V' f g := by
    have w := (boolIsoEquiv_sq p F H (Bool.rec U V) (Bool.rec U' V') (Bool.rec f g) _ _).2
      (x.naturality_sq ..)
    exact w.w

theorem bool_iso_equiv (x : XP p F H) (U : ∀ i, (S i).Obj) :
    x.bool.iso (U false) (U true) = boolIsoEquiv p F H U (x.iso U) := by
  cases U using boolCases
  rfl

theorem bool_iso (x : XP p F H) (U : ∀ i, (S i).Obj) :
    x.bool.iso (U false) (U true) =
      (H.homIso (splitBool p fun i => (U i).vb)).symm.trans
        ((x.iso U).trans (Obj.tensorBool fun i => (F i).obj (U i))) :=
  x.bool_iso_equiv U

theorem isMap_bool (x : XP p F H) (y : XP p F' H')
    (f : ∀ i, (F i).Hom (F' i)) (g : H.Hom H') :
    x.bool.IsMap y.bool (f false) (f true) g ↔ x.IsMap y f g := by
  constructor
  · intro w U
    have t := w.sq (U false) (U true)
    rw [x.bool_iso_equiv U, y.bool_iso_equiv U] at t
    exact ((boolIsoEquiv_map_sq p F H f g U _ _).1 t).w
  · intro w U V
    have h := (boolIsoEquiv_map_sq p F H f g (Bool.rec U V) _ _).2 (w.sq _)
    exact h.w

theorem bool_injective : Function.Injective (bool (p := p) (F := F) (H := H)) := by
  intro x y h
  refine ext fun U => (boolIsoEquiv ..).injective ?_
  rw [← x.bool_iso_equiv, ← y.bool_iso_equiv, h]

variable (p F H)

/-- From binary to Bool-indexed (with given Bool-indexed data). -/
def ofBool (x : XP₂ (p false) (p true) (F false) (F true) H) : XP p F H where
  iso U := (boolIsoEquiv p F H U).symm (x.iso _ _)
  naturality U V f := by
    refine ((boolIsoEquiv_sq p F H U V f _ _).1 ?_).w
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact x.naturality_sq ..

theorem ofBool_iso_equiv (x : XP₂ (p false) (p true) (F false) (F true) H) (U : ∀ i, (S i).Obj) :
    (ofBool p F H x).iso U = (boolIsoEquiv p F H U).symm (x.iso (U false) (U true)) := rfl

theorem ofBool_iso (x : XP₂ (p false) (p true) (F false) (F true) H) (U : ∀ i, (S i).Obj) :
    (ofBool p F H x).iso U =
      (H.homIso (splitBool p fun i => (U i).vb)).trans
        ((x.iso (U false) (U true)).trans (Obj.tensorBool fun i => (F i).obj (U i)).symm) := rfl

@[simp] theorem bool_ofBool (x) : (ofBool p F H x).bool = x := by
  refine XP₂.ext fun U V => ?_
  have e := (ofBool p F H x).bool_iso_equiv (Bool.rec U V)
  rw [ofBool_iso_equiv, Equiv.apply_symm_apply] at e
  exact e

@[simp] theorem ofBool_bool (x : XP p F H) : ofBool p F H x.bool = x :=
  bool_injective (bool_ofBool ..)

def boolEquiv : XP p F H ≃ XP₂ (p false) (p true) (F false) (F true) H :=
  ⟨bool, ofBool p F H, ofBool_bool p F H, bool_ofBool p F H⟩

variable {p F H}

theorem bool_via (x : XP p F H) (U : ∀ i, (S i).Obj) (V : T.Obj) (e) :
    x.bool.via (U false) (U true) V e =
      (x.via U V (e.trans (splitBool p fun i => (U i).vb).symm)).trans
        (Obj.tensorBool _) := by
  unfold via XP₂.via
  rw [x.bool_iso U, mapIso_trans H V (.ofVB _), mapIso_symm]
  rfl

theorem bool_base (x : XP p F H) :
    x.bool.base = x.base.trans (Obj.tensorBool _) := by
  rw [XP₂.base, x.bool_via (fun i => (S i).baseObj),
    ← x.base_eq_via]
  exact (Line.basePartsFrame₂ _ _).iso_isPerm.trans (VB.prodTensorBool_isPerm _).symm

variable (p F H)

theorem ofBool_via (x) (U : ∀ i, (S i).Obj) (V : T.Obj) (e) :
    (ofBool p F H x).via U V e =
      (x.via (U false) (U true) V (e.trans (splitBool p fun i => (U i).vb))).trans
        (Obj.tensorBool fun i => (F i).obj (U i)).symm := by
  unfold via XP₂.via
  rw [ofBool_iso, mapIso_trans H V (.ofVB _)]
  rfl

theorem ofBool_base (x) :
    (ofBool p F H x).base = x.base.trans (Obj.tensorBool fun i => (F i).base).symm := by
  rw [base, ofBool_via, ← x.base_eq_via]
  exact (Line.basePartsFrame _).iso_isPerm.trans (VB.prodTensorBool_isPerm _)

end XP
end Bool

namespace XP₂

variable {S R : LexChart} {p : AG.Hom T.X S.X} {q : AG.Hom T.X R.X}
variable {F F' : LexMod S C} {G G' : LexMod R C} {H H' : LexMod T C}
variable (x : XP₂ p q F G H) (y : XP₂ p q F' G' H')

/-- From binary to Bool-indexed. -/
abbrev toBool : XP (S := Bool.rec S R) (Bool.rec p q) (Bool.rec F G) H :=
  XP.ofBool _ _ _ x

@[simp] theorem bool_toBool : x.toBool.bool = x :=
  XP.bool_ofBool ..

theorem isMap_toBool (f : F.Hom F') (g : G.Hom G') (h : H.Hom H') :
    x.toBool.IsMap y.toBool (Bool.rec f g) h ↔ x.IsMap y f g h := by
  rw [← XP.isMap_bool, bool_toBool, bool_toBool]

theorem congr_via (e : F.Iso F') (f : G.Iso G') (h : H.Iso H')
    (U : S.Obj) (V : R.Obj) (W : T.Obj) (d) :
    (x.congr e f h).via U V W d =
      (h.app W).symm.trans ((x.via U V W d).trans ((e.app U).tens (f.app V))) := by
  refine Obj.Iso.ext fun a => ?_
  obtain ⟨b, rfl⟩ := (h.app W).surjective a
  rw [Obj.Iso.trans_apply, Obj.Iso.symm_apply_apply]
  exact DFunLike.congr_fun ((x.isMap_congr e f h).via U V W d) b

theorem congr_base (e : F.Iso F') (f : G.Iso G') (h : H.Iso H') :
    (x.congr e f h).base = h.base.symm.trans (x.base.trans (e.base.tens f.base)) :=
  x.congr_via e f h _ _ _ _

end XP₂

namespace XP

variable {ι κ : Type} [Finite ι] [Finite κ] {S : ι → LexChart}
variable {p : ∀ i, AG.Hom T.X (S i).X}
variable {F F' : ∀ i, LexMod (S i) C} {H H' : LexMod T C}

section Reindex

omit [Finite ι] [Finite κ] in
private theorem along_surj (e : κ ≃ ι) (A : ι → Type*) :
    Function.Surjective (fun U : ∀ i, A i => fun j => U (e j)) :=
  (Equiv.piCongrLeft A e).symm.surjective

variable (e : κ ≃ ι)

/-- Comparison on reindexed split bundles. -/
abbrev splitReindex {X : ι → Space} {Y : Space}
    (p : ∀ i, AG.Hom Y (X i)) (U : ∀ i, VB (X i)) :
    splitVB (fun j => p (e j)) (fun j => U (e j)) ≃ᵥ splitVB p U :=
  VB.prodTensorEquiv e fun i => (U i).pull (p i)

def reindexIso (x : XP p F H) (W : ∀ j, (S (e j)).Obj) :
    H.on (splitVB (fun j => p (e j)) fun j => (W j).vb) ≅ₒ
      Obj.tensor fun j => (F (e j)).obj (W j) :=
  Equiv.piCongrLeft (fun V : (∀ j, (S (e j)).Obj) =>
    (H.on (splitVB (fun j => p (e j)) fun j => (V j).vb) ≅ₒ Obj.tensor fun j => (F (e j)).obj (V j)))
    (Equiv.piCongrLeft (fun i => (S i).Obj) e).symm
    (fun U =>
      (H.homIso (splitReindex e p fun i => (U i).vb)).trans
        ((x.iso U).trans (Obj.tensorEquiv e fun i => (F i).obj (U i)).symm)) W

theorem reindexIso_apply (x : XP p F H) (U : ∀ i, (S i).Obj) :
    reindexIso e x (fun j => U (e j)) =
      (H.homIso (splitReindex e p fun i => (U i).vb)).trans
        ((x.iso U).trans (Obj.tensorEquiv e fun i => (F i).obj (U i)).symm) := by
  unfold reindexIso
  exact Equiv.piCongrLeft_apply_apply _ (Equiv.piCongrLeft (fun i => (S i).Obj) e).symm _ U

/-- External product after an equivalence of indexing types. -/
def reindex (x : XP p F H) (e : κ ≃ ι) :
    XP (fun j => p (e j)) (fun j => F (e j)) H where
  iso := reindexIso e x
  naturality U V f := by
    obtain ⟨U, rfl⟩ := along_surj e (fun i => (S i).Obj) U
    obtain ⟨V, rfl⟩ := along_surj e (fun i => (S i).Obj) V
    obtain ⟨f, rfl⟩ := along_surj e (fun i => (U i).vb ⟶ᵥ (V i).vb) f
    rw [reindexIso_apply, reindexIso_apply]
    have s := H.xp_sq (VB.prodTensorEquiv_natural e fun i => (f i).pull (p i))
    have t := Obj.tensorEquiv_sq e fun i => (F i).map (U i) (V i) (f i)
    exact (s.vert ((x.naturality_sq U V f).vert t.vinv)).w

theorem reindex_iso (x : XP p F H) (U : ∀ i, (S i).Obj) :
    (x.reindex e).iso (fun j => U (e j)) =
      (H.homIso (splitReindex e p fun i => (U i).vb)).trans
        ((x.iso U).trans (Obj.tensorEquiv e fun i => (F i).obj (U i)).symm) :=
  reindexIso_apply ..

theorem IsMap.reindex {x : XP p F H} {y : XP p F' H'}
    {f : ∀ i, (F i).Hom (F' i)} {g : H.Hom H'}
    (w : x.IsMap y f g) :
    (x.reindex e).IsMap (y.reindex e) (fun j => f (e j)) g := by
  intro U
  obtain ⟨U, rfl⟩ := along_surj e (fun i => (S i).Obj) U
  rw [reindex_iso, reindex_iso]
  exact ((g.xp_sq _).vert ((w.sq U).vert (Obj.tensorEquiv_sq e _).vinv)).w

variable (p F)

/-- Inverse change of indexing. -/
def unreindex (x : XP (fun j => p (e j)) (fun j => F (e j)) H) : XP p F H where
  iso U := (H.homIso (splitReindex e p fun i => (U i).vb)).symm.trans
    ((x.iso (fun j => U (e j))).trans (Obj.tensorEquiv e fun i => (F i).obj (U i)))
  naturality U V f := by
    have s := H.xp_sq (VB.prodTensorEquiv_natural e fun i => (f i).pull (p i))
    have w := x.naturality_sq (fun j => U (e j)) (fun j => V (e j)) (fun j => f (e j))
    have t := Obj.tensorEquiv_sq e fun i => (F i).map (U i) (V i) (f i)
    exact (s.vinv.vert (w.vert t)).w

theorem unreindex_iso (x) (U : ∀ i, (S i).Obj) :
    (unreindex (H := H) p F e x).iso U =
      (H.homIso (splitReindex e p fun i => (U i).vb)).symm.trans
        ((x.iso (fun j => U (e j))).trans (Obj.tensorEquiv e fun i => (F i).obj (U i))) := rfl

@[simp] theorem reindex_unreindex (x) :
    (unreindex (H := H) p F e x).reindex e = x := by
  refine ext fun U => ?_
  obtain ⟨U, rfl⟩ := along_surj e (fun i => (S i).Obj) U
  rw [reindex_iso, unreindex_iso]
  exact Obj.Iso.ext fun _ => by simp only [Obj.Iso.trans_apply, Obj.Iso.symm_apply_apply]

variable {p F}

@[simp] theorem unreindex_reindex (x : XP p F H) :
    unreindex p F e (x.reindex e) = x := by
  refine ext fun U => ?_
  rw [unreindex_iso, reindex_iso]
  exact Obj.Iso.ext fun _ => by simp only [Obj.Iso.trans_apply, Obj.Iso.apply_symm_apply]

theorem isMap_unreindex (f : ∀ i, (F i).Hom (F' i)) (g : H.Hom H') (x y) :
    (unreindex p F e x).IsMap (unreindex p F' e y) f g ↔
      x.IsMap y (fun j => f (e j)) g := by
  constructor
  · intro w
    simpa only [reindex_unreindex] using w.reindex e
  · intro w U
    rw [unreindex_iso, unreindex_iso]
    exact ((g.xp_sq _).vinv.vert ((w.sq _).vert (Obj.tensorEquiv_sq e fun i => (f i).app (U i)))).w

theorem isMap_reindex (x : XP p F H) (y : XP p F' H')
    (f : ∀ i, (F i).Hom (F' i)) (g : H.Hom H') :
    (x.reindex e).IsMap (y.reindex e) (fun j => f (e j)) g ↔ x.IsMap y f g := by
  rw [← isMap_unreindex e f g, unreindex_reindex, unreindex_reindex]

theorem reindex_via (x : XP p F H) (U : ∀ i, (S i).Obj) (V : T.Obj) (d) :
    (x.reindex e).via (fun j => U (e j)) V d =
      (x.via U V (d.trans (splitReindex e p fun i => (U i).vb))).trans
        (Obj.tensorEquiv e fun i => (F i).obj (U i)).symm := by
  unfold via
  rw [reindex_iso, mapIso_trans H V (.ofVB _)]
  rfl

theorem reindex_base (x : XP p F H) :
    (x.reindex e).base = x.base.trans (Obj.tensorEquiv e fun i => (F i).base).symm := by
  rw [base, x.reindex_via e (fun i => (S i).baseObj), ← x.base_eq_via]
  exact (Line.basePartsFrame _).iso_isPerm.trans (VB.prodTensorEquiv_isPerm _ _)

variable (p F)

theorem unreindex_via (x) (U : ∀ i, (S i).Obj) (V : T.Obj) (d) :
    (unreindex (H := H) p F e x).via U V d =
      (x.via (fun j => U (e j)) V (d.trans (splitReindex e p fun i => (U i).vb).symm)).trans
        (Obj.tensorEquiv e fun i => (F i).obj (U i)) := by
  unfold via
  rw [unreindex_iso, mapIso_trans H V (.ofVB _), mapIso_symm]
  rfl

theorem unreindex_base (x) :
    (unreindex (H := H) p F e x).base =
      x.base.trans (Obj.tensorEquiv e fun i => (F i).base) := by
  rw [base, unreindex_via, ← x.base_eq_via]
  exact (Line.basePartsFrame _).iso_isPerm.trans (VB.prodTensorEquiv_isPerm _ _).symm

end Reindex

section Bundle

variable {X Y : Space} {a b : AG.Hom Y X}

/-- Identification along equal morphisms. -/
def pullEq (h : a = b) (U : VB X) : U.pull a ≃ᵥ U.pull b := by cases h; exact .refl _

theorem pullEq_natural (h : a = b) {U V : VB X} (f : U ⟶ᵥ V) :
    (pullEq h V).hom.comp (f.pull a) = (f.pull b).comp (pullEq h U).hom := by
  cases h; rfl

theorem pullEq_isPerm (h : a = b) (U : VB X) : (pullEq h U).IsPerm := by
  cases h; exact .refl _

theorem compose_square {U V W U' V' W' : VB X}
    {a : U ≃ᵥ V} {b : V ≃ᵥ W} {a' : U' ≃ᵥ V'} {b' : V' ≃ᵥ W'}
    {f : U ⟶ᵥ U'} {g : V ⟶ᵥ V'} {k : W ⟶ᵥ W'}
    (h : a'.hom.comp f = g.comp a.hom) (h' : b'.hom.comp g = k.comp b.hom) :
    (a'.trans b').hom.comp f = k.comp (a.trans b).hom :=
  (congrArg (b'.hom.comp ·) h).trans (congrArg (·.comp a.hom) h')

end Bundle

section Singleton

variable [Unique ι]

variable (q : ∀ i, AG.Hom (S default).X (S i).X)

def splitOne (X : ι → Space) (q : ∀ i, AG.Hom (X default) (X i))
    (h : q default = .id _) (U : ∀ i, VB (X i)) : splitVB q U ≃ᵥ U default :=
  (VB.prodTensorOne _).trans (pullEq h _)

theorem splitOne_isPerm (X : ι → Space) (q : ∀ i, AG.Hom (X default) (X i))
    (h : q default = .id _) (U : ∀ i, VB (X i)) : (splitOne X q h U).IsPerm :=
  (VB.prodTensorOne_isPerm _).trans (pullEq_isPerm h _)

variable (F)

/-- External product structure given by identity for a one-element index type. -/
def one (h : q default = .id _) : XP q F (F default) where
  iso U :=
    ((F default).mapIso (.ofVB _) (U default) (splitOne (fun i => (S i).X) q h fun i => (U i).vb)).trans
      (Obj.tensorOne fun i => (F i).obj (U i)).symm
  naturality U V f := by
    have s :
        Sq ((F default).mapIso (.ofVB _) (U default) (splitOne (fun i => (S i).X) q h fun i => (U i).vb)).hom
          ((F default).mapIso (.ofVB _) (V default) (splitOne (fun i => (S i).X) q h fun i => (V i).vb)).hom
          ((F default).hom (splitHom q f)) ((F default).map _ _ (f default)) := by
      constructor
      rw [mapIso_hom, mapIso_hom, hom, ← map_comp, ← map_comp]
      exact congrArg _ (compose_square
        (VB.prodTensorOne_natural fun i => (f i).pull (q i)) (pullEq_natural h _))
    exact (s.vert (Obj.tensorOne_sq fun i => (F i).map (U i) (V i) (f i)).vinv).w

theorem one_iso (h : q default = .id _) (U : ∀ i, (S i).Obj) :
    (one F q h).iso U =
      ((F default).mapIso (.ofVB _) (U default) (splitOne (fun i => (S i).X) q h fun i => (U i).vb)).trans
        (Obj.tensorOne fun i => (F i).obj (U i)).symm := rfl

variable {F}

theorem isMap_one (h : q default = .id _) (f : ∀ i, (F i).Hom (F' i)) :
    (one F q h).IsMap (one F' q h) f (f default) := by
  intro U
  rw [one_iso, one_iso]
  exact (Sq.vert ⟨((f default).naturality _ _ _).symm⟩
    (Obj.tensorOne_sq fun i => (f i).app (U i)).vinv).w

variable (F)

theorem one_via (h : q default = .id _) (U : ∀ i, (S i).Obj)
    (V : (S default).Obj) (e) :
    (one F q h).via U V e =
      ((F default).mapIso V (U default) (e.trans
        (splitOne (fun i => (S i).X) q h fun i => (U i).vb))).trans
        (Obj.tensorOne fun i => (F i).obj (U i)).symm := by
  rw [via, one_iso, mapIso_trans _ V (.ofVB _)]
  rfl

theorem one_base (h : q default = .id _) :
    (one F q h).base = (Obj.tensorOne fun i => (F i).base).symm := by
  have t := (Line.basePartsFrame q).iso_isPerm.trans
    (splitOne_isPerm (fun i => (S i).X) q h fun i => (S i).baseObj.vb)
  rw [base, one_via, t.unique (.refl _) (inferInstanceAs (Subsingleton Unit)), mapIso_refl]
  rfl

end Singleton

section Empty

variable [IsEmpty ι]

abbrev splitEmpty {X : ι → Space} {Y : Space}
    (p : ∀ i, AG.Hom Y (X i)) (U : ∀ i, VB (X i)) :
    splitVB p U ≃ᵥ (0 : Line Y).vb :=
  VB.prodTensorEmpty _

variable (p F H)

/-- External product structure from a base isomorphism for an empty index type. -/
def empty (e : H.base ≅ₒ C.unit) : XP p F H where
  iso U :=
    (H.homIso (splitEmpty p fun i => (U i).vb)).trans
      (e.trans (Obj.tensorEmpty fun i => (F i).obj (U i)).symm)
  naturality U V f := by
    have s := H.xp_sq (g := (0 : Line T.X).vb.id)
      (e := splitEmpty p fun i => (U i).vb)
      (VB.prodTensorEmpty_natural fun i => (f i).pull (p i))
    rw [hom_id] at s
    exact (s.vert ((Sq.hid e.hom).vert
      (Obj.tensorEmpty_sq fun i => (F i).map (U i) (V i) (f i)).vinv)).w

theorem empty_iso (e : H.base ≅ₒ C.unit) (U : ∀ i, (S i).Obj) :
    (empty p F H e).iso U =
      (H.homIso (splitEmpty p fun i => (U i).vb)).trans
        (e.trans (Obj.tensorEmpty fun i => (F i).obj (U i)).symm) := rfl

variable {p F H}

theorem isMap_empty (p : ∀ i, AG.Hom T.X (S i).X)
    (e : H.base ≅ₒ C.unit) (e' : H'.base ≅ₒ C.unit)
    (f : ∀ i, (F i).Hom (F' i)) (g : H.Hom H')
    (w : e'.hom.comp g.base = e.hom) :
    (empty p F H e).IsMap (empty p F' H' e') f g := by
  intro U
  have s : Sq e.hom e'.hom g.base C.unit.id := ⟨w⟩
  rw [empty_iso, empty_iso]
  exact ((g.xp_sq _).vert (s.vert (Obj.tensorEmpty_sq fun i => (f i).app (U i)).vinv)).w

variable (p F H)

theorem empty_via (e : H.base ≅ₒ C.unit) (U : ∀ i, (S i).Obj)
    (V : T.Obj) (d) :
    (empty p F H e).via U V d =
      (H.mapIso V T.baseObj (d.trans (splitEmpty p fun i => (U i).vb))).trans
        (e.trans (Obj.tensorEmpty fun i => (F i).obj (U i)).symm) := by
  rw [via, empty_iso, mapIso_trans _ V (.ofVB _)]
  rfl

theorem empty_base (e : H.base ≅ₒ C.unit) :
    (empty p F H e).base = e.trans (Obj.tensorEmpty fun i => (F i).base).symm := by
  have t : ((Line.basePartsFrame p).iso.trans (splitEmpty p fun i => (S i).baseObj.vb)).IsPerm :=
    (Line.basePartsFrame p).iso_isPerm.trans (VB.prodTensorEmpty_isPerm _)
  rw [base, empty_via, t.unique (.refl _) (inferInstanceAs (Subsingleton Unit)), mapIso_refl]
  rfl

end Empty

theorem congr_via (x : XP p F H)
    (e : ∀ i, (F i).Iso (F' i)) (h : H.Iso H') (U : ∀ i, (S i).Obj) (V : T.Obj) (d) :
    (x.congr e h).via U V d =
      (h.app V).symm.trans ((x.via U V d).trans (Obj.Iso.tensor fun i => (e i).app (U i))) := by
  refine Obj.Iso.ext fun a => ?_
  obtain ⟨b, rfl⟩ := (h.app V).surjective a
  rw [Obj.Iso.trans_apply, Obj.Iso.symm_apply_apply]
  exact DFunLike.congr_fun ((x.isMap_congr e h).via U V d) b

theorem congr_base (x : XP p F H)
    (e : ∀ i, (F i).Iso (F' i)) (h : H.Iso H') :
    (x.congr e h).base =
      h.base.symm.trans (x.base.trans (Obj.Iso.tensor fun i => (e i).base)) :=
  x.congr_via e h _ _ _

end XP
end OAI.NumberTheory.BSD.LexMod
