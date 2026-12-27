module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Forge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Abelian
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.RegularSES
import OAI.NumberTheory.BirchSwinnertonDyer.Sections

/-!
# Restricting global sheaf arrows to a bead

An input to `Forge`: ambient (uncut) sheaf maps on the coefficient words,
with several properties including an image-splitting condition after cutting.

## Formulas

All at the hub, clear glass. Use sheaf arrows; then cut to slots at
the bead leg; then take sections (i.e., `deskAction`). Reduction
from double to simple is given by `QSlot.shrink`; inclusion of
the layer by `QSlot.tailTo`.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead

open Log P2 _root_.CategoryTheory CategoryTheory LegTwist SharedCat

@[expose] public noncomputable section

variable (C : Context) (s : Spec)

/-- Ambient uncut sheaf. -/
abbrev hubX (w : Wrd Unit) := (hub C).XG (.clear _) (fun _ => w)

/-- On ambient sheaves, cut and take sections at the base. -/
abbrev toDesk (τ : ℕ) :
    Sh (hub C).I (hub C).T (Obj (hub C).vp) ⥤ Obj (hub C).vp :=
  QSlot.functor [hubCut C s τ] ⋙
    sectionsFunctor _ _ _ ⋙ (evaluation _ _).obj (base (hub C).ref)

/-- Action of an ambient arrow on the section cell. -/
abbrev deskAction (τ) {v w} (f : hubX C v ⟶ hubX C w) :
    desk C s v τ ⟶ desk C s w τ :=
  (toDesk C s τ).map f

lemma hubCut_two : hubCut C s 2 = hubCut C s + hubCut C s := by
  apply Subtype.ext
  change (hubCut C s 2).val = (hubCut C s).val + (hubCut C s).val
  rw [WX.coe_beadCut, WX.coe_beadCut_one, two_nsmul, map_add, map_add]

lemma hubCut_le_two : hubCut C s ≤ hubCut C s 2 := by
  rw [hubCut_two]
  exact le_add_of_nonneg_right (hubCut C s).prop

abbrev shortSheaf (w) :
    (tray C s w 2).slot ⟶ (tray C s w).slot :=
  QSlot.shrink (hubX C w) (hubCut_le_two C s)

abbrev incSat (w) :
    Sat (tray C s w).slot (tray C s w 2).slot (hubCut C s).val :=
  QSlot.tailTo (hubX C w) (hubCut C s) (hubCut C s) (hubCut C s 2) (hubCut_two C s).le

abbrev shortDesk (w) : desk C s w 2 ⟶ desk C s w 1 :=
  (Γmap (shortSheaf C s w)).app (base (hub C).ref)

abbrev incDesk (w) : shiftCell C s w ⟶ desk C s w 2 :=
  (Γmap (incSat C s w).asNat').app (base (hub C).ref)

/-- Input on ambient sheaves. -/
structure Swatch where
  sound (w τ d) : ((tray C s w τ).box d).Sound
  represented (w τ d) : (reps (hub C).vp).essImage (((tray C s w τ).box d).sec)
  pmap (V W : Primary) (f : Coeff.GeoMap V.obj W.obj) (c : ℝ) :
    hubX C (plus V c) ⟶ hubX C (plus W c)
  pmap_comp (V W X) (f : Coeff.GeoMap V.obj W.obj) (g : Coeff.GeoMap W.obj X.obj) (c) :
    pmap V X (g.comp f) c = pmap V W f c ≫ pmap W X g c
  pmap_id (V c) : pmap V V (.id _) c = 𝟙 _
  pmap_add (V W) (f g : Coeff.GeoMap V.obj W.obj) (c) :
    pmap V W (f+g) c = pmap V W f c + pmap V W g c
  pmap_ses {V W X : Primary} (f : V ⟶ W) (g : W ⟶ X) (h : Coeff.Designated f.hom g.hom)
      (c) :
    IsSES (pmap V W f.hom.geo c) (pmap W X g.hom.geo c)
  punit (c : ℝ) : hubX C (plus .unit c) ≅ hubX C 1
  asc (V : Primary) : hubX C (plus V s.lo) ⟶ hubX C (plus V s.hi)
  naturality (V W) (f : Coeff.GeoMap V.obj W.obj) :
    pmap V W f s.lo ≫ asc W = asc V ≫ pmap V W f s.hi
  asc_unit : asc .unit ≫ (punit s.hi).hom = (punit s.lo).hom
  asc_gInv (V) : HasGInv (deskAction C s 1 (asc V))

end

public section

section
variable {I T A : Type*} [Finite I]
    [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T] [Category* A] [Abelian A]
    {X Y : Sh I T A}

lemma sections_map_add (ps : List (Cut T)) (d : T) (f g : X ⟶ Y) :
    (Γmap (QSlot.map ps (f + g))).app d =
      (Γmap (QSlot.map ps f)).app d + (Γmap (QSlot.map ps g)).app d := by
  have h : QSlot.map ps (f + g) = QSlot.map ps f + QSlot.map ps g := by
    rw [← cancel_epi (QSlot.π _ ps), Preadditive.comp_add,
      QSlot.π_map,QSlot.π_map,QSlot.π_map,Preadditive.add_comp]
  have : (sections I A).Additive := by
    unfold sections
    exact Functor.additive_of_preserves_binary_products _
  rw [h]
  exact (sections I A).map_add

lemma sections_map_shrink (d : T) {p q : Cut T} (h : p ≤ q) (f : X ⟶ Y) :
    (Γmap (QSlot.map [q] f)).app d ≫ (Γmap (QSlot.shrink Y h)).app d =
      (Γmap (QSlot.shrink X h)).app d ≫ (Γmap (QSlot.map [p] f)).app d := by
  let F := sectionsFunctor I T A ⋙ (evaluation _ _).obj d
  change F.map _ ≫ F.map _ = F.map _ ≫ F.map _
  rw [← F.map_comp, ← F.map_comp]
  congr 1
  rw [← cancel_epi (QSlot.π X [q]), ← Category.assoc, QSlot.π_map, Category.assoc,
    QSlot.π_res, ← Category.assoc (QSlot.π X _), QSlot.π_res, QSlot.π_map]

lemma sections_layers [LinearOrder I] (d : T) {p q : Cut T} (eq : q = p + p) (le : p ≤ q)
    (hr : QSlot.Reg X p)
    (hc : Concentrated (QSlot X [p]) (d - p)) :
    IsSES
      ((Γmap (QSlot.tailTo X p p q eq.le).asNat').app d)
      ((Γmap (QSlot.shrink X le)).app d) := by
  subst q
  exact (hr.ses_tail_shrink p).ses_Γ hc

end

variable (C : Context) (s : Spec)
variable {u v w : Wrd Unit}

lemma deskAction_add (τ) (f g : hubX C u ⟶ hubX C v) :
    deskAction C s τ (f + g) = deskAction C s τ f + deskAction C s τ g :=
  sections_map_add [hubCut C s τ] (base (hub C).ref) f g

lemma deskAction_id (τ) (w) : deskAction C s τ (𝟙 (hubX C w)) = 𝟙 _ :=
  (toDesk C s τ).map_id _

lemma deskAction_comp (τ) (f : hubX C u ⟶ hubX C v) (g : hubX C v ⟶ hubX C w) :
    deskAction C s τ (f ≫ g) = deskAction C s τ f ≫ deskAction C s τ g :=
  (toDesk C s τ).map_comp ..

lemma deskAction_short (f : hubX C u ⟶ hubX C v) :
    deskAction C s 2 f ≫ shortDesk C s v = shortDesk C s u ≫ deskAction C s 1 f :=
  sections_map_shrink _ (hubCut_le_two C s) f

lemma deskAction_ses {τ} (hu : (box C s u τ).Sound) (hw : (box C s w τ).Sound)
    {f : hubX C u ⟶ hubX C v} {g : hubX C v ⟶ hubX C w} (h : IsSES f g) :
    IsSES (deskAction C s τ f) (deskAction C s τ g) :=
  (hw.blank.regular.ses h).ses_Γ hu.conc

lemma desk_layers
    (h : ((tray C s w).box (base (hub C).ref - (hubCut C s).val)).Sound) :
    IsSES (incDesk C s w) (shortDesk C s w) :=
  sections_layers (X := hubX C w) _ (hubCut_two C s) (hubCut_le_two C s)
    h.blank.regular.head h.conc

variable {C s}

@[expose] noncomputable def Swatch.toScript (S : Swatch C s) : Script C s where
  sound := S.sound
  represented := S.represented
  pmap V W f c τ := deskAction C s τ (S.pmap V W f c)
  asc V τ := deskAction C s τ (S.asc V)
  punit c τ := (toDesk C s τ).mapIso (S.punit c)
  pmap_comp := by intros; rw [S.pmap_comp, deskAction_comp]
  pmap_id := by intros; rw [S.pmap_id, deskAction_id]
  pmap_add := by intros; rw [S.pmap_add, deskAction_add]
  pmap_ses f g h c τ := deskAction_ses C s (S.sound ..) (S.sound ..) (S.pmap_ses f g h c)
  naturality := by intros; rw [← deskAction_comp, ← deskAction_comp, S.naturality]
  asc_unit τ :=
    ((toDesk C s τ).map_comp _ _).symm.trans (congrArg (toDesk C s τ).map S.asc_unit)
  short := shortDesk C s
  inc := incDesk C s
  layers w := desk_layers C s (S.sound ..)
  asc_short V := deskAction_short C s (S.asc V)
  asc_gInv := S.asc_gInv

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead
