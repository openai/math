module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Germ.Certificate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Peel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Germ.Optic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Spec
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Paths

/-!
# Image of the Betti reading

At the sensors, match the reading into the scalar sheet to the pin
rigged with the unary-seed tools from the integral insertion.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section
namespace BSD.P5.Windfall
open P2 P4 BSD.Bound Log _root_.CategoryTheory CategoryTheory SharedCat
open Short ShelfSpot

namespace Draft
variable {α : Type} {b : Budget α}

variable {C : Context} {P : Primary}
  {B : α → AxBlock ℝ Unit} {c : α → ℝ} (u : Draft C P b B () c)
  (d : OTb b.loose Unit) (s : Cut (Ctrl b.loose.u ℝ))

theorem fixed : Germ.Fixed u.word := ⟨P.obj.ι, fun _ => rfl⟩

theorem boot : Germ.Boot C.model.catalog b.loose B u.word :=
  u.fixed.boot _ _ u.allows

theorem paperBoot : Germ.Boot C.model.catalog b B u.word :=
  u.fixed.boot _ _ u.allows

theorem ap_post :
    (u.wireRig d).ap (u.pinRig d s) (u.post d s) =
      Germ.read C.R B u.word d s :=
  u.post_seen d s

theorem ap_tear {s t} (h : s ≤ t) :
    (u.pinRig d t).ap (u.pinRig d s) (u.tear d h) =
      Germ.snip C.R B u.word d h :=
  u.tear_seen d h

end Draft
end BSD.P5.Windfall
end

/-!
# A concrete display of the scalar sheets

Write the displayed sensor reading using the comparison of the
integral unary seed tools. Work even at original budget.
-/

@[expose] public noncomputable section
namespace BSD.P5.Windfall
open P2 P4 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log _root_.CategoryTheory CategoryTheory SharedCat

namespace Draft
open Germ

variable {α : Type} {b : Budget α}

variable {C : Context} {P : Primary}
  {B : α → AxBlock ℝ Unit} {c : α → ℝ} (u : Draft C P b B () c)
  (d : OTb b.loose Unit) (s : Cut (Ctrl b.loose.u ℝ))

variable {s} {p : Ctrl b.loose.u Pole} {l r : Ctrl b.loose.u ℝ}
variable (h : Aligned p l r s)

/-- Concrete arch band with the original budget. -/
abbrev pane (l r : Ctrl b.loose.u ℝ) :=
  glass C.R B u.fixed (Ctrl.reindex id b.loose_lin l) (Ctrl.reindex id b.loose_lin r)

abbrev board (l r : Ctrl b.loose.u ℝ) : Obj (House C.R b.loose B) :=
  (Obj.change (ease C.R b B)).obj ((reps _).obj (u.pane l r))

abbrev boardRig (l r : Ctrl b.loose.u ℝ) := filmRig C.R B l r u.fixed

include h in theorem paperAligned :
    Aligned (b := b) (Ctrl.reindex id b.loose_lin p)
      (Ctrl.reindex id b.loose_lin l) (Ctrl.reindex id b.loose_lin r) (atPaper s) where
  aligned := h.aligned
  eq := by
    exact without_expected_type (congrArg (fun t : OTb b.loose Unit => t.reindex id b.loose_lin)
      h.eq).trans (Twist.reindex_unary id b.loose_lin () _)

abbrev paneRig (l r : Ctrl b.loose.u ℝ) :=
  filmRig (b := b) C.R B (Ctrl.reindex id b.loose_lin l) (Ctrl.reindex id b.loose_lin r) u.fixed

instance scrub_faithful (R : Realization) [R.World] {I : Type}
    (D : α → AxBlock ℝ I) :
    (reps _ ⋙ saw R b D ⋙ scrub R b D).Faithful where
  map_injective {X Y} _ _ h := by
    have p (Z : House R b D) : (Rig.taut (saw R b D) ((reps _).obj Z)).Represented :=
      ⟨_,⟨Iso.refl _⟩⟩
    exact (reps _ ⋙ saw R b D).map_injective
      (scrub_injective (p X).sense (p Y).sense h)

theorem exists_view :
    ∃ e : (u.paperPin (poleTw p) s).rep ≅ (reps _).obj (u.pane l r),
      (faded (u.paperPin (poleTw p) s)).ap (u.paneRig l r) e.hom =
        (viewer C.R B u.word (paperAligned h)).hom :=
  without_expected_type (u.paperBoot.lIso_viewer u.fixed (paperAligned h)).iso
    (u.paperBoot.represented _ _) ⟨_, ⟨Iso.refl _⟩⟩

def paneIso : (u.paperPin (poleTw p) s).rep ≅ (reps _).obj (u.pane l r) :=
  (exists_view u h).choose

abbrev importRig (d s) := faded ((u.paperPin d s).pull id b.linLe_loose.le)

def screen :
    (Obj.change (ease C.R b B)).obj (u.paperPin (poleTw p) s).rep ≅ u.board l r :=
  (Obj.change (ease C.R b B)).mapIso (u.paneIso h)

theorem viewer_paper :
    (viewer C.R B u.word (paperAligned h)).hom = (viewer C.R B u.word h).hom :=
  rfl

theorem ap_import :
    (u.importRig (poleTw p) s).ap (u.boardRig l r) (u.screen h).hom =
      (faded (u.paperPin (poleTw p) s)).ap (u.paneRig l r) (u.paneIso h).hom :=
  rfl

theorem screen_ap :
    (u.importRig (poleTw p) s).ap (u.boardRig l r) (u.screen h).hom =
      (viewer C.R B u.word h).hom :=
  (u.ap_import h).trans (((u.exists_view h).choose_spec).trans (u.viewer_paper h))

/-- Displaying the scalar sheet. -/
def window : u.Sheet (poleTw p) s ≅ u.board l r :=
  (u.paper_pin _ _).symm ≪≫ u.screen h

private theorem unpin {D E : Type*} [Category* D] [Category* E] {F : D ⥤ E}
    {a z : E} {x y : Rig F a} {k : Rig F z} {e : x.rep ≅ y.rep} {f}
    {g : a ⟶ z} (he : x.ap y e.hom = 𝟙 _) (hf : x.ap k f = g) :
    y.ap k (e.inv ≫ f) = g := by
  rw [← Category.id_comp (y.ap _ _), ← he, ← Rig.ap_comp, e.hom_inv_id_assoc]
  exact hf

theorem ap_window :
    (faded (u.pinRig (poleTw p) s)).ap (u.boardRig l r) (u.window h).hom =
      (viewer C.R B u.word h).hom := by
  have he : (u.importRig (poleTw p) s).ap (faded (u.pinRig (poleTw p) s))
      (u.paper_pin _ _).hom = 𝟙 _ := by
    unfold importRig faded
    rw [Rig.ap_after, u.paper_pin_ap]
    exact CategoryTheory.Functor.map_id ..
  exact without_expected_type unpin he (u.screen_ap h)

theorem ap_display :
    (faded (u.wireRig (poleTw p))).ap (u.boardRig l r)
      (u.post (poleTw p) s ≫ (u.window h).hom) =
      showWire C.R B u.word h := by
  refine (Rig.ap_comp _ (faded (u.pinRig _ _)) _ _ _).trans ?_
  rw [u.ap_window]
  unfold faded
  rw [Rig.ap_after, u.ap_post]
  rfl

end Draft
end BSD.P5.Windfall
end

/-!
# Window prices

The sheet display is sharply priced.
-/

public section
namespace BSD.P5.Windfall
open P2 P4 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log _root_.CategoryTheory CategoryTheory SharedCat

namespace Draft
open Germ
variable {α : Type} {b : Budget α}
variable {C : Context} {P : Primary} {c : α → ℝ}

theorem paper_pin_paid {I : Type} [Finite I] [LinearOrder I]
    {B : α → AxBlock ℝ I} {x : I} (u : Draft C P b B x c) (d : OTb b.loose I)
    (s : Cut (Ctrl b.loose.u ℝ)) :
    (premium C.R b B (u.paperPin d s).rep).PIso (u.sheet d s) (u.paper_pin d s) := by
  exact without_expected_type ink_slot C u.paperValid rfl
    (u.paper_slot s).reg (u.paper_desc s) (d.reindex id b.loose_lin)

variable {B : α → AxBlock ℝ Unit} (u : Draft C P b B () c)

theorem window_paid {p : Ctrl b.loose.u Pole} {l r : Ctrl b.loose.u ℝ}
    {s} (h : Aligned p l r s) :
    (u.sheet (poleTw p) s).PIso
      (premium C.R b B ((reps _).obj (u.pane l r))) (u.window h) :=
  (u.paper_pin_paid ..).symm.trans (premium_pIso C.R b B true (u.paneIso h))

end Draft
end BSD.P5.Windfall
end

/-!
# Camera setup

Uniform twists in arch coordinates; a film rig for sheet
with `tear` sensed as crop; displaying arrows.
-/

@[expose] public noncomputable section
namespace BSD.P5.Windfall
open P2 P4 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log _root_.CategoryTheory CategoryTheory SharedCat
open Germ P3 P3.Odd

variable {α : Type} {b : Budget α}

structure Lens (b : Budget α) where
  p : Ctrl b.loose.u Pole
  sets : α → Backdrop
  left : Ctrl b.loose.u ℝ
  sit (i : α) : p i = (sets i).atDepth (left i)

namespace Lens
variable (l : Lens b)

abbrev d : OTb b.loose Unit := poleTw l.p

abbrev right (s : Cut (Ctrl b.loose.u ℝ)) := l.left + s.val

lemma atDepth (r : Backdrop) (s : ℝ) (x : PlaceOver (.infinite ())) :
    (r.atDepth s) x.lab = -s := by
  have h : r.pole x.lab = 0 := by
    rw [Backdrop.pole, PlaceOver.lab, Pole.uniform_inl, x.property]
    exact r.finite
  rw [Backdrop.atDepth, Pole.sub_apply, h, Pole.smul_apply, x.atBase_lab, mul_one, zero_sub]

lemma aligned (s) : Aligned l.p l.left (l.right s) s :=
  Germ.aligned (fun _ _ => by rw [l.sit, atDepth]) rfl

lemma width (i) : l.d.width () i = (l.sets i).mass - l.left i := by
  simp only [d,poleTw,iunary_eq,Twist.width_unary]
  change (l.p i).width = _
  rw [l.sit, Backdrop.atDepth_width]

lemma size : ExpLin b.loose.u (fun i => (l.sets i).size) := by
  apply (Backdrop.controlled_iff ..).mp
  have h : ∀ i, (l.sets i).pole = (l.p + heftPole _ (.infinite ()) l.left) i := by
    intro i
    rw [Ctrl.add_apply, heftPole_apply, l.sit, Backdrop.atDepth, sub_add_cancel]
  rw [funext h]
  exact Ctrl.controlled _

lemma obtain_lens {d : OTb b.loose Unit} (h : Uniform d) : ∃ l : Lens b, d = l.d := by
  choose m s e using h
  obtain ⟨k,hk,bk⟩ := (d.pole ()).controlled.pole_bound
  have ctl : ExpLin b.loose.u s := by
    obtain ⟨x⟩ := (inferInstance : Nonempty (PlaceOver (.infinite ())))
    refine hk.of_le' fun i => ?_
    simpa only [e, atDepth, abs_neg] using (bk i).depth x.lab
  use ⟨_,m,⟨s,ctl⟩,e⟩
  ext <;> simp [Lens.d,poleTw,iunary_eq]

end Lens

namespace Draft

variable {C : Context} {P : Primary} {B : α → AxBlock ℝ Unit} {c : α → ℝ}
  (u : Draft C P b B () c)
  (l : Lens b)
  (s t : Cut (Ctrl b.loose.u ℝ))

abbrev negative : House C.R b.loose B :=
  (ease C.R b B).obj (u.pane l.left (l.right s))

abbrev shots : α → Raw C.R.A :=
  filmRaw C.R B u.word l.left (l.right s)

abbrev scalarFilm (n : Toll b.loose) : u.shots l s ⟶ u.shots l s :=
  fun i => n.val i • 𝟙 _

abbrev cutFilm : u.shots l s ⟶ u.shots l t :=
  trimFilm C.R B u.word l.left (l.right s) l.left (l.right t)

abbrev sheetRig :=
  (faded (u.pinRig l.d s)).trans (viewer C.R B u.word (l.aligned s))

lemma sheet_repr : (u.sheetRig l s).Represented :=
  u.boot.represented l.d s

private theorem aperture {D E : Type*} [Category* D] [Category* E] {F : D ⥤ E}
    {a b c d : E} {x : Rig F a} {y : Rig F b} {i : a ≅ c} {j : b ≅ d}
    {f} {g : c ⟶ d}
    (h : x.ap y f ≫ j.hom = i.hom ≫ g) :
    (x.trans i).ap (y.trans j) f = g := by
  rw [← cancel_epi i.hom, ← h]
  simp [Rig.trans, Rig.ap]

private theorem changed {D E : Type*} [Category* D] [Category* E] {F : D ⥤ E}
    {a b : E} {x : Rig F a} {y : Rig F b} {i : a ≅ b}
    {f} (h : x.ap y f = i.hom) :
    (x.trans i).ap y f = 𝟙 _ := by
  rw [← cancel_epi i.hom, Category.comp_id]
  simpa [Rig.trans, Rig.ap] using h

lemma blank_screen :
    (u.sheetRig l s).ap (u.boardRig l.left (l.right s)) (u.window (l.aligned s)).hom = 𝟙 _ :=
  changed (u.ap_window (l.aligned s))

lemma frame_post :
    (faded (u.wireRig l.d)).ap (u.sheetRig l s) (u.post l.d s) =
      showWire C.R B u.word (l.aligned s) := by
  refine ((Category.comp_id _).symm.trans ?_).trans (u.ap_display (l.aligned s))
  rw [← u.blank_screen, ← Rig.ap_comp]

variable {s t}

lemma frame_tear (h : t ≤ s) :
    (u.sheetRig l s).ap (u.sheetRig l t) (u.tear l.d h) =
      play (u.cutFilm l s t) := by
  apply aperture
  unfold faded
  rw [Rig.ap_after, u.ap_tear]
  exact (viewer_trim C.R B u.word (l.aligned s) (l.aligned t) h).symm

def display (f : u.negative l s ⟶ u.negative l t) : u.Sheet l.d s ⟶ u.Sheet l.d t :=
  (u.window (l.aligned s)).hom ≫ (reps _).map f ≫ (u.window (l.aligned t)).inv

private theorem displays {D E : Type*} [Category* D] [Category* E] {F : D ⥤ E}
    {a b : E} {x y : Rig F a} {z w : Rig F b} {i : x.rep ≅ y.rep} {j : z.rep ≅ w.rep}
    (h : x.ap y i.hom = 𝟙 _) (k : z.ap w j.hom = 𝟙 _)
    {f} {g} (p : y.ap w f = g) :
    x.ap z (i.hom ≫ f ≫ j.inv) = g := by
  rw [← Category.comp_id (x.ap _ _), ← k, ← Rig.ap_comp, Category.assoc,
    Category.assoc, j.inv_hom_id, Category.comp_id, Rig.ap_comp _ y, h,
    Category.id_comp, p]

lemma frame_display (f : u.negative l s ⟶ u.negative l t) :
    (u.sheetRig l s).ap (u.sheetRig l t) (u.display l f) =
      play (w := u.word) (v := u.word) (s := l.left) (t := l.right s)
        (s' := l.left) (t' := l.right t) f.raw :=
  without_expected_type displays (u.blank_screen l s) (u.blank_screen l t) (snap_ap f)

variable (s)

private theorem throughCenter {D : Type*} [Category* D] [Preadditive D] {x : Obj D}
    (z : CatCenter D) (y : D) (e : x ≅ (reps D).obj y) :
    e.hom ≫ (reps _).map (z.app y) ≫ e.inv = z.onObj.app x := by
  rw [z.pairs_onObj, CatCenter.naturality_assoc, Iso.hom_inv_id, Category.comp_id]

lemma display_scalar (n : Toll b.loose) :
    u.display l (n.center.app (u.negative l s)) = n.center.onObj.app _ := by
  let e : u.Sheet l.d s ≅ (reps _).obj (u.negative l s) := u.window (l.aligned s)
  exact without_expected_type throughCenter n.center (u.negative l s) e

variable {s}

/-- `Shows l f raw` says that a sheet arrow is obtained by displaying
a VP arrow, a.k.a. matrix on the films that meets the ordinary
(loose-budget) support and tameness tests. -/
def Shows (f : u.Sheet l.d s ⟶ u.Sheet l.d t) (raw : u.shots l s ⟶ u.shots l t) : Prop :=
  ∃ g : u.negative l s ⟶ u.negative l t, g.raw = raw ∧ u.display l g = f

lemma shows_scalar (n : Toll b.loose) :
    u.Shows l (n.center.onObj.app _) (u.scalarFilm l s n) :=
  ⟨_,rfl,u.display_scalar l s n⟩

variable {u l}

lemma Shows.frame {f} {raw : u.shots l s ⟶ u.shots l t} (h : u.Shows l f raw) :
    (u.sheetRig l s).ap (u.sheetRig l t) f = play raw := by
  obtain ⟨g,rfl,rfl⟩ := h
  exact u.frame_display l g

end Draft
end BSD.P5.Windfall

end
end OAI.NumberTheory.BirchSwinnertonDyer
