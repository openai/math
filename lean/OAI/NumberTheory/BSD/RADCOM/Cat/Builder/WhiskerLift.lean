module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.Whiskering
public import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.WireUnique
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Total

/-!
# Whiskering lifts

PP maps separately for each side, related by braid.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Builder

open Sheet Ob Arr
namespace Whiskering

variable {C : Sheet}

structure Lift (t : Whiskering C) (w : Wires C) extends t.Laws w where
  L : C.Ob → C.Map C
  R : C.Ob → C.Map C
  [totalL : ∀ X, (L X).Total]
  [totalR : ∀ X, (R X).Total]
  [ppL : ∀ X, (L X).PP]
  [ppR : ∀ X, (R X).PP]
  obL (X Y) : (L X).ob Y = t.prod X Y
  obR (X Y) : (R Y).ob X = t.prod X Y
  arrL (X) {f} : w.Has f → (L X).arr f = t.left X f
  arrR (Y) (f) :
    (R Y).arr f = t.braid Y f.tgt ⊚ (L Y).arr f ⊚ t.braid f.src Y
  cutL (X) {Y : C.Ob} {V} : V ≤ Y.full → (L X).cut V = t.cyl X Y V
  cutR (Y) {X : C.Ob} {U} : U ≤ X.full → (R Y).cut U = t.cylR X Y U

attribute [instance] Lift.totalL Lift.totalR Lift.ppL Lift.ppR

namespace Laws
variable {t : Whiskering C} {w : Wires C} (h : t.Laws w)
include h

theorem src_braid (X Y) : (t.braid X Y).src = t.prod X Y := (h.braid_on X Y).src

theorem tgt_braid (X Y) : (t.braid X Y).tgt = t.prod Y X := (h.braid_on X Y).tgt

theorem iso_braid (X Y) : (t.braid X Y).Iso :=
  ⟨mono_of_left_inv (g := t.braid Y X) (by rw [h.braid_braid, h.src_braid]),
   epi_of_right_inv (g := t.braid Y X) (by rw [h.braid_braid, h.tgt_braid])⟩

theorem inv_braid (X Y) : (t.braid X Y).inv = t.braid Y X := by
  apply (h.iso_braid X Y).inv_eq_of_left
  · simp [h.src_braid, h.tgt_braid]
  · rw [h.braid_braid, h.src_braid]

/-- Cancellation by postcomposition. -/
theorem braid_cancel {X Y} {a b : C.Arr} (ha : a.tgt = t.prod X Y)
    (hb : b.tgt = t.prod X Y)
    (e : t.braid X Y ⊚ a = t.braid X Y ⊚ b) : a = b := by
  replace e := congrArg (fun f => t.braid Y X ⊚ f) e
  simpa [← comp_assoc, h.braid_braid, ha, hb] using e

theorem braid_map {X Y} {U} (hu : U ≤ (t.prod X Y).full) :
    (t.braid Y X).map ((t.braid X Y).map U) = U := by
  rw [← map_comp, h.braid_braid, map_id, inf_eq_left.mpr hu]

end Laws

namespace Lift
variable {t : Whiskering C} {w : Wires C} (l : t.Lift w)
variable {X Y Z : C.Ob} {U V W : C.Cut} {f g : C.Arr}

attribute [simp] obL obR

theorem fullL (X Y : C.Ob) : (l.L X).cut Y.full = (t.prod X Y).full := by
  rw [Map.cut_fullT, l.obL]

theorem fullR (X Y : C.Ob) : (l.R Y).cut X.full = (t.prod X Y).full := by
  rw [Map.cut_fullT, l.obR]

theorem leL (X) (hv : V ≤ Y.full) : (l.L X).cut V ≤ (t.prod X Y).full := by
  rw [← l.fullL]; exact Map.cut_mono _ hv

theorem leR (Y) (hu : U ≤ X.full) : (l.R Y).cut U ≤ (t.prod X Y).full := by
  rw [← l.fullR]; exact Map.cut_mono _ hu

theorem right (Y) (wf : w.Has f) : (l.R Y).arr f = t.right f Y := by
  rw [l.arrR, l.arrL Y wf]; rfl

theorem braidL (X) (f) : t.braid X f.tgt ⊚ (l.L X).arr f =
    (l.R X).arr f ⊚ t.braid X f.src := by
  rw [l.arrR, comp_assoc, comp_assoc, l.braid_braid, comp_id (by simp)]

theorem braidR (Y) (f) : t.braid f.tgt Y ⊚ (l.R Y).arr f =
    (l.L Y).arr f ⊚ t.braid f.src Y := by
  rw [l.arrR, ← comp_assoc, l.braid_braid, id_comp (by simp)]

theorem swapL (X) (hv : V ≤ Y.full) :
    (t.braid X Y).map ((l.L X).cut V) = (l.R X).cut V := by
  rw [l.cutL X hv, l.cutR X hv]; rfl

theorem swapR (Y) (hu : U ≤ X.full) :
    (t.braid X Y).map ((l.R Y).cut U) = (l.L Y).cut U := by
  rw [← l.swapL Y hu, l.braid_map (l.leL Y hu)]

theorem hex (X Y Z) : t.braid (t.prod X Y) Z =
    (l.R Y).arr (t.braid X Z) ⊚ (l.L X).arr (t.braid Y Z) := by
  rw [l.braid_prod, l.right Y (l.braid_wire ..), l.arrL X (l.braid_wire ..)]

theorem hex' (X Y Z) : t.braid Z (t.prod X Y) =
    (l.L X).arr (t.braid Z Y) ⊚ (l.R Y).arr (t.braid Z X) := by
  have i := l.iso_braid X Z
  have j := l.iso_braid Y Z
  rw [← l.inv_braid, l.hex,
    inv_comp_eq ((l.R Y).iso_arrT i) ((l.L X).iso_arrT j),
    ← (l.L X).arr_invT j, ← (l.R Y).arr_invT i, l.inv_braid, l.inv_braid]
  simp [l.tgt_braid, l.src_braid, l.prod_assoc]

/-- Crossed naturality. -/
def Inter (f g : C.Arr) : Prop :=
  (l.L f.tgt).arr g ⊚ (l.R g.src).arr f = (l.R g.tgt).arr f ⊚ (l.L f.src).arr g

theorem inter_symm (h : l.Inter g f) : l.Inter f g := by
  unfold Inter at *
  apply l.braid_cancel (X := f.tgt) (Y := g.tgt) (by simp) (by simp)
  rw [← comp_assoc, l.braidL, comp_assoc, l.braidR]
  conv => rhs; rw [← comp_assoc, l.braidR, comp_assoc, l.braidL]
  rw [← comp_assoc, ← h, comp_assoc]

/-- Transforming left whiskers on cuts. -/
def Slides (f : C.Arr) : Prop :=
  ∀ ⦃Y : C.Ob⦄ ⦃V⦄, V ≤ Y.full →
    ((l.R Y).arr f).map ((l.L f.src).cut V) ≤ (l.L f.tgt).cut V

theorem inter_of (slide : l.Slides f) (wire : ∀ g, w.Has g → l.Inter f g) (g) :
    l.Inter f g :=
  w.natural (l.L f.src) (l.L f.tgt) (fun Y => (l.R Y).arr f)
    (fun _ => by simp) wire (fun _ _ hv => slide hv) g

theorem slides_wire (wf : w.Has f) : l.Slides f := by
  intro Y V hv
  rw [l.right Y wf, l.cutL _ hv, l.cutL _ hv]
  exact l.slide wf hv

theorem inter_wire (wf : w.Has f) (g) : l.Inter f g := by
  refine l.inter_of (l.slides_wire wf) ?_ g
  intro a wa
  unfold Inter
  rw [l.right _ wf, l.right _ wf, l.arrL _ wa, l.arrL _ wa]
  exact l.interchange wf wa

theorem inter_of_slides (hf : l.Slides f) (g) : l.Inter f g :=
  l.inter_of hf (fun _ wa => l.inter_symm (l.inter_wire wa _)) g

end Lift
end Whiskering

end OAI.NumberTheory.BSD.RADCOM.Builder
