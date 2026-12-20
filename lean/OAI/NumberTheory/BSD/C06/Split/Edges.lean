module

public import OAI.NumberTheory.BSD.C06.Split.LabelAction
public import OAI.NumberTheory.BSD.C06.Match.Edge
public import OAI.NumberTheory.BSD.C08.Slot.LabelDefs
public import OAI.NumberTheory.BSD.C08.Slot.Core
public import OAI.NumberTheory.BSD.C08.Slot.JointDefs
import OAI.NumberTheory.BSD.C08.Slot.Joint
import OAI.NumberTheory.BSD.C08.Slot.CoreProof
import OAI.NumberTheory.BSD.C08.Slot.Action

/-!
# Edge actions

On a triple product, edges are numbered 12, 23 and 13. This file
has basic calculus for labels on those edges: preservation,
intertwining and xfer. Includes corresponding slot abbreviations.

## Conventions
* `w.edge13 Y`: label or cut
* `w.rel_edge13 Y`: relation through `link13 X Y Z`
* `Slot.edge13 X Y Z`: slot, abbreviation unfolded by simp
* `Slot.edge13_label`: slot action agrees
* `Label.ev_edge13`: on any event

`Label.edge12` is an abbreviation of `Label.left`. For `ev`
use `rw [Label.ev_edge12]` (simp may prefer `ev_left`).
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.BSD OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj

section

variable {α : Type*} [MeasurableSpace α] {C : Stage} {X X' Y Y' Z Z' : C.Obj}

namespace OAI.NumberTheory.BSD.Label

variable [C.Full]

section
variable {u : Label X.Cut α}

theorem Intertwines.iso {v : Label Y.Cut α} {f : X ⟶ₒ Y} {g : X' ⟶ₒ Y'}
    {a : X ≅ₒ X'} {b : Y ≅ₒ Y'}
    (hu : u.Intertwines f v) (h : Sq a.hom b.hom f g) :
    (u.iso a).Intertwines g (v.iso b) :=
  (u.rel_iso a).intertwines h.toLink (v.rel_iso b) hu

theorem iso_preserves_iff (a : X ≅ₒ X') {U : X.Cut} :
    (u.iso a).Preserves (a.hom.map U) ↔ u.Preserves U :=
  (u.rel_iso a).preserves_iff (a.rel_map_cut _)

theorem Preserves.iso {U : X.Cut} (hu : u.Preserves U) (a : X ≅ₒ X') :
    (u.iso a).Preserves (a.hom.map U) :=
  (iso_preserves_iff a).mpr hu

end

end OAI.NumberTheory.BSD.Label

variable [C.Tensor]
variable {f : X ⟶ₒ X'} {g : Y ⟶ₒ Y'} {h : Z ⟶ₒ Z'}
variable {U : (X ⊗ₒ Y).Cut} {V : (Y ⊗ₒ Z).Cut} {W : (X ⊗ₒ Z).Cut}

variable [C.Full] [C.TensorVol]
variable {u : Label (X ⊗ₒ Y).Cut α} {u' : Label (X' ⊗ₒ Y').Cut α}
variable {v : Label (Y ⊗ₒ Z).Cut α} {v' : Label (Y' ⊗ₒ Z').Cut α}
variable {w : Label (X ⊗ₒ Z).Cut α} {w' : Label (X' ⊗ₒ Z').Cut α}

namespace OAI.NumberTheory.BSD.Label

theorem Intertwines.edge12 (hu : u.Intertwines (f ⊗ₕ g) u') (h : Z ⟶ₒ Z') :
    (u.edge12 Z).Intertwines ((f ⊗ₕ g) ⊗ₕ h) (u'.edge12 Z') :=
  hu.left h

theorem Intertwines.edge23 (hv : v.Intertwines (g ⊗ₕ h) v') (f : X ⟶ₒ X') :
    (v.edge23 X).Intertwines ((f ⊗ₕ g) ⊗ₕ h) (v'.edge23 X') :=
  (hv.right f).iso (assoc_sq f g h).vinv

theorem Intertwines.edge13 (hw : w.Intertwines (f ⊗ₕ h) w') (g : Y ⟶ₒ Y') :
    (w.edge13 Y).Intertwines ((f ⊗ₕ g) ⊗ₕ h) (w'.edge13 Y') :=
  (hw.edge23 g).iso ((braid_sq g f).tens (.vid h))

section
variable (u v w)

omit [C.TensorVol] in
theorem rel_edge12 (Z : C.Obj) : (link12 X Y Z).relLabel u (u.edge12 Z) :=
  u.rel_left Z

theorem rel_edge23 (X : C.Obj) : (link23 X Y Z).relLabel v (v.edge23 X) :=
  (v.rel_right X).relink _

theorem rel_edge13 (Y : C.Obj) : (link13 X Y Z).relLabel w (w.edge13 Y) :=
  (w.rel_edge23 Y).relink _

theorem ev_edge12 (Z : C.Obj) (s : Set α) :
    (u.edge12 Z).ev s = (u.ev s).edge12 Z :=
  ((u.rel_edge12 Z).ev s).unique (Cut.rel_edge12 ..)

theorem push_edge12 (Z : C.Obj) : u.Push (·.edge12 Z) (u.edge12 Z) :=
  fun s _ => u.ev_edge12 Z s

theorem mass_edge12 (Z : C.Obj) :
    (u.edge12 Z).mass = ENNReal.ofReal Z.vol • u.mass :=
  (u.rel_edge12 Z).mass_of_scales Z.scales_tensRight

theorem edge12_iso_tens (e : X ≅ₒ X') (d : Y ≅ₒ Y') (a : Z ≅ₒ Z') :
    (u.edge12 Z).iso ((e.tens d).tens a) =
      (u.iso (e.tens d)).edge12 Z' :=
  (iso_eq_iff_intertwines ..).mpr ((u.intertwines_iso (e.tens d)).edge12 a.hom)

@[simp] theorem ev_edge23 (X : C.Obj) (s : Set α) :
    (v.edge23 X).ev s = (v.ev s).edge23 X :=
  ((v.rel_edge23 X).ev s).unique (Cut.rel_edge23 ..)

theorem push_edge23 (X : C.Obj) : v.Push (·.edge23 X) (v.edge23 X) :=
  fun s _ => v.ev_edge23 X s

theorem mass_edge23 (X : C.Obj) :
    (v.edge23 X).mass = ENNReal.ofReal X.vol • v.mass :=
  (v.rel_edge23 X).mass_of_scales X.scales_tensLeft

theorem edge23_iso_tens (e : X ≅ₒ X') (d : Y ≅ₒ Y') (a : Z ≅ₒ Z') :
    (v.edge23 X).iso ((e.tens d).tens a) =
      (v.iso (d.tens a)).edge23 X' :=
  (iso_eq_iff_intertwines ..).mpr ((v.intertwines_iso (d.tens a)).edge23 e.hom)

@[simp] theorem ev_edge13 (Y : C.Obj) (s : Set α) :
    (w.edge13 Y).ev s = (w.ev s).edge13 Y :=
  ((w.rel_edge13 Y).ev s).unique (Cut.rel_edge13 ..)

theorem push_edge13 (Y : C.Obj) : w.Push (·.edge13 Y) (w.edge13 Y) :=
  fun s _ => w.ev_edge13 Y s

theorem mass_edge13 (Y : C.Obj) :
    (w.edge13 Y).mass = ENNReal.ofReal Y.vol • w.mass :=
  (w.rel_edge13 Y).mass_of_scales Y.scales_tensLeft

theorem edge13_iso_tens (e : X ≅ₒ X') (d : Y ≅ₒ Y') (a : Z ≅ₒ Z') :
    (w.edge13 Y).iso ((e.tens d).tens a) =
      (w.iso (e.tens a)).edge13 Y' :=
  (iso_eq_iff_intertwines ..).mpr ((w.intertwines_iso (e.tens a)).edge13 d.hom)

end

theorem Preserves.edge12 (hu : u.Preserves U) (Z : C.Obj) :
    (u.edge12 Z).Preserves (U.edge12 Z) :=
  (u.rel_edge12 Z).preserves (U.rel_edge12 Z) hu

theorem edge12_preserves_iff (hZ : 0 < Z.vol) :
    (u.edge12 Z).Preserves (U.edge12 Z) ↔ u.Preserves U := by
  have := Z.scales_tensRight.faithful hZ.ne'
  exact (u.rel_edge12 Z).preserves_iff (U.rel_edge12 Z)

theorem Preserves.edge23 (hv : v.Preserves V) (X : C.Obj) :
    (v.edge23 X).Preserves (V.edge23 X) :=
  (v.rel_edge23 X).preserves (V.rel_edge23 X) hv

theorem edge23_preserves_iff (hX : 0 < X.vol) :
    (v.edge23 X).Preserves (V.edge23 X) ↔ v.Preserves V := by
  have := X.scales_tensLeft.faithful hX.ne'
  exact (v.rel_edge23 X).preserves_iff (V.rel_edge23 X)

theorem Preserves.edge13 (hw : w.Preserves W) (Y : C.Obj) :
    (w.edge13 Y).Preserves (W.edge13 Y) :=
  (w.rel_edge13 Y).preserves (W.rel_edge13 Y) hw

theorem edge13_preserves_iff (hY : 0 < Y.vol) :
    (w.edge13 Y).Preserves (W.edge13 Y) ↔ w.Preserves W := by
  have := Y.scales_tensLeft.faithful hY.ne'
  exact (w.rel_edge13 Y).preserves_iff (W.rel_edge13 Y)

end OAI.NumberTheory.BSD.Label

namespace OAI.NumberTheory.ShaFiniteness.Stage.AddFun.Link

variable {D : Stage} [D.Full] [D.Tensor] [D.TensorVol]
variable {x y z : D.Obj} {F : AddFun C D} [F.RExact] [F.Scaling] [F.Monoidal]
variable {l : F.Link X x} {m : F.Link Y y} {n : F.Link Z z}

@[xfer] theorem relLabel.edge12 {p : Label (x ⊗ₒ y).Cut α}
    (hu : (l.tens m).relLabel u p) (n : F.Link Z z) :
    ((l.tens m).tens n).relLabel (u.edge12 Z) (p.edge12 z) :=
  hu.left n

@[xfer] theorem relLabel.edge23 {p : Label (y ⊗ₒ z).Cut α}
    (hv : (m.tens n).relLabel v p) (l : F.Link X x) :
    ((l.tens m).tens n).relLabel (v.edge23 X) (p.edge23 x) :=
  (hv.right l).iso (l.rel_assoc m n).symm

@[xfer] theorem relLabel.edge13 {p : Label (x ⊗ₒ z).Cut α}
    (hw : (l.tens n).relLabel w p) (m : F.Link Y y) :
    ((l.tens m).tens n).relLabel (w.edge13 Y) (p.edge13 y) :=
  (hw.edge23 m).iso ((m.rel_braid l).tens n.rel_refl)

end OAI.NumberTheory.ShaFiniteness.Stage.AddFun.Link

namespace OAI.NumberTheory.BSD.Label

variable {A : X.Cut} {B : Y.Cut} {S : Z.Cut}

/-! Preservation of rectangles. -/

theorem Preserves.edge23_tens (hv : v.Preserves (B ⊗ₛ S)) (A : X.Cut) :
    (v.edge23 X).Preserves ((A ⊗ₛ B) ⊗ₛ S) := by
  simpa [Label.edge23] using (hv.right A).iso (X.assoc Y Z).symm

theorem Preserves.edge13_tens (hw : w.Preserves (A ⊗ₛ S)) (B : Y.Cut) :
    (w.edge13 Y).Preserves ((A ⊗ₛ B) ⊗ₛ S) := by
  simpa [Label.edge13] using (hw.edge23_tens B).iso ((Y.braid X).tens (.refl Z))

theorem edge23_preserves_tens_iff (hX : 0 < X.vol) :
    (v.edge23 X).Preserves ((⊤ ⊗ₛ B) ⊗ₛ S) ↔ v.Preserves (B ⊗ₛ S) := by
  simpa [Cut.edge23] using edge23_preserves_iff (v := v) (V := B ⊗ₛ S) hX

theorem edge13_preserves_tens_iff (hY : 0 < Y.vol) :
    (w.edge13 Y).Preserves ((A ⊗ₛ ⊤) ⊗ₛ S) ↔ w.Preserves (A ⊗ₛ S) := by
  simpa [Cut.edge13, Cut.edge23] using edge13_preserves_iff (w := w) (W := A ⊗ₛ S) hY

end OAI.NumberTheory.BSD.Label
end

/-! ## Edge slots

These abbreviations are unfolded by simp, so position checking
uses the same normal forms without aliases.
-/

namespace OAI.NumberTheory.ShaFiniteness.Stage.Slot

variable {C : Stage} [C.Tensor]

@[simp] abbrev edge12 (X Y Z : C.Obj) : Slot (X ⊗ₒ Y) ((X ⊗ₒ Y) ⊗ₒ Z) :=
  left ..

@[simp] abbrev edge23 (X Y Z : C.Obj) : Slot (Y ⊗ₒ Z) ((X ⊗ₒ Y) ⊗ₒ Z) :=
  (iso (X.assoc Y Z).symm).comp (right ..)

@[simp] abbrev edge13 (X Y Z : C.Obj) : Slot (X ⊗ₒ Z) ((X ⊗ₒ Y) ⊗ₒ Z) :=
  (iso ((Y.braid X).tens (.refl Z))).comp (edge23 Y X Z)

variable {X X' Y Y' Z Z' : C.Obj}

section
variable [C.Strict] [C.TensorVol]

theorem edge12_cut (U : (X ⊗ₒ Y).Cut) (Z : C.Obj) :
    (edge12 X Y Z).cut U = U.edge12 Z := by
  simp [Cut.edge12]

theorem edge23_cut (X : C.Obj) (V : (Y ⊗ₒ Z).Cut) :
    (edge23 X Y Z).cut V = V.edge23 X := by
  simp [Cut.edge23]

theorem edge13_cut (W : (X ⊗ₒ Z).Cut) (Y : C.Obj) :
    (edge13 X Y Z).cut W = W.edge13 Y := by
  rw [edge13, comp_cut, iso_cut, edge23_cut, Cut.edge13]

end

section
variable [C.Full] [C.TensorVol] {α : Type*} [MeasurableSpace α]

theorem edge12_label (u : Label (X ⊗ₒ Y).Cut α) (Z : C.Obj) :
    (edge12 X Y Z).label u = u.edge12 Z := by
  symm
  exact Label.Push.eq_push' fun s _ => by rw [Label.ev_edge12, edge12_cut]

theorem edge23_label (X : C.Obj) (v : Label (Y ⊗ₒ Z).Cut α) :
    (edge23 X Y Z).label v = v.edge23 X := by
  symm
  exact Label.Push.eq_push' fun s _ => by rw [Label.ev_edge23, edge23_cut]

theorem edge13_label (w : Label (X ⊗ₒ Z).Cut α) (Y : C.Obj) :
    (edge13 X Y Z).label w = w.edge13 Y := by
  symm
  exact Label.Push.eq_push' fun s _ => by rw [Label.ev_edge13, edge13_cut]

end

variable [Core C] (p : Slot X X') (q : Slot Y Y') (r : Slot Z Z')

theorem tens_comp_edge12 :
    ((p.tens q).tens r).comp (edge12 X Y Z) = (edge12 X' Y' Z').comp (p.tens q) :=
  tens_comp_left ..

theorem tens_comp_edge23 :
    ((p.tens q).tens r).comp (edge23 X Y Z) = (edge23 X' Y' Z').comp (q.tens r) := by
  apply ext_lr <;> simp

theorem tens_comp_edge13 :
    ((p.tens q).tens r).comp (edge13 X Y Z) = (edge13 X' Y' Z').comp (p.tens r) := by
  apply ext_lr <;> simp

end OAI.NumberTheory.ShaFiniteness.Stage.Slot

/-! ## Checking the cocycle condition via joint triples -/

open OAI.NumberTheory.ShaFiniteness.Stage.Slot

theorem OAI.NumberTheory.BSD.Label.isCocycle_of_joint
    {C : Stage} [C.Full] [C.Tensor] [C.TensorVol] {Y : C.Obj}
    {G : Type*} [Group G] [MeasurableSpace G]
    (u : Label (Y ⊗ₒ Y).Cut G) (hY : Y.vol = 1)
    (h : ∀ (A : C.Obj), A.vol = 1 →
      ∀ (p : Fin 3 → Slot Y A) (j : Joint p),
        Label.MulRel ((j.pair 0 1 (by decide)).label u)
          ((j.pair 1 2 (by decide)).label u) ((j.pair 0 2 (by decide)).label u)) :
    u.IsCocycle := by
  let b := ![Slot.left Y Y, Slot.right Y Y]
  have jb : Joint b :=
    joint_fin_cons (joint_subsingleton (fun _ : Fin 1 => Slot.id Y))
      (apart_left_right ..) rfl (by intro i; fin_cases i; simp [b])
  let p :=
    ![(Slot.edge12 Y Y Y).comp (b 0), (Slot.edge12 Y Y Y).comp (b 1), Slot.right _ Y]
  have ha : (p 0).Apart (Slot.edge23 Y Y Y) := ⟨Slot.iso (Y.assoc Y Y).symm, by simp [p, b], rfl⟩
  have j : Joint p := joint_fin_cons jb ha rfl (by intro i; fin_cases i <;> simp [p, b])
  have h₁ : j.pair 0 1 (by decide) = Slot.edge12 Y Y Y := by
    apply ext_lr <;> simp [Joint.pair, p, b]
  have h₂ : j.pair 1 2 (by decide) = Slot.edge23 Y Y Y := by
    apply ext_lr <;> simp [Joint.pair, p, b]
  have h₃ : j.pair 0 2 (by decide) = Slot.edge13 Y Y Y := by
    apply ext_lr <;> simp [Joint.pair, p, b]
  have r := h _ (by simp [hY]) p j
  rw [h₁, h₂, h₃, edge12_label, edge23_label, edge13_label] at r
  exact r
