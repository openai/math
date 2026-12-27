module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Seat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Soil
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SpectatorPlain

/-!
# Scalar gauge for a seat

Thickness-`j` leg slots at each axis, with spectators, at backdrop
twist. For nonempty seats this is already the ground slot of the
corresponding plate; on the blank seat the tower is constant through
thickness, and is just the spectators. All maps towards larger faces,
narrower slabs, higher backdrop twists and lower thickness are just
dressed restrictions (`dial` here for the rational arrow).
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
open _root_.CategoryTheory CategoryTheory Log BSD.Bound

open P2 SharedCat

variable {C : Context} {a b c : Seat} {j k l : ℕ}

lemma Seat.here (le : a ≤ b) (h : Here C b.face) : Here C a.face :=
  fun _ hx ↦ h (le.1 hx)

namespace Seat

def cuts (a : Seat) (j : ℕ) : Multiset (Cut (TT ℝ)) :=
  a.face.val.map fun x ↦ j • (a.slab x).cut x

@[simp] lemma blank_cuts (j) : blank.cuts j = 0 := rfl

@[simp] lemma placed_cuts (A : Plate) (j) :
    (placed A).cuts j = A.cuts j := rfl

lemma cut_mem (j) {x} (h : x ∈ a.face) : j • (a.slab x).cut x ∈ a.cuts j :=
  Multiset.mem_map.mpr ⟨x,h,rfl⟩

lemma cuts_le (le : a ≤ b) (lo : k ≤ j) : ∀ p ∈ a.cuts j, ∃ q ∈ b.cuts k, q ≤ p := by
  intro p h
  obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp h
  have nn (c : Cut (TT ℝ)) : 0 ≤ c := c.prop
  exact ⟨_,cut_mem _ (le.1 hx),(nsmul_le_nsmul_left (nn _) lo).trans
    (nsmul_le_nsmul_right (Slab.cut_anti x (le.2 x hx)) j)⟩

end Seat

namespace Backdrop

variable (D : Backdrop C)

lemma tab_plain : C.Plain D.box := ⟨D.axes, D.nonneg⟩

@[instance_reducible] def tab (a : Seat) (j : ℕ) : Dress C :=
  match a with
  | .blank => C.plain D.box
  | .placed A => D.baseFloor j (.cell A)

lemma tab_cell (a j) : (D.tab a j).cell = ⟨1,a.cuts j,D.rect⟩ := by cases a <;> rfl

@[simp] lemma tab_support (a j) : (D.tab a j).support = D.foot a.face := by
  cases a with
  | blank => rw [Seat.face_blank,foot_empty]; rfl
  | placed => rfl

lemma tab_valid (ha : Here C a.face) (j) : (D.tab a j).Valid := by
  cases a with
  | blank => exact D.tab_plain.valid
  | placed A => exact D.base_valid j (p:=.cell A) ha

abbrev tabQ (a : Seat) (j : ℕ) : QA C := (payQ C).obj (D.tab a j).raw

lemma tabZ_over (ha : Here C a.face) (j) :
    (D.tab a j).raw.over (C.inBlock (D.foot a.face)) := by
  rw [← tab_support D a j]
  exact (D.tab_valid ha j).over

lemma tabQ_over (ha : Here C a.face) (j) :
    (D.tabQ a j).over (C.inBlockQ (D.foot a.face)) :=
  fun r s ↦ (C.mem_inBlockQ _).mpr (D.tabZ_over ha j r s)

/-- Scalar restriction: used for all the operations of activation, thinning, rise. -/
def dial (a j) (E : Backdrop C) (b k) : D.tabQ a j ⟶ E.tabQ b k :=
  (payQ C).map ((D.tab a j).res (E.tab b k))

lemma dial_id (ha : Here C a.face) (j) : D.dial a j D a j = 𝟙 _ := by
  rw [dial,(D.tab_valid ha j).res_id]; exact (payQ C).map_id _

lemma dial_blank (j k) : D.dial .blank j D .blank k = 𝟙 _ :=
  D.dial_id (a:=.blank) (by simp [Here]) j

variable {D} {E F : Backdrop C}

lemma tab_refines (r : D ≤ E) (le : a ≤ b) (lo : k ≤ j) :
    (D.tab a j).cell.Refines (E.tab b k).cell := by
  rw [tab_cell,tab_cell]
  exact .of_le rfl (LegTwist.rectangle.monotone' r) (Seat.cuts_le le lo)

@[reassoc] lemma dial_dial (r : D ≤ E) (le : a ≤ b) (lo : k ≤ j)
    (r' : E ≤ F) (le' : b ≤ c) (lo' : l ≤ k) (hc : Here C c.face) :
    D.dial a j E b k ≫ E.dial b k F c l = D.dial a j F c l := by
  have hb := Seat.here le' hc
  have ha := Seat.here le hb
  exact ((payQ C).map_comp ..).symm.trans <| congrArg (payQ C).map
    ((D.tab_valid ha _).res_comp (E.tab_valid hb _) (F.tab_valid hc _)
      (tab_refines r le lo) (tab_refines r' le' lo'))

lemma dial_over (r : D ≤ E) (le : a ≤ b) (lo : k ≤ j) (hb : Here C b.face) :
    (D.dial a j E b k).over (C.inBlockQ (D.foot a.face ∪ E.foot b.face)) := by
  have ha := Seat.here le hb
  rw [← tab_support D a j, ← tab_support E b k]
  intro x y
  exact (C.mem_inBlockQ _).mpr <| (D.tab_valid ha j).res_over (E.tab_valid hb k)
    (tab_refines r le lo) x y

lemma dial_over_self (D : Backdrop C) (le : a ≤ b) (lo : k ≤ j) (hb : Here C b.face) :
    (D.dial a j D b k).over (C.inBlockQ (D.foot b.face)) := by
  simpa only [Set.union_eq_right.mpr (D.foot_mono le.1)] using dial_over (le_refl D) le lo hb

lemma dial_placed (A B : Plate) (r : D ≤ E) (t : Spanway j (.cell A) k (.cell B)) :
    D.dial (.placed A) j E (.placed B) k = plumb r t := rfl

end Backdrop
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
