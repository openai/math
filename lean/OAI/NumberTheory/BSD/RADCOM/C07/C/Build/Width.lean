module
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Build.System
import OAI.NumberTheory.BSD.RADCOM.Pencil.Diag.Basic

/-!
# Pin width utilities
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Braid.Setup.Pin

variable [EvalTheory] {T : Tower} {W : Coh} [W.Coords] {P : GoodSet}
  [W.RRegular P] {Γ : Setup T W P}

variable (s : Γ.Pin)

lemma width_step (c q) :
    s.width (step c s.y q) = s.width c + q • HMat.diagId {s.y} := by
  rw [width, width, diag_step (Finset.mem_singleton_self _), add_right_comm]

lemma width_step' {i} (h : i ≠ s.y) (c q) :
    s.width (step c i q) = s.width c := by
  rw [width, width, diag_step' (by simpa)]

lemma cable_obj (B c) :
    (s.cable B).obj c = Γ.place.red Γ.d ((s.v.vertical B s.w).obj (s.width c)) :=
  rfl

lemma cable_map (B c q r) :
    (s.cable B).map c s.y q r = Γ.place.redArr Γ.d
      ((s.v.vertical B s.w).map (s.width c) (s.width c + q • HMat.diagId {s.y}) r) := by
  rw [width, add_right_comm _ s.D]
  exact ite_eq_left (Finset.mem_singleton_self _)

lemma cable_map_off {i} (h : i ≠ s.y) (B c q r) :
    (s.cable B).map c i q r = ((s.cable B).obj c).id :=
  ite_eq_right (by simpa)

variable {s} [T.CoreBridge]

lemma Valid.dp (h : s.Valid) {c} (hc : Above 0 c) : (s.width c).DP s.S := by
  simpa [width,diag,Finset.singleton_union, h.memY] using
    (HMat.DP.diagOn_rat (s := {s.y}) (fun i _ => hc i)).add_union h.fixed

lemma Valid.diagonal (h : s.Valid) (c) :
    (s.width c).diagonal s.y = c s.y := by
  rw [width, HMat.diagonal_add, diagonal_diag, h.fixed.on.diagonal_eq_zero (i := s.y) (by simp)]
  simp

lemma Valid.vert_obj (h : s.Valid) (B) {c} (hc : Above 0 c) :
    (s.v.vertical B s.w).obj (s.width c) = (s.phase c).fam.S B s.w := by
  exact congrArg ((W.vertex P (.slot B s.w)).ob) (h.prep.obj (h.dp hc))

lemma Valid.obj_eq (h : s.Valid) (B) {c} (hc : Above 0 c) :
    (s.cable B).obj c = s.obj B c :=
  congrArg _ (h.vert_obj B hc)

end OAI.NumberTheory.BSD.RADCOM.Braid.Setup.Pin
