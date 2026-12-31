module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Banks
import Mathlib.Tactic.Linarith

/-!
Unary obstruction calculation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

variable {P : Type*} [AddCommGroup P] [Fuel P] [Lattice P] [Banks P]
  {i j : ℕ} {t : Weight} {p q : P} {s : Bool} {B C : Box P}

omit [Fuel P] [Lattice P] [Banks P] in
theorem put_put (B : Box P) (i x y) :
    put (put B i x) i y = put B i y := by
  ext j; rcases eq_or_ne i j with rfl|ne
  · rw [put_at,put_at]
  rw [put_away ne, put_away ne, put_away ne]

omit [Lattice P] [Banks P] in
theorem debt_put (t : Weight) (B : Box P) (i x) :
    (t.atBox (put B i x)).w i = -debt t i x := by
  rw [Weight.atBox_w, put_at, debt, neg_neg]

/-- Box capped at p on one territory. -/
def face (B : Box P) (i : ℕ) (p : P) (s : Bool) :=
  put B i (shiftOn (B i) p s)

theorem shiftOn_sub (p q : P) (s) : shiftOn q p s = q - bank s (q-p) := by
  rw [shiftOn, map_sub, map_sub]; abel

theorem face_cut (B : Box P) (i p s) : face B i p s = cut B i (bank s (B i-p)) := by
  rw [face,put,shiftOn_sub,sub_sub_cancel]

theorem face_edge (B : Box P) (i p s) : bank s (face B i p s i) = bank s p := by
  rw [face, put_at, shiftOn_here]

theorem face_away (ne : i ≠ j) : face B i p s j = B j := put_away ne

variable {L : Type*} [ConditionallyCompleteLattice L] {W : Box P → L}

def faces (W : Box P → L) (B : Box P) (i) (p) :=
  W (face B i p false) ⊔ W (face B i p true)

theorem intoFaces (s : Bool) : W (face B i p s) ≤ faces W B i p := by
  cases s
  · exact le_sup_left
  exact le_sup_right

variable [IsOrderedAddMonoid P]

theorem face_le (le : p ≤ B i) : face B i p s ≤ B := by
  rw [face_cut]; exact cut_le (bank_nn _ (sub_nonneg.mpr le))

theorem le_face (le : B ≤ C) (q : bank s (B i) ≤ bank s p) :
    B ≤ face C i p s :=
  le_put le (bank_order s (by rwa [shiftOn_here])
    (by rw [shiftOn_there]; exact monoBank _ (le i)))

omit [IsOrderedAddMonoid P] in
private theorem face_face (B : Box P) (i p) :
    face (face B i p false) i p true = put B i p := by
  rw [face,face,put_put,put_at]
  congr 1
  have h0 := shiftOn_there (shiftOn (B i) p false) p true
  rw [Bool.not_true, shiftOn_here] at h0
  exact (bothBank false _).symm.trans
    ((congrArg₂ (·+·) h0 (shiftOn_here _ p true)).trans (bothBank false p))

namespace Rect

variable [Ranked L] [Flowing P] (h : Rect t W)
include h

omit [Flowing P] in
theorem faces_le (le : p ≤ B i) : faces W B i p ≤ W B :=
  sup_le (h.mono (face_le le)) (h.mono (face_le le))

private theorem lose (wide : Wide t i p q) (le : q ≤ B i) (s) :
    W B ≤ W (face B i q s) ⊔ W (face B i p (!s)) := by
  rw [face_cut, face_cut]
  have d := (side_bank s (sub_nonneg.mpr le)).apart
    (side_bank _ (sub_nonneg.mpr (wide.le.trans le)))
  refine (h.crt d ?_).ge
  rw [Weight.atBox_w]
  have w := wide.high s
  unfold debt at w
  have u := congrArg mass (bothBank s (B i-p))
  have k : bank s (B i-p) = bank s (B i-q) + bank s (q-p) := by rw [← map_add]; congr 1; abel
  rw [map_add,k,map_add] at u
  have z : mass (B i-p) = mass (B i) - mass p := map_sub ..
  linarith

theorem face_span (wide : Wide t i p q) (le : q ≤ B i) :
    W (put B i q) ⊔ faces W B i p = W B := by
  refine le_antisymm (sup_le (h.mono (put_le le_rfl le)) (h.faces_le (wide.le.trans le))) ?_
  have l : q ≤ face B i q false i := by
    rw [face,put_at]
    apply bank_order false
    · rw [shiftOn_here]
    · rw [shiftOn_there]; exact monoBank _ le
  refine (h.lose wide le false).trans (sup_le ?_ ((intoFaces _).trans le_sup_right))
  have r := h.lose wide l true
  rw [face_face] at r
  exact r.trans (sup_le_sup le_rfl ((h.mono
    (put_mono (face_le le) (shiftOn_mono (face_le le i) le_rfl _))).trans (intoFaces false)))

omit [Flowing P] in
theorem faces_mono (le : B ≤ C) (l : p ≤ q) :
    faces W B i p ≤ faces W C i q :=
  sup_le_sup (h.mono (put_mono le (shiftOn_mono (le i) l _)))
    (h.mono (put_mono le (shiftOn_mono (le i) l _)))

variable [OrderBot L] [Valley L]

private theorem cross (m : Mild t i p q)
    (l : bank s (B i) ≤ bank s q) (r : bank (!s) (C i) ≤ bank (!s) p) :
    W B ⊓ W C = ⊥ := by
  rw [h.meet]
  have le : (B ⊓ C) i ≤ shiftOn p q s := by
    apply bank_order s
    · rw [shiftOn_here]; exact (monoBank s (show (B⊓C) i ≤ B i from inf_le_left)).trans l
    · rw [shiftOn_there]; exact (monoBank _ (show (B⊓C) i ≤ C i from inf_le_right)).trans r
  apply h.dies (i := i)
  rw [Weight.atBox_w]
  exact neg_nonneg.mp ((m.shift s).trans (debt_anti _ _ le))

theorem apart_faces (le : B ≤ C) (m : Mild t i p (B i)) :
    Disjoint (W B) (faces W C i p) := by
  let x := face C i (B i) false
  have xb : W B ≤ W x := h.mono (le_face le le_rfl)
  have l : W (face C i p false) ≤ W x :=
    h.mono (put_mono le_rfl (shiftOn_mono le_rfl m.le _))
  have z : W x ⊓ W (face C i p true) = ⊥ := h.cross m (face_edge ..).le (face_edge ..).le
  rw [disjoint_iff, ← inf_eq_left.mpr xb, inf_assoc, faces,
    inf_comm (W x), sup_inf_assoc_of_le _ l, inf_comm _ (W x), z, sup_bot_eq]
  exact h.cross (s := true) m le_rfl (face_edge ..).le

/-- After modding out faces, critical slots show the entire diagram
on other axes. -/
theorem showsFace (beat : Beat t i p q) (le : B ≤ C) (low : q ≤ B i) :
    Shows (faces W C i p) (W (put C i q)) (W B) (W (put B i q)) :=
  ⟨h.apart_faces (put_le le_rfl (low.trans (le i))) (by rw [put_at]; exact beat.mild),
    h.mono (put_mono le le_rfl), h.mono (put_le le_rfl low),
    (h.face_span beat.wide low).ge.trans (sup_le_sup le_rfl (h.faces_mono le le_rfl))⟩

end Rect
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
