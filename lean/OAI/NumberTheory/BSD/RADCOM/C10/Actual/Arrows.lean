module

public import OAI.NumberTheory.BSD.RADCOM.C10.Actual.Exit
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.TenSheet

public section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Kit
open Sheet Sheet.Arr

variable (s : Kit) [s.PlugLaw]
variable {I : Type} [Fintype I]

/-! ## Plugs -/

section
variable (c d : Hue) (p q : Plug)

@[simp, wt] lemma src_exit : (s.exit c p q).src = s.plug c p := (s.exit_on c p q).src

@[simp, wt] lemma tgt_exit : (s.exit c p q).tgt = s.plug c q := (s.exit_on c p q).tgt

@[simp, wt] lemma src_retag : (s.retag c d p).src = s.plug c p := (s.retag_on c d p).src

@[simp, wt] lemma tgt_retag : (s.retag c d p).tgt = s.plug d p := (s.retag_on c d p).tgt

@[wt] lemma retag_iso : (s.retag c d p).Iso := by
  constructor
  · apply mono_of_left_inv (g := s.retag d c p)
    rw [s.retag_comp, s.retag_self, src_retag]
  · apply epi_of_right_inv (g := s.retag d c p)
    rw [s.retag_comp, s.retag_self, tgt_retag]

end

/-! ## Exits -/

section
variable (v : Ind I) (k : ℕ) (l r l' r' : ℝ)

lemma between_on : s.between v k l r l' r' :ₒ s.window v k l r ⟶ s.window v k l' r' :=
  s.exit_on ..

@[simp, wt] lemma src_between : (s.between v k l r l' r').src = s.window v k l r :=
  (s.between_on v k l r l' r').src

@[simp, wt] lemma tgt_between : (s.between v k l r l' r').tgt = s.window v k l' r' :=
  (s.between_on v k l r l' r').tgt

lemma project_on : s.project v k l r :ₒ s.full v k ⟶ s.window v k l r := s.exit_on ..

@[simp, wt] lemma src_project : (s.project v k l r).src = s.full v k :=
  (s.project_on v k l r).src

@[simp, wt] lemma tgt_project : (s.project v k l r).tgt = s.window v k l r :=
  (s.project_on v k l r).tgt

end

section
variable (A : Atom I) (l r l' r' : A.K → ℝ)

lemma trayBetween_on :
    s.trayBetween A l r l' r' :ₒ s.trayWindows A l r ⟶ s.trayWindows A l' r' := by
  apply ten_on
  exact fun _ _ => s.between_on ..

@[simp, wt] lemma src_trayBetween :
    (s.trayBetween A l r l' r').src = s.trayWindows A l r :=
  (s.trayBetween_on A l r l' r').src

@[simp, wt] lemma tgt_trayBetween :
    (s.trayBetween A l r l' r').tgt = s.trayWindows A l' r' :=
  (s.trayBetween_on A l r l' r').tgt

lemma trayProject_on : s.trayProject A l r :ₒ s.tray A ⟶ s.trayWindows A l r := by
  apply ten_on
  exact fun _ _ => s.project_on ..

@[simp, wt] lemma src_trayProject : (s.trayProject A l r).src = s.tray A :=
  (s.trayProject_on A l r).src

@[simp, wt] lemma tgt_trayProject : (s.trayProject A l r).tgt = s.trayWindows A l r :=
  (s.trayProject_on A l r).tgt

end

section
variable (P : Pins I) (c : P.J ↪ Shade) (r r' : P.J → ℝ)

lemma pinBetween_on : s.pinBetween P c r r' :ₒ s.pinWindows P c r ⟶ s.pinWindows P c r' := by
  apply ten_on
  exact fun _ _ => s.exit_on ..

@[simp, wt] lemma src_pinBetween : (s.pinBetween P c r r').src = s.pinWindows P c r :=
  (s.pinBetween_on P c r r').src

@[simp, wt] lemma tgt_pinBetween : (s.pinBetween P c r r').tgt = s.pinWindows P c r' :=
  (s.pinBetween_on P c r r').tgt

lemma pinProject_on : s.pinProject P c r :ₒ s.plate P c ⟶ s.pinWindows P c r := by
  apply ten_on
  exact fun _ _ => s.exit_on ..

@[simp, wt] lemma src_pinProject : (s.pinProject P c r).src = s.plate P c :=
  (s.pinProject_on P c r).src

@[simp, wt] lemma tgt_pinProject : (s.pinProject P c r).tgt = s.pinWindows P c r :=
  (s.pinProject_on P c r).tgt

end

/-! ## Retagging -/

section
variable (t t' : I ↪ ℕ)

lemma ancRetag_on : s.ancRetag t t' :ₒ s.anc t ⟶ s.anc t' := by
  apply ten_on
  exact fun _ _ => s.retag_on ..

@[simp, wt] lemma src_ancRetag : (s.ancRetag t t').src = s.anc t :=
  (s.ancRetag_on t t').src

@[simp, wt] lemma tgt_ancRetag : (s.ancRetag t t').tgt = s.anc t' :=
  (s.ancRetag_on t t').tgt

@[wt] lemma ancRetag_iso : (s.ancRetag t t').Iso := by
  apply iso_ten
  exact fun _ _ => s.retag_iso ..

end

section
variable (P : Pins I) (c c' : P.J ↪ Shade) (r : P.J → ℝ)

lemma pinWindowsRetag_on :
    s.pinWindowsRetag P c c' r :ₒ s.pinWindows P c r ⟶ s.pinWindows P c' r := by
  apply ten_on
  exact fun _ _ => s.retag_on ..

@[simp, wt] lemma src_pinWindowsRetag :
    (s.pinWindowsRetag P c c' r).src = s.pinWindows P c r :=
  (s.pinWindowsRetag_on P c c' r).src

@[simp, wt] lemma tgt_pinWindowsRetag :
    (s.pinWindowsRetag P c c' r).tgt = s.pinWindows P c' r :=
  (s.pinWindowsRetag_on P c c' r).tgt

@[wt] lemma pinWindowsRetag_iso : (s.pinWindowsRetag P c c' r).Iso := by
  apply iso_ten
  exact fun _ _ => s.retag_iso ..

lemma plateRetag_on : s.plateRetag P c c' :ₒ s.plate P c ⟶ s.plate P c' := by
  apply ten_on
  exact fun _ _ => s.retag_on ..

@[simp, wt] lemma src_plateRetag : (s.plateRetag P c c').src = s.plate P c :=
  (s.plateRetag_on P c c').src

@[simp, wt] lemma tgt_plateRetag : (s.plateRetag P c c').tgt = s.plate P c' :=
  (s.plateRetag_on P c c').tgt

@[wt] lemma plateRetag_iso : (s.plateRetag P c c').Iso := by
  apply iso_ten
  exact fun _ _ => s.retag_iso ..

end

section
variable (t t' : I ↪ ℕ) (A : Atom I) (c : A.spr.J ↪ Shade) (d : A.K ↪ ℕ)
  (l r : A.K → ℝ)

lemma trayWindowsRetag_on :
    s.trayWindowsRetag A d l r :ₒ s.trayWindows A l r ⟶ s.trayWindows (A.recolor A.tint d) l r := by
  apply ten_on
  exact fun _ _ => s.retag_on ..

@[simp, wt] lemma src_trayWindowsRetag :
    (s.trayWindowsRetag A d l r).src = s.trayWindows A l r :=
  (s.trayWindowsRetag_on A d l r).src

@[simp, wt] lemma tgt_trayWindowsRetag :
    (s.trayWindowsRetag A d l r).tgt = s.trayWindows (A.recolor A.tint d) l r :=
  (s.trayWindowsRetag_on A d l r).tgt

@[wt] lemma trayWindowsRetag_iso : (s.trayWindowsRetag A d l r).Iso := by
  apply iso_ten
  exact fun _ _ => s.retag_iso ..

lemma trayRetag_on : s.trayRetag A d :ₒ s.tray A ⟶ s.tray (A.recolor A.tint d) := by
  apply ten_on
  exact fun _ _ => s.retag_on ..

@[simp, wt] lemma src_trayRetag : (s.trayRetag A d).src = s.tray A :=
  (s.trayRetag_on A d).src

@[simp, wt] lemma tgt_trayRetag : (s.trayRetag A d).tgt = s.tray (A.recolor A.tint d) :=
  (s.trayRetag_on A d).tgt

@[wt] lemma trayRetag_iso : (s.trayRetag A d).Iso := by
  apply iso_ten
  exact fun _ _ => s.retag_iso ..

lemma panelRetag_on : s.panelRetag A c d :ₒ s.panel A ⟶ s.panel (A.recolor c d) :=
  (s.plateRetag_on _ _ _).mul (s.trayRetag_on _ _)

@[simp, wt] lemma src_panelRetag : (s.panelRetag A c d).src = s.panel A :=
  (s.panelRetag_on A c d).src

@[simp, wt] lemma tgt_panelRetag : (s.panelRetag A c d).tgt = s.panel (A.recolor c d) :=
  (s.panelRetag_on A c d).tgt

@[wt] lemma panelRetag_iso : (s.panelRetag A c d).Iso :=
  (s.plateRetag_iso _ _ _).mul (s.trayRetag_iso _ _)

lemma boardRetag_on :
    s.boardRetag t t' A c d :ₒ s.board t A ⟶ s.board t' (A.recolor c d) :=
  (s.ancRetag_on _ _).mul (s.panelRetag_on _ _ _)

@[simp, wt] lemma src_boardRetag : (s.boardRetag t t' A c d).src = s.board t A :=
  (s.boardRetag_on t t' A c d).src

@[simp, wt] lemma tgt_boardRetag :
    (s.boardRetag t t' A c d).tgt = s.board t' (A.recolor c d) :=
  (s.boardRetag_on t t' A c d).tgt

@[wt] lemma boardRetag_iso : (s.boardRetag t t' A c d).Iso :=
  (s.ancRetag_iso _ _).mul (s.panelRetag_iso _ _ _)

end


end OAI.NumberTheory.BSD.RADCOM.C10.Kit

namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet

variable {I I' : Type} {A : Atom I} {B : Atom I'} {f : I ↪ I'}

/-- Recolor to target colors. -/
@[expose, instance_reducible] def AtomEmb.colored [Finite I] (e : AtomEmb f A B) : Atom I :=
  A.recolor (e.spr.trans B.tint) (e.ind.trans B.ink)

namespace Kit
variable (s : Kit) [s.PlugLaw] [Fintype I]
  (t : I ↪ ℕ) (t' : I' ↪ ℕ) (e : AtomEmb f A B)

lemma panelMap_on : s.panelMap e :ₒ s.panel A ⟶ s.panel e.colored := s.panelRetag_on ..

@[simp, wt] lemma src_panelMap : (s.panelMap e).src = s.panel A := (s.panelMap_on e).src

@[simp, wt] lemma tgt_panelMap : (s.panelMap e).tgt = s.panel e.colored :=
  (s.panelMap_on e).tgt

@[wt] lemma panelMap_iso : (s.panelMap e).Iso := s.panelRetag_iso ..

lemma boardMap_on : s.boardMap t t' e :ₒ s.board t A ⟶ s.board (f.trans t') e.colored :=
  s.boardRetag_on ..

@[simp, wt] lemma src_boardMap : (s.boardMap t t' e).src = s.board t A :=
  (s.boardMap_on t t' e).src

@[simp, wt] lemma tgt_boardMap :
    (s.boardMap t t' e).tgt = s.board (f.trans t') e.colored := (s.boardMap_on t t' e).tgt

@[wt] lemma boardMap_iso : (s.boardMap t t' e).Iso := s.boardRetag_iso ..

end Kit
end OAI.NumberTheory.BSD.RADCOM.C10
