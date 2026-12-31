module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Fill
public import OAI.NumberTheory.Langlands.DG.SwapDiag

/-!
# Play in second variable
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican

set_option backward.isDefEq.lazyProjDelta false
open _root_.CategoryTheory DG Carousel DG.Brand

variable {A B X Y : DGCat.{0}}

def turn (F : Act A X Y) : Act X A Y :=
  (swapDiag A.bar X.bar Y).obj F

def turned : Brand (Act A X Y) →* Brand (Act X A Y) :=
  map (swapDiag A.bar X.bar Y).h

lemma turn_turn (F : Act A X Y) : turn (turn F) = F := by
  exact congrArg (fun H => Strict.obj H F) (swapDiag_swapDiag ..)

lemma turned_turned (w : Brand (Act A X Y)) : turned (turned w) = w := by
  rw [turned, turned, ← map_comp, ← Strict.comp_h, swapDiag_swapDiag, Strict.id_h, map_id]

lemma fits_turned {F G : Act A X Y} {w} (h : Fits w F G) :
    (turned w).Fits (turn F) (turn G) := h.map _

private lemma paste {A B C D : DGCat.{0}}
    (s : Strict B D) (t : Strict A B) (u : Strict C D) (v : Strict A C)
    (h : s.comp t = u.comp v) (a) : s.obj (t.obj a) = u.obj (v.obj a) :=
  congrArg (fun H => Strict.obj H a) h

lemma turn_comp (F : Act A X Y) (i : Enh B A) :
    turn (F.comp i) = pull i (turn F) := by
  rw [pull, Strict.enh_comp]
  show (swapDiag ..).obj ((i.pre _).obj F) = _
  unfold turn
  apply paste
  rw [pre_eq_pull, pre_eq_pull, swap_pull_left]

lemma turned_pre (w : Brand (Act A X Y)) (i : Enh B A) :
    turned (pre i w) = pulled i (turned w) := by
  unfold turned pre pulled post push
  rw [Strict.enh_post, Strict.enh_h, ← map_comp, ← Strict.comp_h,
    ← map_comp, ← Strict.comp_h, pre_eq_pull, swap_pull_left, pre_eq_pull]

lemma turn_pull (F : Act A X Y) (i : Enh B X) :
    turn (pull i F) = (turn F).comp i := by
  rw [← turn_turn F, ← turn_comp, turn_turn, turn_turn]

lemma turned_pulled (w : Brand (Act A X Y)) (i : Enh B X) :
    turned (pulled i w) = pre i (turned w) := by
  rw [← turned_turned w, ← turned_pre, turned_turned, turned_turned]

lemma ob_turn (F : Act A X Y) (x) : (turn F).ob x = col F x := by
  rw [col, Strict.enh_comp]
  exact congrArg (fun H => Strict.obj H F) (vert_swap A.bar X.bar Y x)

lemma col_turn (F : Act A X Y) (a) : col (turn F) a = F.ob a := by
  rw [← ob_turn, turn_turn]

variable [Stable Y]
    {P : Price Y.triCat} {T : Diag seq B → Prop} {i : Enh B X}

def FullInc (P : Price Y.triCat) (T : Diag seq B → Prop) (i : Enh B X)
    (H : Act A X Y) : Prop :=
  ∀ a, Fill P T i (H.ob a)

lemma fullInc_iff {H : Act A X Y} :
    FullInc P T i H ↔ FullRun P T i (turn H) := by
  simp only [FullInc, FullRun, col_turn]

lemma FullInc.compare {H H' : Act A X Y} (h : FullInc P T i H)
    (h' : FullInc P T i H') (r : Route T i) (c : P.DirectComplete)
    {w} (e : Fits w (pull i H) (pull i H')) :
    ∃ a, Fits a H H' ∧ pulled i a = w := by
  have d := fits_turned e
  rw [turn_pull, turn_pull] at d
  obtain ⟨v,t,k⟩ := (fullInc_iff.mp h).compare (fullInc_iff.mp h') r c d
  have s := fits_turned t
  rw [turn_turn, turn_turn] at s
  exact ⟨_,s,by rw [← turned_pre, k, turned_turned]⟩

theorem play_inc {H : Act A B Y} (r : Route T i) (c : P.DirectComplete)
    (h : ∀ a, ReadyRaw P T i (H.ob a)) :
    ∃ G w, FullInc P T i G ∧ Fits w (pull i G) H := by
  obtain ⟨G,w,g,t⟩ := play (F := turn H) r c (fun a => by rw [col_turn]; exact h a)
  refine ⟨turn G,turned w,by rw [fullInc_iff,turn_turn]; exact g,?_⟩
  have := fits_turned t
  rw [turn_comp,turn_turn] at this
  exact this

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
