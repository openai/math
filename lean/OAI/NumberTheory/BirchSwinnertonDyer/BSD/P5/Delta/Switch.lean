module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Drive
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Ferry

/-!
# Switches

Switches on any scene: arithmetic earning of the test turn with
exponent the matching winding, and similarly in reverse.

Agreement of actual static arrows with restriction followed by
switch on the receiving scene.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta

open _root_.CategoryTheory CategoryTheory P2 P3.Stars P4

variable {s : Setting} {X : Scene s} {i j c d : ℝ}

namespace Blank

open Platform

section
variable (A : Blank X (.lead i c)) (B : Blank X (.lead i d))

private lemma up (l : c ≤ d) : s.Earns X.face (A.drive B 1) :=
  ⟨_,(climb X.has_table A.mem l).over A B (confined_table X),
    (climb X.has_table A.mem l).dye rfl l A B⟩

private lemma down (l : c ≤ d) : s.QEarns X.face (B.turn A 0) := by
  obtain ⟨f,r,-,t⟩ := climbed_back X.has_table l A B
  refine ⟨f,t (confined_table X),?_⟩
  apply (cancel_epi (A.turn B 0)).mp
  rw [turn_turn,add_zero,turn_self,turn_zero A B,
    ← (climb X.has_table A.mem l).dye rfl l A B]
  change s.H.map (s.cash.map (climbed X.has_table l A B)) ≫ _ = _
  rw [← Functor.map_comp,r,s.H.map_id]

end

private lemma use_edge {w : Window} (u : X.Route i j w)
    {p} (f : s.Follow i j w p)
    (A : Blank X (.lead i c)) (B : Blank X (.lead j d)) :
    s.QEarns X.face (A.turn B p) := by
  obtain ⟨t,l,h⟩ := can_fly w c d
  let C := X.pick (.lead j t) u.right
  have D := fly X.has_table u h
  have high : s.Earns X.face (A.turn C p) :=
    ⟨_,D.over A C (confined_table X), D.glide u h f A C⟩
  have := high.q.comp (down B C l)
  rwa [turn_turn,add_zero] at this

/-- Coefficient action, integral. -/
theorem letter (A : Blank X (.lead i c)) (a) : s.Earns X.face (A.op a) :=
  ⟨_,(write X.has_table A.mem c a).over A A (confined_table X),
    (write X.has_table A.mem c a).paint le_rfl A A⟩

/-- Change of cutoff. -/
theorem change (A : Blank X (.lead i c)) (B : Blank X (.lead i d)) :
    s.QEarns X.face (A.drive B 1) := by
  rcases le_total c d with h | h
  · exact (up A B h).q
  · rw [← turn_zero]
    exact down B A h

/-- Switch forward (in orientation of the edge time). -/
theorem switch {w : Window} (e : X.Edge i j w) (g : s.Small w)
    (A : Blank X (.lead i c)) (B : Blank X (.lead j d)) :
    s.QEarns X.face (A.turn B (s.wind i j w)) :=
  use_edge (Scene.Edge.route e g) (.wind g) A B

/-- Switch in reverse. -/
theorem reverse {w : Window} (e : X.Edge i j w) (g : s.Small w)
    (A : Blank X (.lead j d)) (B : Blank X (.lead i c)) :
    s.QEarns X.face (A.turn B (-s.wind i j w)) :=
  use_edge (Scene.Edge.route e g).flip (Setting.Follow.wind g).flip A B

end Blank

namespace Venue
open Platform

lemma tap_op (S : Venue s.k) (a) :
    s.peek (S.tap a) = (S.medal 0).op a := by
  have h := S.scene.has_table
  rw [tap_mail h]
  exact (write h S.root_mem 0 a).paint le_rfl _ _

private lemma rise_turn (T : Venue s.k) (l : c ≤ d) :
    s.peek (T.rise l) = (T.medal c).turn (T.medal d) 0 := by
  have h := T.scene.has_table
  rw [rise_mail h,Blank.turn_zero]
  exact (climb h T.root_mem l).dye rfl l _ _

/-- Crossing exponent. -/
def crossing (T : Venue s.k) (i : ℝ) : s.Power :=
  if i = T.root then 0 else s.wind i T.root (T.wind i ())

private lemma enter_turn {S T : Venue s.k} (u : S.Strike T)
    (A : Blank T.scene (.lead S.root 0)) :
    s.peek u.enter = (S.medal 0).give A ≫ A.turn (T.medal u.top) (T.crossing S.root) := by
  have j := T.scene.has_table
  by_cases n : S.root = T.root
  · rw [enter_same j u A n,s.peek_comp,(dye_same j u n).dye n u.nonneg,
      crossing,ite_eq_left n,Blank.turn_zero]
  · rw [enter_move j u A n,s.peek_comp,
      (fly j (route u n) (Platform.trim u n)).glide
        (route u n) (Platform.trim u n) (.wind (route u n).short),crossing,ite_eq_right n]

lemma Strike.restrict_switch {S T : Venue s.k} (u : S.Strike T)
    (A : Blank T.scene (.lead S.root 0)) :
    s.H.map u.beat = (S.medal 0).give A ≫ A.turn (T.medal 0) (T.crossing S.root) := by
  apply (cancel_mono ((T.medal 0).turn (T.medal u.top) 0)).mp
  rw [Category.assoc,Blank.turn_turn,add_zero,← rise_turn T u.nonneg,← enter_turn u A]
  exact (s.H.map_comp _ _).symm.trans (congrArg s.H.map u.beat_rise)

end Venue

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
