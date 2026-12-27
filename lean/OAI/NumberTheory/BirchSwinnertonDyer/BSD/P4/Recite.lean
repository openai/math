module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pin.Album
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mail

/-!
# Canonical step presentations

An actual arrow `Recites` if given by the sensor step
(movement between two slot addresses, preserving the word).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open _root_.CategoryTheory CategoryTheory SharedCat P2 Log

namespace Sense.Step
variable {R : Realization} [R.World]
variable {I : Type} [Finite I] [LinearOrder I] {p : Nat.Primes} {S : Sense R p I}
variable {ps qs rs : List (Cut (STw p I))} {a b c : STw p I}
variable {x y z : Wrd I}

abbrev write (h : S.Step ps a qs b) (e : x = y) :
    (S.slot x ps).obj a ⟶ (S.slot y qs).obj b :=
  Eq.rec (motive := fun y _ => (S.slot x ps).obj a ⟶ (S.slot y qs).obj b) (h.hom x) e

lemma write_comp (h : S.Step ps a qs b) (k : S.Step qs b rs c) (e : x = y) (d : y = z) :
    h.write e ≫ k.write d = (h.trans k).write (e.trans d) := by
  subst z y
  exact h.hom_comp _ _

lemma read_write (h : S.Step ps a qs b) (e : x = y) :
    (sections I _).map (h.write e) = h.mail e := by
  subst y
  rfl

lemma hom_res_map (h : S.Step ps a qs b) (k : S.Restr ps qs) (x : Wrd I) :
    h.hom x = (S.res x k).app a ≫ (S.slot x qs).map (homOfLE h.le) := by
  have f := (k.step (le_refl a)).hom_comp x (S.step_inc (ps := qs) h.le)
  rwa [hom_res, hom_map, eq_comm] at f

end Sense.Step

namespace Pin.Tape
variable {α I : Type} {R : Realization} [R.World] {u : Budget α}
variable {B : α → AxBlock ℝ I}
variable [Finite I] [LinearOrder I] {s : Sonde R u B}
variable {ps qs ts : List (Cut (STw s.p I))}
variable {a b c : STw s.p I} {x y z : Wrd I}
variable {X Y Z : R.sat.RAb}

structure Recites
    (r : Tape s ((s.sense.slot x ps).obj a) X)
    (q : Tape s ((s.sense.slot y qs).obj b) Y)
    (f : X ⟶ Y) : Prop where
  word : x = y
  step : s.sense.Step ps a qs b
  «says» : r.Says q (step.write word) f

lemma recites_id (r : Tape s ((s.sense.slot x ps).obj a) X) :
    r.Recites r (𝟙 _) where
  word := rfl
  step := s.sense.step_refl
  «says» := by
    change r.Says r (s.sense.step_refl.hom x) _
    rw [Sense.Step.hom_id]
    exact r.says_id

namespace Recites
variable {r : Tape s ((s.sense.slot x ps).obj a) X}
variable {q : Tape s ((s.sense.slot y qs).obj b) Y}
variable {t : Tape s ((s.sense.slot z ts).obj c) Z} {f : X ⟶ Y}

lemma comp {g : Y ⟶ Z} (h : r.Recites q f) (k : q.Recites t g) :
    r.Recites t (f ≫ g) where
  word := h.word.trans k.word
  step := h.step.trans k.step
  «says» := (h.step.write_comp k.step h.word k.word) ▸ h.says.comp k.says

lemma le (h : r.Recites q f) : a ≤ b := h.step.le

lemma restr {q : Tape s ((s.sense.slot y qs).obj a) Y} (h : r.Recites q f) :
    s.sense.Restr ps qs := s.sense.step_self.mp h.step

lemma unique {g} (h : r.Recites q f) (k : r.Recites q g) : f = g :=
  h.says.unique k.says rfl

lemma says_hom {q : Tape s ((s.sense.slot x qs).obj b) Y} (h : r.Recites q f) :
    r.Says q (h.step.hom x) f := h.says

lemma says_map {q : Tape s ((s.sense.slot x ps).obj b) Y} (h : r.Recites q f) :
    r.Says q ((s.sense.slot x ps).map (homOfLE h.le)) f :=
  h.step.hom_map x ▸ h.says_hom

lemma says_res {q : Tape s ((s.sense.slot x qs).obj a) Y} (h : r.Recites q f) :
    r.Says q ((s.sense.res x h.restr).app a) f :=
  h.step.hom_res x ▸ h.says_hom

lemma says_res_map {q : Tape s ((s.sense.slot x qs).obj b) Y} (h : r.Recites q f)
    (k : s.sense.Restr ps qs) :
    r.Says q ((s.sense.res x k).app a ≫ (s.sense.slot x qs).map (homOfLE h.le)) f :=
  h.step.hom_res_map k x ▸ h.says_hom

end Recites
end Pin.Tape

namespace Pin.Album
variable {C : Context} {W : WX C} {i : W.α} {p : Nat.Primes}
variable {a b : Beat W.I p}
variable {X Y : Raw C.R.A} (r : Album W i p a X) (q : Album W i p b Y) (n : ℕ)

lemma recites_of_rough {f}
    (h : (r.rough n).Recites (q.rough n) f) :
    (r.tape n).Recites (q.tape n) f := by
  obtain ⟨_,_,_,rfl⟩ := r
  obtain ⟨_,_,_,rfl⟩ := q
  exact h

lemma recites_mail (w : r.box.w i = q.box.w i)
    (t : WX.Box.Towards (probe W i p n) r.box q.box) {f : X ⟶ Y}
    (h : (r.listen n).peer (q.listen n) (t.mail w) = (probe W i p n).raw.map f) :
    (r.tape n).Recites (q.tape n) ((channel C p n).map f) := by
  refine r.recites_of_rough q n ⟨w,t,r.says_peer q ?_⟩
  exact (congrArg _ (t.read_write w)).trans h

lemma recites_refines (t : r.box.Refines q.box) {f : X ⟶ Y}
    (peer : r.view.peer q.view t.hom = f) :
    (r.tape n).Recites (q.tape n) ((channel C p n).map f) := by
  subst f
  exact r.recites_mail q n (congrFun t.w i) (t.towards _) <|
    WX.Box.peer_sonar_tracks _ _ _ _ _ (t.tracks _ r.solid q.solid)

end Pin.Album
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
