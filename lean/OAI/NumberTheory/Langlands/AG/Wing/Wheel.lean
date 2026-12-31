module

public import OAI.NumberTheory.Langlands.AG.Wing.Char
import OAI.NumberTheory.Langlands.AG.Wing.Stem.Open

/-! # The two wing inclusions commute with base change -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Wing

open Langlands

open _root_.CategoryTheory Space QC

variable {k : Type} [CommRing k] {p : ℕ} [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
variable {X T X' T' : Space k}

section

variable {M : QC T} {M' : QC T'} {s : M.Sec} {s' : M'.Sec} {i : X ⟶ T} {i' : X' ⟶ T'}

lemma Ribbon.zero_pull (h : Ribbon p s i) {A : Space k} (a : A ⟶ X) :
    s.pull (a ≫ i) = 0 :=
  congrArg (Sec.pull a) h.zero

variable [IsPerfect p T] [IsPerfect p X] [IsPerfect p T'] [IsPerfect p X']

lemma Ribbon.wheel (h : Ribbon p s i) (h' : Ribbon p s' i') (j : T' ⟶ T)
    (e : ∀ {W : Space k} (f : W ⟶ T'), s.pull (f ≫ j) = 0 ↔ s'.pull f = 0) :
    ∃ r, IsPullback r i' i j := by
  obtain ⟨r, w⟩ := h.lift _ ((e i').mpr h'.zero)
  have := h.mono
  have := h'.mono
  refine ⟨r, .mk' w (fun _ _ _ _ => (cancel_mono i').mp) ?_⟩
  have := (pb.isPullback i j).isPerfect p
  obtain ⟨c, g⟩ := h'.lift (pb.snd i j) ((e _).mp ((pb.condition i j) ▸ h.zero_pull (pb.fst i j)))
  intro W a b hab
  have t : (pb.lift _ _ hab ≫ c) ≫ i' = b := by rw [Category.assoc, g]; rfl

  exact ⟨_, (cancel_mono i).mp (by rw [Category.assoc _ r, w, ← Category.assoc _ i', t, hab]), t⟩

end

open perfection (proj)

private lemma rose {ι : Type} [IsPerfect p T] [IsPerfect p T']
    (w : Stem T (Option ι)) (w' : Stem T' (Option ι))
    (j : T' ⟶ T) (e : w.pull j = w') :
    ∃ r, IsPullback r (proj p _ ≫ w'.s) (proj p _ ≫ w.s) j ∧
      (∀ {Z : Space k} (f : Z ⟶ w'.S.perfection p),
        (w.v.v none).pull ((f ≫ r) ≫ proj p _) = 0 ↔
          (w'.v.v none).pull (f ≫ proj p _) = 0) ∧
      (∀ {Z : Space k} (f : Z ⟶ w'.S.perfection p),
        w.stamp.sec.pull ((f ≫ r) ≫ proj p _) = 0 ↔
          w'.stamp.sec.pull (f ≫ proj p _) = 0) := by
  subst w'
  refine ⟨(w.base j).perfection p, ((w.base_pb j).perfection p).of_iso
    (.refl _) (.refl _) (asIso (proj p _)) (asIso (proj p _)) rfl rfl rfl rfl, ?_, ?_⟩ <;>
    intros <;> rfl


variable {ι : Type} {u : Stem X ι} {F : Fire p u T} {u' : Stem X' ι} {F' : Fire p u' T'}

lemma Fire.wheel (h : F.Foot) (h' : F'.Foot)
    (j : T' ⟶ T) (e : F.w.pull j = F'.w) :
    ∃ r, IsPullback r F'.π F.π j ∧
      (∃ a, IsPullback a F'.rs F.rs r) ∧
      (∃ b, IsPullback b F'.rq F.rq r) := by
  have := h.total
  have := h'.total
  obtain ⟨r, sq, v, s⟩ := rose (p := p) _ _ _ e
  exact ⟨r, sq, h.strict.wheel h'.strict r (@v), h.bubble.wheel h'.bubble r (@s)⟩

lemma Stem.pull_eq {s : Stem T ι} {s' : Stem T' ι} {f : T' ⟶ T}
    (h : ∀ i, (s.x i).pull f = s'.x i) : s.pull f = s' := by
  cases s'; exact congrArg (fun w => Stem.mk w) (funext h)

lemma Stem.ideal_pull (s : Stem T ι) (f : T' ⟶ T) : (s.pull f).ideal = s.ideal.pull f := rfl

end OAI.NumberTheory.Langlands.AG.Wing
