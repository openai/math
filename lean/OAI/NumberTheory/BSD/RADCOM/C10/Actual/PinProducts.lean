module

public import OAI.NumberTheory.BSD.RADCOM.C10.Actual.Apart
public import OAI.NumberTheory.BSD.RADCOM.C10.Actual.Functor
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.TenSplit

public section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Kit
open Sheet
open scoped Function Classical

variable (s : Kit) [s.PlugLaw]
variable {I I₁ I₂ : Type} [Fintype I] [Fintype I₁] [Fintype I₂]

lemma ten_offRange {M : Type*} [Monoid M] (e : I₁ ↪ I) {g : I → M} {f : I₁ → M}
    (h : Pairwise (Commute on g)) (he : ∀ i, g (e i) = f i) :
    Finset.univ.ten g = Finset.univ.ten f * (offRange e).ten g := by
  refine (Finset.ten_univ_emb e h he).trans (congrArg (_ * ·) ?_)
  apply Finset.ten_congr _ (fun _ _ => rfl)
  ext i
  simp [offRange]

/-! ## Anchors -/

section
variable (t u : I ↪ ℕ)

omit [Fintype I] in
private lemma commuteAnc : Pairwise (Commute on fun i => s.plug (.anc (t i)) .anc) := by
  intro i j h
  apply Ob.Apart.commute
  kit_apart
  exact t.injective.ne h

omit [Fintype I] in
private lemma commuteAncRetag :
    Pairwise (Commute on fun i => s.retag (.anc (t i)) (.anc (u i)) .anc) := by
  intro i j h
  apply Arr.commute_of_apart
  · simp only [src_retag]
    kit_apart
    exact t.injective.ne h
  · simp only [tgt_retag]
    kit_apart
    exact u.injective.ne h

lemma anc_emb (f : I₁ ↪ I) :
    s.anc t = s.anc (f.trans t) * s.ancOn t (offRange f) := by
  unfold anc
  exact ten_offRange f (s.commuteAnc t) (fun _ => rfl)

lemma anc_surj (f : I₁ ↪ I) (hf : Function.Surjective f) :
    s.anc t = s.anc (f.trans t) := by
  unfold anc
  exact Finset.ten_univ_pull f hf (s.commuteAnc t) (fun _ => rfl)

lemma ancRetag_surj (f : I₁ ↪ I) (hf : Function.Surjective f) :
    s.ancRetag t u = s.ancRetag (f.trans t) (f.trans u) := by
  unfold ancRetag
  exact Finset.ten_univ_pull f hf (s.commuteAncRetag t u) (fun _ => rfl)

lemma anc_split {f : I₁ ↪ I} {g : I₂ ↪ I} (h : Split f g) :
    s.anc t = s.anc (f.trans t) * s.anc (g.trans t) := by
  unfold anc
  exact Finset.ten_univ_split f g h.disj h.cover (s.commuteAnc t)
    (fun _ => rfl) (fun _ => rfl)

lemma ancRetag_split {f : I₁ ↪ I} {g : I₂ ↪ I} (h : Split f g) :
    s.ancRetag t u =
      s.ancRetag (f.trans t) (f.trans u) * s.ancRetag (g.trans t) (g.trans u) := by
  unfold ancRetag
  exact Finset.ten_univ_split f g h.disj h.cover (s.commuteAncRetag t u)
    (fun _ => rfl) (fun _ => rfl)

end

/-! ## Pins -/

variable {P : Pins I} {P₁ : Pins I₁} {P₂ : Pins I₂}

section
variable (c c' : P.J ↪ Shade) (r r' : P.J → ℝ)

/-- Pairwise commutation, pin window products. -/
lemma commutePin : Pairwise (Commute on fun j =>
    s.plug (.spr (c j)) (s.sprPlug P j (r j))) := by
  intro i j h
  apply Ob.Apart.commute
  kit_apart
  exact c.injective.ne h

/-- Pairwise commutation, pin exit products. -/
lemma commutePinExit : Pairwise (Commute on fun j =>
    s.exit (.spr (c j)) (s.sprPlug P j (r j)) (s.sprPlug P j (r' j))) := by
  intro i j h
  apply Arr.commute_of_apart
  · simp only [src_exit]
    kit_apart
    exact c.injective.ne h
  · simp only [tgt_exit]
    kit_apart
    exact c.injective.ne h

lemma commutePinRetag : Pairwise (Commute on fun j =>
    s.retag (.spr (c j)) (.spr (c' j)) (s.sprPlug P j (r j))) := by
  intro i j h
  apply Arr.commute_of_apart
  · simp only [src_retag]
    kit_apart
    exact c.injective.ne h
  · simp only [tgt_retag]
    kit_apart
    exact c'.injective.ne h

lemma plate_emb (e : PinEmb P₁ P) :
    s.plate P c =
      s.plate P₁ (e.pin.trans c) * s.plateOn P c (offRange e.pin) := by
  unfold plate pinWindows
  refine ten_offRange e.pin (s.commutePin c _) ?_
  intro j
  rw [e.sprPlug]
  rfl

end

section
variable (P) (c c' : P.J ↪ Shade) (r r' : P.J → ℝ) [IsEmpty P.J]

omit [s.PlugLaw] in
lemma pinWindows_empty : s.pinWindows P c r = 1 := by
  rw [pinWindows, Finset.univ_eq_empty, Finset.ten_empty]

omit [s.PlugLaw] in
lemma pinBetween_empty : s.pinBetween P c r r' = 1 := by
  rw [pinBetween, Finset.univ_eq_empty, Finset.ten_empty]

omit [s.PlugLaw] in
lemma pinWindowsRetag_empty : s.pinWindowsRetag P c c' r = 1 := by
  rw [pinWindowsRetag, Finset.univ_eq_empty, Finset.ten_empty]

omit [s.PlugLaw] in
lemma plate_empty : s.plate P c = 1 := s.pinWindows_empty P c 1

omit [s.PlugLaw] in
lemma pinProject_empty : s.pinProject P c r = 1 := s.pinBetween_empty P c 1 r

omit [s.PlugLaw] in
lemma plateRetag_empty : s.plateRetag P c c' = 1 := s.pinWindowsRetag_empty P c c' 1

end

section
variable (P) (c c' : P.J ↪ Shade) (r r' : P.J → ℝ) [Subsingleton P.J]

omit [s.PlugLaw] in
lemma pinWindows_subsingleton (j : P.J) :
    s.pinWindows P c r = s.plug (.spr (c j)) (s.sprPlug P j (r j)) :=
  Finset.ten_univ_unique _ _

omit [s.PlugLaw] in
lemma pinBetween_subsingleton (j : P.J) :
    s.pinBetween P c r r' = s.exit (.spr (c j)) (s.sprPlug P j (r j)) (s.sprPlug P j (r' j)) :=
  Finset.ten_univ_unique _ _

omit [s.PlugLaw] in
lemma pinWindowsRetag_subsingleton (j : P.J) :
    s.pinWindowsRetag P c c' r = s.retag (.spr (c j)) (.spr (c' j)) (s.sprPlug P j (r j)) :=
  Finset.ten_univ_unique _ _

omit [s.PlugLaw] in
lemma plate_subsingleton (j : P.J) :
    s.plate P c = s.plug (.spr (c j)) (s.sprPlug P j 1) :=
  s.pinWindows_subsingleton P c 1 j

omit [s.PlugLaw] in
lemma pinProject_subsingleton (j : P.J) :
    s.pinProject P c r = s.exit (.spr (c j)) (s.sprPlug P j 1) (s.sprPlug P j (r j)) :=
  s.pinBetween_subsingleton P c 1 r j

omit [s.PlugLaw] in
lemma plateRetag_subsingleton (j : P.J) :
    s.plateRetag P c c' = s.retag (.spr (c j)) (.spr (c' j)) (s.sprPlug P j 1) :=
  s.pinWindowsRetag_subsingleton P c c' 1 j

end

section
variable (c c' : P.J ↪ Shade) (r r' : P.J → ℝ)
  (e₁ : PinEmb P₁ P)
  (h : Function.Surjective e₁.pin)
include h

lemma pinWindows_surj :
    s.pinWindows P c r =
      s.pinWindows P₁ (e₁.pin.trans c) (r ∘ e₁.pin) := by
  unfold pinWindows
  refine Finset.ten_univ_pull e₁.pin h (s.commutePin c r) ?_
  · intro j
    rw [e₁.sprPlug]
    rfl

lemma pinBetween_surj :
    s.pinBetween P c r r' =
      s.pinBetween P₁ (e₁.pin.trans c) (r ∘ e₁.pin) (r' ∘ e₁.pin) := by
  unfold pinBetween
  refine Finset.ten_univ_pull e₁.pin h (s.commutePinExit c r r') ?_
  · intro j
    rw [e₁.sprPlug, e₁.sprPlug]
    rfl

lemma pinWindowsRetag_surj :
    s.pinWindowsRetag P c c' r =
      s.pinWindowsRetag P₁ (e₁.pin.trans c) (e₁.pin.trans c') (r ∘ e₁.pin) := by
  unfold pinWindowsRetag
  refine Finset.ten_univ_pull e₁.pin h (s.commutePinRetag c c' r) ?_
  · intro j
    rw [e₁.sprPlug]
    rfl

lemma plate_surj :
    s.plate P c =
      s.plate P₁ (e₁.pin.trans c) := s.pinWindows_surj c 1 e₁ h

lemma pinProject_surj :
    s.pinProject P c r =
      s.pinProject P₁ (e₁.pin.trans c) (r ∘ e₁.pin) := s.pinBetween_surj c 1 r e₁ h

lemma plateRetag_surj :
    s.plateRetag P c c' =
      s.plateRetag P₁ (e₁.pin.trans c) (e₁.pin.trans c') :=
  s.pinWindowsRetag_surj c c' 1 e₁ h

end

section
variable (c c' : P.J ↪ Shade) (r r' : P.J → ℝ)
  (e₁ : PinEmb P₁ P) (e₂ : PinEmb P₂ P)
  (h : Split e₁.pin e₂.pin)
include h

lemma pinWindows_split :
    s.pinWindows P c r =
      s.pinWindows P₁ (e₁.pin.trans c) (r ∘ e₁.pin) *
      s.pinWindows P₂ (e₂.pin.trans c) (r ∘ e₂.pin) := by
  unfold pinWindows
  refine Finset.ten_univ_split e₁.pin e₂.pin h.disj h.cover (s.commutePin c r) ?_ ?_
  · intro j
    rw [e₁.sprPlug]
    rfl
  · intro j
    rw [e₂.sprPlug]
    rfl

lemma pinBetween_split :
    s.pinBetween P c r r' =
      s.pinBetween P₁ (e₁.pin.trans c) (r ∘ e₁.pin) (r' ∘ e₁.pin) *
      s.pinBetween P₂ (e₂.pin.trans c) (r ∘ e₂.pin) (r' ∘ e₂.pin) := by
  unfold pinBetween
  refine Finset.ten_univ_split e₁.pin e₂.pin h.disj h.cover (s.commutePinExit c r r') ?_ ?_
  · intro j
    rw [e₁.sprPlug, e₁.sprPlug]
    rfl
  · intro j
    rw [e₂.sprPlug, e₂.sprPlug]
    rfl

lemma pinWindowsRetag_split :
    s.pinWindowsRetag P c c' r =
      s.pinWindowsRetag P₁ (e₁.pin.trans c) (e₁.pin.trans c') (r ∘ e₁.pin) *
      s.pinWindowsRetag P₂ (e₂.pin.trans c) (e₂.pin.trans c') (r ∘ e₂.pin) := by
  unfold pinWindowsRetag
  refine Finset.ten_univ_split e₁.pin e₂.pin h.disj h.cover (s.commutePinRetag c c' r) ?_ ?_
  · intro j
    rw [e₁.sprPlug]
    rfl
  · intro j
    rw [e₂.sprPlug]
    rfl

lemma plate_split :
    s.plate P c =
      s.plate P₁ (e₁.pin.trans c) *
      s.plate P₂ (e₂.pin.trans c) := s.pinWindows_split c 1 e₁ e₂ h

lemma pinProject_split :
    s.pinProject P c r =
      s.pinProject P₁ (e₁.pin.trans c) (r ∘ e₁.pin) *
      s.pinProject P₂ (e₂.pin.trans c) (r ∘ e₂.pin) := s.pinBetween_split c 1 r e₁ e₂ h

lemma plateRetag_split :
    s.plateRetag P c c' =
      s.plateRetag P₁ (e₁.pin.trans c) (e₁.pin.trans c') *
      s.plateRetag P₂ (e₂.pin.trans c) (e₂.pin.trans c') :=
  s.pinWindowsRetag_split c c' 1 e₁ e₂ h

end

end OAI.NumberTheory.BSD.RADCOM.C10.Kit
