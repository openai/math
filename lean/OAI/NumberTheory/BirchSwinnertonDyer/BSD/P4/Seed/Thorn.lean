module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.Hom.BandStrict

import Mathlib.Tactic.Linarith

/-! Using bands for Laurent multipliers. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed
open CategoryTheory Category Wide Wide.Band

variable {C : Type*} [Category* C] [Preadditive C]
    {X Y Z : Band C} {f f' : X ⟶ Y} {g : Y ⟶ Z}
    {k l i j r s c d : ℝ}

/-- Action at a pair of endpoints. -/
def Acts (f : X ⟶ Y) {k l i j} (a : X.B k l ⟶ Y.B i j) : Prop :=
  ∃ h h', f.app h h' = a

namespace Acts

variable {a a' : X.B k l ⟶ Y.B i j}

lemma unique (h : Acts f a) (h' : Acts f a') : a = a' := by
  obtain ⟨_,_,rfl⟩ := h
  obtain ⟨_,_,rfl⟩ := h'
  rfl

lemma id (X : Band C) (i j) : Acts (𝟙 X) (𝟙 (X.B i j)) :=
  ⟨_,_,Hom.app_id_self ..⟩

lemma tr (X : Band C) (u : i ≤ k) (v : j ≤ l) :
    Acts (𝟙 X) (X.tr u v) :=
  ⟨_,_,Hom.app_id _ u v⟩

lemma comp (h : Acts f a) {b : Y.B i j ⟶ Z.B r s} (h' : Acts g b) :
    Acts (f ≫ g) (a ≫ b) := by
  obtain ⟨_,_,rfl⟩ := h
  obtain ⟨_,_,rfl⟩ := h'
  exact ⟨_,_,(Hom.app_app ..).symm⟩

lemma mul {f g : End X} {a : X.B k l ⟶ X.B i j} {b : X.B i j ⟶ X.B r s}
    (h : Acts f b) (h' : Acts g a) : Acts (f * g) (a ≫ b) :=
  h'.comp h

lemma pre (h : Acts f a) (u : k ≤ r) (v : l ≤ s) :
    Acts f (X.tr u v ≫ a) := by simpa using (tr X u v).comp h

lemma post (h : Acts f a) (u : r ≤ i) (v : s ≤ j) :
    Acts f (a ≫ Y.tr u v) := by simpa using h.comp (tr Y u v)

lemma zero : Acts (0 : X ⟶ Y) (0 : X.B k l ⟶ Y.B i j) :=
  ⟨_,_,Hom.app_zero ..⟩

lemma add (h : Acts f a) (h' : Acts f' a') : Acts (f+f') (a+a') := by
  obtain ⟨_,_,rfl⟩ := h
  obtain ⟨_,_,rfl⟩ := h'
  exact ⟨_,_,Hom.app_add ..⟩

lemma nsmul (h : Acts f a) (n : ℕ) : Acts (n • f) (n • a) := by
  induction n with
  | zero => rw [zero_smul,zero_smul]; exact zero
  | succ _ ih => rw [succ_nsmul,succ_nsmul]; exact ih.add h

lemma sum {ι : Type*} (t : Finset ι) {x : ι → (X ⟶ Y)} {y : ι → (X.B k l ⟶ Y.B i j)}
    (h : ∀ z ∈ t, Acts (x z) (y z)) : Acts (∑ z ∈ t, x z) (∑ z ∈ t, y z) := by
  classical

  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact zero
  | insert _ _ h₀ ih =>
    rw [Finset.sum_insert h₀,Finset.sum_insert h₀]
    exact (h _ (by simp)).add (ih fun z hz => h z (by simp [hz]))

lemma match_iff (h : Acts f a) (h' : Acts f' a') :
    a = a' ↔ Hom.Allows (f-f') k j := by
  obtain ⟨_,_,rfl⟩ := h
  obtain ⟨_,_,rfl⟩ := h'
  exact Hom.app_eq ..

/-- Convenient extensionality: two band maps act by the same arrow,
with the input lower and output upper endpoints arbitrary. -/
lemma ext (h : ∀ k j, ∃ (i l : ℝ) (u : X.B k l ⟶ Y.B i j), Acts f u ∧ Acts f' u) :
    f = f' := by
  refine Hom.ext _ _ fun k j => ?_
  obtain ⟨_,_,_,⟨_,_,rfl⟩,_,_,e⟩ := h k j
  exact ⟨_,_,_,_,_,_,e.symm⟩

end Acts


/-- Has filtration loss at most c. -/
def Loss (f : X ⟶ Y) (c : ℝ) : Prop := ∀ ⦃k i⦄, c ≤ k - i → f.Allows k i


open scoped Classical in
/-- Band action, with default. -/
def strike (f : X ⟶ Y) (k l i j) : X.B k l ⟶ Y.B i j :=
  if h : f.Allows k i ∧ f.Allows l j then f.app h.1 h.2 else 0


namespace Loss

lemma acts (h : Loss f c) (u : c ≤ k - i) (v : c ≤ l - j) :
    Acts f (strike f k l i j) := ⟨h u,h v,by rw [strike,_root_.dite_eq_left (And.intro (h u) (h v))]⟩

lemma mono (h : Loss f c) (le : c ≤ d) : Loss f d :=
  fun _ _ e => h (le.trans e)

lemma comp (h : Loss f c) (h' : Loss g d) : Loss (f ≫ g) (c+d) :=
  fun k _ e => (h (i := k-c) (by linarith)).comp (h' (by linarith))

lemma mul {f g : End X} (h : Loss f c) (h' : Loss g d) : Loss (f*g) (c+d) := by
  rw [add_comm]
  exact h'.comp h

lemma zero : Loss (0 : X ⟶ Y) c := fun _ _ _ => Hom.Allows.zero ..

lemma add (h : Loss f c) (h' : Loss f' c) : Loss (f+f') c :=
  fun _ _ e => (h e).add (h' e)

lemma strict (h : f.Fits 1) : Loss f 0 :=
  fun _ _ e => h.le (sub_nonneg.mp e)

end Loss


/-- Pointwise weak division criterion for a band isomorphism.
Same-duration trials only, no naturality required. -/
structure Burns (f : X ⟶ Y) (c : ℝ) : Prop where
  nn : 0 ≤ c
  fits : f.Fits 1
  split (k : ℝ) {l s : ℝ} (h : s ≤ l) : ∃ t, t ≫ Y.tr (le_refl k) h = 𝟙 _
  trial {k l i j : ℝ} (hk : i ≤ k) (hl : j ≤ l) (u : k-i = c) (v : l-j = c) :
    (∃ a, a ≫ f.app (fits.refl i) (fits.refl j) = Y.tr hk hl) ∧
    (∃ b, f.app (fits.refl k) (fits.refl l) ≫ b = X.tr hk hl)

namespace Burns
variable (H : Burns f c)

include H
lemma le (u : c ≤ k - i) : i ≤ k := sub_nonneg.mp (H.nn.trans u)

lemma lift (u : c ≤ k - i) (l : ℝ) :
    ∃ a, a ≫ f.app (H.fits.refl i) (H.fits.refl l) =
      Y.tr (H.le u) (le_refl l) := by
  have hk : i ≤ i+c := by linarith [H.nn]
  have h : l ≤ l+c := by linarith [H.nn]
  obtain ⟨t,ht⟩ := H.split (i+c) h
  obtain ⟨a,ha⟩ := (H.trial hk h (by linarith) (by linarith)).1
  refine ⟨Y.tr (by linarith) le_rfl ≫ t ≫ a, ?_⟩
  rw [assoc,assoc,ha,← Y.tr_tr le_rfl h hk le_rfl,← assoc t,ht,id_comp,Y.tr_tr]


def fuse (u : c ≤ k - i) (l : ℝ) : Y.B k l ⟶ X.B i l :=
  (H.lift u l).choose

@[reassoc]
lemma fuse_app (u : c ≤ k - i) (l : ℝ) :
    H.fuse u l ≫ f.app (H.fits.refl i) (H.fits.refl l) =
      Y.tr (H.le u) (le_refl l) := (H.lift u l).choose_spec

lemma agree (v : c ≤ l - j) {W} {a b : W ⟶ X.B i l}
    (e : a ≫ f.app (H.fits.refl i) (H.fits.refl l) =
      b ≫ f.app (H.fits.refl i) (H.fits.refl l)) :
    a ≫ X.tr le_rfl (H.le v) = b ≫ X.tr le_rfl (H.le v) := by
  have u : i-c ≤ i := sub_le_self _ H.nn
  obtain ⟨t,ht⟩ := (H.trial u (sub_le_self l H.nn) (by linarith) (by linarith)).2
  refine Rep.via_low X u ?_
  rw [assoc,assoc,X.tr_tr,← X.tr_tr u (sub_le_self l H.nn) le_rfl
    (show j ≤ l-c by linarith),← ht]
  simp only [assoc]
  rw [← assoc a,e,assoc]


def ash (u : c ≤ k - i) (v : c ≤ l - j) : Y.B k l ⟶ X.B i j :=
  H.fuse u l ≫ X.tr le_rfl (H.le v)

def pile : Rep Y X where
  Allows k i := c ≤ k - i
  mono := by intros; linarith
  exists_toll := ⟨Toll.shift c,fun k => by simp⟩
  app := H.ash
  tr_app {k r i l s j} hk hl u v := by
    rw [ash,ash,← assoc]
    let u' : c ≤ k - i := by linarith
    have e : H.fuse u' l ≫ X.tr le_rfl (H.le (show c ≤ l - j by linarith)) =
        (H.fuse u' l ≫ X.tr le_rfl hl) ≫ X.tr le_rfl (H.le v) := by
      rw [assoc,X.tr_tr]
    rw [e]
    apply H.agree v
    rw [assoc,H.fuse_app,assoc,H.fits.naturality,
      H.fuse_app_assoc,Y.tr_tr,Y.tr_tr]
  app_tr u v hk hl := by
    rw [ash,ash,assoc,X.tr_tr,← X.tr_tr hk le_rfl le_rfl (hl.trans (H.le v)),← assoc]
    apply H.agree (by linarith)
    rw [assoc,H.fits.naturality,H.fuse_app_assoc,H.fuse_app,Y.tr_tr]

lemma acts (u : c ≤ k - i) (v : c ≤ l - j) :
    Acts H.pile.hom (H.ash u v) :=
  ⟨_,_,H.pile.hom_app u v⟩


lemma burns : ∃ g : Y ⟶ X, Loss g c ∧ f ≫ g = 𝟙 _ ∧ g ≫ f = 𝟙 _ := by
  have fa k l : Acts f (f.app (H.fits.refl k) (H.fits.refl l)) := ⟨_,_,rfl⟩
  refine ⟨_,fun _ _ h => H.pile.allows h,Acts.ext ?_,Acts.ext ?_⟩
  · intro k j
    have u : c ≤ k - (k-c) := by linarith
    have v : c ≤ j+c-j := by linarith
    refine ⟨_,_,_,?_,Acts.tr X (H.le u) (H.le v)⟩
    have h := (fa ..).comp (H.acts u v)
    rw [ash,← assoc,H.agree v (b := X.tr (H.le u) le_rfl),X.tr_tr] at h
    · exact h
    · rw [assoc,H.fuse_app,H.fits.naturality]
  · intro k j
    have u : c ≤ k - (k-c) := by linarith
    have v : c ≤ j+c-j := by linarith
    refine ⟨_,_,_,?_,Acts.tr Y (H.le u) (H.le v)⟩
    have h := (H.acts u v).comp (fa ..)
    rw [ash,assoc,H.fits.naturality,H.fuse_app_assoc,Y.tr_tr] at h
    exact h

end Burns
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed
