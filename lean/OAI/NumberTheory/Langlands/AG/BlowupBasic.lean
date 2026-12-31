module

public import OAI.NumberTheory.Langlands.AG.QIdeal.Basic
public import OAI.NumberTheory.Langlands.AG.ChartedDefs

/-!
# Universal property of perfected blowup

In the category of charted spaces. We also require the lift property
for perfect affine test schemes (in particular, valuation rings).
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG
open Space

variable {k : Type} [Field k] {X Y Z : Space k} {A B : CommAlgCat.{0} k}

/-- Test domain for blowups: charted space or perfect affine scheme. -/
def BlowTest (X : Space k) : Prop :=
  Charted X ∨ (IsAffine X ∧
    ∃ (p : ℕ) (_ : Fact p.Prime) (_ : CharP k p) (_ : PerfectRing k p), IsPerfect p X)

lemma Charted.blowTest (h : Charted X) : BlowTest X := Or.inl h

/-- Terminal object in the category of maps from test domains which
principalize `I` with dense complement. -/
structure IsBlowup (I : QIdeal X) (f : Y ⟶ X) : Prop where
  target : Charted X
  domain : Charted Y
  fg : I.FG
  principal : (I.pull f).Principal
  dense : Dense (I.pull f).good
  universal : ∀ {Z} (g : Z ⟶ X), BlowTest Z → (I.pull g).Principal →
    Dense (I.pull g).good → ∃! a, a ≫ f = g

namespace IsBlowup

variable {I : QIdeal X} {f : Y ⟶ X} (h : IsBlowup I f)

section lift

variable (g : Z ⟶ X) (ht : BlowTest Z) (hp : (I.pull g).Principal) (hd : Dense (I.pull g).good)
include h ht hp hd

/-- Unique lift. -/
def lift : Z ⟶ Y := (h.universal g ht hp hd).exists.choose

@[reassoc (attr := simp)]
lemma lift_comp : h.lift g ht hp hd ≫ f = g := (h.universal g ht hp hd).exists.choose_spec

end lift

include h

lemma hom_ext {a b : Z ⟶ Y} (hw : a ≫ f = b ≫ f)
    (ht : BlowTest Z) (hd : Dense (I.pull (a ≫ f)).good) : a = b :=
  (h.universal (a ≫ f) ht (h.principal.pull a) hd).unique rfl hw.symm

lemma endo_eq {a : Y ⟶ Y} (hw : a ≫ f = f) : a = 𝟙 Y :=
  (h.universal _ h.domain.blowTest h.principal h.dense).unique hw (Category.id_comp _)

section unique
variable {g : Z ⟶ X} (h' : IsBlowup I g)

def iso : Y ≅ Z where
  hom := h'.lift f h.domain.blowTest h.principal h.dense
  inv := h.lift g h'.domain.blowTest h'.principal h'.dense
  hom_inv_id := h.endo_eq (by simp)
  inv_hom_id := h'.endo_eq (by simp)

@[reassoc (attr := simp)]
lemma iso_hom_comp : (h.iso h').hom ≫ g = f := by simp [iso]

@[reassoc (attr := simp)]
lemma iso_inv_comp : (h.iso h').inv ≫ f = g := by simp [iso]

end unique

lemma base {W : Space k} {a : W ⟶ Y} {b : Z ⟶ X} {f' : W ⟶ Z}
    (sq : IsPullback a f' f b)
    (hz : Charted Z) (hw : Charted W)
    (hd : Dense ((I.pull b).pull f').good) : IsBlowup (I.pull b) f' where
  target := hz
  domain := hw
  fg := h.fg.pull _
  principal := by
    rw [← QIdeal.pull_comp, ← sq.w]
    exact h.principal.pull a
  dense := hd
  universal := by
    intro T g ht hp hd
    obtain ⟨u,hu,uniq⟩ := h.universal (g ≫ b) ht hp hd
    refine ⟨sq.lift u g hu,sq.lift_snd .., fun v hv => sq.hom_ext ?_ ?_⟩
    · change v ≫ f' = g at hv
      rw [sq.lift_fst]
      exact uniq _ (by dsimp only; rw [Category.assoc, sq.w, ← Category.assoc, hv])
    · exact hv.trans (sq.lift_snd ..).symm

omit h in
lemma id (hx : Charted X) (hfg : I.FG) (hp : I.Principal) (hd : Dense I.good) :
    IsBlowup I (𝟙 _) where
  target := hx
  domain := hx
  fg := hfg
  principal := hp
  dense := hd
  universal g _ _ _ := by simp

lemma isIso (hp : I.Principal) (hd : Dense I.good) : IsIso f := by
  rw [← h.iso_hom_comp (id h.target h.fg hp hd)]
  infer_instance

lemma base_good {W : Space k} {a : W ⟶ Y} {b : Z ⟶ X} {f' : W ⟶ Z}
    (sq : IsPullback a f' f b)
    (hz : Charted Z) (hw : Charted W) (hb : Set.range (ptMap b) ⊆ I.good) : IsIso f' := by
  rw [← I.pull_eq_top] at hb
  apply (h.base sq hz hw (by simp [hb])).isIso
  · rw [hb]; exact QIdeal.principal_top
  · simp [hb]

end IsBlowup
end OAI.NumberTheory.Langlands.AG
