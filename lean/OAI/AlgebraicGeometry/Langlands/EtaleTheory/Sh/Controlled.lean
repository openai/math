module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Quiet
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Constructible
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Sub

/-! # Uniformly stratified families -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh

open CategoryTheory

variable {ℓ : ℕ} {S : Site} {X Y : Spc}

section

variable {A B C D E : Sh S X} {f : A.Hom B} {g : B.Hom C} {h : C.Hom D} {k : D.Hom E}

lemma Exact.pull (s : Exact f g) (u : Y ⟶ X) : Exact (f.pull u) (g.pull u) :=
  fun p => s (p.map u)

lemma Exact.range_short (s : Exact f g) : SES f.range.ι g.factor := by
  have e : f.range = g.ker :=
    Subsheaf.ext (funext fun p => AddSubgroup.ext fun x => (s p x).symm)
  rw [e]
  exact g.ses_factor

lemma FinLisse.range (a : A.FinLisse) (b : B.FinLisse) (f : A.Hom B) : f.range.obj.FinLisse :=
  finLisse_image a b _ _ f.factor_surjective f.range.injective

lemma Exact.range_left (s : Exact f g) (b : B.FinLisse) (c : C.FinLisse) : f.range.obj.FinLisse :=
  s.range_short.lisse_left b (b.range c g)

lemma Exact.range_right (s : Exact f g) (a : A.FinLisse) (b : B.FinLisse) : g.range.obj.FinLisse :=
  s.range_short.lisse_right (a.range b f) b

lemma five_lisse (s : Exact f g) (t : Exact g h) (u : Exact h k)
    (a : A.FinLisse) (b : B.FinLisse) (d : D.FinLisse) (e : E.FinLisse) : C.FinLisse :=
  t.range_short.lisse (s.range_right a b) (u.range_left d e)

variable {beat : Beat S X}

lemma five_quiet (s : Exact f g) (t : Exact g h) (u : Exact h k)
    (a : A.Quiet ℓ beat) (b : B.Quiet ℓ beat) (d : D.Quiet ℓ beat) (e : E.Quiet ℓ beat) :
    C.Quiet ℓ beat :=
  t.range_short.quiet
    (b.quotient _ g.factor_surjective (s.range_right a.lisse b.lisse))
    (d.sub _ h.range.injective (u.range_left d.lisse e.lisse))

lemma Quiet.meet_left (h : A.Quiet ℓ beat) (c : Beat S X) : A.Quiet ℓ (beat.meet c) :=
  h.mono (fun _ _ x => x.1)

lemma Quiet.meet_right (h : A.Quiet ℓ beat) (c : Beat S X) : A.Quiet ℓ (c.meet beat) :=
  h.mono (fun _ _ x => x.2)

end

def Controlled (ℓ : ℕ) {I : Type*} (F : I → Sh S X) : Prop :=
  Stratified (fun _ u => Formation ℓ (fun i => (F i).pull u))

variable {I : Type*} {F : I → Sh S X}

lemma Controlled.stratified (h : Controlled ℓ F) :
    Stratified (fun _ u => Formation ℓ (fun i => (F i).pull u)) := h

lemma Controlled.constructible (h : Controlled ℓ F) (i) : (F i).Constructible :=
  h.stratified.mono (by rintro _ _ ⟨_,w⟩; exact (w i).lisse)

lemma Formation.controlled (h : Formation ℓ F) : Controlled ℓ F :=
  Stratified.of_forall (fun _ u => h.pull u)

lemma Controlled.pull (h : Controlled ℓ F) (u : Y ⟶ X) :
    Controlled ℓ (fun i => (F i).pull u) :=
  h.stratified.pull u

lemma Controlled.reindex (h : Controlled ℓ F) {J : Type*} (j : J → I) :
    Controlled ℓ (fun i => F (j i)) :=
  h.stratified.mono (by rintro _ _ ⟨b,w⟩; exact ⟨b,fun _ => w _⟩)

lemma five_controlled {A B C D E : I → Sh S X}
    {f : ∀ i, (A i).Hom (B i)} {g : ∀ i, (B i).Hom (C i)}
    {h : ∀ i, (C i).Hom (D i)} {k : ∀ i, (D i).Hom (E i)}
    (s : ∀ i, Exact (f i) (g i)) (t : ∀ i, Exact (g i) (h i)) (u : ∀ i, Exact (h i) (k i))
    (a : Controlled ℓ A) (b : Controlled ℓ B) (d : Controlled ℓ D) (e : Controlled ℓ E) :
    Controlled ℓ C := by
  apply ((a.stratified.and b.stratified).and (d.stratified.and e.stratified)).mono
  rintro Y v ⟨⟨⟨a,ha⟩,⟨b,hb⟩⟩,⟨d,hd⟩,⟨e,he⟩⟩
  exact ⟨(a.meet b).meet (d.meet e), fun i =>
    five_quiet ((s i).pull v) ((t i).pull v) ((u i).pull v)
      (((ha i).meet_left _).meet_left _) (((hb i).meet_right _).meet_left _)
      (((hd i).meet_left _).meet_right _) (((he i).meet_right _).meet_right _)⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh
