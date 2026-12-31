module

public import OAI.NumberTheory.Langlands.AG.DeltaDef
public import OAI.NumberTheory.Langlands.AG.ExactPair.Abelian
public import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Dimension shifting

Vanishing “two out of three” lemmas, preservation of scalar actions by
effaceability, and comparison on acyclic objects.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open CategoryTheory.Category

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]

namespace LES

section

variable [Preadditive C] [Preadditive D] {H : ℕ → C ⥤ D}
  {A B R : C} {f : A ⟶ B} {g : B ⟶ R}

lemma isZero_left (h : LES H) (s : SEPair f g) {n : ℕ}
    (hb : IsZero ((H (n+1)).obj B)) (hr : IsZero ((H n).obj R)) :
    IsZero ((H (n+1)).obj A) :=
  (h.data.exact₁ s n).isZero hr hb

lemma isZero_mid (h : LES H) (s : SEPair f g) {n : ℕ}
    (ha : IsZero ((H n).obj A)) (hr : IsZero ((H n).obj R)) :
    IsZero ((H n).obj B) :=
  (h.data.exact₂ s n).isZero ha hr

lemma isZero_right (h : LES H) (s : SEPair f g) {n : ℕ}
    (ha : IsZero ((H (n+1)).obj A)) (hb : IsZero ((H n).obj B)) :
    IsZero ((H n).obj R) :=
  (h.data.exact₃ s n).isZero hb ha

lemma isZero_left_of_epi (h : LES H) (s : SEPair f g) {n : ℕ}
    (hb : IsZero ((H (n+1)).obj B)) (e : Epi ((H n).map g)) :
    IsZero ((H (n+1)).obj A) := by
  have := (h.data.exact₁ s n).mono (by
    rw [← cancel_epi ((H n).map g), (h.data.exact₃ s n).zero, comp_zero])
  exact hb.of_mono ((H _).map f)

lemma sePair_zero (h : LES H) (s : SEPair f g) (ha : IsZero ((H 1).obj A)) :
    SEPair ((H 0).map f) ((H 0).map g) :=
  ⟨h.data.exact₂ s 0, h.data.mono s, (h.data.exact₃ s 0).epi' ha⟩

/-- Vanishing of the higher terms. -/
abbrev Acyclic (H : ℕ → C ⥤ D) (A : C) : Prop :=
  ∀ n, IsZero ((H (n+1)).obj A)

omit [Preadditive C] [Preadditive D] in
lemma acyclic_of_iso (e : A ≅ B) (hb : Acyclic H B) : Acyclic H A :=
  fun n => (hb n).of_iso ((H (n+1)).mapIso e)

lemma acyclic_right (h : LES H) (s : SEPair f g) (ha : Acyclic H A) (hb : Acyclic H B) :
    Acyclic H R := fun n => h.isZero_right s (ha (n+1)) (hb n)

lemma acyclic_mid (h : LES H) (s : SEPair f g) (ha : Acyclic H A) (hr : Acyclic H R) :
    Acyclic H B := fun n => h.isZero_mid s (ha n) (hr n)

end

variable [Abelian C] [Abelian D] [Abelian E] {H : ℕ → C ⥤ D}

/-- Positive terms are effaceable. -/
def Effaceable (H : ℕ → C ⥤ D) : Prop :=
  ∀ n A, ∃ (B : C) (i : A ⟶ B), Mono i ∧ (H (n+1)).map i = 0

/-- If scalar actions (i.e., endomorphisms of the identity functor)
are respected in degree zero, they are respected in all degrees. -/
lemma map_action (h : LES H) (eff : Effaceable H)
    (a : ∀ X : C, X ⟶ X) (b : ∀ Y : D, Y ⟶ Y)
    (ha : ∀ {A B} (f : A ⟶ B), f ≫ a B = a A ≫ f)
    (hb : ∀ {A B} (f : A ⟶ B), f ≫ b B = b A ≫ f)
    (z : ∀ X, (H 0).map (a X) = b _)
    (n : ℕ) (X : C) : (H n).map (a X) = b _ := by
  induction n generalizing X with
  | zero => exact z X
  | succ n ih =>
    obtain ⟨B, i, _, e⟩ := eff n X
    have s := SEPair.cokernel i
    have := (h.data.exact₁ s n).epi e
    have w := h.data.naturality s s n (a X) (a B) (a _) (ha i).symm (ha _).symm
    rw [← cancel_epi (h.data.δ s n), ← w, ih, hb]

lemma linear (h : LES H) (eff : Effaceable H)
    (k : Type*) [Semiring k] [Linear k C] [Linear k D]
    (z : (H 0).Linear k) (n : ℕ) : (H n).Linear k := by
  rw [Functor.linear_iff] at z ⊢
  intro X r
  exact h.map_action eff (fun A => r • 𝟙 A) (fun A => r • 𝟙 A)
    (by simp) (by simp) (fun A => z A r) n X

/-- Comparison with a second δ-functor along a functor `F`, restricted to
objects satisfying `P`. Shift using a common effacement `η`. -/
theorem compare_via {K : ℕ → E ⥤ D}
    (h : LES H) (k : LES K) (F : C ⥤ E) (P : C → Prop)
    (T : C ⥤ C) (η : ∀ A, A ⟶ T.obj A)
    (nat : ∀ {A B} (f : A ⟶ B), f ≫ η B = η A ≫ T.map f)
    (mono : ∀ A, Mono (η A))
    (pt : ∀ A, P (T.obj A))
    (pr : ∀ {A B R} {f : A ⟶ B} {g : B ⟶ R}, SEPair f g → P A → P B → P R)
    (ex : ∀ {A B R} {f : A ⟶ B} {g : B ⟶ R}, SEPair f g → P A → P B →
      SEPair (F.map f) (F.map g))
    (ht : ∀ A, Acyclic H (T.obj A)) (kt : ∀ A, Acyclic K (F.obj (T.obj A)))
    (e : H 0 ≅ F ⋙ K 0) (n : ℕ) :
    ∃ u : ∀ A, P A → ((H n).obj A ≅ (K n).obj (F.obj A)),
      ∀ {A B} (f : A ⟶ B) (ha : P A) (hb : P B),
        (H n).map f ≫ (u B hb).hom = (u A ha).hom ≫ (K n).map (F.map f) := by
  induction n with
  | zero => exact ⟨fun A _ => e.app A, fun f _ _ => e.hom.naturality f⟩
  | succ n ih =>
    obtain ⟨u, hu⟩ := ih
    obtain ⟨d⟩ := h
    obtain ⟨l⟩ := k
    have s A := SEPair.cokernel (η A)
    have t A (ha : P A) := ex (s A) ha (pt A)
    have p A (ha : P A) := pr (s A) ha (pt A)
    have epi A : Epi (d.δ (s A) n) := (d.exact₁ _ _).epi' (ht A n)
    choose v hv using fun A ha =>
      (d.exact₃ (s A) n).exists_desc_iso (l.exact₃ (t A ha) n)
        (epi A) ((l.exact₁ _ _).epi' (kt A n)) _ _
        (hu (cokernel.π (η A)) (pt A) (p A ha))
    refine ⟨v, ?_⟩
    intro A B f ha hb
    let c := cokernel.map _ _ f (T.map f) (nat f).symm
    have w : T.map f ≫ cokernel.π (η B) = cokernel.π (η A) ≫ c :=
      by symm; apply cokernel.π_desc
    have w' := l.naturality (t A ha) (t B hb) n
      (F.map f) (F.map (T.map f)) (F.map c)
      (by rw [← F.map_comp, nat, F.map_comp])
      (by rw [← F.map_comp, w, F.map_comp])
    rw [← cancel_epi (d.δ (s A) n), ← assoc,
      ← d.naturality (s A) (s B) n f (T.map f) c (nat f) w,
      assoc, hv B hb, ← assoc, hu c (p A ha), assoc, w',
      ← assoc, ← hv A ha, assoc]

/-- Comparison of δ-functors by a common effacement. -/
theorem compare {K : ℕ → C ⥤ D}
    (h : LES H) (k : LES K)
    (T : C ⥤ C) (η : ∀ A, A ⟶ T.obj A)
    (nat : ∀ {A B} (f : A ⟶ B), f ≫ η B = η A ≫ T.map f)
    (mono : ∀ A, Mono (η A))
    (ht : ∀ A, Acyclic H (T.obj A)) (kt : ∀ A, Acyclic K (T.obj A))
    (e : H 0 ≅ K 0) (n : ℕ) : Nonempty (H n ≅ K n) := by
  obtain ⟨u, hu⟩ := h.compare_via k (𝟭 C) (fun _ => True)
    T η nat mono (fun _ => trivial) (fun _ _ _ => trivial)
    (fun s _ _ => s) ht kt e n
  exact ⟨NatIso.ofComponents (fun A => u A trivial) (fun f => hu f trivial trivial)⟩

/-- Leray composition formula on acyclic objects given a common effacement. -/
theorem leray {K : ℕ → E ⥤ D} {F : ℕ → C ⥤ E}
    (h : LES H) (k : LES K) (f : LES F)
    (T : C ⥤ C) (η : ∀ A, A ⟶ T.obj A)
    (nat : ∀ {A B} (g : A ⟶ B), g ≫ η B = η A ≫ T.map g)
    (mono : ∀ A, Mono (η A))
    (ft : ∀ A, Acyclic F (T.obj A))
    (ht : ∀ A, Acyclic H (T.obj A)) (kt : ∀ A, Acyclic K ((F 0).obj (T.obj A)))
    (e : H 0 ≅ F 0 ⋙ K 0)
    {A : C} (ha : Acyclic F A) (n : ℕ) :
    Nonempty ((H n).obj A ≅ (K n).obj ((F 0).obj A)) := by
  obtain ⟨u, -⟩ := h.compare_via k (F 0) (Acyclic F)
    T η nat mono ft (fun s => f.acyclic_right s)
    (fun s p _ => f.sePair_zero s (p 0)) ht kt e n
  exact ⟨u A ha⟩

omit [Abelian C] in
lemma effaceable_of_acyclic (H : ℕ → C ⥤ D)
    (hp : ∀ A, ∃ (B : C) (i : A ⟶ B), Mono i ∧ Acyclic H B) : Effaceable H := by
  intro n A
  obtain ⟨B, i, m, h⟩ := hp A
  exact ⟨B, i, m, (h n).eq_of_tgt _ _⟩

/-- If higher terms are effaceable but degree zero preserves epimorphisms, all
higher terms vanish. -/
lemma acyclic_of_exact (h : LES H) (eff : Effaceable H)
    (epi : ∀ {A B} (g : A ⟶ B), Epi g → Epi ((H 0).map g))
    (A : C) : Acyclic H A := by
  intro n
  induction n generalizing A with
  | zero =>
    obtain ⟨B, i, _, e⟩ := eff 0 A
    have s := SEPair.cokernel i
    have p := (h.data.exact₁ s 0).epi e
    have := epi (cokernel.π i) inferInstance
    rw [IsZero.iff_id_eq_zero, ← cancel_epi (h.data.δ s 0), comp_id, comp_zero,
      ← cancel_epi ((H 0).map (cokernel.π i)), (h.data.exact₃ s 0).zero, comp_zero]
  | succ n ih =>
    obtain ⟨B, i, _, e⟩ := eff (n+1) A
    have := (h.data.exact₁ (SEPair.cokernel i) _).epi e
    exact (ih _).of_epi (h.data.δ (SEPair.cokernel i) (n+1))

end LES
end OAI.NumberTheory.Langlands.AG
