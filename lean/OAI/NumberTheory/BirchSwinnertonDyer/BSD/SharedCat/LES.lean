module

public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair

/-!
# Long exact sequences

`LES f g` packages connecting maps for a long exact sequence, and
`LES.Ladder` records commutativity with a family of vertical maps.
Indices are cohomological (`ℤ`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

universe w w' v u

namespace BSD.SharedCat

variable {D : Type*} [Category* D] [Abelian D]
  {A B C A' B' C' : ℤ → D}

/-- Long exact sequence with given f and g. -/
structure LES (f : ∀ i, A i ⟶ B i) (g : ∀ i, B i ⟶ C i) where
  δ' (i j : ℤ) (h : i + 1 = j) : C i ⟶ A j
  exact₁' (i j h) : ExactPair (δ' i j h) (f j)
  exact₂ (i) : ExactPair (f i) (g i)
  exact₃' (i j h) : ExactPair (g i) (δ' i j h)

namespace LES

variable {f : ∀ i, A i ⟶ B i} {g : ∀ i, B i ⟶ C i} (s : LES f g)

abbrev δ (i) : C i ⟶ A (i+1) := s.δ' i (i+1) rfl

lemma exact₁ (i) : ExactPair (s.δ i) (f (i+1)) := s.exact₁' i _ rfl
lemma exact₃ (i) : ExactPair (g i) (s.δ i) := s.exact₃' i _ rfl

section

include s

lemma isZero₁ (i) (hc : IsZero (C (i-1))) (hb : IsZero (B i)) : IsZero (A i) :=
  (s.exact₁' _ _ (sub_add_cancel ..)).isZero hc hb

lemma isZero₂ (i) (ha : IsZero (A i)) (hc : IsZero (C i)) : IsZero (B i) :=
  (s.exact₂ i).isZero ha hc

lemma isZero₃ (i) (hb : IsZero (B i)) (ha : IsZero (A (i+1))) : IsZero (C i) :=
  (s.exact₃ i).isZero hb ha

lemma isZero₁_iff (i) : IsZero (A i) ↔ Epi (g (i-1)) ∧ Mono (g i) := by
  rw [(s.exact₃' _ _ (sub_add_cancel ..)).epi_iff, (s.exact₂ i).mono_iff,
    (s.exact₁' _ _ (sub_add_cancel ..)).isZero_iff]

lemma isZero₂_iff (i) : IsZero (B i) ↔ Epi (s.δ' (i-1) i (by omega)) ∧ Mono (s.δ i) := by
  rw [(s.exact₁' _ _ _).epi_iff, (s.exact₃ i).mono_iff, (s.exact₂ i).isZero_iff]

lemma isZero₃_iff (i) : IsZero (C i) ↔ Epi (f i) ∧ Mono (f (i+1)) := by
  rw [(s.exact₂ i).epi_iff, (s.exact₁ i).mono_iff, (s.exact₃ i).isZero_iff]

lemma mono_f (i) (h : IsZero (C (i-1))) : Mono (f i) :=
  (s.exact₁' _ _ (sub_add_cancel ..)).mono_iff.mpr (h.eq_of_src ..)
lemma epi_f (i) (h : IsZero (C i)) : Epi (f i) := ((s.isZero₃_iff _).mp h).1

lemma isIso_f (i) (hp : IsZero (C (i-1))) (h : IsZero (C i)) : IsIso (f i) := by
  have := s.mono_f i hp
  have := s.epi_f i h
  exact isIso_of_mono_of_epi _

lemma mono_g (i) (h : IsZero (A i)) : Mono (g i) := ((s.isZero₁_iff _).mp h).2
lemma epi_g (i) (h : IsZero (A (i+1))) : Epi (g i) :=
  (s.exact₃ i).epi_iff.mpr (h.eq_of_tgt ..)

lemma isIso_g (i) (h : IsZero (A i)) (hs : IsZero (A (i+1))) : IsIso (g i) := by
  have := s.mono_g i h
  have := s.epi_g i hs
  exact isIso_of_mono_of_epi _

lemma isIso_δ' (i j hij) (h : IsZero (B i)) (hs : IsZero (B j)) :
    IsIso (s.δ' i j hij) := by
  have := (s.exact₃' i j hij).mono_iff.mpr (h.eq_of_src ..)
  have := (s.exact₁' i j hij).epi_iff.mpr (hs.eq_of_tgt ..)
  exact isIso_of_mono_of_epi _

lemma ses (i) (hp : IsZero (C (i-1))) (hs : IsZero (A (i+1))) : IsSES (f i) (g i) :=
  ⟨s.exact₂ i, s.mono_f i hp, s.epi_g i hs⟩

end

variable {f' : ∀ i, A' i ⟶ B' i} {g' : ∀ i, B' i ⟶ C' i}

/-- Vertical maps intertwine two long exact sequences. -/
structure Ladder (s : LES f g) (t : LES f' g')
    (a : ∀ i, A i ⟶ A' i) (b : ∀ i, B i ⟶ B' i) (c : ∀ i, C i ⟶ C' i) : Prop where
  comm₁ (i) : a i ≫ f' i = f i ≫ b i
  comm₂ (i) : b i ≫ g' i = g i ≫ c i
  comm₃' (i j hij) : c i ≫ t.δ' i j hij = s.δ' i j hij ≫ a j

namespace Ladder

variable {s} {t : LES f' g'}
  {a : ∀ i, A i ⟶ A' i} {b : ∀ i, B i ⟶ B' i} {c : ∀ i, C i ⟶ C' i}
  (h : s.Ladder t a b c)

include h

lemma comm₃ (i) : c i ≫ t.δ i = s.δ i ≫ a (i+1) := h.comm₃' i _ rfl

attribute [reassoc] comm₁ comm₂ comm₃' comm₃

lemma mono₁ (i) (h0 : Epi (b (i-1))) (h1 : Mono (c (i-1))) (h3 : Mono (b i)) :
    Mono (a i) :=
  ExactPair.four_mono
    (s.exact₃' (i-1) i (by omega)) (s.exact₁' (i-1) i (by omega))
    (t.exact₃' (i-1) i (by omega)) (t.exact₁' (i-1) i (by omega))
    _ _ _ _ (h.comm₂ (i-1)) (h.comm₃' (i-1) i (by omega)) (h.comm₁ i)
    h0 h1 h3

lemma epi₁ (i) (h0 : Epi (c (i-1))) (h2 : Epi (b i)) (h3 : Mono (c i)) :
    Epi (a i) :=
  ExactPair.four_epi
    (s.exact₁' (i-1) i (by omega)) (s.exact₂ i)
    (t.exact₁' (i-1) i (by omega)) (t.exact₂ i)
    _ _ _ _ (h.comm₃' (i-1) i (by omega)) (h.comm₁ i) (h.comm₂ i)
    h0 h2 h3

lemma isIso₁ (i) (h0 : Epi (b (i-1))) (h1 : IsIso (c (i-1))) (h3 : IsIso (b i)) (h4 : Mono (c i)) :
    IsIso (a i) :=
  ExactPair.five
    (s.exact₃' (i-1) i (by omega)) (s.exact₁' (i-1) i (by omega)) (s.exact₂ i)
    (t.exact₃' (i-1) i (by omega)) (t.exact₁' (i-1) i (by omega)) (t.exact₂ i)
    _ _ _ _ _ (h.comm₂ (i-1)) (h.comm₃' (i-1) i (by omega)) (h.comm₁ i) (h.comm₂ i)
    h0 h1 h3 h4

lemma mono₂ (i) (h0 : Epi (c (i-1))) (h1 : Mono (a i)) (h3 : Mono (c i)) :
    Mono (b i) :=
  ExactPair.four_mono
    (s.exact₁' (i-1) i (by omega)) (s.exact₂ i)
    (t.exact₁' (i-1) i (by omega)) (t.exact₂ i)
    _ _ _ _ (h.comm₃' (i-1) i (by omega)) (h.comm₁ i) (h.comm₂ i)
    h0 h1 h3

lemma epi₂ (i) (h0 : Epi (a i)) (h2 : Epi (c i)) (h3 : Mono (a (i+1))) :
    Epi (b i) :=
  ExactPair.four_epi
    (s.exact₂ i) (s.exact₃ i)
    (t.exact₂ i) (t.exact₃ i)
    _ _ _ _ (h.comm₁ i) (h.comm₂ i) (h.comm₃ i)
    h0 h2 h3

lemma isIso₂ (i) (h0 : Epi (c (i-1))) (h1 : IsIso (a i)) (h3 : IsIso (c i)) (h4 : Mono (a (i+1))) :
    IsIso (b i) :=
  ExactPair.five
    (s.exact₁' (i-1) i (by omega)) (s.exact₂ i) (s.exact₃ i)
    (t.exact₁' (i-1) i (by omega)) (t.exact₂ i) (t.exact₃ i)
    _ _ _ _ _ (h.comm₃' (i-1) i (by omega)) (h.comm₁ i) (h.comm₂ i) (h.comm₃ i)
    h0 h1 h3 h4

lemma mono₃ (i) (h0 : Epi (a i)) (h1 : Mono (b i)) (h3 : Mono (a (i+1))) :
    Mono (c i) :=
  ExactPair.four_mono
    (s.exact₂ i) (s.exact₃ i)
    (t.exact₂ i) (t.exact₃ i)
    _ _ _ _ (h.comm₁ i) (h.comm₂ i) (h.comm₃ i)
    h0 h1 h3

lemma epi₃ (i) (h0 : Epi (b i)) (h2 : Epi (a (i+1))) (h3 : Mono (b (i+1))) :
    Epi (c i) :=
  ExactPair.four_epi
    (s.exact₃ i) (s.exact₁ i)
    (t.exact₃ i) (t.exact₁ i)
    _ _ _ _ (h.comm₂ i) (h.comm₃ i) (h.comm₁ (i+1))
    h0 h2 h3

lemma isIso₃ (i) (h0 : Epi (a i)) (h1 : IsIso (b i)) (h3 : IsIso (a (i+1))) (h4 : Mono (b (i+1))) :
    IsIso (c i) :=
  ExactPair.five
    (s.exact₂ i) (s.exact₃ i) (s.exact₁ i)
    (t.exact₂ i) (t.exact₃ i) (t.exact₁ i)
    _ _ _ _ _ (h.comm₁ i) (h.comm₂ i) (h.comm₃ i) (h.comm₁ (i+1))
    h0 h1 h3 h4

end Ladder

section iso

variable (a : ∀ i, A i ≅ A' i) (b : ∀ i, B i ≅ B' i) (c : ∀ i, C i ≅ C' i)
  (hf : ∀ i, (a i).hom ≫ f' i = f i ≫ (b i).hom)
  (hg : ∀ i, (b i).hom ≫ g' i = g i ≫ (c i).hom)

/-- Transport a long exact sequence. -/
def ofIso : LES f' g' where
  δ' i j h := (c i).inv ≫ s.δ' i j h ≫ (a j).hom
  exact₁' i j h := (s.exact₁' i j h).of_iso (c i) (a j) (b j) (by simp) (hf j)
  exact₂ i := (s.exact₂ i).of_iso (a i) (b i) (c i) (hf i) (hg i)
  exact₃' i j h := (s.exact₃' i j h).of_iso (b i) (c i) (a j) (hg i) (by simp)

lemma ladder_ofIso : s.Ladder (s.ofIso a b c hf hg)
    (fun i => (a i).hom) (fun i => (b i).hom) (fun i => (c i).hom) :=
  ⟨hf,hg,fun _ _ _ => Iso.hom_inv_id_assoc ..⟩

end iso

section map

variable {E : Type*} [Category* E] [Abelian E]
  (F : D ⥤ E) [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- Apply an exact functor. -/
def map : LES (fun i => F.map (f i)) (fun i => F.map (g i)) where
  δ' i j h := F.map (s.δ' i j h)
  exact₁' i j h := (s.exact₁' i j h).map F
  exact₂ i := (s.exact₂ i).map F
  exact₃' i j h := (s.exact₃' i j h).map F

end map

section functor

variable {J : Type*} [Category* J] {X Y Z : ℤ → J ⥤ D}
  {u : ∀ i, X i ⟶ Y i} {v : ∀ i, Y i ⟶ Z i}

/-- Assemble a diagram of long exact sequences. -/
def assemble (L : ∀ j, LES (fun i => (u i).app j) (fun i => (v i).app j))
    (h : ∀ {j k} (α : j ⟶ k), (L j).Ladder (L k) (fun i => (X i).map α)
      (fun i => (Y i).map α) (fun i => (Z i).map α)) : LES u v where
  δ' i k hik :=
    { app := fun j => (L j).δ' i k hik
      naturality := fun _ _ α => (h α).comm₃' i k hik }
  exact₁' i k hik := .of_app fun j => (L j).exact₁' i k hik
  exact₂ i := .of_app fun j => (L j).exact₂ i
  exact₃' i k hik := .of_app fun j => (L j).exact₃' i k hik

end functor

end LES
end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
