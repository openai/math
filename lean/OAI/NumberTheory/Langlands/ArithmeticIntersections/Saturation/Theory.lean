module

public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Models, embeddings, restrictions and ultracones

Abstract setting for EC (Paper 1 `amb:ec`).

We abstract away from the syntax of arithmetic systems. Models have an
underlying set of **tokens**; we don't reconstruct models from unstructured
data, and they can carry additional structure not definable in the signature.
We never manipulate formulas: our "signature" serves only to define the
notion of hom, by preservation of basic finite-arity relations.
-/

@[expose] public section

noncomputable section

open Set Function Cardinal Filter

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Saturation

/-- A class of models in a finitary relational language. -/
structure Theory where
  Model : Type 1
  Tok : Model → Type
  nonempty_tok : ∀ A, Nonempty (Tok A)
  Sym : ℕ → Type
  rel {A : Model} {n : ℕ} : Sym n → (Fin n → Tok A) → Prop

namespace Theory

attribute [instance] nonempty_tok

variable {T : Theory} {A B C : T.Model}

/-- A structure-preserving map of tokens. -/
def Hom (f : T.Tok A → T.Tok B) : Prop :=
  ∀ ⦃n⦄ ⦃s : T.Sym n⦄ ⦃t⦄, T.rel s t → T.rel s (f ∘ t)

theorem hom_id : Hom (id : T.Tok A → _) := fun _ _ _ h => h

theorem Hom.comp {f : T.Tok A → T.Tok B} {g : T.Tok B → T.Tok C}
    (hg : Hom g) (hf : Hom f) : Hom (g ∘ f) :=
  fun _ _ _ h => hg (hf h)

/-- Identification with an induced substructure. -/
structure Emb (f : T.Tok A → T.Tok B) : Prop where
  hom : Hom f
  inj : Injective f
  refl ⦃n⦄ ⦃s : T.Sym n⦄ ⦃t⦄ : T.rel s (f ∘ t) → T.rel s t

theorem Emb.comp {f : T.Tok A → T.Tok B} {g : T.Tok B → T.Tok C}
    (hg : Emb g) (hf : Emb f) : Emb (g ∘ f) :=
  ⟨hg.hom.comp hf.hom, hg.inj.comp hf.inj, fun _ _ _ h => hf.refl (hg.refl h)⟩

theorem Emb.cancel {f : T.Tok A → T.Tok B} {g : T.Tok B → T.Tok C}
    (hg : Emb g) (hf : Hom (g ∘ f)) : Hom f :=
  fun _ _ _ h => hg.refl (hf h)

theorem Emb.factor {e : T.Tok B → T.Tok C} (he : Emb e)
    {f : T.Tok A → T.Tok C} (hf : Hom f) (hr : ∀ a, f a ∈ range e) :
    ∃ g, Hom g ∧ ∀ a, e (g a) = f a := by
  choose g hg using hr
  have h : e ∘ g = f := funext hg
  exact ⟨g, he.cancel (h.symm ▸ hf), hg⟩

/-- Small token hulls. -/
def LS (T : Theory) (κ : Cardinal.{0}) : Prop :=
  ∀ (A : T.Model) (X : Set (T.Tok A)), #X ≤ κ →
    ∃ (B : T.Model) (e : T.Tok B → T.Tok A), Emb e ∧ #(T.Tok B) ≤ κ ∧ X ⊆ range e

/-- `X` is a retract, in a weak sense: it admits a family of returns.
They need not commute. -/
def Returning (X : Set (T.Tok A)) : Prop :=
  ∀ Z ⊆ X, Z.Countable → ∃ f : T.Tok A → T.Tok A,
    Hom f ∧ (∀ a, f a ∈ X) ∧ ∀ z ∈ Z, f z = z

/-- A limit model over an ultrafilter, with token evaluation.
It is *not* required that basic relations satisfy Łoś's theorem, but that
homs out of a fixed model pass to the limit. -/
structure Cone {ι : Type} (l : Filter ι) (B : ι → T.Model) where
  apex : T.Model
  eval : (∀ i, T.Tok (B i)) → T.Tok apex
  congr {x y} : (∀ᶠ i in l, x i = y i) → eval x = eval y
  hom {A : T.Model} (f : ∀ i, T.Tok A → T.Tok (B i)) :
    (∀ᶠ i in l, Hom (f i)) → Hom (fun a => eval (fun i => f i a))

def Ultracones (T : Theory) : Prop :=
  ∀ {ι : Type} (u : Ultrafilter ι), (∃ d : ι → ℕ, Tendsto d (u : Filter ι) atTop) →
    ∀ B : ι → T.Model, Nonempty (Cone (u : Filter ι) B)

def Restrictions (T : Theory) : Prop :=
  ∀ (A : T.Model) (X : Set (T.Tok A)), Returning X →
    ∃ (B : T.Model) (e : T.Tok B → T.Tok A), Emb e ∧ range e = X

def SmallSignature (T : Theory) : Prop := ∀ n, #(T.Sym n) ≤ 𝔠

end Theory
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Saturation
