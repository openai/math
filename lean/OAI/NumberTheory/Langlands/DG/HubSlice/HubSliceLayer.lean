module

public import OAI.NumberTheory.Langlands.DG.HubSlice.HubLayer
public import OAI.NumberTheory.Langlands.DG.HubSlice

/-!
# Slicing coherent pullbacks into coherent hubs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG.HubSlice

open CategoryTheory

-- Layer evaluation compares composites through a match.
set_option backward.isDefEq.lazyProjDelta false

variable {A B C D : DGCat.{0}}

def Pair (f : Fam A C) (g : Fam B C) (p : Fam D A) (q : Fam D B) : Prop :=
  ∃ r : ∀ k X, (f k).obj ((p k).obj X) ≅ (g k).obj ((q k).obj X),
    (∀ k, Binary (f k) (g k) (p k) (q k) (r k)) ∧
    Coherent _ _ (fun k X => (r k X).hom)

variable {I : Type} {E : DGCat.{0}} {L M : I → DGCat.{0}}

def Fan (F : ∀ i, Fam E (M i)) (G : ∀ i, Fam (L i) (M i))
    (P : Fam D E) (Q : ∀ i, Fam D (L i)) : Prop :=
  ∃ r : ∀ k i X, (F i k).obj ((P k).obj X) ≅ (G i k).obj ((Q i k).obj X),
    (∀ k, IsHub (fun i => F i k) (fun i => G i k) (P k) (fun i => Q i k) (r k)) ∧
    ∀ i, Coherent _ _ (fun k X => (r k i X).hom)

lemma to_hub {F : ∀ i, Enh E (M i)} {G : ∀ i, Enh (L i) (M i)}
    {P : Enh D E} {Q : ∀ i, Enh D (L i)} [Stable D]
    (h : Fan (fun i => e (F i)) (fun i => e (G i)) (e P) (fun i => e (Q i))) :
    Nonempty (Hub F G) := by
  obtain ⟨r,l,t⟩ := h
  exact ⟨⟨D,P,Q,r none,l none,
    fun K => r (some K), fun K => l (some K),
    fun _ i X j => (t i _ _ (.vertex j) X).symm.eq,fun p i => t i _ _ (.pull p)⟩⟩

variable {f : Fam A C} {g : Fam B C} {p : Strict D A} {q : Strict D B}
    (u : Strict A E) (v : ∀ i, Strict B (L i)) (w : ∀ i, Strict C (M i))
    {F : ∀ i, Enh E (M i)} {G : ∀ i, Enh (L i) (M i)}

theorem slicing [Stable D] (h : Pair f g (s p) (s q))
    (hu : ∀ k, (s u k).IsEquivalence)
    (hv : ∀ k, Prod (fun i => s (v i) k))
    (hw : ∀ k, Prod (fun i => s (w i) k))
    (a : ∀ i, Linked (fun k => s u k ⋙ e (F i) k) (fun k => f k ⋙ s (w i) k))
    (b : ∀ i, Linked (fun k => s (v i) k ⋙ e (G i) k) (fun k => g k ⋙ s (w i) k)) :
    Nonempty (Hub F G) := by
  choose α coh _ using a
  choose β _ coh' using b
  obtain ⟨r,t,c⟩ := h
  apply to_hub (P := (u.comp p).enh) (Q := fun i => ((v i).comp q).enh)
  simp only [e_enh, s_comp]
  refine ⟨fun k i X => transfer (fun i => α i k) (fun i => β i k) i (r k X),
    fun k => slice _ _ (hv k) (hw k) (t k), fun i => ?_⟩
  exact ((coh i).pre p).comp ((c.post (w i)).comp ((coh' i).pre q))

end OAI.NumberTheory.Langlands.DG.HubSlice
