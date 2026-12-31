module

public import OAI.NumberTheory.Langlands.EN.Piece
public import OAI.NumberTheory.Langlands.LabelFinite
public import OAI.NumberTheory.Langlands.FinLaw.Uniform

/-!
# Pieces on finite labels are precisely uniform readings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EN

open Lab
open FinLaw (unif)

variable {A B C : Lab finiteKit}

lemma map_unif_gate (e : Gate A B) : (unif A).map e = unif B :=
  FinLaw.map_unif_equiv e.toEquiv

lemma exists_gate_of_map_unif {γ : Type*} (f : A → γ) (g : B → γ)
    (hc : Nat.card A = Nat.card B)
    (h : (unif A).map f = (unif B).map g) :
    ∃ e : Gate A B, ∀ a, g (e a) = f a := by
  obtain ⟨e,he⟩ := FinLaw.exists_equiv_of_map_unif f g hc h
  exact ⟨⟨e, True.intro⟩,he⟩

namespace Piece

lemma map_unif (p : Piece A B) : (unif A).map p = unif B := by
  change (unif A).map (Prod.fst ∘ p.coord) = _
  rw [FinLaw.map_comp, map_unif_gate]
  exact FinLaw.map_unif_fst

lemma exists_ofUnif (f : A → B) (h : (unif A).map f = unif B) :
    ∃ p : Piece A B, ∀ a, p a = f a := by
  obtain ⟨a⟩ := (inferInstance : Nonempty A)
  obtain ⟨e,he⟩ := FinLaw.exists_prod_of_map_unif h (f a)
  have : Nonempty {x // f x = f a} := ⟨⟨a,rfl⟩⟩
  exact ⟨⟨Lab.ofFinite {x // f x = f a}, ⟨e, True.intro⟩⟩, he⟩

/-- Make the specified projection definitional. -/
def copyProj (p : Piece A B) (f : A → B) (h : ∀ a, p a = f a) : Piece A B :=
  let g : A → B.prod p.rest := fun a => (f a, (p.coord a).2)
  have hg (a) : g a = p.coord a := Prod.ext (h a).symm rfl
  ⟨p.rest, ⟨⟨g,p.coord.symm, fun a => by rw [hg, Gate.symm_apply_apply],
    fun b => by rw [hg, Gate.apply_symm_apply]⟩, True.intro⟩⟩

/-- Turn a uniform reading into a piece; chooses an arbitrary complement. -/
def ofUnif (f : A → B) (h : (unif A).map f = unif B) : Piece A B :=
  (exists_ofUnif f h).choose.copyProj f (exists_ofUnif f h).choose_spec

@[simp] lemma ofUnif_apply (f : A → B) (h) (a : A) :
    ofUnif f h a = f a := rfl

/-- If `p` refines `q`, the latter reads a piece of `p`. -/
lemma exists_comp (p : Piece A B) (q : Piece A C) (h : ∀ a b, p a = p b → q a = q b) :
    ∃ r : Piece B C, ∀ a, r (p a) = q a := by
  obtain ⟨c⟩ := (inferInstance : Nonempty p.rest)
  let g (b : B) := q (p.coord.symm (b,c))
  have hg : (fun a => g (p a)) = q := funext fun _ => h _ _ (p.apply_symm _)
  have hm : (unif B).map g = unif C := by rw [← p.map_unif, FinLaw.map_map, hg, q.map_unif]
  exact ⟨.ofUnif g hm, congrFun hg⟩

lemma indep_iff (p : Piece A B) (q : Piece A C) :
    (unif A).Indep p q ↔ (unif A).map (fun a => (p a, q a)) = unif (B × C) := by
  rw [FinLaw.Indep, p.map_unif, q.map_unif, FinLaw.unif_prod]

/-- Joint piece from independent pieces. -/
def joint (p : Piece A B) (q : Piece A C) (h : (unif A).Indep p q) : Piece A (B.prod C) :=
  ofUnif (fun a => (p a, q a)) ((p.indep_iff q).mp h)

@[simp] lemma joint_apply (p : Piece A B) (q : Piece A C) (h) (a : A) :
    p.joint q h a = (p a, q a) := rfl

lemma indep_compl (p : Piece A B) : (unif A).Indep p p.compl :=
  (p.indep_iff _).mpr (map_unif_gate p.coord)

end Piece
end OAI.NumberTheory.Langlands.EN
