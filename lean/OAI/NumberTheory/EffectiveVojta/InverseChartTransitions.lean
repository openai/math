module

public import OAI.NumberTheory.EffectiveVojta.ChartTransitions

/-!
# Reversing chart transitions

To reverse a transition we additionally need equations for the *starting patch*.
This is useful, for example, when an identification with a model's generic fibre
is given only in the direction *from* that fibre.
-/

namespace OAI.NumberTheory.EffectiveVojta

open AlgebraicGeometry CategoryTheory

private def filterRecipe (e : EqPatch) : Recipe := [(0, e.2, [], Poly.projs e.1)]

private theorem mem_filterRecipe {e : EqPatch} {F : Type} [Field F] {β : F} {xs zs : List F}
    (hx : xs.length = e.1) :
    zs ∈ (filterRecipe e).eval β xs ↔ e.Holds β xs ∧ zs = xs := by
  simp [filterRecipe, Recipe.eval, Clause.eval, ← hx, EqPatch.Holds, Poly.eval_projs]

/-- Compile the reverse transition, filtering preimages to lie on the starting patch. -/
public def Recipe.back (e : EqPatch) (m : ℕ) (r : Recipe) : Recipe :=
  Recipe.comp m (filterRecipe e) (Recipe.inv e.1 m r)

-- Large product
attribute [local irreducible] Primrec
set_option synthInstance.maxSize 512 in
open Primrec in
public theorem Recipe.primrec_back :
    Primrec fun p : EqPatch × ℕ × Recipe => Recipe.back p.1 p.2.1 p.2.2 := by
  have h : Primrec filterRecipe :=
    list_cons.comp (pair (const _) (pair snd (pair (const _) (Poly.primrec_projs.comp fst))))
      (const _)
  exact Recipe.primrec_comp.comp (pair (fst.comp snd)
    (pair (h.comp fst) (Recipe.primrec_inv.comp (pair (fst.comp fst) snd))))

variable {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ Sp K}

/-- Reversing an exact transition. -/
public theorem Patch.Transition.back {a b : Patch π} {α : K} {r : Recipe} {e : EqPatch}
    (h : a.Transition b α r) (he : e.Encodes α a) :
    b.Transition a α (Recipe.back e b.n r) := by
  intro F _ y hy zs
  let := (π.pt y).toRingHom.toAlgebra
  have hyK : π.pt y = Sp.pt (algebraMap K F) := (Sp.pt_toRingHom _).symm
  rw [Recipe.back, Recipe.mem_eval_comp (b.length_coord y)]
  simp only [Recipe.mem_eval_inv (b.length_coord y)]
  constructor
  · rintro ⟨xs, ⟨hlen, hr⟩, hf⟩
    obtain ⟨hok, rfl⟩ := (mem_filterRecipe hlen).mp hf
    obtain ⟨x, hxK, hx, eq⟩ := (he.2 _).mp hok
    have hk : π.pt y = π.pt x := hyK.trans hxK.symm
    rw [hk, ← eq] at hr
    obtain ⟨hb, hcoord⟩ := (h x hx _).mp hr
    rw [b.pt_ext hy hb hk hcoord]
    exact ⟨hx, eq.symm⟩
  · rintro ⟨ha, rfl⟩
    have hok := (he.2 _).mpr ⟨y, hyK, ha, rfl⟩
    exact ⟨_, ⟨hok.1, (h _ ha _).mpr ⟨hy, rfl⟩⟩, (mem_filterRecipe hok.1).mpr ⟨hok, rfl⟩⟩

end OAI.NumberTheory.EffectiveVojta
