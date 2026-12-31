module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Envelope

/-!
# Functoriality of envelopes
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf

variable {R A B C : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
  {s t u : R} {d e k : ℕ}
  (x : R →+* A) (y : R →+* B) (z : R →+* C)
  (f : A →+* B) (g : B →+* C) (hf : ∀ r, f (x r) = y r) (hg : ∀ r, g (y r) = z r)
  {I J K : Type} (i : I → J) (j : J → K) (hs : t ∣ s) (ht : u ∣ t)

namespace Red

def push : Red s x →+* Red t y :=
  lift s x ((mk t y).comp f) (by rw [RingHom.comp_apply,hf,mk_eq_zero]; exact map_dvd _ hs)

lemma push_mk (a) : push x y f hf hs (mk s x a) = mk t y (f a) := rfl

lemma push_id : push x x (RingHom.id _) (fun _ ↦ rfl) (dvd_refl s) = RingHom.id _ := by
  ext w
  obtain ⟨a,rfl⟩ := surj s x w
  rw [push_mk]; rfl

lemma push_comp (h : ∀ r, g.comp f (x r) = z r) :
    (push y z g hg ht).comp (push x y f hf hs) =
    push x z (g.comp f) h (ht.trans hs) := by
  ext w
  obtain ⟨a,rfl⟩ := surj s x w
  rw [RingHom.comp_apply,push_mk,push_mk,push_mk]; rfl

end Red

namespace Env

lemma push_id :
    push x x (RingHom.id _) (fun _ ↦ rfl) (id : I → I) (dvd_refl s) (le_refl d) = RingHom.id _ := by
  apply ext
  · intro r; rw [push_c]; rfl
  · intro i a; rw [push_v]; rfl

lemma push_comp (h : ∀ r, g.comp f (x r) = z r) (hd : e ≤ d) (he : k ≤ e) :
    (push y z g hg j ht he).comp (push x y f hf i hs hd) =
    push x z (g.comp f) h (j ∘ i) (ht.trans hs) (he.trans hd) := by
  apply ext
  · intro r; rw [RingHom.comp_apply,push_c,push_c,push_c]
  · intro i a; rw [RingHom.comp_apply,push_v,push_v,push_v]; rfl

lemma red_push (hd : e+1 ≤ d+1) :
    (red t e y J).comp (push x y f hf i hs hd) =
    (Red.push x y f hf hs).comp (red s d x I) := by
  apply ext
  · intro r; rw [RingHom.comp_apply,RingHom.comp_apply,push_c,red_c,red_c,Red.push_mk,hf]
  · intro i a; rw [RingHom.comp_apply,RingHom.comp_apply,push_v,red_v,red_v,Red.push_mk]

end Env
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf
