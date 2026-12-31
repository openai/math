module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Morphisms

/-!
# Algebraic input at perfectoid stalks
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf

variable {R A W : Type} [CommRing R] [CommRing A] [CommRing W]

/-- `W` presents `A mod s` and is formally étale in nilpotent thickenings
(over `R mod s`). -/
structure Crystal (s : R) (x : R →+* A) (r : R →+* W) (θ : W →+* Red s x) (ξ : W) : Prop where
  base (t : R) : θ (r t) = Red.mk s x (x t)
  surj : Function.Surjective θ
  ker : RingHom.ker θ = Ideal.span {ξ, r s}
  regular (a : W) : r s ∣ ξ * a → r s ∣ a
  lifts {T U : Type} [CommRing T] [CommRing U]
    (p : T →+* U) (y : R →+* T) (f : Red s x →+* U)
    (surj : Function.Surjective p) (nil : IsNilpotent (RingHom.ker p))
    (ys : y s = 0)
    (sq : ∀ t, f (Red.mk s x (x t)) = p (y t)) :
    ∃! g : W →+* T, (∀ t, g (r t) = y t) ∧ (∀ w, p (g w) = f (θ w))

namespace Crystal

variable {s : R} {x : R →+* A} {r : R →+* W} {θ : W →+* Red s x} {ξ : W}
  (h : Crystal s x r θ ξ)

include h

lemma zero : θ ξ = 0 :=
  (show ξ ∈ RingHom.ker θ from h.ker.symm ▸ Ideal.subset_span (Set.mem_insert ..))

variable (d : ℕ) (I : Type) [Nonempty I]

lemma exEmb :
    ∃! g : W →+* Env s (d+1) x I,
      (∀ t, g (r t) = Env.c s _ x I t) ∧ (∀ w, Env.red s d x I (g w) = θ w) :=
  h.lifts _ _ (RingHom.id _) (Env.red_surj _ _ _ _) ⟨_, Env.nil ..⟩ (Env.c_s ..)
    (fun _ ↦ (Env.red_c ..).symm)

/-- Canonical map from `W` to the finite envelope. -/
def emb : W →+* Env s (d+1) x I := (h.exEmb d I).choose

lemma emb_base (t) : h.emb d I (r t) = Env.c s _ x I t := (h.exEmb d I).choose_spec.1.1 t

lemma red_emb (w) : Env.red s d x I (h.emb d I w) = θ w := (h.exEmb d I).choose_spec.1.2 w

lemma unique (g : W →+* Env s (d+1) x I)
    (hb : ∀ t, g (r t) = Env.c s _ x I t)
    (hr : ∀ w, Env.red s d x I (g w) = θ w) :
    g = h.emb d I :=
  (h.exEmb d I).unique ⟨hb,hr⟩ ⟨h.emb_base d I, h.red_emb d I⟩

lemma ker_emb_ge : Ideal.span {ξ ^ (d+1), r s} ≤ RingHom.ker (h.emb d I) := by
  rw [Ideal.span_le]
  rintro _ (rfl|rfl)
  · have hz : h.emb d I ξ ∈ RingHom.ker (Env.red s d x I) := by
      rw [RingHom.mem_ker,h.red_emb,h.zero]
    rw [SetLike.mem_coe,RingHom.mem_ker,map_pow]
    have := Ideal.pow_mem_pow hz (d+1)
    rw [Env.nil] at this
    exact this
  · rw [SetLike.mem_coe,RingHom.mem_ker,h.emb_base, Env.c_s]

lemma push_emb {B Z : Type} [CommRing B] [CommRing Z]
    {t : R} {y : R →+* B} {r' : R →+* Z} {θ' : Z →+* Red t y} {ξ' : Z} (h' : Crystal t y r' θ' ξ')
    (f : A →+* B) (hf : ∀ a, f (x a) = y a) (hs : t ∣ s)
    (g : W →+* Z) (hr : ∀ a, g (r a) = r' a) (hg : ∀ w, θ' (g w) = Red.push x y f hf hs (θ w))
    {J : Type} [Nonempty J] (i : I → J) {e : ℕ} (hd : e+1 ≤ d+1) :
    (Env.push x y f hf i hs hd).comp (h.emb d I) = (h'.emb e J).comp g := by
  have hzero : Env.c t (e+1) y J s = 0 := by
    have := map_dvd (Env.c t (e+1) y J) hs
    rwa [Env.c_s,zero_dvd_iff] at this
  refine (h.lifts (Env.red t e y J) _ (Red.push x y f hf hs)
    (Env.red_surj _ _ _ _) ⟨_,Env.nil ..⟩ hzero (by simp [Red.push_mk,hf,Env.red_c])).unique ?_ ?_
  · constructor
    · intro a; rw [RingHom.comp_apply,h.emb_base,Env.push_c]
    · intro w; rw [RingHom.comp_apply,← RingHom.comp_apply,Env.red_push,RingHom.comp_apply,h.red_emb]
  · simp [hr,h'.emb_base,h'.red_emb,hg]

end Crystal

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf
