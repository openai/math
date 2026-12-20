module

public import OAI.NumberTheory.BSD.AG.VB.Prod
public import OAI.NumberTheory.BSD.AG.VB.Triv
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Finiteness.Prod

/-!
# Pointwise criterion for short exact sequences

We often use surjectivity on the right combined with a left inverse
on the left (per fiber), with zero composition and rank equality.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.AG.VB

open Function

private theorem module_exact {R P Q S : Type}
    [CommRing R] [Nontrivial R]
    [AddCommGroup P] [AddCommGroup Q] [AddCommGroup S]
    [Module R P] [Module R Q] [Module R S]
    [Module.Finite R P] [Module.Finite R Q] [Module.Finite R S]
    [Module.Free R P] [Module.Free R Q] [Module.Free R S]
    (f : P →ₗ[R] Q) (g : Q →ₗ[R] S) (r : Q →ₗ[R] P)
    (hz : ∀ x, g (f x) = 0) (hr : LeftInverse r f)
    (hg : Surjective g)
    (hd : Module.finrank R Q ≤ Module.finrank R P + Module.finrank R S) :
    Function.Exact f g := by
  have hs : Surjective (r.prod g) := by
    rintro ⟨x,z⟩
    obtain ⟨y,rfl⟩ := hg z
    refine ⟨f (x - r y) + y, Prod.ext ?_ ?_⟩
    · exact show r _ = x from by rw [map_add, hr, sub_add_cancel]
    · exact show g _ = _ from by rw [map_add, hz, zero_add]
  have hi : Injective (r.prod g) :=
    (OrzechProperty.bijective_of_surjective_of_finrank_le _ hs
      (by rw [Module.finrank_prod]; exact hd)).1
  intro y
  exact ⟨fun hy => ⟨r y, hi (Prod.ext (hr _) ((hz _).trans hy.symm))⟩, by
    rintro ⟨x,rfl⟩
    exact hz x⟩

public theorem ses_of_split_of_rank {X : Space} {E F G : VB X}
    {f : E ⟶ᵥ F} {g : F ⟶ᵥ G}
    (hz : g.comp f = 0)
    (hf : ∀ p, ∃ r : F.Fiber p →ₗ[p.R] E.Fiber p, LeftInverse r (f.fiber p))
    (hg : g.Surj) (hr : F.rank ≤ E.rank + G.rank) :
    SES f g := by
  refine ⟨fun p => (hf p).choose_spec.injective, ?_, hg⟩
  intro p
  obtain ⟨r, hl⟩ := hf p
  apply module_exact (f.fiber p) (g.fiber p) r _ hl (hg p)
  · simpa only [Fiber, Module.finrank_pi, rank] using hr
  · exact fun x => congrArg (fun u => u.fiber p x) hz

end OAI.NumberTheory.BSD.AG.VB

public section

namespace OAI.NumberTheory.BSD.AG

open Function

namespace VB

/-- Exactness of the two-by-two Koszul-type complex by local bijectivity
of one arrow each in the first and second differentials. -/
theorem ses_square {X : Space} {A B C D : VB X}
    {s : A ⟶ᵥ B} {t : A ⟶ᵥ C} {u : B ⟶ᵥ D} {v : C ⟶ᵥ D}
    (hz : u.comp s + v.comp t = 0)
    (hcol : ∀ p, Bijective (s.fiber p) ∨ Bijective (t.fiber p))
    (hrow : ∀ p, Bijective (u.fiber p) ∨ Bijective (v.fiber p))
    (hr : B.rank + C.rank ≤ A.rank + D.rank) :
    SES (s.prod t) (u.coprod v) := by
  apply ses_of_split_of_rank
  · rw [Hom.coprod_prod]
    exact hz
  · intro p
    rcases hcol p with hs | ht
    · let e := LinearEquiv.ofBijective (s.fiber p) hs
      refine ⟨e.symm.toLinearMap ∘ₗ (fst B C).fiber p, ?_⟩
      exact e.symm_apply_apply
    · let e := LinearEquiv.ofBijective (t.fiber p) ht
      refine ⟨e.symm.toLinearMap ∘ₗ (snd B C).fiber p, ?_⟩
      exact e.symm_apply_apply
  · intro p y
    rcases hrow p with hu | hv
    · obtain ⟨x,rfl⟩ := hu.2 y
      refine ⟨(inl B C).fiber p x, ?_⟩
      exact congrArg (fun m => m.fiber p x) (u.coprod_inl v)
    · obtain ⟨x,rfl⟩ := hv.2 y
      refine ⟨(inr B C).fiber p x, ?_⟩
      exact congrArg (fun m => m.fiber p x) (u.coprod_inr v)
  · rwa [rank_prod]

theorem Hom.bijective_fiber_of_isUnit_scalar {X : Space} {A B : Line X}
    {s : A.vb ⟶ᵥ B.vb} {p : Point X} (h : IsUnit (s.scalar p.x)) :
    Bijective (s.fiber p) := by
  constructor
  · intro a b hab
    funext i
    cases i
    exact h.mul_right_inj.mp (by rw [← s.fiber_scalar, ← s.fiber_scalar, hab])
  · intro b
    refine ⟨fun _ => (h.unit⁻¹).val * b (), funext ?_⟩
    rintro ⟨⟩
    rw [s.fiber_scalar]
    exact Units.mul_inv_cancel_left h.unit (b ())

end VB

theorem Line.ses_square {X : Space} {A B C D : Line X}
    {s : A.vb ⟶ᵥ B.vb} {t : A.vb ⟶ᵥ C.vb} {u : B.vb ⟶ᵥ D.vb} {v : C.vb ⟶ᵥ D.vb}
    (h : u.comp s + v.comp t = 0)
    (hcol : ∀ ⦃R : LR⦄ (x : X R), IsUnit (s.scalar x) ∨ IsUnit (t.scalar x))
    (hrow : ∀ ⦃R : LR⦄ (x : X R), IsUnit (u.scalar x) ∨ IsUnit (v.scalar x)) :
    VB.SES (s.prod t) (u.coprod v) :=
  VB.ses_square h
    (fun p => (hcol p.x).imp VB.Hom.bijective_fiber_of_isUnit_scalar
      VB.Hom.bijective_fiber_of_isUnit_scalar)
    (fun p => (hrow p.x).imp VB.Hom.bijective_fiber_of_isUnit_scalar
      VB.Hom.bijective_fiber_of_isUnit_scalar)
    (by simp)

end OAI.NumberTheory.BSD.AG
