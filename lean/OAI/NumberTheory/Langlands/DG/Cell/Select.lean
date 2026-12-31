module

public import OAI.NumberTheory.Langlands.DG.Grading
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


namespace Cell

theorem pseudoinverse {A B : Type} [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
    (D : A →ₗ[ℚ] B) :
    ∃ H : B →ₗ[ℚ] A, ∀ a, D (H (D a)) = D a := by
  obtain ⟨p,hp⟩ := D.range.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  obtain ⟨q,hq⟩ := D.rangeRestrict.exists_rightInverse_of_surjective
    D.range_rangeRestrict
  refine ⟨q ∘ₗ p, fun a => ?_⟩
  suffices D.rangeRestrict (q (p (D a))) = D.rangeRestrict a from congrArg Subtype.val this
  rw [← LinearMap.comp_apply, hq,LinearMap.id_apply]
  exact LinearMap.congr_fun hp (D.rangeRestrict a)

variable {G A B : Gr}

/-- Combine selectors on fixed-degree errors to recover a linear correction. -/
theorem blend {C : Type} [AddCommGroup C] [Module ℚ C] (r s : ℤ)
    (L : ℤ → A × B →ₗ[ℚ] C) :
    ∃ l : A × B →ₗ[ℚ] C, ∀ {t a b}, Deg (r+t) a → Deg (s+t) b → l (a,b) = L t (a,b) := by
  let p := Gr.lift (fun n => L (n-r) ∘ₗ LinearMap.inl _ _ _ ∘ₗ (A.piece n).subtype)
  let q := Gr.lift (fun n => L (n-s) ∘ₗ LinearMap.inr _ _ _ ∘ₗ (B.piece n).subtype)
  refine ⟨p.coprod q, ?_⟩

  intro t a b ha hb
  change p a + q b = _
  unfold p q
  rw [Gr.lift_apply _ ha,Gr.lift_apply _ hb]
  change L (r+t-r) (a,0) + L (s+t-s) (0,b) = _
  rw [add_sub_cancel_left,add_sub_cancel_left,← map_add]
  simp

variable (m n : ℤ) (U : Submodule ℚ A) (V : Submodule ℚ B)
  (D : A × B →ₗ[ℚ] A × B)

theorem selector :
    ∃ l : A × B →ₗ[ℚ] A × B, ∀ {t a b}, Deg (m+1+t) a → Deg (n+1+t) b →
      (Deg (m+t) (l (a,b)).1 ∧ (l (a,b)).1 ∈ U) ∧
      (Deg (n+t) (l (a,b)).2 ∧ (l (a,b)).2 ∈ V) ∧
      ((∃ u v, Deg (m+t) u ∧ Deg (n+t) v ∧ u ∈ U ∧ v ∈ V ∧ D (u,v) = (a,b)) →
        D (l (a,b)) = (a,b)) := by
  let W t := ((A.piece (m+t)) ⊓ U).prod ((B.piece (n+t)) ⊓ V)
  choose H h using fun t => pseudoinverse (D ∘ₗ (W t).subtype)
  obtain ⟨l,e⟩ := blend (m+1) (n+1) (fun t => (W t).subtype ∘ₗ H t)
  refine ⟨l, ?_⟩
  intro t a b ha hb
  rw [e ha hb]
  refine ⟨(H t (a,b)).property.1, (H t (a,b)).property.2, ?_⟩
  rintro ⟨u,v,hu,hv,mu,mv,hD⟩

  rw [← hD]
  exact h t ⟨(u,v),⟨hu,mu⟩,hv,mv⟩

end Cell
end OAI.NumberTheory.Langlands.DG
