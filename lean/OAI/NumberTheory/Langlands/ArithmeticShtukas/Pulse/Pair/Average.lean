module

public import OAI.NumberTheory.Langlands.GField
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Reading

/-! Uniformity for restriction on complex embeddings. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Pair

open ArithmeticIntersections Meters

private lemma avg_comm {α β : Type} [Finite α] [Finite β] (f : α → β → ℝ) :
    favg (fun x => favg (f x)) = favg (fun y => favg (fun x => f x y)) := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  simp only [favg_eq, ← Finset.sum_div]
  rw [Finset.sum_comm, div_right_comm]

private lemma avg_perm {α : Type} [Finite α] (f : α → ℝ) (p : α ≃ α) :
    favg (fun x => f (p x)) = favg f := by
  let := Fintype.ofFinite α
  simp only [favg_eq, p.sum_comp]

variable {E F : GField}

lemma avg_emb (i : E →+* F) (e : E →+* ℂ) :
    ∃ r : (F →+* ℂ) → Gal(E/ℚ),
      (∀ σ x, e (r σ x) = σ (i x)) ∧
      ∀ f, favg (fun σ => f (r σ)) = favg f := by
  let := i.toAlgebra
  let := e.toAlgebra
  let r (σ : F →+* ℂ) : Gal(E/ℚ) := σ.toRatAlgHom.restrictNormal' E
  have hr σ x : e (r σ x) = σ (i x) := σ.toRatAlgHom.restrictNormal_commutes E x
  refine ⟨r, hr, fun f => ?_⟩
  have right (g : Gal(E/ℚ)) : favg (fun σ => f (r σ * g)) = favg (fun σ => f (r σ)) := by
    obtain ⟨g, rfl⟩ := AlgEquiv.restrictNormalHom_surjective F g
    let p : (F →+* ℂ) ≃ (F →+* ℂ) := {
      toFun σ := σ.comp g.toRingEquiv.toRingHom
      invFun σ := σ.comp g.symm.toRingEquiv.toRingHom
      left_inv σ := by ext; simp
      right_inv σ := by ext; simp }
    refine Eq.trans ?_ (avg_perm (fun σ => f (r σ)) p)
    refine congrArg favg (funext fun σ => congrArg f (AlgEquiv.ext fun x => e.injective ?_))
    change e (r σ (g.restrictNormal E x)) = _
    rw [hr, hr]
    exact congrArg σ (g.restrictNormal_commutes E x)
  have left σ : favg (fun g => f (r σ * g)) = favg f :=
    avg_perm f (Equiv.mulLeft _)
  simpa only [left, right, favg_const] using avg_comm (fun g σ => f (r σ * g))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Pair
