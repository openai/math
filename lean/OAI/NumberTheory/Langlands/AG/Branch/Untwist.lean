module

public import OAI.NumberTheory.Langlands.AG.Branch.Defs
public import OAI.NumberTheory.Langlands.AG.Equiv
import OAI.NumberTheory.Langlands.AG.PerfectEquiv.RootEquiv
import OAI.NumberTheory.Langlands.AG.MorphismsBaseChange

/-! Bringing a root-stage branch back to the ground stage. -/

namespace OAI.NumberTheory.Langlands.AG.Branch

open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {X U W : Space k}

private lemma surj_base (σ τ : k →+* k) (h : τ.comp σ = .id k) :
    Function.Surjective (Space.baseChange τ) :=
  fun Y => ⟨Y.baseChange σ, by rw [← baseChange_comp, h]; rfl⟩

private lemma surj_hom (σ τ : k →+* k) (h : τ.comp σ = .id k) (g : σ.comp τ = .id k) :
    Function.Surjective (Space.Hom.baseChange τ (X := U) (Y := X)) := by
  obtain ⟨U', rfl⟩ := surj_base _ _ g U
  obtain ⟨X', rfl⟩ := surj_base _ _ g X
  refine Function.Surjective.of_comp (g := Space.Hom.baseChange σ (X := U') (Y := X')) ?_
  change Function.Surjective (Space.Hom.baseChange (τ.comp σ) (X := U') (Y := X'))
  rw [h]
  exact Function.surjective_id

variable (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

private lemma step {f : U ⟶ X.baseChange (rootTwist p)} (h : Branch f) :
    ∃ (V : Space k) (g : V ⟶ X) (a : U ⟶ V),
      a ≫ g = f ≫ X.rootProjHom p ∧ PerfectEquiv p a ∧ Branch g := by
  let σ := (pfrobEquiv k p).toRingHom
  have e : (rootTwist p).comp σ = .id k := RingHom.ext (pfrobEquiv k p).symm_apply_apply
  have d : σ.comp (rootTwist p) = .id k := RingHom.ext (pfrobEquiv k p).apply_symm_apply
  obtain ⟨V, rfl⟩ := surj_base _ _ e U
  obtain ⟨g, rfl⟩ := surj_hom _ _ e d f
  refine ⟨V, g, V.rootProjHom p, hom_ext (fun R x => g.naturality (rootProj p R) x),
    .root_proj p _, ?_⟩
  change Branch (g.baseChange (.id k))
  rw [← d]
  exact ⟨h.finiteMap.baseChange σ, h.diagonal.baseChange σ⟩

public lemma untwist {w : W ⟶ X.perfection p}
    {n : ℕ} {f : U ⟶ X.rootStage p n} {a : W ⟶ U}
    (e : a ≫ f = w ≫ perfection.π p X n) (ha : PerfectEquiv p a) (hf : Branch f) :
    ∃ (V : Space k) (g : V ⟶ X) (b : W ⟶ V),
      b ≫ g = w ≫ perfection.proj p X ∧ PerfectEquiv p b ∧ Branch g := by
  induction n generalizing U with
  | zero => exact ⟨_, _, _, e, ha, hf⟩
  | succ n ih =>
    obtain ⟨V, g, c, ec, hc, hg⟩ := step p (X := X.rootStage p n) hf
    apply ih _ (ha.comp hc) hg
    change c ≫ g = f ≫ X.rootStep p n at ec
    rw [Category.assoc, ec, ← Category.assoc, e, Category.assoc, perfection.π_step]

end OAI.NumberTheory.Langlands.AG.Branch
