module

public import OAI.NumberTheory.Langlands.AG.BaseChangeSecs

/-!
# Strict transport of spaces and bases along field identifications
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual

open _root_.CategoryTheory AG

variable {k l : Type} [Field k] [Field l]

open Function

variable (σ : l ≃+* k)

lemma onto_restrictAlg : Surjective (restrictAlg (σ : l →+* k)) := by
  intro A
  use restrictAlg (σ.symm : k →+* l) A
  change restrictAlg (σ.trans σ.symm).toRingHom A = A
  rw [σ.self_trans_symm]
  rfl

lemma onto_baseChangeHom (X Y : Space l) :
    Surjective (fun f : X ⟶ Y => f.baseChange (σ : l →+* k)) := by
  let F := Space.baseChangeFunctor (σ : l →+* k)
  let G := Space.baseChangeFunctor (σ.symm : k →+* l)
  have h : F ⋙ G = 𝟭 _ := by
    change Space.baseChangeFunctor (σ.trans σ.symm).toRingHom = _
    rw [σ.self_trans_symm]
    rfl
  have h' : G ⋙ F = 𝟭 _ := by
    change Space.baseChangeFunctor (σ.symm.trans σ).toRingHom = _
    rw [σ.symm_trans_self]
    rfl
  exact (CategoryTheory.Equivalence.mk F G (eqToIso h.symm) (eqToIso h')).functor.map_surjective

variable {ι : Type} {X : Space l}

open QC

lemma secBC_bijective (M : QC X) :
    Bijective (Sec.baseChange σ.toRingHom (M := M)) := by
  have hf : Bijective (Sec.baseChange σ.symm.toRingHom ∘
      Sec.baseChange σ.toRingHom (M := M)) := by
    change Bijective (Sec.baseChange (σ.trans σ.symm).toRingHom (M := M))
    rw [σ.self_trans_symm]
    exact bijective_id
  have hg : Bijective (Sec.baseChange σ.toRingHom ∘
      Sec.baseChange σ.symm.toRingHom (M := (baseChange σ.toRingHom).obj M)) := by
    change Bijective (Sec.baseChange (σ.symm.trans σ).toRingHom (M := _))
    rw [σ.symm_trans_self]
    exact bijective_id
  refine ⟨hf.1.of_comp, fun t => ?_⟩
  obtain ⟨s, h⟩ := hf.2 (t.baseChange σ.symm.toRingHom)
  exact ⟨s, hg.1.of_comp h⟩

open Module


lemma basisBC (M : QC X) :
    (∀ b : Basis ι l M.Sec, ∃ c : Basis ι k ((baseChange σ.toRingHom).obj M).Sec,
      ∀ i, c i = (b i).baseChange σ.toRingHom) ∧
    (∀ c : Basis ι k ((baseChange σ.toRingHom).obj M).Sec, ∃ b : Basis ι l M.Sec,
      ∀ i, c i = (b i).baseChange σ.toRingHom) := by
  let N := (baseChange σ.toRingHom).obj M
  let := Module.compHom N.Sec σ.toRingHom
  let f := Sec.baseChangeL σ.toRingHom M
  let g : M.Sec →ₗ[l] N.Sec :=
    { f with map_smul' := fun c x => f.map_smulₛₗ c x }
  let e := LinearEquiv.ofBijective g (secBC_bijective σ M)
  constructor
  · intro b
    refine ⟨(b.map e).mapCoeffs σ (fun _ _ => rfl), fun i => ?_⟩
    erw [Basis.mapCoeffs_apply, Basis.map_apply]
    rfl
  · intro c
    have h (a : k) (x : N.Sec) : σ.symm a • x = a • x := by
      change σ (σ.symm a) • x = _
      rw [σ.apply_symm_apply]
    refine ⟨(c.mapCoeffs σ.symm h).map e.symm, fun i => ?_⟩
    rw [Basis.map_apply, Basis.mapCoeffs_apply]
    exact (e.apply_symm_apply _).symm

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual
