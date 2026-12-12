module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.GroupExponential
public import OAI.AlgebraicGeometry.ZilberPink.Pink.LieProduct

/-!
# Exponentiation commutes with maps (use the graph)
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set Filter Topology NormedSpace OAI.NumberTheory.Transcendence.Exponential.Flow.Bridge

attribute [local instance 100] LieRing.ofAssociativeRing

namespace RealApproximation

scoped instance {n : Type} [Fintype n] [DecidableEq n]
    (S : LieSubalgebra ℂ (Matrix n n ℂ)) : IsTopologicalAddGroup S :=
  inferInstanceAs (IsTopologicalAddGroup S.toSubmodule)

end RealApproximation

open scoped RealApproximation

namespace QGrp

open scoped Matrix.Norms.Operator

lemma exp_blocks {n m : Type} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (A : Matrix n n ℂ) (B : Matrix m m ℂ) :
    exp (fromBlocks A 0 0 B) = fromBlocks (exp A) 0 0 (exp B) := by
  let f : Matrix n n ℂ × Matrix m m ℂ →ₐ[ℂ] Matrix (n ⊕ m) (n ⊕ m) ℂ :=
    AlgHom.ofLinearMap
      { toFun := fun p => fromBlocks p.1 0 0 p.2
        map_add' := by intros; simp [fromBlocks_add]
        map_smul' := by intros; simp [fromBlocks_smul] }
      fromBlocks_one
      (by intros; simp [fromBlocks_multiply])
  have he : exp (A, B) = (exp A, exp B) :=
    Prod.ext (NormedSpace.map_exp (RingHom.fst _ _) continuous_fst _)
      (NormedSpace.map_exp (RingHom.snd _ _) continuous_snd _)
  exact (NormedSpace.map_exp f f.toLinearMap.continuous_of_finiteDimensional (A,B)).symm.trans
    (congrArg f he)

variable {G H K : QGrp}

lemma Hom.d_apply (f : G.Hom H) (D : ZTangent (1 : G)) (i j) :
    (f.d (tangentLie _ D)).val i j = D.eval (fun z => H.mat (f z) i j) := by
  rw [Hom.d, lieMap_tangentLie, coe_tangentLie, tangentMat_dmapTo,
    D.deriv_matrix_apply]
  · rfl
  · have := f.regular
    fun_prop

lemma Hom.d_join (f : G.Hom H) (g : G.Hom K) (X) :
    ((f.join g).d X).val = fromBlocks (f.d X).val 0 0 (g.d X).val := by
  obtain ⟨D, rfl⟩ := (tangentLie _).surjective X
  ext i j
  rw [d_apply]
  cases i <;> cases j
  · rw [fromBlocks_apply₁₁,d_apply]; rfl
  · exact D.eval_const 0
  · exact D.eval_const 0
  · rw [fromBlocks_apply₂₂,d_apply]; rfl

lemma Hom.ex_join (f : G.Hom H) (g : G.Hom K) (X) :
    (H.pair K).ex ((f.join g).d X) = both (H.ex (f.d X)) (K.ex (g.d X)) := by
  apply inj_mat
  rw [mat_ex,d_join]
  exact exp_blocks _ _

lemma QSub.ex_mem (S : G.QSub) {X} (hx : X ∈ S.skin) : G.ex X ∈ S.inside :=
  cexp_mem S.closed hx

lemma Hom.map_ex (f : G.Hom H) (X) : f (G.ex X) = H.ex (f.d X) := by
  let j := G.id.join f
  have h : j.d X ∈ j.im.skin := j.skin_im.symm ▸ (LinearMap.mem_range_self _ X)
  obtain ⟨y,e⟩ := (j.mem_im _).mp (j.im.ex_mem h)
  unfold j at e
  rw [ex_join, d_id, join_apply] at e
  have e₁ : y = G.ex X := by simpa [QGrp.id] using congrArg fst e
  simpa [e₁] using congrArg snd e

lemma Hom.map_ln (f : G.Hom H) : ∀ᶠ g in 𝓝 (1 : G), f.d (G.ln g) = H.ln (f g) := by
  rw [eventually_one]
  have t : Tendsto f.d (𝓝 0) (𝓝 0) := map_zero f.d ▸
    f.d.toLinearMap.continuous_of_finiteDimensional.tendsto 0
  filter_upwards [G.ln_ex, t.eventually H.ln_ex] with X h h'
  rw [h,f.map_ex,h']

lemma ex_mem_local {S : Subgroup (GL G.n ℂ)} (hc : ZClosed (SetLike.coe S)) :
    ∀ᶠ X in 𝓝 (0 : G.lie), (G.ex X).val ∈ S ↔ X ∈ G.slice S := by
  have t : Tendsto (fun X : G.lie => X.val) (𝓝 0) (𝓝 0) := continuous_subtype_val.tendsto _
  filter_upwards [t.eventually (cexp_local hc)] with X h
  exact ⟨h,cexp_mem hc⟩
