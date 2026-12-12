module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.RealTwist

/-!
# Two commuting compact real structures must agree. Here
we need only the case of inner twist.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set

attribute [local instance 100] LieRing.ofAssociativeRing

namespace QGrp

open scoped RealApproximation Matrix.Norms.Operator Pointwise
open Filter Topology

variable {G : QGrp} {j : G}

lemma ex_liouville {X : G.lie} {K : Set G} (k : IsCompact K)
    (m : ∀ z : ℂ, G.ex (z • X) ∈ K) : X = 0 := by
  let f := fun z : ℂ => G.mat (G.ex (z • X))
  have a : Differentiable ℂ f :=
    (show Differentiable ℂ (G.mat ∘ G.ex) from
      fun Y => (G.analytic_ex Y).differentiableAt).comp
      (by fun_prop)
  have b : Bornology.IsBounded (range f) :=
    (k.image G.continuous_mat).isBounded.subset (by rintro _ ⟨z,rfl⟩; exact ⟨_,m z,rfl⟩)
  have t : Tendsto (fun z : ℂ => z • X) (𝓝[≠] 0) (𝓝 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using (show Continuous (fun z : ℂ => z • X) from
      continuous_id'.smul continuous_const).tendsto 0
  obtain ⟨z,hz,e⟩ := ((show ∀ᶠ z : ℂ in 𝓝[≠] 0, z ≠ 0 from self_mem_nhdsWithin).and (t.eventually G.ln_ex)).exists
  have he : G.ex (z • X) = G.ex ((0 : ℂ) • X) :=
    G.embedding_mat.injective (a.apply_eq_apply_of_bounded b z 0)
  rw [he,zero_smul, G.ln_ex.self_of_nhds] at e
  exact (smul_eq_zero.mp e.symm).resolve_left hz

lemma RealTwist.center_of_compact (c : RealTwist j) (hc : G.Conn)
    (k : G.Cartan j) (w : G.CompactType) : j ∈ Subgroup.center G := by
  suffices G.ad j = LinearMap.id by
    exact (center_iff hc j).mpr (fun X => by rw [this]; rfl)
  apply LinearMap.ext_on G.span_clear
  intro X hX
  change G.lieCc X = X at hX
  let Y := G.ad j X - X
  have e : G.lieCc Y = Y := by
    rw [show Y = _ - _ from rfl, map_sub,lieCc_ad,hX,c.real]
  have r : mistCc j Y = -Y := by
    change G.ad j (G.lieCc Y) = _
    rw [e,show Y = _ - _ from rfl,map_sub, ← Module.End.mul_apply, ← map_mul,
      (center_iff hc _).mp c.center X, neg_sub]
  apply sub_eq_zero.mp
  change Y = 0
  have k₁ : IsCompact (SetLike.coe (chill j)) := k.2
  apply ex_liouville (IsCompact.mul (show IsCompact _ from w) k₁)
  intro z
  rw [← Complex.re_add_im z,add_smul,ex_add _ _ _
    (((Commute.refl Y.val).smul_left _).smul_right _)]
  apply Set.mul_mem_mul
  · apply G.steam_clear.ex
    change G.lieCc _ = _
    rw [map_smulₛₗ,e,Complex.conj_ofReal]
    rfl
  · apply (steam_chill j).ex
    rw [RealApproximation.mem_fix,map_smulₛₗ,r,map_mul,Complex.conj_I,Complex.conj_ofReal,
      mul_neg, neg_smul, smul_neg, neg_neg]
