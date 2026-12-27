module

public import OAI.NumberTheory.BirchSwinnertonDyer.Conversion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Arithmetic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Exponential

/-!
# The velocity predicate
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian

open BSD.Common

section Velocity

open Arch
variable {K : Type} [RCLike K]

lemma velocity_iff (G : GS K) (c : ℝ → G.spec.rational) (v : G.Lie) :
    Velocity K G.spec c v.val ↔ G.HasVelocity c v := by
  constructor
  · rintro ⟨S,_,_,y,a,j,h,ha,hj⟩
    let f : S →+* curves K :=
      (RingHom.pi fun t => (a t).toRingHom).codRestrict _ fun s =>
        (h s).2.differentiableAt
    have hf : f.comp (algebraMap K S) = curvesConst K := by
      ext s t; exact (a t).commutes _
    refine ⟨G.map f hf y, ?_, ?_⟩
    · refine ha.mono fun t ht => ?_
      rw [G.map_map]
      exact ht
    · rw [G.map_map]
      have e : (curvesJet K).comp f = j.toRingHom := RingHom.ext fun s =>
        TrivSqZeroExt.ext (h s).1 (h s).2.deriv
      have tr : ∀ (g : S →+* DualNumber K) (hg : g.comp (algebraMap K S) = _),
          g = j.toRingHom → G.map g hg y = v.val := by
        rintro _ _ rfl
        exact hj
      exact tr _ _ e
  · rintro ⟨y,ha,hj⟩
    let : Algebra K (curves K) := (curvesConst K).toAlgebra
    let a (t : ℝ) : curves K →ₐ[K] K := ⟨curvesEval K t, fun _ => rfl⟩
    let j : curves K →ₐ[K] DualNumber K :=
      ⟨curvesJet K, fun x => DFunLike.congr_fun (curvesJet_const K) x⟩
    exact ⟨curves K,inferInstance,inferInstance,y,a,j,
      fun s => ⟨rfl,(show DifferentiableAt ℝ s.val 0 from s.prop).hasDerivAt⟩,ha,hj⟩

end Velocity

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian
