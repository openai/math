module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.SNCModelBasic

/-!
# A correspondence between compactifications
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate Analytic
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator

open Spec AG
namespace SNCModel
variable {s : PureDomain} {U V : PeriodQuotient s} {S : SNCModel U} {C : SNCModel V} {g : s.G}

structure ModelCorrespondence (S : SNCModel U) (C : SNCModel V) (g : s.G) where
  map : S.T → C.T
  morph : Morph map
  conj (h) : h ∈ U.Γ → g * h * g⁻¹ ∈ V.Γ
  eqn (d) : map (S.p d) = C.p (g • d)

/-- Two arrows from a third compactification, implementing Hecke. -/
structure HeckeSpan (C : SNCModel V) (g : s.G) where
  U : PeriodQuotient s
  S : SNCModel U
  left : ModelCorrespondence S C 1
  right : ModelCorrespondence S C g

namespace ModelCorrespondence

variable (r : ModelCorrespondence S C g) {x : S.T}

lemma iso (d) : HolIsoAt r.map (S.p d) :=
  (S.holIsoAt _).comp_iff.mp (((C.holIsoAt _).comp (s.holIsoAt _ d)).congr
    (.of_forall fun _ => (r.eqn _).symm))

lemma freq (x) :
    ∃ᶠ t in 𝓝 x, 𝓝 (r.map t) ≤ Filter.map r.map (𝓝 t) :=
  (mem_closure_iff_frequently.mp (S.dense_p x)).mono (by
    rintro _ ⟨d,rfl⟩
    exact (r.iso d).map_nhds_eq.ge)

lemma tendsto (x) : Tendsto (g • ·) (S.above x) (C.above (r.map x)) :=
  C.tendsto_iff.mpr (by
    simp only [← r.eqn]
    exact (r.morph.continuous.tendsto _).comp (S.tendsto_above x))

end ModelCorrespondence
end SNCModel
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
