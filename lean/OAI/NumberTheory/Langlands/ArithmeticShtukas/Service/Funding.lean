module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Setup
public import OAI.NumberTheory.Langlands.Geometry
public import OAI.NumberTheory.Langlands.LatticeModifications.EmissionSunrise
public import OAI.NumberTheory.Langlands.LatticeModifications.Terrain.Season

/-!
# Adequacy of the actual weather service
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology Supply Emission Rush

variable {F : Type} [Field F] [NumberField F]
variable {L : Ac.{0}} [Tensor L]

namespace Service

variable {g' : FieldSetup F} {p : Nat.Primes}

/-- Funding of actual campaigns, also when weather checks are bandwidth-restricted. -/
structure Funded (Q : Service g' L p) (q : Fuel) : Prop where
  dim : q.d = g'.clock.totalDim
  tempo : Rush.tempo.Valid
  scale {I : Type} {U : UFrame I} {y} {T : I → Terrain Q.scope y} {f} :
    Terrain.Season U f T →
    (Q.film.patch T).Fueled U q (fun i => (T i).sched)
  sunrise {I : Type} {U : UFrame I} {y} {T : I → Terrain Q.scope y} {f : Face}
      {W : I → ℝ} {β : TempoBand U} :
    f.Nonempty → Terrain.Season U f T →
    (∀ t, β.time t → Terrain.Season.In f T t.regime.lo) → (∀ᶠ i in U.f, 1 ≤ W i) →
    (Q.film.years W).Sunrise β (fun i => Q.dials (W i)) (fun _ => g'.clock.totalDim)
      (Q.film.patch T) f

variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

/-- Funded service at a donor, matching the intended Frobenius. -/
structure Standing (d : Donor K) (Q : Service g.setup L d.p) (q : Fuel) : Prop
    extends Q.Funded q where
  theta : Q.scope.theta = g.frob d.F

end Service

end OAI.NumberTheory.Langlands.ArithmeticShtukas
