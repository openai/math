module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.County.Berth
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Long

/-!
# Lighting both kinds of berths
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

variable {c : County g K I} {x : Ramp g.clock I} {v : LongVisit g K I}
    {δ : g.d.Leg → ℝ}

abbrev LongVisit.constant (d : Donor K) (k : g.d.High → ℤ) : LongVisit g K I :=
  ⟨d, fun _ => k⟩

namespace County.LitBerth

lemma of_long {p : LongPlan g K I} (hx : (County.long p).Eligible U x)
    (hv : v ∈ p.visits) (td : Tendsto (p.r - v.lag) U.f (𝓝 δ)) :
    (County.long p).LitBerth U x v δ where
  eligible := hx
  port := ⟨.long v hv, rfl, rfl⟩
  restores := ((show p.OK U from hx.ok).visits _ hv).restores
  tendsto := td
  color _ ha := hx.all _ ha v hv
  nonneg := ((show p.OK U from hx.ok).visits _ hv).nonneg

lemma of_long' {p : LongPlan g K I} (hx : (County.long p).Eligible U x)
    (hv : v ∈ p.visits) : ∃ δ, (County.long p).LitBerth U x v δ :=
  ((show p.OK U from hx.ok).ref _ hv).imp fun _ => of_long hx hv

lemma of_abs {p : AbsPlan g K} (hx : (absolute p).Eligible U x)
    {d : Donor K} {k : g.d.High → ℤ} (hv : Visit.high d k ∈ p.visits)
    (k0 : 0 ≤ k) (fixes : g.Fixes (d.frobs k))
    (col : x.All ((LongVisit.constant d k).Color U)) :
    (absolute p).LitBerth U x (.constant d k) (p.vista.r - g.d.highLag d.p k) where
  eligible := hx
  port := ⟨.absolute _ hv, rfl, rfl⟩
  restores := Eventually.of_forall fun _ => fixes
  tendsto := tendsto_const_nhds
  color := col
  nonneg := Eventually.of_forall fun _ => k0

end County.LitBerth
end OAI.NumberTheory.Langlands.ArithmeticShtukas
