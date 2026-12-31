module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthInteriorLaw
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SixthChannelsStationDefs

/-!
# Tuned law facts and channel estimates

The background settings are centered at the nominal scale channel reading.
Their base scale log has a compensating bias so as to make that
reading effect exactly **zero**, which ensures comparison even with
constructions not using the scale channel. The scale reading on an
arbitrary input is equivalent to a change only to the station base law's
z-slot; ic feedback uses this new scale via the gauge constraint.

See also `Sixth.Channels.Law` (`Match`, `LawLink`) for the generic echo
and locality API. Here `(h : TunedAt)` gives `h.periodic.move` for
example.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open ER Set Filter Topology Cyl

@[expose] public section
variable [Epoch]

/-- Exact law identities. -/
structure TunedAt [Cur] : Prop where
  periodic : settings.Periodic Δ
  reg : settings.RegBase ⊤ (tube 1)
  seamed : ∃ d > 0, settings.Seamed ⊤ readWindow d 0 Δ
  f : settings.f = 0
  cap : settings.cap = []
  cap_zero : law.cap = 0
  ic : law.ic = (station.law .inner).ic
  gaugeMap_eq : gaugeMap = (station.law .inner).ia
  gaugeMap_z (g x) : Raw.z (gaugeMap g x) = 0
  gaugeMap_off (g) : tsupport (gaugeMap g) ⊆ readPatch
  ic_off (c) : tsupport (law.ic c) ⊆ readPatch
  base_a : law.base.a = (station.law .inner).base.a - scaleAux (scaleCoeff gStar)
  base_lam : law.base.lam = 0
  base_f : law.base.f = 0
  ia (g) : law.ia g = varA g (scaleCoeff g)
  freeze_a (g) : (law.freeze g).a =
    (station.law .inner).base.a + gaugeMap g +
    scaleAux (scaleCoeff g - scaleCoeff gStar)
  freeze_lam (g) : (law.freeze g).lam = 0
  freeze_f (g) : (law.freeze g).f = - law.ic (law.C g)
  freeze_z (g x) : Raw.z ((law.freeze g).a x) =
    X.cons (-1 + scaleZ (scaleCoeff g - scaleCoeff gStar) (x 0)) 0
  freeze (g) : law.freeze g =
    (lawPlus (station.law .inner) (scaleCoeff g - scaleCoeff gStar)).freeze g
  freeze_congr {g h} : (∀ x ∈ readPatch, g =ᶠ[𝓝 x] h) → law.freeze g = law.freeze h
  frozen : frozenStar = (station.law .inner).freeze gStar
  z (x) : Raw.z (frozenStar.a x) = -dtCov
  periodic_a : Periodic frozenStar.a Δ
  periodic_f : Periodic frozenStar.f Δ
  periodic_data : Periodic frozenStar.data Δ
  periodic_jet : Periodic jetStar Δ
  a_reg (g) : COn ⊤ (law.freeze g).a (tube 1)
  f_reg (g) : ContDiff ℝ (↑(⊤ : ℕ∞)) (law.freeze g).f
  data_reg (g) : COn ⊤ (law.freeze g).data (tube 1)
  linC (h) : law.linC gStar h = varC h (scaleCoeff h)
  var_freeze (h) : law.varFreeze gStar h = varFreeze h (scaleCoeff h)
  linF (h) : law.linF gStar h = varF h (scaleCoeff h)
  station_linF (h) : (station.law .inner).linF gStar h = varF h 0
  station_cF (c) : (station.law .inner).cF gStar c = law.cF gStar c
  var_a_reg (h M) : ContDiff ℝ (↑(⊤ : ℕ∞)) (varFreeze h M).a
  var_f_reg (h M) : ContDiff ℝ (↑(⊤ : ℕ∞)) (varFreeze h M).f

/-- Aggregate FIR estimates at the nominal tuned metric. -/
structure TunedFIR : Prop where
  now : Ev TunedAt
  station : StationFIR
  gauge : Reader K Δ readPatch gaugeMap
  ic : Reader K Δ readPatch law.ic
  ia : Reader K Δ readPatch law.ia
  quiet {u : ℋ TenF} : QuietTest K readPatch u →
    ∀ i : ℋ ℤ, K.Negl (scaleCoeff u i)
  a : (View.of K (tube 1)).Band 0 0 0 frozenStar.a
  a_ord (x : ℋ (X 4)) : Ev (x ∈ tube 1) → ordinary.Dom (frozenStar.a x) 1
  f : (View.all K (X 4)).Null frozenStar.f
  data : (View.of K (tube 1)).Band 0 0 0 frozenStar.data
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
