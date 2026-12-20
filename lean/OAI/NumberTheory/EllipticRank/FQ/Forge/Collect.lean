module
public import OAI.NumberTheory.EllipticRank.FQ.Forge.Plan

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
set_option synthInstance.maxSize 4096

attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi
open HX.Knobs

variable {z : Input} {a b : z.sig.Wire}

def Plan.lockup (E : Plan a) := E.full (seeAll a)

theorem Plan.ok_lockup (E : Plan a) : (stock z).Ok E.lockup :=
  E.ok_full ((layout z).sense_eye a)

/-- Length reader working across Eyes. -/
def Method.lengthRead (τ : Method z) (E : Plan a) : Oracle.Read :=
  τ.bill E.lockup - τ.bill E.g

@[legal] theorem Method.legal_lengthRead (τ : Method z) :
    Legal (fun a => @lengthRead z a τ) := by unfold lengthRead Plan.lockup; legal

namespace Lab

theorem length_reads (L : Lab z) (E : Plan a) :
    Reads z L.ω (L.τ.lengthRead E) (L.zone E).dim :=
  (L.reads E.ok_lockup).sub (L.reads E.ok)

def length (ω : Oracle.Eye) (v : Mode z) {a : z.sig.Wire} (E : Plan a) :=
  ((single ω v).zone E).dim

theorem length_eq_cost (ω : Oracle.Eye) (v : Mode z) (E : Plan a) :
    length ω v E = Firing.charge ω v E.lockup - Firing.charge ω v E.g := rfl

@[legal] theorem legal_length (ω : Oracle.Eye) : Legal (@length z ω) := by
  legal_intro P v hv a ha E h
  apply plot_reads (r := fun i =>
    Firing.invoice (v i) (E i).lockup - Firing.invoice (v i) (E i).g)
  · unfold Plan.lockup; legal
  · intro i
    rw [length_eq_cost]
    exact (Firing.reads ω _ (E i).ok_lockup).sub (Firing.reads ω _ (E i).ok)

theorem integrate (L : Lab z) (E : Plan a) :
    (L.zone E).dim = L.τ.apply fun v => length L.ω v E :=
  (L.τ.sub (legal_charge L.ω E.ok_lockup) (legal_charge L.ω E.ok)).symm

theorem integrate_leak (L : Lab z) (E F : Plan a) :
    (L.zone E).leak (L.zone F) =
      L.τ.apply fun v => ((single L.ω v).zone E).leak ((single L.ω v).zone F) := by
  simp only [HX.Zone.leak, ← zone_both]
  rw [integrate L,integrate L,← L.τ.sub (by legal) (by legal)]
  rfl

end Lab

/-- Local at a hot place. -/
abbrev localAt (v : z.loc) := Lab.single Oracle.master (hot z v)

abbrev ambient := Lab.hot

theorem ambient_dim (E : Plan a) :
    ((ambient z).zone E).dim =
      reval (cloud z) fun v => Lab.length Oracle.master (hot z v) E :=
  Lab.integrate _ _

/-- Compare integrated zones by local comparison: leak integrates. -/
theorem ambient_le {E F : Plan a}
    (h : ∀ v, (localAt v).zone E ≤ (localAt v).zone F) :
    (ambient z).zone E ≤ (ambient z).zone F := by
  rw [← HX.Zone.leak_eq_zero, Lab.integrate_leak]
  change reval (cloud z) (fun v => ((localAt v).zone E).leak ((localAt v).zone F)) = 0
  simp [HX.Zone.leak_eq_zero.mpr (h _)]

theorem ambient_eq {E F : Plan a}
    (h : ∀ v, (localAt v).zone E = (localAt v).zone F) :
    (ambient z).zone E = (ambient z).zone F :=
  le_antisymm (ambient_le fun v => (h v).le) (ambient_le fun v => (h v).ge)
