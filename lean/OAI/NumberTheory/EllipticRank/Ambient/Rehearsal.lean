module

public import OAI.NumberTheory.EllipticRank.Ambient.Choreography
public import OAI.NumberTheory.EllipticRank.Ambient.Provisions
public import OAI.NumberTheory.EllipticRank.Ambient.Booking
public import OAI.NumberTheory.EllipticRank.Ambient.Delivered

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open NSA Growth ScaleSeq

set_option synthInstance.maxSize 4096

variable [Spectrum.WAPI]

theorem playhouse_veto (z : Playhouse) (h : Provisions z.p) :
    Geo.Veto (Ej 20) (z.showing .high).env (z.showing .high).stock := by
  refine @veto_match _ _ _ _ _ (@h.premises.veto) ?_ ?_
  · pstd; rfl
  · pstd; rfl

/-- Station construction under program condition `P`. -/
def Virtuosity (P : Hy Program → Prop) : Prop :=
  ∀ z : Playhouse, Provisions z.p → P (pamphlet z.p) →
    ∃ b : Showpiece z, b.Ready ∧ (∃ t, b.Signed t) ∧ Gauges (b.plates .mid .big)

theorem premiere (geo : Geo.Goal) (gate : Gate.Audience) (host : Hospitality)
    (fees : ∃ K0, 10^12 ≤ K0 ∧ Uniform K0)
    (ready : Oracle.Ready) (mill : FQ.Delivery)
    {P : Hy Program → Prop} (plan : Choreography P) (skill : Virtuosity P) :
    Delivered := by
  obtain ⟨K0,lo,uni⟩ := fees
  refine ⟨K0,lo,?_⟩
  intro a cost i
  obtain ⟨s,pre,h⟩ := premises geo host uni a cost i
  obtain ⟨q,rfl,bits,goods⟩ := plan s pre
  obtain ⟨p,e,ink⟩ : ∃ p, pamphlet p = q ∧ ★(p.Inked) := by
    have house := pre.privileges
    standardize with house
    exact booking gate q house.house
  have scene : sceneOf p = ★(q.toScenery) := by
    standardize with e; subst q; rfl
  have supplies : Provisions p := by
    refine ⟨scene.symm ▸ pre, ?_, ink⟩
    rw [←runbits_succ]
    have : ★(p.bits) = ★(q.bits) := by standardize with e; subst q; rfl
    rw [this,bits]
  let z := supplies.playhouse ready mill
  obtain ⟨b,R,S,G⟩ := skill z supplies (show P (pamphlet p) by rwa [e])
  refine ⟨z,b,Soundstage.match_of_stage ?_,⟨R,S,playhouse_veto z supplies⟩,G⟩
  change snapshot (sceneOf p) = _
  rwa [scene]

end OAI.NumberTheory.EllipticRank.Casting
