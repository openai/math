module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board.AudioRide
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board.RadioEcho
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board

open scoped Names

open_stabilization_methods

/-!
# Medium as capsule packet

The medium's taper and short remainder ensure exact identities with
playback in the sector. Hence capsule estimates apply.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Filter Topology SmoothBranching.Ultra
open scoped ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

open Branching.Wedge SmoothBranching.Wedge Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Next

section
namespace Medium

variable [Cusp.Engine] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {θ : Turf} {B : Board θ} {z : Hy ℂ} {U : Set P}
  {l : Hy (P → Lilt θ)} {d : Hy (P → Duo (Lilt θ))}

local notation "H" => (θ.prominence : ℝ)

variable (h : B.Medium U l) (ha : B.Axle)
include h ha

theorem wave :
    Ev (∀ p ∈ U, Set.EqOn
      (B.capsule.wave (B.muted (l p)) (B.short (l p))) (l p).g (B.sectorAt (l p))) := by
  filter_upwards [h.cusp, h.proper] with _ hc hp p hp'
  exact ha.wave_tail (hp p hp').fit (hc p hp') _

theorem dwave (hd : B.MediumPair z U l d) :
    Ev (∀ p ∈ U, ∀ i, Set.EqOn
      (B.capsule.dwave (B.muted (l p)) (B.muteVar (d p i)) (B.short (l p))
        (B.dshort (l p) (d p i))) (d p i).g (B.sectorAt (l p))) := by
  filter_upwards [hd.cusp, h.proper, hd.proper] with _ hdc hp hdp p hp' i
  have hv := hp p hp'
  exact ha.dwave_tail hv ((hdp p hp').fit i) (hdc p hp' i) hv.lit.cusp hv.lit.g _

theorem safe :
    B.capsule.Safe U (fun p => B.muted (l p)) (fun p => B.short (l p)) := by
  obtain ⟨K,hK,hs,hg⟩ := h.valid
  refine ⟨K,hK,hs,?_⟩
  filter_upwards [hg, h.wave ha, h.proper] with _ hg hw hp p hp' x hx
  have hy : (B.muted (l p)).chart x ∈ B.sectorAt (l p) :=
    ha.chart_sectorAt (hp p hp').fit hx
  rw [hw p hp' hy]
  exact hg p hp' _ (ha.sectorAt_sub hy)

variable [Capsule.ForwardAPI]

theorem high :
    JointPure .base U B.S 1 (H + 3) (fun p =>
      B.capsule.F (B.muted (l p)) (B.short (l p)) - (B.muted (l p)).F₀) :=
  h.ready.forward.high h.short (h.safe ha)

theorem highD (hd : B.MediumPair z U l d) (i) :
    JointPure .base U B.S (fare B.P z) (H - 1) (fun p =>
      B.capsule.dF (B.muted (l p)) (B.muteVar (d p i)) (B.short (l p))
        (B.dshort (l p) (d p i)) - (B.muted (l p)).dF₀ (B.muteVar (d p i))) :=
  (h.ready.forwardD (hd.variation i)).high h.short (hd.dshort i) (h.safe ha)

end Medium
end

namespace Axle

open Set

variable {θ : Turf} {B : Board θ} (ha : B.Axle)
  {l dl : Lilt θ} (hf : B.Fitted l)
  {m dm : EnvFn} (hm : EqOn m B.τ.tip.env (B.sectorAt l))
  {p dp : RunList}

include hm

lemma raw_stem :
    EqOn ((B.packet l p).raw l.under) (ress m l.under) (B.sectorAt l) := by
  intro x hx
  rw [ress, hm hx]
  rfl

include ha hf

lemma F₀ :
    EqOn (B.packet l p).F₀ ((ress m l.under ∘ l.Y) ∘ B.X) B.S.domain := by
  intro x hx
  simp only [Capsule.Packet.F₀, B.packet_stem, Function.comp_apply, ha.packet_sector hf hx p]
  exact raw_stem hm (ha.chart_sectorAt hf hx)

lemma dF₀ (hv : B.FitVar l dl) (hd : EqOn dm 0 (B.sectorAt l)) (q : TenField) :
    EqOn ((B.packet l p).dF₀ (B.pvar dl dp) - q ∘ l.Y ∘ B.X)
      (l.follow dl (ress m l.under) (dRess m dm l.under dl.under - q) ∘ B.X)
      B.S.domain := by
  intro x hx
  have hy : (B.packet l p).chart x ∈ B.sectorAt l := ha.chart_sectorAt hf hx
  have hn := (ha.isOpen_sectorAt hf).mem_nhds hy
  simp only [Function.comp_apply, Pi.sub_apply, Capsule.Packet.dF₀, Capsule.Packet.dresid,
    B.packet_stem, B.pvar_stem, ((raw_stem hm).eventuallyEq_of_mem hn).fderiv_eq,
    Lilt.follow, along, ha.packet_sector hf hx p, ha.pvar_sector hv hx dp,
    Capsule.Packet.draw, dRess, hm hy, hd hy]
  exact (sub_add_eq_add_sub ..).symm

end Axle

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board
