module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondFoundryMailRule
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondFoundryReadMail
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitInstalledSeat
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondFoundryReadMail -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Foundry.Place -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitSeatAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDSupport -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthLayoutBoard -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLayoutValid -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTapeFacts -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondFoundryInstalled -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Obtaining the gate profiles `readMail` (Thread.3)

After gate placement, apply the gate supply of the installation with
slowly growing moment order to obtain all the required estimates. The
gate control is on the anchor; transfer to our sampled release using
exact interior agreement (even linear responses agree).

See `Release` (installation specification)
(core control construction).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

open scoped Accelerate FastAdditive

noncomputable section

set_option autoImplicit false

-- begin internal

section
namespace PostOffice

open Set Filter Topology Foundry Cyl

section
open scoped Dominance
open Aug

variable {c : Source.Config} {B : Set (X 3)} {d : ℕ}

/-- Finite cost conditions at a sufficiently large order
provide LeanMail. For the order j primitive we can take an
appropriate derivative of the given high primitive. -/
lemma quota_mail {n : ℋ ℕ} (hn : Large n) (hc : IsCompact B)
    (hoff : ∀ y ∈ B, X.tail y ≠ 0)
    {f : ℋ Source.Profile}
    (h : Ev (Paid n B f (Ep.K.val ^ slack n))) :
    Packet.LeanMail f := by
  obtain ⟨u, h⟩ := Ev.exists_iff.mp h
  obtain ⟨r, hr, hB⟩ := parse_box hc hoff
  intro j
  refine ⟨pds (List.replicate (n-j) 0) u, r, ?_, fun x => ?_, by dominance only, ?_⟩
  · evt [h, hn j] with h hn
    rw [← pds_append, ← List.replicate_add, Nat.add_sub_of_le hn, h.2.2.2]
  · refine .of_one_cost (.of_ev (h.mono fun h => (valid_pds _ h.1).smooth _ trivial))
      fun w _ _ => Scale.Bd.zero_iff.mp fun ε hε => ?_
    evt [h, hn w.length, hn.slack_le hε] with h hn he
    rw [← pds_append]
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le Ep.K.one_lt.le he)
    exact h.2.2.1.bound _ (by rw [List.length_append, List.length_replicate]; omega) x
  · exact h.mono fun h => ⟨hr, fun y hy => hB _ (h.2.1 (tsupport_pds_subset _ _ (subset_closure hy)))⟩

lemma transfer {a : Anchor c} {S : Station c} {m : ℕ} {ε : ℝ} (h : Released a m ε S)
    {x : X 4} (hx : ∀ᶠ y in 𝓝 x, gap (a.s.H .inner) y < 0)
    {φ : Source.Profile} (hφ : Source.Valid φ) {r r' : Run c ℝ}
    (hr : a.s.orbit.LinOrbit (.ofProfile φ) r) (hr' : S.orbit.LinOrbit (.ofProfile φ) r') :
    Gate.readVar d (S.G .inner) (ER.tensor r'.g) x =
      Gate.readVar d (a.s.G .inner) (ER.tensor r.g) x := by
  have hg : S.G .inner =ᶠ[𝓝 x] a.s.G .inner := hx.mono fun y hy =>
    congrArg ER.unpack (h.inside y hy.le)
  have hf : ER.tensor r'.g =ᶠ[𝓝 x] ER.tensor r.g := hx.mono fun y hy =>
    congrArg ER.unpack (h.response _ hφ _ _ hr hr' y hy.le)
  rw [Gate.readVar, tape_congr hg, tape_congr hf]; rfl

end

open Ep

variable [Epoch]

def area : ℋ (Set (X 4)) := Metric.closedBall site cluster
def seats : ℋ (GateAddr → X 4) := fun a => (seat a.val).x

lemma area_cv (y : ℋ (X 4)) (hy : Ev (y ∈ area)) : Cv y site :=
  tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => dist_nonneg) hy cluster_cv)

lemma separation [Seated] :
    ∃ δ : ℋ ℝ, Ev (0 < δ) ∧ K.Bd 0 δ⁻¹ ∧
      Ev (∀ a, seats a ∈ area) ∧
      Ev (∀ a b, b ≠ a → seats b 0 = seats a 0 ∧ δ ≤ dist (seats b) (seats a)) := by
  let p : ℋ (ℕ → Prop) := fun n => ∀ a b, a ∈ board.gates → b ∈ board.gates → b ≠ a →
    K.val ^ (-slack n) ≤ dist (seat b).x (seat a).x
  have hh (n : ℕ) : Ev (p n) := by
    refine Ev.forall_iff.mpr fun a => Ev.forall_imp.mpr fun b ha =>
      Ev.imp_iff.mpr fun hb => Ev.imp_iff.mpr fun hne => ?_
    exact Seated.gate_gap hb ha hne _ (neg_lt_zero.mpr (slack_pos n))
  obtain ⟨n, hn, h⟩ := diagonal (p := p) hh
  obtain ⟨_, _, hs⟩ := Seated.specs
  refine ⟨K.val ^ (-slack n), .all (Real.rpow_pos_of_pos K.pos _), ?_,
    hs.mono (fun hs a => hs.near a.2), ?_⟩
  · exact (mag_power K hn.cv_slack.neg).inv.bd.mono (neg_neg (0 : ℝ)).le
  · evt [h, hs]
    exact fun a b hne => ⟨(hs.time b.2).trans (hs.time a.2).symm,
      h _ _ a.2 b.2 (fun e => hne (Subtype.ext e))⟩

lemma card_bd [Designed] : K.Bd 0 (Fintype.card GateAddr : ℋ ℝ) := by
  simpa [GateAddr, Fifth.Small] using gates_small

/-- Choose moment order growing slowly; hence every moment order at subpower
cost, as needed for LeanMail. Transfer exact control by remote compatibility. -/
lemma result [Designed] [Seated] (ha : Depot κ anchor) :
    ∃ f : ℋ (ReadKnob → Source.Profile), MailRule seats f := by
  obtain ⟨δ, hp, hδ, hz, hw⟩ := separation
  obtain ⟨B, hc⟩ := ha.supply
  obtain ⟨n, hn, h⟩ := diagonal
    (p := fun m => ∃ φ, Quota (d := gateD) anchor.s seats B m (K.val ^ slack m) φ)
    (hc.quota area_cv hp hδ card_bd hz hw gateD)
  obtain ⟨φ, h⟩ := Ev.exists_dep.mp h
  refine ⟨fun k => φ k, .all ⟨φ.map_add, φ.map_smul⟩,
    h.mono (fun h k => (h k).1), fun k hk => ?_, ?_⟩
  · exact quota_mail hn hc.compact hc.off ((h.and hk).mono fun hh => (hh.1 k).2.2 hh.2)
  · have hi := site_inside ha.toGood.roomy
    have hin : Ev (∀ y ∈ area, ∀ᶠ t in 𝓝 y, gap (anchor.s.H .inner) t < 0) :=
      Ev.forall_imp.mpr fun y hy => (area_cv y hy).eventually (eventually_eventually_nhds.mpr hi)
    evt [h, hz, hin]
    intro k r hr a
    obtain ⟨_, hr', he⟩ := (h k).2.1
    exact (transfer ha.sent (hin _ (hz a)) (h k).1 hr' hr).trans (he a)

end PostOffice
end

-- end internal

namespace Ep

open PostOffice Foundry -- internal

/-- The profile columns `readMail` satisfy all requirements of `MailRule`
for gate locations given by seats. -/
public theorem readMail_rule :
    Usually (MailRule (fun a => (seat a.val).x) readMail) := /-impl-/ by
  have h : Usually (Designed → Seated → MailRule seats (sorter seats)) := by
    apply withDepot
    intro _ _ ha _ _
    exact Classical.epsilon_spec (p := MailRule seats) (result ha)
  exact ((h.and designed).and seated).mono fun ⟨⟨h, hd⟩, hs⟩ => h hd hs

end Ep

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
