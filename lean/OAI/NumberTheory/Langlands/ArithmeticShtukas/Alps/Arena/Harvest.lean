module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Flurries
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.FlakeTicket.Drift
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Leak
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Partners
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Prow

/-! Filing via drifting tickets and pulse switches. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena
open Filter LatticeModifications Place Supply PIT
open scoped Ac _root_.Topology

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {D ι : Type} [AddCommGroup D]
variable (a : Arena x t s U f D ι)


/-- Pollination only needed on dyed words. -/
def Snowstorm (β : a.Ballot) (P : a.Blossom) :=
  ∀ (x : ℕ → Qty) (Y : ℕ → I → Tokens) (m : ℕ → I → Marker) (g : ∀ n, PIT.Pulse a.engine (Y n)),
    Tendsto x atTop (𝓝 0) →
    (∀ᶠ n in atTop, Dyed a.old.st (x n) (Y n) (m n) ∧ P (m n) (Y n) (g n)) →
    Sluggish U (fun k =>
      let Y' := fun i => Y (k i) i
      let v : PIT.Pulse a.engine Y' := fun i => g (k i) i
      ∀ fee, FreePulse a.old.st fee Y' →
        (a.edict β).guard.OK U (PIT.Pulse.shot v) →
        (a.edict β).toOrders.Pulses U fee v)

variable {a} {β : a.Ballot}
variable {P : a.Blossom} (z : a.Sprinkles a.H P) (w : a.Snowstorm β P)
variable {d : Term I D} {c : Challenge a.engine d}

open FlakeTicket

include z w

omit [VelocityKit] in
/-- Drift at one stair. -/

theorem drift_ticket [U.CI]
    (r : Rill (a.edict β) a.office) (s : Stair a.engine)
    (f : ∀ᶠ n in atTop, a.Alerts (s.sample (r.d d.tag n)) a.old.region c) :
    Sluggish U (fun k =>
      ∃ t : a.FlakeTicket c (moving r s d k),
        t.Issued a.old.region k ∧
        ∀ fee, FreePulse a.old.st fee (together (moving r s d k).text d.text) →
          (a.edict β).Switch fee t.v) := by
  let Y n := together (annual r s d n).text d.text
  have l : ∀ n, ∃ t : a.FlakeTicket c (annual r s d n),
      a.Alerts (s.sample (r.d d.tag n)) a.old.region c →
      t.Issued a.old.region (fun _ => n) ∧ P s.stamp.mark (Y n) t.v := by
    intro n
    by_cases g : a.Alerts (s.sample (r.d d.tag n)) a.old.region c
    case neg => exact ⟨Classical.ofNonempty,fun e => (g e).elim⟩
    obtain ⟨v,j,p,y,b,u⟩ := z _ _ _ _ g n
    exact ⟨⟨v,y⟩,fun _ => ⟨⟨j,b,u⟩,p⟩⟩
  choose t l using l
  have wind := w r.width Y (fun _ => s.stamp.mark) (fun n => (t n).v) r.small
    (f.mono fun n g => ⟨by rw [← r.width_d d.tag]; exact g.dyed, (l n g).2⟩)
  have tick := sluggish a.old.region r s t (f.mono fun n g => (l n g).1)
  refine (wind.and tick).mono fun k _ ⟨u,v⟩ => ?_
  exact ⟨_, v, fun fee c => ⟨u _ c v.1.2,v.1⟩⟩

variable [OpenWater] [HarborCore]

/-- Harvest a filed clearance certificate. Compare `StoneClear`. -/
theorem harvest {flat : Prop} (h : a.Manor) (duty : a.Refill)
    (r : Rill (a.edict β) a.office) (v : c.Valid (a.edict β))
    (g : c.PassesPlus (a.edict β) r.d a.crew) :
    c.Filed (a.edict β) flat := by
  intro A u
  obtain ⟨s,a0,hst,f⟩ := flurry h r v g u
  have : U.CI := a0.ci
  have cash := r.drift a0 v.start.approaches.supports
  obtain ⟨k,esc,q,t,iss,sw⟩ :=
    (cash.and (drift_ticket z w r s f)).exists_growing
  have b := r.dx_blank d.tag k
  have wl : (a.edict β).head.lab (r.dx d.tag k + d.tag) = 0 := by
    rw [Heading.lab,b.1,b.2]
    exact (h.basic β).heading.lab_zero (I := I)
  have ready := a0.trial _ q
  refine ⟨moving r s d k, ready.caster, TestCase.caster_apart (a0.start _ q),fun _ => wl,
    t.v,sw _ ?_,t.y,?_,?_⟩
  · have l := hst.start.start _ q
    rw [Term.sheet_use] at l
    have yr := (ready.inked_term v.start l).1
    exact ⟨yr.toWordTag,b,{yr.usage with roles := .of_forall fun _ _ _ => Set.mem_univ _}⟩
  · intro j
    have m := ((hst.port j).sees (h.basic β) q v.start.approaches.supports
      (.inr wl) (v.port j)).markedFee ready
    exact ⟨h.pays duty β esc m (iss.2.1 j).2,(iss.2.1 j).1⟩
  · intro j
    have m := ((hst.dest j).sees (h.basic β) q v.start.approaches.supports
      (.inr wl) (v.dest j)).markedFee ready
    exact h.pays duty β esc m (iss.2.2 j)

theorem controls {flat : Prop} (h : a.Manor) (duty : a.Refill) (p : (a.edict β).Partners flat) :
    ∃ d, NearZero (a.edict β) d ∧ a.crew.Controls (a.edict β) d flat := by
  obtain ⟨r⟩ := has_rill h β
  exact ⟨_,r.near,fun _ _ v g => (harvest z w h duty r v g).reversed (h.basic β) p v⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena
