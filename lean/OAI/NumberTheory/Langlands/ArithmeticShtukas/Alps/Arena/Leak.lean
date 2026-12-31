module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Forecast
public import OAI.NumberTheory.Langlands.Keep
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Spat

/-! Literal row payment by letting leak depths escape. -/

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


variable [OpenWater] [HarborCore]
variable {a}

/-- Invoice input. -/
def Refill (a : Arena x t s U f D ι) :=
  ∀ z, MarkedFee a.old.st a.old.head z → ∀ b,
    Invoice a.old.st a.office z b (a.office.duo.cut z.tag.yaw b)

omit [Wires.ExtensionKit] [Serre.Available] [Brew] [Blend] [GenericKit] [VelocityKit]
  [OpenWater] [HarborCore] in
private theorem feet (p : Film) (X : p.C) : Antitone (p.foot X) := by
  refine antitone_nat_of_succ_le ?_
  intro n
  rw [Film.foot,Film.force,Mor.range_seq]
  exact Mor.push_le_range _ _

theorem Manor.pays (h : a.Manor) (w : a.Refill) (β : a.Ballot)
    {k} {n : I → ℕ} (esc : Tendsto n U.f atTop)
    {z} (m : MarkedFee a.old.st a.old.head z) {u : Shot a.engine z.box}
    (q : a.LitRow a.old.region n k z u) :
    (a.edict β).fired k z u := by
  let t : Scalars a.office.lamp := fun i => (a.office.ink i).forceSc (n i)
  have vr := m.tickets h.key.basic h.key.aboard.toFoundation.wealth
  refine h.fired _ (h.harbor.leak (t := t) (w _ m k) vr ⟨?_,?_⟩ q)
  · exact .of_forall fun i => (h.key.aboard.full i).wr.forceSc _
  · intro x b _ c
    obtain ⟨r,d⟩ := h.sole (b + z.tag.yaw)
    let P := (a.office.duo.cut b c).push t
    let Q := a.office.duo.cut (b + z.tag.yaw) (c || k)
    have e : ∀ᶠ i in U.f, ∀ Y, P.cut i Y ≤ Q.cut i Y := by

      filter_upwards [esc.eventually (eventually_ge_atTop r)] with i ei Y
      refine le_trans ?_ ((feet _ _ ei).trans (d (c || k) i Y))
      exact Mor.push_le_range _ _
    intro Y l _
    change Tendsto (fun i => (a.office.lamp i).gap (P.cut i (Y i)) (Q.cut i (Y i)) /
      a.old.st.unit l i) U.f (𝓝 0)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [e] with i ei
    rw [(a.office.lamp i).gap_low (ei _), zero_div]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena
