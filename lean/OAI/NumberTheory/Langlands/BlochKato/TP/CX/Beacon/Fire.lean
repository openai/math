module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Beacon.Outpost
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Beacon.Angles

/-!
# Igniting the cables

Given local permit, at any wide chart angle before the jump.
The input is a singleton X-class with reserve; produce a P-side
witness class, together a seed for the cable.

-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Beacon
open Scale Studio Twist _root_.OAI.NumberTheory.Langlands.BlochKato.TP.CX.Stream

variable {G : Type} [Group G] [TopologicalSpace G] [GalCompact G] [Stabilizers G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [HasContact G]
variable {I : Batch}

open _root_.OAI.NumberTheory.Langlands.BlochKato.TP.CX.Path
variable {p : Panel G} {S : Finset (Place ℚ)} {π : I.Blocks}
variable {E : Point} {U P X : Hull E I G} {D ι : Type}
variable {x y z : ℕ} {T : Finset ℕ} {K : Set (HD I G)} {d : HD I G}
variable {l : Lantern U P X D ι} {c : Cable I G}
local notation "s" => c.fuse S x y z
variable [Fintype ι] [Fintype D] [DecidableEq D] [DecidableEq ι]

namespace Permit

omit [Stabilizers G] [SecondCountableTopology G] [HasContact G] in
private theorem finite (f : Fanout p x y T K) : K.Finite := by
  induction f with
  | nil => exact Set.finite_empty
  | leaf _ _ _ _ _ _ ih => exact ih.insert _

variable [Fabric.ForestTheorem] [PaletteAPI G]

theorem fire (r : Permit p S π y l)
    (o : Outpost p x y z T K) (rich : c.Rich p)
    (h : Chart p y (insert x T) HB.wide d) (ld : Laid I.all d) :
    l.Ignites s K (d - purse S z) d := by
  have fit := r.fit o rich.ok
  -- After swinging, use generation at the depth that still has reserve.
  have low := h.sub (purse_chart (S := S) o.yz.symm)
  have epic := r.fills o.xy o.fan (low.angle r.ok (ld.sub (purse_laid ..))) rich
  obtain ⟨_, _, ready⟩ := r.ready
  have early : d - purse S z + l.jump.price = d - purse S z + night p y := by
    rw [r.leap]
  have late : d + l.jump.price = d + night p y := by rw [r.leap]
  have due :
      d - purse S z + night p y + ((s).g.fee + (s).g.fee) ≤ d + night p y := by
    rw [sub_add_eq_add_sub, sub_add_eq_add_sub, sub_le_iff_le_add]
    exact add_le_add le_rfl (ice_add ..)
  have rate : (s).b.fee = mark x (HP.stamp S HB.cubeFee) := by
    change pike S x c.fare = _
    rw [rich.fare]
  obtain ⟨k, cheap, st⟩ := o.fan.steer
  apply ready.ignite fit (r.here o.fan) due early late (mend_fee ..) rfl rfl
  · rw [r.leap]
    exact h.bij r.ok r.nat.pUse.loom o.fan.tree (isolated o.xy o.fan) d1
  · exact via_cargo epic rate fit.x.b
  · -- Hot vanishing for X.
    exact (rich.oil r.ok o.toRoom o.fan.not_y o.free low
      r.nat.xUse cheap (st r.nat.xUse) fit.x).1 _ (by decide)
  · -- Universal purity in degree zero; so can lift across dock.
    apply r.nat.surj
    exact ⟨((finite o.fan).insert _).insert _, fun _ u =>
      (rich.oil r.ok o.toRoom o.fan.not_y o.free low u cheap (st u)
        (o.good u rich.ok)).2⟩

end Permit
end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Beacon
