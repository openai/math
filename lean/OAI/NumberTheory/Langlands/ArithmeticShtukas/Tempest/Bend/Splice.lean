module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Bend
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.Inlet
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.Buoy
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Day
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Uniform
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark.Short.SparkMission

/-!
# Approving westward maneuvers by paired lanes
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest

open ArithmeticIntersections
open LatticeModifications Supply Costume Filter
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [Arith.HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
variable {W : Hanger g} {S : Finset Nat.Primes} {h : Stage g.d.N} {hs : h.size < g.d.N}
variable {I J : Type} {U : UFrame I} {V : UFrame J}

namespace Bend

variable [W.Equipped] [W.T.ProductLaws] [HasDonors g W.T.K]
  [(W.T.levelLock S).CanFold]
  (ss : g.S₀ ⊆ S)
  {μ : (W.gsys S (h.next hs)).Spec (W.gsys S h)}
  (axes : ∀ j {X} (t : (W.T.levelLock S).unary.pred X),
      μ.sp ((W.T.levelLock S).axis j t) =
        (W.T.levelLock S).axis (Option.map h.merge j) t)

include ss axes

lemma tier (inlet : W.Inlet) (test : W.LaneTest W.grove) (give : W.GiveTest W.grove) :
    Tier μ := by
  intro p hp I U D u m ok
  obtain ⟨d, hs', -⟩ := HasDonors.exists g W.T.K 1 S 0
  have hd := fun t => hs' (ss t)
  obtain ⟨_, parent, child⟩ := inlet.pair hd hs' hs μ axes
    (hp.straight U h hs') (hp.straight U (h.next hs) hs')
  exact test.tie (W.τ _) ss give (Warehouse.Equipped.ready (W := W.toWarehouse)).library
    (W.bg.fuel g.setup) (W.τ h) child parent u ok

lemma splice [AwlLaw] (inlet : W.Inlet) (test : W.LaneTest W.grove) (give : W.GiveTest W.grove)
    (north : (awl μ).x.Key W.shop)
    (up : GUp (W.G S h) (W.bg.fuel g.setup) h)
    (dawn : ∀ {p : Spark g} (_ : p.Short) {I : Type} (U : UFrame I),
      (prow μ U).years.Dawn U (prow μ U).buttons g.dimensions
        ((W.G S (h.next hs)).workPatch p p.face) p.face) :
    Knot μ := by
  have key := ((W.gsilk S h).keyed (W.gdress S h)).key
  intro p hp I U
  have tgt := up.dawn (hp.variegated U h)
  exact Tier.loop (tier ss axes inlet test give) hp north key (dawn hp U)
    tgt

end Bend
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest
