module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Race
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Landfall

/-!
# Physical matching across a landfall
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional

open ArithmeticIntersections

open LatticeModifications Supply Gig Latitude Clearance
open Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable [Arith.HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
variable (W : Pallas g)
variable {I J : Type} {U : UFrame I} {V : UFrame J}

variable (S : Finset Nat.Primes) {r : Stage g.d.N} (τ : Hall.Fold W.T r.Axis)

variable {a : Glade g W.T.K} {x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I} {b : U.Branch V}
variable {k : J → r.Packet → ℤ} {wind : J → r.Packet → TimeGroup W.T.K}
variable {c : County g W.T.K J} {y : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock J}

open WireSys

theorem Landfall.triangle (hq : a.d.p ∉ g.S₀) (h : Landfall a x b k wind c y) :
    Fuze.Triangle b (.id V)
      (τ.flight (W.lock S) wind)
      (W.ferry a.d hq)
      (W.probe S r τ a.d hq ((Excursion.straight g r I a.d).drives b k)) := by
  let drive := (Excursion.straight g r I a.d).drives b k
  filter_upwards [h.near] with i near A z
  rw [UFrame.Branch.trans_id]
  change Tendsto (fun j => dist (W.visitEmb a.d hq ((τ.fspec (W.lock S) (drive j)).sp z))
    (W.visitEmb a.d hq ((τ.fspec (W.lock S) (wind j)).sp z))) (b.over i).f (𝓝 0)
  refine (τ.fspec_near (W.lock S) near z).congr fun j => ?_
  rw [Emb.dist_app]
  exact dist_comm ..

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional
