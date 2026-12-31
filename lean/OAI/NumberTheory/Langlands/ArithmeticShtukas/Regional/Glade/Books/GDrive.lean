module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.Wind
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Booking
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Books
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.WindOps

/-!
# Glade mission eligibility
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
variable {I J : Type} {V : UFrame J}
open WireSys

namespace Glade

variable {U : UFrame I}

variable (a : Glade g W.T.K)
variable (S : Finset Nat.Primes) (r : Stage g.d.N)

variable (hq : a.d.p ∉ g.S₀)
variable (x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I)
variable (b : U.Branch V) (k : J → r.Packet → ℤ)
variable (t : AlleyTerrain (W.scope a.d hq))
variable (L : Daylight g.setup)
variable (s : Sign) (fc : Col → g.clock.Color)
variable {W a S r hq x b k t L s fc}
variable (h : a.Books W S r hq x b k t L s fc)

include h

variable (τ : Hall.Fold W.T r.Axis)

variable [W.T.SecantLaws] [RankQuotients.{0}]

lemma Books.lane : Hall.Lane W U (Excursion.straight g r I a.d) hq h.hot.good
    (Emb.id _).spec x (a.book W S r τ hq x b k t).run := by
  have m := W.lane_drives τ hq h.hot.good h.hot.eligible
    (b := b) (k := k) (Eventually.of_forall h.fresh)
  have e : (Excursion.straight g r I a.d).hues x = x :=
    g.relagRamp_one (K := W.T.K) (s := r) (x := x)
  rw [e] at m
  exact m

lemma Books.real : (a.book W S r τ hq x b k t).p.Real b := by
  have E := h.hot.exposure h.fresh
  have P := W.probe_real τ hq E
  exact P

lemma Books.works : (a.book W S r τ hq x b k t).run.Works U :=
  (h.lane τ).good.mono fun _ h => h.1

end Glade

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional
