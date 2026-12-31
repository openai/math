module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Ovation
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Funding
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Day
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Arrival
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Funded.FinaleKit
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Trip
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Current.BriefCurrent

/-!
# Promo finale in the generic case
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology Supply Emission Rush

variable {F : Type} [Field F] [NumberField F]
variable {L : Ac.{0}} [Tensor L]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable [Serre.Available.{0}]
variable {s : Stage g.d.N} {R : RGov g K L} {G : GGov g L}

namespace Service

variable {d : Donor K} {Q : Service g.setup L d.p}
variable {S : Finset Nat.Primes} {r : Q.RHitch R} {h : Q.GHitch K G s}

theorem GPromo.ovation {q : Fuel} {a : Hitch.Guide h}
    (promo : Q.GPromo d S h a) (fund : Q.Funded q) (up : GUp G q s) :
    Q.GOvation d S h where
  promo := ⟨_,promo⟩
  finale := by
    intro I J M U V Z b c e k x y z W he ed hz wide
    have go := he.board (staged c)
    exact fund.finale_top
      ((he.fitting Q.scope (by rw [ed])).reindex c.reindex)
      wide.lim
      (up.dawn he.eligible.variegated)
      (up.scale U x)
      (go.lagCurrent hz Q.scope).briefing
      (promo.forge he ed (wide.post (stageStep Z))).1
      (fun d hd => by
        have hp := promo.passage go ed hd
        exact hp)

end Service

end OAI.NumberTheory.Langlands.ArithmeticShtukas
