module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tips.Resilient
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.GOvation.StraightSlip
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.ClaimRepeat
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.ClaimSample
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lags.Pinned
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.SpreadClaim

/-!
# Persistence using the pinned schedule
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Supply Emission

variable {L : Ac.{0}} [Tensor L]

variable [Serre.Available.{0}]
variable {s : Stage g.d.N} {S : Finset Nat.Primes}
variable {R : RGov g K L} {G : GGov g L}

variable {D : Depot L}

namespace Service

variable {d : Donor K} {Q : Service g.setup L d.p} {a : Q.film.Tariff D}
variable {x : Ramp g.clock I} {A : Face}

namespace GOvation

variable {h : Q.GHitch K G s} (p : Q.GOvation d S h) (l : Q.LagLodge a)
variable {b : U.Branch V} {e : Excursion g K s I} {z : s.Packet → TimeGroup K}
    {k : J → s.Packet → ℤ} {y : Ramp g.clock J}
include p l

variable (hd : d.p ∉ S) {t : Spark g} {i j : G.Pad U}
include hd

open Lab
variable [Theme.GrowLaw] [BookLaw] [CableKit] [Price.InitialAPI] [SplitLaw]

lemma resilient (w : D.Law) : (Q.tips d h a).Resilient where
  through hp hi := p.straight_through l hd w hp hi (Lags.pinned_fresh _ _)
  walk hp hi hj time := p.straight_walk l hd w hp hi hj time (Lags.pinned_fresh _ _)
  echo {I J U V _ _ f t} hp hi hj sync c :=
    GSlip.repeat_gClaim
      (p.straight_slip l hd hp hi (Lags.pinned_fresh _ _) (c ∘ Sigma.fst)) w sync
      (z := f.spreads (fun _ => .id (Lags.pin s.Packet).u))
      (Lags.pinned_bridge _ U V f)
      (p.straight_slip l hd hp hj (Lags.pinned_fresh _ _) ((c ∘ f) ∘ Sigma.fst))
  scan {I M J U X V r spark _} hp hi ci bij rows sync c := by
    have e := spreadClaim d.frobs c (fun k => g.plainLag Q.scope (k ∘ s.pack) spark.colors)
      (p.straight_slip l hd hp hi (Lags.pinned_fresh _ _) (c ∘ Sigma.fst))
      w ci bij
      (v' := fun _ => 1) ⟨1, one_pos, tendsto_const_nhds⟩ sync
      (rows.mono fun k hk => p.straight_slip l hd hp hk (Lags.pinned_fresh _ _)
        ((c ∘ r.row k) ∘ Sigma.fst))
    exact e

end GOvation
end Service
end OAI.NumberTheory.Langlands.ArithmeticShtukas
