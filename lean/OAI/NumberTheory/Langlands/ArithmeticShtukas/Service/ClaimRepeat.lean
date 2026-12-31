module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Slip
import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Tariff.Slip.SlipRepeat

/-!
Claims through reindexing.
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

variable {P : Nat.Primes} {D : Depot L}

namespace Service

variable (Q : Service g.setup L P)

open Rush.Film Lab

variable {y : ℕ → g.setup.QuakeShape}
variable {r : Q.RHitch R} {h : Q.GHitch K G s}

variable {Q} {a : Q.film.Tariff D} {A B : Face} {v : ℝ}
variable [Theme.GrowLaw] [CableKit] [Price.InitialAPI] [BookLaw]

private abbrev spread (f : V.Reindex U) : (Draw.frame V).Reindex (Draw.frame U) :=
  f.spreads (fun _ => .id UFrame.omega)

variable {I' J' : Type} {U' : UFrame I'} {V' : UFrame J'} {f : U'.Reindex U}
    {t : Tempo U'} {v' : ℝ}

namespace RSlip

variable {α : r.Guide} {c : I → Multiplier} {T : I → Terrain Q.scope y}
    {i : R.Pad U} (u : Q.RSlip α a c A B T i v)
include u

lemma repeat_rClaim (l : D.Law) (sync : i.tempo.Sync f t)
    (u' : Q.RSlip α a (c ∘ f) A B (T ∘ f) (i.piece f t) v') :
    (D.echo (R.years I) f A i.data).pull
        (Q.rClaim r a (c ∘ f) A B (T ∘ f) (i.piece f t)) =
      Q.rClaim r a c A B T i :=
  u.repeat_charge l sync (z := spread f) (Draw.bridges _ _ f) u'

end RSlip
namespace GSlip

variable {α : h.Guide} {c : J → Multiplier} {T : J → Terrain Q.scope y}
    {i : G.Pad U} {b : U.Branch V} {m : J → s.Packet → TimeGroup K}
    (u : Q.GSlip α a b m c A B T i v)
include u


lemma repeat_gClaim {z : V'.Reindex V} {b' : U'.Branch V'} (l : D.Law)
    (sync : i.tempo.Sync f t) (br : b.Bridges b' f z)
    (u' : Q.GSlip α a b' (m ∘ z) (c ∘ z) A B (T ∘ z) (i.piece f t) v') :
    (D.echo (G.years I) f A i.data).pull
        (Q.gClaim h a b' (m ∘ z) (c ∘ z) A B (T ∘ z) (i.piece f t)) =
      Q.gClaim h a b m c A B T i :=
  u.repeat_charge l sync (z := spread z) (br.seq (Draw.bridges _ _ z)) u'

lemma repeat_gClaim_here {z : V'.Reindex V} {b' : U.Branch V'} (l : D.Law)
    (br : b.Bridges b' id z)
    (u' : Q.GSlip α a b' (m ∘ z) (c ∘ z) A B (T ∘ z) i v') :
    Q.gClaim h a b' (m ∘ z) (c ∘ z) A B (T ∘ z) i = Q.gClaim h a b m c A B T i :=
  u.repeat_here l (z := spread z) (br.seq (Draw.bridges _ _ z)) u'

end GSlip

end Service
end OAI.NumberTheory.Langlands.ArithmeticShtukas
