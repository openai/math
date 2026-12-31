module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Ovation
import OAI.NumberTheory.Langlands.Staging

/-!
# Readiness at the finale stage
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
variable {I J : Type} {U : UFrame I} {V : UFrame J}

namespace ROvation

variable (p : Q.ROvation d r)

/-- Any guide backing these assurances. -/
def guide : Hitch.Guide r := p.promo.choose

lemma criterion : Q.RPromo d r p.guide := p.promo.choose_spec

lemma ready {b : U.Branch V} {W} (w : b.Far W) :
    p.guide.Ready (tail b) (fun _ => ()) (W ∘ Sigma.fst) :=
  (p.criterion.forge (w.post (stageStep V))).2

end ROvation

namespace GOvation

variable (p : Q.GOvation d S h)

def guide : Hitch.Guide h := p.promo.choose

lemma criterion : Q.GPromo d S h p.guide := p.promo.choose_spec

lemma ready {M : Type} {Z : UFrame M} {b : U.Branch V} {c : V.Branch Z}
    {e : Excursion g K s I} {k x y W} (he : e.Exposure S b k x y)
    (ed : e.d = d) (w : c.Far W) :
    p.guide.Ready (tail (b.trans c)) (e.drives b k ∘ c.base ∘ Sigma.fst)
      (W ∘ Sigma.fst) :=
  (p.criterion.forge he ed (w.post (stageStep Z))).2

end GOvation

end Service

end OAI.NumberTheory.Langlands.ArithmeticShtukas
