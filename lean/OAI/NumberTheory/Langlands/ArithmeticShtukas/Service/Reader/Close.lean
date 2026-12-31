module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Bonus
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vice.PathMap
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Reader.Live

/-!
# Closing shifts repeat and chain
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Supply Emission

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]
variable {G : GGov g L}
variable {D : Depot L}
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Vice Rush
variable {v : EraStock G} {p : Spark g} {A : Face}
variable {s : Stage g.d.N} {Ang : Type} {P : Nat.Primes}
variable {x y : s.Packet} {Ω : UFrame Ang} {Q : Service g.setup L P}


namespace Service.Reader

variable {R : Q.Reader v s Ang}
variable {B : Book s Ang P J} {b : U.Branch V}
variable {d : I → Multiplier} {W : J → Multiplier}


lemma Live.closeFeeds (h : R.Live x y Ω) (t : B.Time x Ω b d W)
    {I' J' : Type} {U' : UFrame I'} {V' : UFrame J'} {b' : U'.Branch V'}
    {f : I' → I} {e : J' → J}
    (s : (B.pull e).Time x Ω b' (d ∘ f) (W ∘ e))
    (z : b.Bridges b' f e) :
    (R.close B b d W).Feeds f (stageMap e)
      (R.close (B.pull e) b' (d ∘ f) (W ∘ e)) :=
  h.feeds (t.post (stageStep V)) (f := f) (e := stageMap e)
    (s.post (stageStep V')) z.staged

lemma Live.feed (h : R.Live x y Ω)
    (U : UFrame I) (d ν : I → Multiplier) (V : UFrame J) (f : J → I) :
    (R.finalMove x U Ω d ν).Feeds f (stageMap (dropYear P f))
      (R.finalMove x V Ω (d ∘ f) (ν ∘ f)) :=
  h.closeFeeds (timing P x U Ω d ν) (f := f) (e := dropYear P f)
    (timing P x V Ω _ (ν ∘ f)) (bridge_path P x Ω ν U V f)

lemma Loops.closeChains {ζ : J → Ang}
    {k : Shift (v.years d) b (v.years (d ∘ b.base))}
    (l : R.Loops x Ω ζ k) {K : Type} {Z : UFrame K}
    {C : Book s Ang P K} {c : V.Branch Z} {W'}
    (t : C.Time x Ω c (d ∘ b.base) W') :
    k.Chains (R.close C c (d ∘ b.base) W')
      (R.close (C.early (ζ ∘ c.base)) (b.trans c) d W') :=
  l (t.post (stageStep Z))

end Service.Reader

end OAI.NumberTheory.Langlands.ArithmeticShtukas
