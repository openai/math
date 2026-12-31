module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Bonus
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Reader.Live
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pays
public import OAI.NumberTheory.Langlands.LatticeModifications.Fork

/-!
# Vertical readings and finale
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

/-- Finale on the band forked at the station. -/
structure Open (R : Q.Reader v s Ang) (x y : s.Packet) (Ω : UFrame Ang) :
    Prop extends R.Live x y Ω where
  sound : v.Sound
  finale {I J : Type} {U : UFrame I} {V : UFrame J}
    {B : Book s Ang P J} {b : U.Branch V} {d W} {p : Spark g} {A : Face} :
    B.Time x Ω b d W → p.Short → p.face ⊆ A →
    Q.film.Finale ⊤ (fork b ⊤) (v.coupon d) Q.dials g.dimensions (G.workPatch p A)
      A (Q.pages y p B) (wide W) (R.close B b d W) (fun _ => 1)

variable {R : Q.Reader v s Ang}

lemma Open.final (o : R.Open x y Ω) (U : UFrame I) (d ν : I → Multiplier)
    (hp : p.Short) (ha : p.face ⊆ A) :
    Q.film.Finale ⊤ (fork (path P x U Ω ν) ⊤) (v.coupon d) Q.dials g.dimensions
      (G.workPatch p A) A (Q.logPages Ang y p ν) (wide (width d ν))
      (R.finalMove x U Ω d ν) (fun _ => 1) :=
  o.finale (timing P x U Ω d ν) hp ha

end Service.Reader

end OAI.NumberTheory.Langlands.ArithmeticShtukas
