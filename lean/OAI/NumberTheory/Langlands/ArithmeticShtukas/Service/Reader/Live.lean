module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Pages
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Ignition
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Feeds
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.ShiftChains

/-!
# Raw vertical reading criterion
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

/-- Raw vertical reading criterion. -/
structure Live (R : Q.Reader v s Ang) (x y : s.Packet) (Ω : UFrame Ang) : Prop where
  lit {I J : Type} {U : UFrame I} {V : UFrame J}
    {B : Book s Ang P J} {b : U.Branch V} {d W} :
    B.Time x Ω b d W →
    (R.move B b d W).Ignited (v.coupon d) (fun j => Q.dials (wide W j))
  goes {I J : Type} {U : UFrame I} {V : UFrame J}
    {B : Book s Ang P J} {b : U.Branch V} {d W} {p : Spark g} {A : Face} :
    B.Time x Ω b d W →
    p.Short → p.face ⊆ A →
    (R.move B b d W).Goes (G.workPatch p A)
      (Q.film.patch (Q.pages y p B)) A (fun _ => 1)
  feeds {I J I' J' : Type} {U : UFrame I} {V : UFrame J}
    {U' : UFrame I'} {V' : UFrame J'}
    {B : Book s Ang P J} {b : U.Branch V} {d W}
    {b' : U'.Branch V'} {f : I' → I} {e : J' → J} :
    B.Time x Ω b d W →
    (B.pull e).Time x Ω b' (d ∘ f) (W ∘ e) →
    b.Bridges b' f e →
    (R.move B b d W).Feeds f e (R.move (B.pull e) b' (d ∘ f) (W ∘ e))

/-- Raw criterion on an angular shift: prepending the shift is
the same as replacing the angle. -/
def Loops (R : Q.Reader v s Ang) (x : s.Packet) (Ω : UFrame Ang)
    {b : U.Branch V} {d} (ζ : J → Ang)
    (k : Shift (v.years d) b (v.years (d ∘ b.base))) : Prop :=
  ∀ {K : Type} {Z : UFrame K} {B : Book s Ang P K} {c : V.Branch Z} {W},
    B.Time x Ω c (d ∘ b.base) W →
    k.Chains (R.move B c (d ∘ b.base) W)
      (R.move (B.early (ζ ∘ c.base)) (b.trans c) d W)

end Service.Reader

end OAI.NumberTheory.Langlands.ArithmeticShtukas
