module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Walk
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Leg.LegXi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.FrameJet

/-!
# Terminology for the jet comparison
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open _root_.CategoryTheory CategoryTheory P3 P2 SharedCat Surf Disk Common Hodge
open scoped SharedCat.Cut

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]


@[expose] section

/-- White column representing de Rham jets on a leg band below the cutoff.
Here `c` is the cutoff, `[a,b)` the band and `k` its multiplicity. -/
structure MatRep.Sprays (X : LocalRep p ι) (c a b : ℝ) (k : ℕ)
    (v : DR (base p) X.V) (u : ι → Mist p) : Prop where
  bounds : a ≤ b
  below : b ≤ c
  represents : ∀ (q : Phase p), ∀ j ∈ freqs p a b q, ∀ i,
    (BDRPlus.t p)^k ∣ legPlus p j (u i q) - X.jet j (X.frame (freq p c q)) v i


variable {R : Realization} [R.World] {I : Type} [Finite I] [LinearOrder I]
variable {S : Sense R p I} {x y : I} {E E' : Cut Seam}
variable {ps qs : List (Cut (SBase p I))} {P P' : Cut (SBase p I)}
variable {j : Job p ι}

namespace Sense.Walk

/-- Discrepancy between transported and destination columns, in paid fee. -/
def skew (w : S.Walk x y E ps j P) (u v : ι → Mist p) (i : ι) :
    Sat (S.pond ps) (S.pond ps) P.val :=
  (∑ r, (S.walk x y E ps j P i r).prepend (S.pondAct (j.o.src x y) (w.src_live _)
    (Mist.red p S.n ((j.o.src u v) r)))) -
    (Sat.ofNat (S.pondAct (j.o.dest x y) (w.dest_live _)
      (Mist.red p S.n ((j.o.dest u v) i)))).relax P.2

end Sense.Walk

/-- Comparison conclusion at exponent `M`, universally in sensor parameters,
the actual compact seam (up to `E`), and fee. `X,Y` specify the legs.
The discrepancy times p^M on the seam is in the ideal of leg equations. -/
def Surf.Couples (j : Job p ι) (E : Cut Seam) (u v : ι → Mist p)
    (X Y : Leg) (M : ℕ) : Prop :=
  ∀ ⦃R : Realization⦄ [R.World] ⦃I : Type⦄ [Finite I] [LinearOrder I]
    ⦃S : Sense R p I⦄ ⦃x y F ps P⦄, F ≤ E →
    ∀ (w : S.Walk x y F ps j P) (i : ι), ∃ L N : Sat (S.pond ps) (S.pond ps) P.val,
    (p ^ M : ℕ) • w.skew u v i =
      L.append (S.pondAct x w.left (Leg.xiA p S.n X)) +
      N.append (S.pondAct y w.right (Leg.xiA p S.n Y))

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
