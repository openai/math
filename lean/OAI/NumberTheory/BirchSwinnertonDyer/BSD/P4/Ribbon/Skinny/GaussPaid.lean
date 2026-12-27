module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Gaussian
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Shrink
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Skinny.Pocket
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.GaussPaidImpl

/-!
# Gaussian matrix entries
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4.Ribbon.Skinny
open Common P5 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {I : Type} {C : Context} {u : I → ℝ} {X Y : I → Ribbon}
variable {f : ∀ i, (X i).wide C ⟶ (Y i).wide C}

/-- Band cost for a move whose matrix entry depends only on the
relative Gaussian color of the roots. By splitting the connector
into two colors, it suffices to pay for plain change of center. -/
lemma paid_gauss (hx : Skinny C u X) (hy : Skinny C u Y)
    (p : I → Nat.Primes) (hp : ExpLin u (fun i => (p i).val))
    (odd : ∀ i, (p i).val ≠ 2)
    (short : ∀ i, (Y i).ShortAt (p i))
    (base : ∀ i, (X i).base = (Y i).base)
    (n : I → ℤˣ → ℤ) (hn : ∀ s, ExpLin u (fun i => n i s))
    (writes : ∀ i, Writes (f i) (fun ℓ g =>
      n i (gaussChar (g (X i).star.root / g (Y i).star.root)) •
        signal (X i) (Y i) (identity _ _) ℓ g)) :
    PaidBand .subq u (fun i => (f i).localMap (.finite (ratPlace (p i)))) := by
  exact hx.paid_gauss_aux hy p hp odd short base n hn writes

end BSD.P4.Ribbon.Skinny

end OAI.NumberTheory.BirchSwinnertonDyer
