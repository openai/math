module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop.Billow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop.Whorl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop.Rift.Current
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop.Glint

/-!
# Reading dlogs on the Laurent overfield
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop

open Filter BSD.Common Hodge Modular.Geo

variable {p : Nat.Primes}

/-- Horizontal dlog and Kummer, up to the factor ζ_p−1. -/
lemma hor_kappa (Φ : Sea p ≃+* ℂ) (n : ℕ) (v : (Rift p)ˣ) :
    ∃ e : Zinc p n, ∀ t : Billow p,
      snip n (thorn Φ) *
        (kappa Φ n (algebraMap _ (Sea p) v.val) t -
         snip n (algebraMap _ (Sea p) (algebraMap (Disk p) (Rift p) (Rift.dlog v))) *
           kappa Φ n (Sea.S p) t) =
        t • e - e :=
  Glint.hor_kappa Φ n v

/-- Read the vertical symbol from a Whorl certificate. -/
lemma Whorl.vertical (Φ : Sea p ≃+* ℂ) {L n j : ℕ}
    {x a d : Rift p} (h : Whorl L x a (a*d))
    (hx : ‖x‖ ≤ 1) (ha : ‖a‖ = 1) (hL : p.val ^ n ∣ L)
    {t : Sea p} (ht : t ^ (p.val ^ j) = Sea.S p) :
    Vertical Φ n j
      (Rift.pour (NeZero.pos _) ht x)
      (Rift.pour (NeZero.pos _) ht a)
      (Rift.pour (NeZero.pos _) ht d) :=
  Rod.vertical Φ h hx ha hL ht

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop
