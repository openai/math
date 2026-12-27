module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Data
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Global.Free
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Price.Dress

/-!
# Challenge via Poitou–Tate
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur

open BSDSpec.Mazur BSDSpec.Kato
open Common Common.CRep P6 P6.Length _root_.CategoryTheory CategoryTheory
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

variable {p : Primes} {E : EC ℚ} {S : Finset Primes}
variable {hs : E.Eligible p S} {k : ℕ} {t : Basin p}

open Comparator.Kato (placesQ)

theorem Punt.canPlay (P : Punt hs k t)
    {W : WeierstrassCurve ℤ} (F : Frame W p placesQ E.cofShape)
    (log : Log (W.baseChange ℚ) p)
    (vane : E.Vane ((-1)^k) (F.y ((-1)^k)))
    (residual : Strong W p → Global.Vanished hs k ∧ Subsingleton (localAt P.D p).invariants)
    (presents : ∀ m : Measure t k,
      Presents placesQ log (fun y => t.ask y ∈ m.U) (P.records m))
    (ident : ∀ (b : Z p) (z : (Crew hs k).Z1) (chip : t.Ch),
      E.Crit (F.y ((-1)^k)) p (Patch.wind k) {p} b (fun g => z (GalS.proj ℚ S g)) →
      P.Agrees chip z → Identity F t k (2*b) chip) :
    CanPlay F log t k := by
  exact Price.canPlay P F log vane residual presents ident

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur
