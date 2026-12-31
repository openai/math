module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Each
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate.Accounts
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Service
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Staff
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.ClearanceClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.NectarClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Run
import OAI.NumberTheory.Langlands.ArithmeticShtukas.MotionKitClosure
import OAI.NumberTheory.Langlands.LatticeModifications.SealClose
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Coincidence.Meeting.Guest.Rating
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sash.Hired.Sharp
import OAI.NumberTheory.Langlands.AG.Concrete.Closure

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay

open _root_.Filter LatticeModifications
open scoped AG.Concrete Concrete
open scoped Staff
variable [Zenith]

theorem coincides : ∀ᶠ t in season,
    t.Each fun x => ∀ o, x.NearAccounts o → o.Coincides := by
  have := motionKit
  have := sealLaw
  filter_upwards [executed, weather, illuminated, enamel, hired, serves, nectar]
    with t exe sky lit gloss hire serve endow p b e o near
  have sun := exe.sunny
  refine p.settle sun sky ?_ ?_ e near
  · intro m j
    obtain ⟨_, h⟩ := lit j.d j.hd
    exact j.listen sun p (hire p j.d j.hd) (serve p j.d j.hd) (gloss p j.d j.hd)
      h.toPrepared h.lit.festival (endow _)
  · intro m j
    exact (hire p j.d j.hd).sharp (serve p j.d j.hd) (j.prom sun _) .direct sun.law.toBasicLaw
      (fun _ => id) (j.fits sun)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay
