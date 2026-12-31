module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Gate.Trip.Tail
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Gate.Trip.Valid.Sector
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Gate.SampleGap
import OAI.NumberTheory.Langlands.SectorAPI

/-!
# Tail criterion from dry climbs and sampling
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Gate.Trip
open Arith First Filter

variable [HaveSun] {B : Base} [B.Valid] {T : PlaceTower} {k : ℕ}
  {z : Stage B T k} {p : Nat.Primes} {F : GField} {s : Trip z p F}
  [Digit.API] [GoodModelAPI] [B.R.GroupingKit] [SystemGrouping B.R]

theorem Valid.tail (h : s.Valid)
    (picks : ∀ v : AbovePrime (T.K k) p, ∀ e : (B.prime p).Eval,
      e.Picks (B.place _ (.finite v.val)) → ∀ w : (z.r.prime p).Sample e,
        ∀ᶠ a in w.V.f, a.2.Picks (B.place _ (.finite v.val))) :
    s.Tail := by
  intro v hm e he w j g y t ht
  simp_rw [← h.rep_dry ht.ok]
  have hs := B.subsector_prime v.property
  apply sample_gap hs w (picks v e he w) (h.dry_good ht.ok)
  rcases ht.mem.1.eq_or_lt with h0 | pos
  · subst t
    have zro i : s.dry i y 0 = 0 := by
      rw [dry, emit_zero _ ht.thick]
      change (z.d.crop i).cap (B.prime p) 0 0 = 0
      rw [Crop.cap, Crop.localize, Place.pull_zero, LMS.mul_zero_zero, shift_zero, inf_idem]
    simp [zro, hs.system.res_zero]
  · exact (h.climbs hm ht pos).dry

end Gate.Trip

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
