module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Gate.Trip.EmitRay
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Gate.Echo
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Gate.Climbs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SystemGrouping
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Gate.CropRes
import OAI.NumberTheory.Langlands.SectorAPI
import OAI.NumberTheory.Langlands.Score.ScoreBounds

/-!
# Contact in a matched sector
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Gate.Trip
open Arith First

variable [HaveSun] {B : Base} [B.Valid] {T : PlaceTower} {k : ℕ}
  {z : Stage B T k} {p : Nat.Primes} {F : GField}
  {s : Trip z p F} {v : AbovePrime (T.K k) p}

variable [Digit.API] [GoodModelAPI] [B.R.GroupingKit] [SystemGrouping B.R]

theorem Valid.climbs (h : s.Valid) (hm : s.Matches v)
    {j c y t} (ht : s.Touch j c y t) (pos : 0 < t) :
    Climbs (z.r.place _ (.finite v.val)) z.d.bridge t
      (fun i => (B.prime p).res _ (s.dry i y t))
      ((s.ramp j c).lat _ t) := by
  obtain ⟨x,g,hp,hx,hg⟩ := h.pair j c
  have hb := hx.band.scale pos.le
  rw [mul_zero] at hb
  have le : t ≤ t * s.q.S := le_mul_of_one_le_right pos.le
    (Nat.one_le_cast.mpr h.task.plan.one_lt.le)
  have r := h.stage.dock.climbs v.val (hp.scale t) hb.1
    (pos.le.trans le) hb.2
  have r' := reclip r pos.le le
  rw [Place.Lat.scalarLat_eq, h.echo hg _ pos] at r'
  convert r' using 1
  funext i
  erw [dry, restrict_cap (B.subsector_prime v.property)]
  erw [h.res_emit hm ht pos hx i]
  unfold Dock.cap Crop.cap
  rw [inf_assoc, inf_eq_right.mpr (shift_mono le_rfl le)]
  rfl

end Gate.Trip

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
