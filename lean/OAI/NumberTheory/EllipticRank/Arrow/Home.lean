module
public import OAI.NumberTheory.EllipticRank.Arrow.Recital
public import OAI.NumberTheory.EllipticRank.Ambient.Rack

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting.Playhouse
open OAI.NumberTheory.RankCircuits NSA Growth
open Performance Arrow Square
set_option synthInstance.maxSize 4096

open HX Obj
attribute [local implicit_reducible] Knobs.prod Knobs.pi

variable (z : Playhouse) (v : View) (r : Rack)

abbrev box := (z.showing v).booth (z.fuel v).toMill

abbrev tower := Πₕ _ : Chorus, z.box v

/-- Whole object at each rack (booth for solo; product of booths for big). -/
@[implicit_reducible] def home : (z.gauge v).C.Obj where
  wire := z.wire v r
  num := match r with
    | .solo => (z.box v).num
    | .big => (z.tower v).num
  den := match r with
    | .solo => (z.box v).den
    | .big => (z.tower v).den
  le := by cases r; exact (z.box v).le; exact (z.tower v).le

instance :
    @Whole (no_index v.level) (no_index (z.input v).sig) (no_index (z.gauge v).C) (z.box v) :=
  instWholeBooth ..

instance :
    @Whole (no_index v.level) (no_index (z.input v).sig) (no_index (z.gauge v).C) (z.home v r) := by
  cases r
  · exact inferInstanceAs (z.box v).Whole
  · exact inferInstanceAs (z.tower v).Whole

example : (z.home v r).Whole := inferInstance
example : (z.home .mid .solo).Whole := inferInstance
example : (z.box .high).Whole := inferInstance

abbrev roofZone := (z.home v r).num

theorem roof_top (U : (z.gauge v).C.Zone (z.wire v r)) :
    U ≤ z.roofZone v r := Whole.le (z.home v r) U

theorem ht_roof :
    letI : (z.raw v).G.Light (z.raw v).primes := (z.raw v).g_small
    (z.gauge v).ht (z.roofZone v r) = 0 := by
  have := (z.raw v).g_small
  have h : (z.gauge v).ht (z.box v).num = 0 :=
    (z.showing v).ht_booth (z.fuel v).toMill
  cases r
  · exact h
  · change (z.gauge v).ht (z.tower v).num = 0
    rw [pi_num (by legal), (z.gauge v).ht_isWeight.pi (fun _ : Chorus => (z.box v).num)]
    rw [Scale.sum_const,h,mul_zero]

theorem dim_home :
    (z.home v r).dim = (z.chassis v r).unit * v.level.res (z.showing v).width := by
  have h : (z.box v).dim = v.level.res (z.showing v).width :=
    (z.showing v).dim_booth (z.fuel v).toMill
  cases r
  · change (z.box v).dim = 1 * _
    rw [one_mul,h]
  · change (z.tower v).dim = v.level.res (ScaleSeq.Ej 12) * _
    rw [HX.Obj.dim_pi (fun _ : Chorus => z.box v), Scale.sum_const, h]
    simp [Chorus,ScaleSeq.EjN_cast]

theorem dim_roof :
    (z.roofZone v r).dim = (z.chassis v r).unit * v.level.res (z.showing v).width :=
  (Lucid.dim (z.home v r)).symm.trans (z.dim_home v r)

end OAI.NumberTheory.EllipticRank.Casting.Playhouse
