module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Venue.Reader.RingBack
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Bell
public import OAI.NumberTheory.Langlands.SectorAPI

/-!
# Detecting a sector along the raw samples
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Arith Measurements Filter
open scoped Ac PF.PrimeCentral _root_.Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]

open Node
variable [Full B.R] [HaveSun]
variable {E : Finset Nat.Primes} {d : Press B}

variable {b : Booth d E}

namespace Venue

namespace Reader
variable {v : Venue b} {p : E} {e : (v.hall p).Eval}
variable (r : v.Reader p e)

variable [B.Regular] [v.home.Regular] [B.R.Grouping] [B.R.GroupingEval]
variable [v.home.R.Grouping] [v.home.R.GroupingEval]

lemma sector (hr : d.Ready) (F : LField) (w : FinPlace F)
    (hw : v.home.sector p e F = w) :
    ∀ᶠ j in r.filter, B.sector p (d.c.harp j.ω).pitch F = w := by
  let A : Row B.R.Bs := 1
  have q : w.p = p := hw ▸ v.home.p_sector ..
  have h := (B.subsector_prime q).under
  have k : (v.m.place (B.place F (.finite w))).Under (v.m.place (B.prime p)) :=
    (v.home.subsector_prime q).under
  have lim := r.old_pitch hr A 0 (bell h _)
  erw [Map.lat_zero, lat_bell h v.m k, Place.Eval.pt_zero] at lim
  have pos := (bell_picks k (v.image A) e).mpr (v.home.sector_eq_iff.mp hw)
  filter_upwards [lim.eventually (lt_mem_nhds pos)] with j hj
  rw [B.sector_eq_iff, ←bell_picks h A.asB]
  rw [Place.Eval.pt_zero] at hj
  exact hj

lemma sample (hr : d.Ready) (F : LField) (w : FinPlace F)
    (hw : v.home.sector p e F = w) :
    ∀ᶠ j in r.filter, ∀ᶠ s in haze.f, B.sector p ((d.c.harp j.ω).sample s) F = w := by
  filter_upwards [r.sector hr F w hw] with j hj
  rw [←hj]
  exact (d.c.harp j.ω).pitch_lim.eventually
    ((IsLocallyConstant.iff_eventually_eq _).mp (B.isLocallyConstant_sector p F) _)


lemma level (hr : d.Ready) (T : PlaceTower) (hT : ∀ s, (d.c.X s).T = T)
    (m : ℕ) (w : AbovePrime (T.K m) p.val)
    (hw : v.home.sector p e (T.K m) = w.val) :
    ∀ᶠ j in r.filter, ∀ᶠ s in haze.f, ∀ x,
      (d.c.harp j.ω).ear.e s ((T.K m).emb x) = (T.emb p m w) x := by
  filter_upwards [r.sample hr (T.K m) w hw] with j hj
  filter_upwards [hj] with s hs
  obtain rfl := hT s
  let path := (d.c.harp j.ω).path s
  have pick : path.Picked ((d.c.harp j.ω).sample s) := (d.c.X s).picks p _
  have val : (path.place m).val = w.val :=
    (B.sector_eq_iff.mpr (pick m)).symm.trans hs
  obtain rfl : path.place m = w := Subtype.ext val
  exact path.emb_emb m

end Reader
end Venue
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
