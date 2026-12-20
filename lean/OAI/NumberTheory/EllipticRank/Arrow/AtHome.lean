module
public import OAI.NumberTheory.EllipticRank.Arrow.Home

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting.Playhouse
open OAI.NumberTheory.RankCircuits NSA Growth
open Performance Arrow Square
set_option synthInstance.maxSize 4096

open HX Obj
attribute [local implicit_reducible] Knobs.prod Knobs.pi

variable (z : Playhouse) (v : View) (r : Rack)

/-- Housing action on `home`: recital on booth for solo rack,
repeat for big. We'll use solo for jams. -/
def band : Housing.Action (z.showing v).env (z.showing v).stock (z.home v r) :=
  let a := (z.showing v).recital (z.fuel v).toMill
  match r with
  | .solo => a
  | .big => a.many Chorus

abbrev beat := (z.band v r).atKey

abbrev boxBeat := (z.showing v).act (z.fuel v).toMill

theorem beat_big (k) : z.beat v .big k = Hom.many Chorus (z.boxBeat v k) :=
  Housing.Action.atKey_many ((z.showing v).recital (z.fuel v).toMill) Chorus k

theorem ht_beat (k) :
    letI : (z.raw v).G.Light (z.raw v).primes := (z.raw v).g_small
    (z.gauge v).ht (z.beat v r k).graph.zone = 0 := by
  have := (z.raw v).g_small
  have h : (z.gauge v).ht (z.boxBeat v k).graph.zone = 0 :=
    (z.showing v).ht_act (z.fuel v).toMill k
  cases r
  · exact h
  · rw [beat_big]
    exact Hom.weight_many Chorus (z.boxBeat v k) (z.gauge v).ht_isWeight h

theorem beat_active {a tol} (h : (z.showing v).Ready tol a) (nn : 0 ≤ tol)
    (mod : v.level.Mod tol) :
    (z.beat v r (.inr a)).ker.dim ≤ v.level.res tol * (z.home v r).dim := by
  have k : (z.boxBeat v (.inr a)).ker.dim ≤ v.level.res tol * (z.box v).dim :=
    (z.showing v).recital_active (z.fuel v).toMill h nn mod
  cases r
  · exact k
  · rw [beat_big]
    change (Hom.many Chorus _).ker.dim ≤ v.level.res tol * (z.tower v).dim

    rw [Hom.kernel_many,HX.Obj.dim_pi (fun _ : Chorus => z.box v),Scale.sum_const,
      mul_left_comm (v.level.res tol)]
    apply mul_le_mul_of_nonneg_left k
    change 0 ≤ v.level.res (hcard Chorus)
    simp only [Chorus, hcard_hFin, ScaleSeq.EjN_cast]
    rtrop only [v.range]

theorem beat_bank (k M) :
    ((z.home v r).byMap (z.home v r) (z.bank v r M)).Links (z.beat v r k) (z.beat v r k) := by
  have h : ((z.box v).byMap (z.box v) (z.strut v M)).Links (z.boxBeat v k) (z.boxBeat v k) :=
    (z.showing v).link_strut (z.fuel v).toMill (z.beam v M) k
  cases r
  · exact h
  · rw [beat_big]
    change ((z.tower v).byMap (z.tower v) (Knobs.block fun _ => z.strut v M)).Links _ _
    rw [Hom.byMap_many]
    exact h.many_maps Chorus

theorem beat_eval (k) (i : Chorus) :
    (Hom.eval (fun _ => z.box v) i).Links (z.beat v .big k) (z.boxBeat v k) := by
  rw [beat_big]; unfold Hom.Links
  ext; simp

end OAI.NumberTheory.EllipticRank.Casting.Playhouse
