module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.PreviewDress
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Press.Ready.Lamp
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Node.Batch
public import OAI.NumberTheory.Langlands.SectorAPI

/-!
# Literal sample sectors
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Arith Measurements _root_.Filter Node Node.Raw
open scoped Ac PF.PrimeCentral _root_.Topology

variable {rawFog : UFrame ℕ} [RawFree rawFog]
variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable [Full B.R] [HaveSun]
variable {E : Finset Nat.Primes} {p : E} {T : PlaceTower}
variable (d : Press B) (e : (d.raw E).Sample p)

namespace Press

def spot : (B.prime p).Eval :=
  ((d.raw E).V.ultra.map fun j => (d.c.harp (seed e j).ω).pitch).lim

lemma spot_lim :
    Tendsto (fun j => (d.c.harp (seed e j).ω).pitch) (d.raw E).V.f (𝓝 (d.spot e)) :=
  Ultrafilter.le_nhds_lim _

abbrev bulb (j : Node.Tick) := d.lamp (seed e j)

lemma lights (hr : d.Ready) :
    Tendsto (d.bulb e) (d.raw E).V.f (Lantern.sky d.U p) :=
  fun _ h => (seed_tendsto e).eventually (hr.often h).eventually

variable [B.Regular] [B.R.Grouping] [B.R.GroupingEval]

lemma spot_level (T) (hT : ∀ s, (d.c.X s).T = T)
    (m : ℕ) (w : AbovePrime (T.K m) p.val)
    (hw : B.sector p (d.spot e) (T.K m) = w.val) :
    ∀ᶠ j in (d.raw E).V.f, ∀ᶠ s in haze.f, ∀ x,
      (d.bulb e j).ear.e s ((T.K m).emb x) = (T.emb p m w) x := by
  have hs (x) := (IsLocallyConstant.iff_eventually_eq _).mp
    (B.isLocallyConstant_sector p (T.K m)) x
  filter_upwards [(d.spot_lim e).eventually (hs _)] with j hj
  let i := (seed e j).ω
  filter_upwards [(d.c.harp i).pitch_lim.eventually (hs _)] with s h
  obtain rfl := hT s
  let path := (d.c.harp i).path s
  have pick : path.Picked ((d.c.harp i).sample s) := (d.c.X s).picks p _
  have val : (path.place m).val = w.val :=
    (B.sector_eq_iff.mpr (pick m)).symm.trans ((h.trans hj).trans hw)
  obtain rfl : path.place m = w := Subtype.ext val
  exact path.emb_emb m

@[implicit_reducible]
def view (hr : d.Ready) (hT : ∀ s, (d.c.X s).T = T) :
    Look T d.U p where
  f := Filter.map (d.bulb e) (d.raw E).V.f
  ne := by infer_instance
  sky := d.lights e hr
  v F := B.sector p (d.spot e) F
  level := d.spot_level e T hT

end Press
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
