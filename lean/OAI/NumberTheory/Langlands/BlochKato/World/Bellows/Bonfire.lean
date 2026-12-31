module

public import OAI.NumberTheory.Langlands.BlochKato.World.Bellows.Lantern
public import OAI.NumberTheory.Langlands.BlochKato.World.FiresAPI

/-!
# All radii at once
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.World.Bellows

open WeightMonodromy

open ArithmeticIntersections Packet EN Lab GaloisReciprocity Winding

open Mixed Meters Passive Price

def AlwaysBright : Prop :=
  ∀ [Arith.HaveSun] {E : Base} [E.R.Full] [E.R.Ambient] {T : PlaceTower}
    {N : Sky finiteKit E.R} (g : GLift N) {M : Sky.Screen E N (Physical.script T)},
    g.Good → M.Valid Set.univ Physical.rate 1 → Bright g


variable [Digit.API] [Air.API]
variable [Arith.ReadKit] [SlotLossAPI] [GraphZeroAPI] [SensorAPI]
variable [LMS.JTheory.{0}] [Port.Observe] [StabilizeAPI]
variable [EmHeatTheorem] [WindPayAPI]

theorem fires_of (kit : ∀ R : Arith, R.GroupingKit) (bright : AlwaysBright) :
    FiresAPI := by
  constructor
  intro _ _ K _ _ _ C ℓ h ram D cert
  unfold Reel.Encoder.Certified at cert
  choose ρ geo eff red using cert
  have interp n : Interpolable (ρ n) :=
    ⟨(geo n).isContinuous, (geo n).finitelyRamified,
      Lift.GlobalLift.interpolate _ (geo n) (eff n)⟩
  choose c _ pay using (fun n => windPay (ρ n) (interp n))
  choose r hr using (fun n => uniform h (c n))
  refine ⟨r,fun n => (hr n).pos, ?_⟩
  intro _ _ B E _ _ _ T s d N g M hs hd hg hm hj rev k W H ha hl
  have := kit E.R
  refine ⟨fun n => (hr n).pos,fun p => DecalOK.atmosphereOK (decal_OK p hl),?_⟩
  intro hk L hL
  refine ⟨squad g W H M ℓ L, ok_squad hl hm hk hL, ?_⟩
  intro n Y Z y z apart hy hz hne a table f hf _ _ pos law
  exact light h (ram k) ha hs hm (bright g hg hm) hl apart hne hf pos law
    (pay n hs hd hg hm hj)
    (fun _ hp => (hr n).safe (red n k) hk hp hL hy hz hne table)

end OAI.NumberTheory.Langlands.BlochKato.World.Bellows
