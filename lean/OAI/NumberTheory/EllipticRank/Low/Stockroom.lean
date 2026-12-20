module
public import OAI.NumberTheory.EllipticRank.Low.Pilot

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

open OAI.NumberTheory.RankCircuits.Square
open Obj Cable

namespace Ask
variable {z : Plates false} {r : Scope z.toParams} (a : Ask z r)

abbrev tinwire : a.b.W := { tin a.reel with w := z.w }
abbrev pairwire : a.b.W := Knobs.prod a.tinwire a.tinwire

theorem takes {f : z.sigX.Arr z.w z.w}
    (n : a.top.image f ≤ a.top) (d : z.den.image f ≤ z.den) :
    Takes a.tinwire a.tinwire f := by
  intro U k
  have e : edge a.tinwire U = U := tin_edge _
  rw [e]
  rcases k with rfl|rfl
  · exact Zone.image_le_iff.mp n
  · exact Zone.image_le_iff.mp d

abbrev engine : Motor r.drop where
  sigX := a.b.reel.sig
  Q := a.b.gauge
  w := a.tinwire
  track A := clasp _ _ (z.track A) (a.takes (a.bounded.top_track A) (a.bounded.den_track A))
  legal_track := by legal
  track_one := byUp z.track_one
  track_mul h k := byUp (z.track_mul h k)
  track_add h k := byUp (z.track_add h k)
  unit := 1

abbrev chassis : Chassis := ⟨_,a.engine⟩

abbrev motor : GridMotor a.chassis where
  strut M := clasp _ _ (a.grid.strut M)
    (a.takes (a.bounded.top_strut M) (a.grid.den_img M))
  legal_strut := by legal
  strut_one := byUp a.grid.strut_one
  strut_add M N := byUp (a.grid.strut_add M N)
  strut_mul M N := byUp (a.grid.strut_mul M N)
  strut_track k := byUp (a.grid.strut_track k)

abbrev frosty (U : z.C.Zone z.w) := a.b.Fresh (w := a.tinwire) U

theorem n_eq : (a.b.room a.tinwire).n = a.top := tin_edge _
theorem d_eq : (a.b.room a.tinwire).d = z.den := tin_edge _

theorem contained {U : z.C.Zone z.w} (d : z.den ≤ U) (n : U ≤ a.top) :
    (a.b.room a.tinwire).Has U := ⟨by rw [d_eq]; exact d, by rw [n_eq]; exact n⟩

theorem cold_v (x) : a.frosty (z.v x) :=
  ⟨a.contained (z.den_le x) (a.bounded.v_le x),a.funds.v x⟩

abbrev paper : Liner true a.chassis where
  v x := a.b.ice _ (a.cold_v x)
  legal_v := by legal
  le _ := bot_le

abbrev sheets : Sheets true := ⟨a.chassis,a.paper⟩

theorem hit_v (x) : a.b.pale.Hit (z.v x) (a.sheets.v x) :=
  a.b.hit_ice (a.cold_v x)

abbrev lineup : GridAction a.sheets where
  toGridMotor := a.motor
  den_img M := by simp only [show a.sheets.den = ⊥ from rfl, Zone.image_bot,le_refl]
  image_strut h k w d := (a.hit_v _).carries _ (a.hit_v _) (a.grid.image_strut h k w d)

end Ask
