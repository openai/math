module
public import OAI.NumberTheory.EllipticRank.Low.Preflight

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX OAI.NumberTheory.RankCircuits.Square
set_option synthInstance.maxSize 4096

namespace Render

variable {z : Plates false} {ρ : Scope z.toParams} {o : KitParts ρ.drop}
variable (F : Render z ρ o)
include F

set_option maxHeartbeats 300000
variable [Pages z]

theorem getFlightPage : FlightPage o.out where
  flies_zero := by
    intro s p m n
    ferry F.tune using @FlightPage.flies_zero false z _ s p m n
  flies_add := by
    intro s p m n A B h1 h2
    ferry F.tune using @FlightPage.flies_add false z _ s p m n A B (F.flies.mpr h1) (F.flies.mpr h2)
  flies_neg := by
    intro s p m n A h1
    ferry F.tune using @FlightPage.flies_neg false z _ s p m n A (F.flies.mpr h1)
  flies_mul := by
    intro s p m n o A B h1 h2
    ferry F.tune using @FlightPage.flies_mul false z _ s p m n o A B (F.flies.mpr h1) (F.flies.mpr h2)
  flies_res := by
    intro s t p m n A h1 h2 h3
    ferry F.tune using @FlightPage.flies_res false z _ s t p m n A h1 h2 (F.flies.mpr h3)
  flies_ok := by
    intro s p m n A h1
    exact @FlightPage.flies_ok false z _ s p m n A (F.flies.mpr h1)
  flies_sep := by
    intro p m n A h1 h2 h3 h4 s
    ferry F.tune using @FlightPage.flies_sep false z _ p m n A h1 h2 h3 h4 s
  flies_coherent := by
    intro p m n A h1 h2 h3 h4 s
    ferry F.tune using @FlightPage.flies_coherent false z _ p m n A h1 h2 h3 h4 s
  flies_twist := by
    intro s p m e
    ferry F.tune using @FlightPage.flies_twist false z _ s p m e
  sub_shape := by
    intro m n h1 h2 s p
    ferry F.tune using @FlightPage.sub_shape false z _ m n h1 h2 s p
  sub_sep := by
    intro s p
    ferry F.tune using @FlightPage.sub_sep false z _ s p
  sub_ratio := by
    intro s p
    ferry F.tune using @FlightPage.sub_ratio false z _ s p

theorem getHotPage (crew : Crew o.out) : HotPage o.out where
  free_Y_mass := by
    intro s p m h1 h2 h3
    ferry F.tune using @HotPage.free_Y_mass false z _ s p m h1 h2 h3
    trop [ρ.bigger]
  resY_self := by
    intro s p m h1 h2 h3
    ferry F.tune using @HotPage.resY_self false z _ s p m h1 h2 h3
  resY_comp := by
    intro s t p m u h1 h2 h3 h4 h5
    ferry F.tune using @HotPage.resY_comp false z _ s t p m u h1 h2 h3 h4 h5
  resY_surj_canon := by
    intro s t p h1 h2 h3
    ferry F.tune using @HotPage.resY_surj_canon false z _ s t p h1 h2 h3
  resY_surj_thick := by
    intro s t p m h1 h2 h3 h4 h5
    ferry F.tune using @HotPage.resY_surj_thick false z _ s t p m h1 h2 h3 h4 h5
  resY_ey := by
    intro s t p x h1 h2 h3 h4
    ferry F.tune using @HotPage.resY_ey false z _ s t p x h1 h2 h3 h4
  radY_on := by
    intro s p m h1 h2 h3
    ferry F.tune using @HotPage.radY_on false z _ s p m h1 h2 h3
    · intro; relates
    · legal
  resY_radY := by
    intro s t p m h1 h2 h3 h4 a
    ferry F.tune using @HotPage.resY_radY false z _ s t p m h1 h2 h3 h4 a
  radY_rank_mass := by
    intro s p m a b h1 h2 h3 h4
    ferry F.tune using @HotPage.radY_rank_mass false z _ s p m a b h1 h2 h3 h4
    trop [ρ.bigger]
  ey_surj := by
    intro s p x h1 h2 h3 h4
    ferry F.tune using @HotPage.ey_surj false z _ s p x h1 h2 h3 h4
  ey_vy := by
    intro s p x y A h1 h2 h3
    ferry F.tune using @HotPage.ey_vy false z _ s p x y A h1 h2 (F.pass h3)
  fly_one := by
    intro s p m h1 h2 h3
    ferry F.tune using @HotPage.fly_one false z _ s p m h1 h2 h3
  fly_add := by
    intro s p m n A B h1 h2 h3 h4 h5 h6
    ferry F.tune using @HotPage.fly_add false z _ s p m n A B h1 h2 h3 h4 (F.flies.mpr h5) (F.flies.mpr h6)
  fly_mul := by
    intro s p m n o A B h1 h2 h3 h4 h5 h6 h7
    ferry F.tune using @HotPage.fly_mul false z _ s p m n o A B h1 h2 h3 h4 h5 (F.flies.mpr h6) (F.flies.mpr h7)
  resY_fly := by
    intro s t p m n A h1 h2 h3 h4 h5 h6
    ferry F.tune using @HotPage.resY_fly false z _ s t p m n A h1 h2 h3 h4 h5 (F.flies.mpr h6)
  radY_fly := by
    intro s p m n A h1 h2 h3 h4 h5 a
    ferry F.tune using @HotPage.radY_fly false z _ s p m n A h1 h2 h3 h4 (F.flies.mpr h5) a
  fly_mask_le := crew.fly_mask_le
  Y_off := crew.Y_off
  powY_range_le := by
    intro s p m e h h1 h2 h3 h4 h5
    ferry F.tune using @HotPage.powY_range_le false z _ s p m e h h1 h2 h3 (F.mod h4) h5
    all_goals assumption
  le_powY_range := by
    intro s p m e h h1 h2 h3 h4 h5
    ferry F.tune using @HotPage.le_powY_range false z _ s p m e h h1 h2 h3 (F.mod h4) h5
    all_goals assumption
  cost_canon := by
    intro s p h1 h2
    ferry F.tune using @HotPage.cost_canon false z _ s p h1 h2
  cost_twist_mass := by
    intro s p m e h1 h2 h3 h4
    ferry F.tune using @HotPage.cost_twist_mass false z _ s p m e h1 h2 h3 h4
    trop [ρ.bigger]
  dim_changeY_mass := by
    intro s p m n h1 h2 h3 h4 h5
    ferry F.tune using @HotPage.dim_changeY_mass false z _ s p m n h1 h2 h3 h4 (F.flies.mpr h5)
    trop [ρ.bigger]
