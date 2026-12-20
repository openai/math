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

theorem getLensPage : LensPage o.out where
  lo_surj := by
    intro s t p k h1
    ferry F.tune using @LensPage.lo_surj false z _ s t p k h1
  hi_surj := by
    intro s t p k h1
    ferry F.tune using @LensPage.hi_surj false z _ s t p k h1
  dim_Lens_mass := by
    intro s t p k h1
    ferry F.tune using @LensPage.dim_Lens_mass false z _ s t p k h1
    trop [ρ.bigger,h1.low,h1.high,h1.has]
  lo_ey := by
    intro s t p k x h1 h2
    ferry F.tune using @LensPage.lo_ey false z _ s t p k x h1 h2
  ey_joint := by
    intro s t p k x h1 h2 h3
    ferry F.tune using @LensPage.ey_joint false z _ s t p k x h1 h2 h3
  le_lo_ker := by
    intro s t p k h1
    ferry F.tune using @LensPage.le_lo_ker false z _ s t p k h1
    trop [ρ.bigger,h1.low,h1.high,h1.has]
  lo_ker_le := by
    intro s t p k h1
    ferry F.tune using @LensPage.lo_ker_le false z _ s t p k h1
    trop [ρ.bigger,h1.low,h1.high,h1.has]
  le_hi_ker := by
    intro s t p k e h1 h2
    ferry F.tune using @LensPage.le_hi_ker false z _ s t p k e h1 h2
  hi_ker_le := by
    intro s t p k e h1 h2
    ferry F.tune using @LensPage.hi_ker_le false z _ s t p k e h1 h2
  lo_ker_layer := by
    intro s t p k w h1 h2 h3
    ferry F.tune using @LensPage.lo_ker_layer false z _ s t p k w h1 h2 h3
    trop [ρ.bigger,h1.low,h1.high,h1.has,h1.low.mono h2]
  focus_comm := by
    intro s t p k r u h1 h2 h3 h4
    ferry F.tune using @LensPage.focus_comm false z _ s t p k r u h1 h2 h3 h4
  beam_comm := by
    intro s t p k A B h1 h2 h3 h4 h5 h6
    ferry F.tune using @LensPage.beam_comm false z _ s t p k A B h1 h2 h3 h4 h5 h6

theorem getDigitPage : DigitPage o.out where
  cut_vy := by
    intro p x y h1 h2 h3 h4
    ferry F.tune using @DigitPage.cut_vy false z _ p x y h1 h2 h3 h4
  cut_comp := by
    intro p x y w h1 h2 h3 h4 h5 h6
    ferry F.tune using @DigitPage.cut_comp false z _ p x y w h1 h2 h3 h4 h5 h6
  arc_on := by
    intro p x a h1 h2 h3
    ferry F.tune using @DigitPage.arc_on false z _ p x a h1 h2 h3
    · intro; relates
    · legal
  arc_step := by
    intro p x a b c h1 h2 h3 h4 h5 h6
    ferry F.tune using @DigitPage.arc_step false z _ p x a b c h1 h2 h3 h4 h5 h6
  arc_shift := by
    intro p x a h1 h2 h3 b  k
    ferry F.tune using @DigitPage.arc_shift false z _ p x a h1 h2 h3 b  k
  arc_free_mass := by
    intro p x a b h1 h2 h3 h4 h5
    ferry F.tune using @DigitPage.arc_free_mass false z _ p x a b h1 h2 h3 h4 h5
    -- As in RC Drizzle
    have lim : 0 ≤ hlog (b/a) ∧ hlog (b/a) ≤ p.log := by
      standardize with h3 h4 h5
      have g := (one_le_div h3).mpr h4
      exact ⟨Real.log_nonneg g, Real.log_le_log (zero_lt_one.trans_le g)
        ((div_le_iff₀ h3).mpr (by rwa [mul_comm]))⟩
    trop [ρ.bigger]
  cut_arc := by
    intro p x y a h1 h2 h3 h4 h5 b
    ferry F.tune using @DigitPage.cut_arc false z _ p x y a h1 h2 h3 h4 h5 b
  arc_vy := by
    intro p x A a h1 h2 h3 b
    ferry F.tune using @DigitPage.arc_vy false z _ p x A a h1 (F.pass h2) h3 b
  arc_shift_vy := by
    intro p x y e a h1 h2 h3 h4 h5 b
    ferry F.tune using @DigitPage.arc_shift_vy false z _ p x y e a h1 h2 h3 h4 h5 b
  cut_shift_zero := by
    intro p x y e b h1 h2 h3 h4 h5 h6
    ferry F.tune using @DigitPage.cut_shift_zero false z _ p x y e b h1 h2 h3 h4 h5 h6
  ey_arc_surj := by
    intro s p x h1 h2 h3 h4
    ferry F.tune using @DigitPage.ey_arc_surj false z _ s p x h1 h2 h3 h4
  ey_prefix_eq := by
    intro s p x b e h h1 h2 h3 h4 h5 h6 h7 h8
    ferry F.tune using @DigitPage.ey_prefix_eq false z _ s p x b e h h1 h2 h3 h4 h5 h6 (F.mod h7) h8
    all_goals assumption
  prefix_le_ey := by
    intro s p x b h h1 h2 h3 h4 h5 h6 h7
    ferry F.tune using @DigitPage.prefix_le_ey false z _ s p x b h h1 h2 h3 h4 h5 (F.mod h6) h7
    all_goals assumption
