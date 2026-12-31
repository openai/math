module

public import OAI.NumberTheory.Langlands.BlochKato.World
public import OAI.NumberTheory.Langlands.BoothUnit
public import OAI.NumberTheory.Langlands.SquareHeat
public import OAI.NumberTheory.Langlands.BlochKato.StabilizeAPI
public import OAI.NumberTheory.Langlands.BlochKato.Tone
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Sound
public import OAI.NumberTheory.Langlands.EN.Physical
import OAI.NumberTheory.Langlands.BlochKato.Heat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Weather
import OAI.NumberTheory.Langlands.EntropyGeoMetric
import OAI.NumberTheory.Langlands.BlochKato.Tone.ToneRel
import OAI.NumberTheory.Langlands.RankHomGrid

/-!
# The heat of the weather
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.World

open ArithmeticIntersections Packet Mark EN

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Mixed.Spindle E.R}
  [HaveMarker] [E.R.Ambient] [Arith.HaveSys]
  {N : Sky finiteKit E.R} (g : GLift N)
  (W : World C k B E r ⟨s, g.regs 1⟩)

/-- The heat in the external engine corresponds on the nose, via marker
placement, to all thermal cuts in the arithmetic lift. -/
structure Stoked (H : Heat W.Ext) : Prop where
  law : H.Law
  speed {A : Lab finiteKit} (p : Mark.Place A) :
    dist (H.line p.wires 1) 0 ^ 2 = Real.log (Nat.card A)
  lit (A : Lab finiteKit) (p : Mark.Place A) (t u : ℝ) :
    W.fresh.emb (OrderDual.ofDual ((H.line p.wires t).val.gt (-u))) =
      W.marker.putCut p ((g.flag 1 (anchor N.gen A t)).ge u)
  tone {A : Lab finiteKit} (p : Mark.Place A) (t : Tone A) (u : ℝ) :
    W.fresh.emb (OrderDual.ofDual ((H.ambient.eval p (t.state _)).val.ge u)) =
      W.marker.putCut p ((g.flag 1 (t.state N.gen)).gt (-u))

theorem exists_stoked [StabilizeAPI] [g.Sound] (h : HasRate N.gen 1) :
    ∃ H, W.Stoked g H := by
  let m := Mounting.ofValid (g.regs 1).valid_mount
  have center (A : Lab finiteKit) (x : State g.weather.G A) :
      (g.weather.embed x).mean = 0 := by
    have e : (m.showCut A).mapScore (g.weather.embed x) = (g.flag 1 (g.into x)).toScore :=
      Score.ext (funext (g.weather_ge x))
    have a := congrArg Score.mean e
    rw [RankHom.mean_mapScore, m.scale, one_mul] at a
    exact a.trans (g.mean_flag 1 (g.into x))
  let F : Furnace (g.regs 1) := ⟨_, m, g.weather, g.valid_weather h, center _⟩
  refine ⟨W.heat F, W.heat_law F, ?_, ?_, ?_⟩
  · intro A p
    rw [W.heat_line, ← W.light_zero F p, W.light_dist, dist_anchor_one,
      Real.sq_sqrt (rate_nonneg ..), F.valid.hasRate, one_mul]
  · intro A p t u
    rw [W.heat_line, W.val_light, Score2.toScore_dual, Score.gt_dual, neg_neg]
    rfl
  · intro A p t u
    have ht : g.into (t.state _) = t.state N.gen :=
      Tone.state_rel (fun _ x y => g.into x = y) g.into_anchor
        (by rintro _ _ _ x _ rfl; exact g.into_push _ _)
        (by rintro _ _ _ _ _ _ rfl rfl; exact g.into_tens _ _) t
    rw [W.heat_temp_ge, ← ht, ← g.weather_gt]
    rfl

end OAI.NumberTheory.Langlands.BlochKato.World
