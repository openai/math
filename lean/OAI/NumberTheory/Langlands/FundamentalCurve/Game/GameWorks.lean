module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.GameSeeds
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.ClockWorks
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.OperatorRules
public import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.Play
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.ClockSeed.PacksRows.SeedWorks

/-! # Unary property carried by game seeds -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game
open Shadow TimeGroup CategoryTheory

variable {G : Ground} {A : Arena G} {k : Type} [Field k]
  {g : Game G k} {s : Scores A g.R} [s.Play g.model]

local notation "Ctx" => Context.free G.Z 1

private theorem bound (h : g.OperatorRules s) (a : ℕ → g.Chart Ctx)
    (w : ℕ → ℝ) (d : ℝ) (hw : ∀ n, 1 ≤ w n)
    (hb : ∀ n, s.height (g.read 1 (a n)) ≤ d * w n) :
    g.Uniform s Ctx a w := by
  refine fun _ => ⟨max d 0, le_max_right _ _, fun x _ n => ?_⟩
  have he : (fun i => (1 : (Context.free G.Z 1).Pose) i * x 0) = x := by
    funext i
    rw [show i = 0 from Subsingleton.elim (α := Fin 1) _ _]
    exact one_mul _
  have htr := (h.read (a n)).equivariant 1 (x 0)
  rw [he] at htr
  change s.height (g.read x (a n)) ≤ _
  rw [Fin.sum_univ_one, htr, s.height_tr _ (h.strict _ _).rat, mul_comm]
  exact mul_le_mul_of_nonneg_right ((hb n).trans (mul_le_mul_of_nonneg_right (le_max_left ..)
    (zero_le_one.trans (hw n)))) (scale_pos _).le

theorem Packs.works (h : g.OperatorRules s)
    {C : (g.stage Ctx).ClockSeed} (hp : g.Packs s C) :
    (g.stage Ctx).ClockWorks (fun a => s.height (g.read 1 a)) C.clock := by
  refine Stage.ClockSeed.PacksRows.works (C := C) ?_
  intro r I hi a w d ha hw hb
  suffices all : ∀ t : (Stage.Subst.refl (g.stage Ctx)).Record, t C.row ∉ I →
      (C.atRecord (.refl _) t).mask.Packs a w from all r hi
  rw [← g.subst_id]
  exact fun t ht => hp _ t I ht a w ha hw (bound h a w d hw hb)

theorem Seeds.hasMasks (h : g.OperatorRules s) (hs : g.Seeds s) :
    (g.stage Ctx).HasMasks (fun a => s.height (g.read 1 a)) := by
  intro r hcop
  obtain ⟨C,he,hp⟩ := hs r hcop
  exact ⟨_, hp.works h, he⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Game
