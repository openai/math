module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.LoomAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.LoftAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.SleeveAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.ReelAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Salary.Payday.API
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Warp
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.SleeveTailor
import OAI.NumberTheory.Langlands.FundamentalCurve.Salary.Mint

/-! Feeding the warp with calibrated crests. -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open Spindle ED Var Mirror ArithmeticIntersections Arith

set_option autoImplicit false

variable [Division] [TorsionData] [Code.Phases] [Serre.Available.{0}]

theorem loomAPI [LoftAPI] [CoatAPI] [ReelAPI] [Salary.Payday] : LoomAPI where
  loom {I U} _ {R} _ _ _ {M X Λ} _ _ _ {τ C} _ _ _ _ _ _ _ {I' V} _ {x a}
      ha {N} _ _ _ _ _ _ _ stamped clear := by
    obtain ⟨t, ht⟩ := stamped
    obtain ⟨c, y, hc, hy, dress⟩ := CoatAPI.dress ht (.ofValid ha) linear_tRight
    refine ⟨c, y, loom_of_warp (τ := LeafBox.ofToll ∘ τ) ?_ (measurable_of_finite _)
      ha.studio ha.ledger hc hy⟩
    intro w
    let j := amberLens X w
    have clear' : ∀ c K, a.s.reg w c K → ∃ X', (j.col c).cut X' = K := by
      intro c K h
      obtain ⟨X', e⟩ := clear h
      refine ⟨X', ?_⟩
      rw [cut_amberLens, e]
      rw [← Mor.seq_push]
      simp
    obtain ⟨G, _, _, S, Z, z, g, i, hg, runway, illu⟩ :=
      LoftAPI.build a.s ha.studio w j amber_tight clear'
    obtain ⟨A, F, _, rfl, hf, sealed⟩ := dress w illu runway
    have : F.Still := ⟨hf.total, fun t => hf.nonpos t .one⟩
    have := hf.tame
    obtain ⟨_, tints, sketch, _⟩ := hf.ink
    have peace : Salary.Peace a.s a.l w := fun p P => ha.ledger.flat ..
    obtain ⟨Ω, _, _, r, row, record, hr⟩ := Salary.reel_exists hf.toIllustration ha.ledger peace
      hf.toRunway hf.weft tints sketch
    refine ⟨G, inferInstance, inferInstance, S, A, F, inferInstance, g, i, Ω, inferInstance, r, row, hg, hf,
      hr, record.meas, ?_, fun _ h => record.cell h⟩
    exact Salary.Payday.paid inferInstance ha ht hf.toIllustration sealed hr record

end OAI.NumberTheory.Langlands.FundamentalCurve.Down
