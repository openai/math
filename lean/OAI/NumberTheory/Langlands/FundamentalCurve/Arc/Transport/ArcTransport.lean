module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Arc.ArcBasic
import OAI.NumberTheory.Langlands.RawPP.Length.LengthExchange
import OAI.NumberTheory.Langlands.PP.CutsBasic

/-!
# Transport along a change of tape width
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Arc

open MeasureTheory
open scoped Ac

variable {C : Ac.{0}} [Tensor C] {S : WireSys C} {T : NNReal → C}
variable {Ω : Type} {a d : Ω → ℝ} {w v : NNReal}

/-- Identifies the window along an arrow on tapes: equality by pullback,
and surjectivity modulo the denominator. -/
structure Transport (j : Arc S T Ω) (ρ : Mor (T w) (T v)) (d : Ω → ℝ) : Prop where
  pre {X} (x : S.pred X) : S.pre (X ◁ₐ ρ) (j.wCut v d x) = j.wCut w d x
  fills (X) : S.map (X ◁ₐ ρ) ⊤ ⊔ j.den v d X = ⊤

namespace Transport

variable [MeasurableSpace Ω] {μ : Measure Ω}
variable {j : Arc S T Ω} {ρ : Mor (T w) (T v)} {X : C}

theorem of_carry (hw : j.Packet μ w d) (hv : j.Packet μ v d)
    (carry : ∀ ⦃X⦄ (x : S.pred X), S.map (X ◁ₐ ρ) (j.wCut w d x) ≤ j.wCut v d x)
    (fills : ∀ X, S.map (X ◁ₐ ρ) ⊤ ⊔ j.den v d X = ⊤) :
    j.Transport ρ d where
  fills := fills
  pre := by
    intro X x
    refine (eq_of_le_of_rk_ge (S.map_le_iff.mp (carry x)) ?_).symm
    have g : S.map (X ◁ₐ ρ) ⊤ ⊔ j.wCut v d x = ⊤ :=
      top_unique ((fills X).ge.trans (sup_le_sup le_rfl (hv.den_le_wCut x)))
    have e : rk (⊤ ⊓ S.pre (X ◁ₐ ρ) (j.wCut v d x)) +
        rk (S.map (X ◁ₐ ρ) ⊤ ⊔ j.wCut v d x) =
        rk (⊤ : S.pred (X ⊗ₒ T w)) + rk (j.wCut v d x) :=
      S.len.exchange ..
    rw [top_inf_eq, g, S.rk_top, S.rk_top, S.mass_tensor, S.mass_tensor,
      hw.mass, hv.mass, hv.rk_wCut, hv.rk_den] at e
    rw [hw.rk_wCut, hw.rk_den]
    linarith only [e]

variable (h : j.Transport ρ d)
include h

theorem den_pre (hw : j.Packet μ w d) (hv : j.Packet μ v d) (X) :
    S.pre (X ◁ₐ ρ) (j.den v d X) = j.den w d X := by
  rw [← hw.wCut_bot, ← hv.wCut_bot, h.pre]

omit [MeasurableSpace Ω] in
theorem carry (x : S.pred X) :
    S.map (X ◁ₐ ρ) (j.wCut w d x) ≤ j.wCut v d x :=
  S.map_le_iff.mpr (h.pre x).ge

omit [MeasurableSpace Ω] in
theorem map_pre {y : S.pred (X ⊗ₒ T v)} (hy : j.den v d X ≤ y) :
    S.map (X ◁ₐ ρ) (S.pre (X ◁ₐ ρ) y) ⊔ j.den v d X = y := by
  rw [S.map_pre, inf_comm, inf_sup_assoc_of_le _ hy, h.fills, inf_top_eq]

theorem map (hv : j.Packet μ v d) (x : S.pred X) :
    S.map (X ◁ₐ ρ) (j.wCut w d x) ⊔ j.den v d X = j.wCut v d x := by
  rw [← h.pre]
  exact h.map_pre (hv.den_le_wCut _)

theorem grade_pre (k : j.Transport ρ a)
    (hw : j.Packet μ w a) (hv : j.Packet μ v a) (x : S.pred X) :
    S.pre (X ◁ₐ ρ) (j.gCut v a d x) = j.gCut w a d x := by
  rw [gCut, gCut, S.pre_inf, h.pre, k.den_pre hw hv]

theorem grade_map (k : j.Transport ρ a)
    (ha : Earlier a d) (hw : j.Ready μ w d) (hv : j.Ready μ v d) (x : S.pred X) :
    S.map (X ◁ₐ ρ) (j.gCut w a d x) ⊔ j.den v d X = j.gCut v a d x := by
  rw [← h.grade_pre k (hw.packet ha) (hv.packet ha)]
  exact h.map_pre (hv.den_le_gCut ha x)

end Transport
end OAI.NumberTheory.Langlands.FundamentalCurve.Arc
