module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tide
public import OAI.NumberTheory.Langlands.FundamentalCurve.Screen
public import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadSeam
public import OAI.NumberTheory.Langlands.PPLengthBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadBasic

/-!
# From tape to windows

In a ArcBeam the one-sided relation is ready to be used for proving
that tape cuts realize window predicates (even for variable
shorter durations, i.e., predicates joined with a mark).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open MeasureTheory
open scoped Ac

variable {C : Ac.{0}} [Tensor C]
variable {Ω Ψ : Type} [MeasurableSpace Ω] [MeasurableSpace Ψ]

/-- One-sided integral comparison from tape to a family of evaluating
windows. w = width, T = tape at w, r = tape multiplier; d = end date.
μ = address measure, ν = evaluation measure. -/
structure ArcBeam (S : WireSys C) (T : C) (μ : Measure Ω) (ν : Measure Ψ)
    (addr : Ψ → Ω) (r : ℝ) (w : NNReal) (d : Ω → ℝ) (q : Ψ → WinRead S) where
  date : Arc.EndDate μ w d
  screen : Screen μ ν addr d
  good (e) : (q e).Good (d (addr e))
  layered (e) : (q e).Layered (d (addr e))
  tide : Tide ν (S.toRankPP.pull (tRight T)) (fun e => (q e).toRankPP)
  factor : tide.r = r
  base (X) : tide.base X = r * (w - ∫ z, d z ∂μ) * S.mass X

variable {S : WireSys C} {T X : C} {μ : Measure Ω} {ν : Measure Ψ}
  {addr : Ψ → Ω} {r : ℝ} {w : NNReal} {c d : Ω → ℝ} {q : Ψ → WinRead S}
  (B : ArcBeam S T μ ν addr r w d q)

namespace ArcBeam

include B in
theorem pos : 0 < r := B.factor ▸ B.tide.r_pos

/-- A tape predicate reaches a cut through date c. -/
def Lands (a : S.pred (X ⊗ₒ T)) (c : Ω → ℝ) (x : S.pred X) : Prop :=
  B.tide.reaches a (fun e => (q e).sp x ⊔ (q e).mark (c (addr e)) X)

include B in
theorem mark_bot (e) : (q e).mark (d (addr e)) X = ⊥ := by
  refine (eq_of_le_of_rk_ge bot_le ?_).symm
  rw [(B.good e).rk_mark, sub_self, max_self, zero_mul, RankPP.rk_bot]

/-- A candidate realizes a cut through c if it reaches it and has
the correct rank. -/
structure Realizes (a : S.pred (X ⊗ₒ T)) (c : Ω → ℝ) (x : S.pred X) : Prop where
  earlier : Arc.Earlier c d
  lands : B.Lands a c x
  rank : rk a = r * (∫ z, c z ∂μ) * rk x + r * (w - ∫ z, c z ∂μ) * S.mass X

namespace Realizes

variable {B} {a b : S.pred (X ⊗ₒ T)} {x : S.pred X}

theorem sharp (h : B.Realizes a c x) :
    B.tide.Sharp a (fun e => (q e).sp x ⊔ (q e).mark (c (addr e)) X) := by
  have eq (e) : rk ((q e).sp x ⊔ (q e).mark (c (addr e)) X) =
      c (addr e) * rk x + (d (addr e) - c (addr e)) * S.mass X :=
    B.layered e _ (h.earlier.nonneg _) (h.earlier.le _) _
  have i₁ := (B.date.earlier h.earlier).integrable
  have ic := B.screen.integrable i₁
  have id := B.screen.integrable B.date.integrable
  refine ⟨h.lands, ?_, ?_⟩
  · simp only [eq]
    exact (ic.mul_const _).add ((id.sub ic).mul_const _)
  · rw [B.factor, B.base]
    change rk a - _ = _
    simp only [eq]
    have isub : Integrable (fun z => d (addr z)-c (addr z)) ν := id.sub ic
    rw [h.rank, integral_add (ic.mul_const _) (isub.mul_const _),
      integral_mul_const, integral_mul_const, integral_sub id ic,
      (B.screen.earlier h.earlier).date i₁, B.screen.date B.date.integrable]
    ring

theorem unique (h : B.Realizes a c x) (g : B.Realizes b c x) : a = b :=
  h.sharp.unique g.sharp

theorem cut (h : B.Realizes a d x) :
    B.tide.Sharp a (fun e => (q e).sp x) := by
  simpa only [B.mark_bot, sup_bot_eq] using h.sharp

theorem mark (h : B.Realizes a c ⊥) :
    B.tide.Sharp a (fun e => (q e).mark (c (addr e)) X) := by
  simpa only [fun e => (B.good e).sp_bot (X := X), bot_sup_eq] using h.sharp

end Realizes
end ArcBeam
end OAI.NumberTheory.Langlands.FundamentalCurve
