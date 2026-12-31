module

public import OAI.NumberTheory.Langlands.FundamentalCurve.FocusRoll
public import OAI.NumberTheory.Langlands.FundamentalCurve.RollArrival
import OAI.NumberTheory.Langlands.FocusArrow
import OAI.NumberTheory.Langlands.FundamentalCurve.Roll.RollBridge
import OAI.NumberTheory.Langlands.PP.TrackBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadBasic

/-!
# A path through intrinsic focus lenses

A flow formed by going to infinite width and focusing inside each
width. To show *arrival* the standard witness is:
`section ⊔ denominator`. The former pays little to approach `sp x`
using only generic thinness. The latter pays little to approach
the marker, via an inclusion at slightly earlier durations.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Filter MeasureTheory
open scoped Ac

variable {C : Ac.{0}} [Tensor C] {X W : C} {S : WireSys C}

namespace WinRead

variable {p : WinRead S} {d : ℝ}

theorem Good.lcyl_mark (g : p.Good d) (b : ℝ) (X Y : C) :
    p.ten.lcyl X (p.mark b Y) = p.mark b (X ⊗ₒ Y) := by
  rw [TensorPP.lcyl, g.cyl_mark, PP.Mark.iso]

theorem Good.tax_lcyl_zero (g : p.Good d) {k K : S.pred W} {b : ℝ}
    (h : p.sp K ≤ p.mark b W ⊔ p.sp k) (X : C) :
    p.tax k (S.ten.lcyl X K) (p.mark b X) = 0 := by
  have h := p.ten.lcyl_mono X h
  rw [TensorPP.lcyl_sup, g.lcyl_mark] at h
  rw [tax, g.cyl_mark, g.sp_lcyl, g.sp_lcyl, gap_eq_zero.mpr h, zero_div]

end WinRead

namespace Focus

/-- Family of lenses with growth/focus parameters. The path itself
is independent of narrow width and of window family. -/
structure Path (S : WireSys C) (T : NNReal → C) (ι : Type) where
  H : S.Sub
  r : ℝ
  rad (w u) : Mor (T w) (T u)
  k (u) : ι → S.pred (T u)
  focus (u : NNReal) : Filter ι

namespace Path

variable {T : NNReal → C} {ι : Type} (P : Path S T ι)

/-- Thinness criterion for sections. Use u-dependent witnesses,
but don't let them depend on focus choice. -/
def Thin (x : S.pred X) (a : ∀ u, S.pred (X ⊗ₒ T u)) : Prop :=
  ∀ ε > 0, ∀ᶠ u in atTop, P.H.mem (a u) ∧
    ∀ᶠ i in (P.focus u),
      gap (a u) (S.ten.cyl (T u) x ⊔ S.ten.lcyl X (P.k u i)) ≤
        (S.mass (T u) - rk (P.k u i)) * ε

variable {Ω : Type} [MeasurableSpace Ω]

abbrev roll (w : NNReal) (p : Ω → WinRead S) (u : NNReal) (i : ι) :=
  lensRoll p P.H (P.rad w u) (P.k u i)

/-- The intrinsic flow through this path, for a measured window family. -/
def flow (w : NNReal) (μ : Measure Ω) (p : Ω → WinRead S) (d : Ω → ℝ) :
    RollFlow S (T w) μ (fun z => (p z).toRankPP) where
  rolls := atTop.bind fun u => (P.focus u).map (P.roll w p u)
  r := P.r
  base X := P.r * (w - ∫ z, d z ∂μ) * S.mass X

/-- Leakage criterion for a wide scalar denominator, targeting depth c.
Through arbitrarily close durations a.e., it lands in the focus kernel. -/
def Low (μ : Measure Ω) (p : Ω → WinRead S) (c : Ω → ℝ)
    (K : ∀ u, S.pred (T u)) : Prop :=
  ∀ ε > 0, ∀ᶠ u in atTop, P.H.mem (K u) ∧ ∀ᶠ i in P.focus u,
    ∃ b : Ω → ℝ,
      Integrable (fun z => |b z - c z|) μ ∧
      (∫ z, |b z - c z| ∂μ) ≤ ε ∧
      ∀ᵐ z ∂μ, (p z).sp (K u) ≤ (p z).mark (b z) (T u) ⊔ (p z).sp (P.k u i)

structure Open (μ : Measure Ω) (p : Ω → WinRead S) (d : Ω → ℝ) : Prop where
  safe (w) : (P.flow w μ p d).Safe
  i : Integrable d μ
  hd (z) : 0 ≤ d z
  good (z) : (p z).Good (d z)
  lenses : ∀ᶠ u in atTop, ∀ᶠ i in (P.focus u), ∀ z, (p z).Lens (P.k u i)

variable {P} {w : NNReal} {μ : Measure Ω} {p : Ω → WinRead S} {d : Ω → ℝ}

theorem eventually_rolls {B : _ → Prop} :
    (∀ᶠ R in (P.flow w μ p d).rolls, B R) ↔
      ∀ᶠ u in atTop, ∀ᶠ i in P.focus u, B (P.roll w p u i) := Iff.rfl

namespace Open

variable (h : P.Open μ p d)
include h

theorem sound (w : NNReal) :
    ∀ᶠ u in atTop, ∀ᶠ i in P.focus u, (P.roll w p u i).Sound :=
  eventually_rolls.mp (h.safe w).sound

omit h in
private theorem slack (t : ℝ) (ε : ℝ) (he : 0 < ε) :
    ∃ δ > 0, t * δ ≤ ε :=
  ⟨ε / max 1 t, div_pos he (lt_max_of_lt_left zero_lt_one), by
    rw [← mul_div_assoc, div_le_iff₀ (lt_max_of_lt_left zero_lt_one), mul_comm ε]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) he.le⟩

variable {c : Ω → ℝ} {K : ∀ u, S.pred (T u)}

theorem budget_den (lo : P.Low μ p c K) (X : C) (w : NNReal) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ u in atTop, ∀ᶠ i in P.focus u,
      (P.roll w p u i).Budget μ (S.ten.lcyl X (K u)) (fun z => (p z).mark (c z) X) ε := by
  obtain ⟨δ,hd,he'⟩ := slack (S.mass X) ε he
  filter_upwards [lo δ hd, h.sound w] with u hu ss
  filter_upwards [hu.2, ss] with i hi s
  obtain ⟨b,bi,be,bh⟩ := hi
  have hm := P.H.lcyl X hu.1
  refine ⟨hm, _, bi.mul_const (S.mass X), ?_, ?_⟩
  · filter_upwards [bh] with z hz
    refine (s.shift hm z ((p z).mark (b z) X) _).trans ?_
    change (p z).tax _ _ _ + _ ≤ _
    rw [(h.good z).tax_lcyl_zero hz, zero_add]
    exact (gap_le_rdist ..).trans ((h.good z).dist_mark ..)
  · rw [integral_mul_const, mul_comm]
    exact (mul_le_mul_of_nonneg_left be (S.mass_nonneg X)).trans he'

variable [S.Independent]
  {x : S.pred X} {a : ∀ u, S.pred (X ⊗ₒ T u)}

theorem budget_section (ha : P.Thin x a) (w : NNReal) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ u in atTop, ∀ᶠ i in P.focus u,
      (P.roll w p u i).Budget μ (a u) (fun z => (p z).sp x) ε := by
  obtain ⟨δ,hd,he'⟩ := slack (∫ z, d z ∂μ) ε he
  filter_upwards [ha δ hd, h.lenses] with u hu l
  filter_upwards [hu.2, l] with i hi lens
  refine ⟨hu.1, _, h.i.mul_const δ, Eventually.of_forall (fun z => ?_), ?_⟩
  · refine ((lens z).tax_le (h.good z) _ _ hi).trans ?_
    rw [max_eq_left (h.hd z)]
  · rw [integral_mul_const]
    exact he'

/-- Arrival from generation at sufficiently large widths. -/
theorem arrives (ha : P.Thin x a) (lo : P.Low μ p c K)
    {b : S.pred (X ⊗ₒ T w)}
    (fill : ∀ᶠ u in atTop, S.map (P.rad w u) ⊤ ⊔ K u = ⊤)
    (gen : ∀ᶠ u in atTop,
      S.map (X ◁ₐ P.rad w u) b ≤ a u ⊔ S.ten.lcyl X (K u)) :
    (P.flow w μ p d).Arrives b (fun z => (p z).thru (c z) x) := by
  intro ε he
  rw [eventually_rolls]
  filter_upwards [h.budget_section ha w _ (half_pos he), h.budget_den lo X w _ (half_pos he),
    h.sound w, fill, gen] with u hu hK hs hf hg
  filter_upwards [hu,hK,hs] with i ha hK s
  have bound := ha.sup s hK
  rw [add_halves] at bound
  refine ⟨_, ?_, ?_, bound⟩
  · replace hf := congrArg (S.ten.lcyl X) hf
    rw [TensorPP.lcyl_sup, TensorPP.lcyl_map, TensorPP.lcyl_top, TensorPP.lcyl_top] at hf
    exact top_unique (hf.ge.trans (sup_le_sup le_rfl le_sup_right))
  · exact le_trans (gap_nonpos.mpr ((S.map_le_iff ..).mp hg)) he.le

end Open

end Path
end Focus
end OAI.NumberTheory.Langlands.FundamentalCurve
