module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Drawing
import OAI.NumberTheory.Langlands.WireSys.OfCategory
import OAI.NumberTheory.Langlands.WireSys.RankHom
import Mathlib.MeasureTheory.Integral.Bochner.Set
import OAI.NumberTheory.Langlands.Score.PairLayer
import OAI.NumberTheory.Langlands.RankHomGrid
import OAI.NumberTheory.Langlands.SlabIntegral
import OAI.NumberTheory.Langlands.Degree.HNMean
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree

/-!
# The account

For each cut we apportion degree minus pairing, along the spectator slope
axis. At threshold t we take

* degree intersected with the high part
* minus partial pairing (first moment in the high part of the spectator
  slopes restricted to the cut).
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Hub

open Arith MeasureTheory

variable {O : Arith} (h : Hub O) (P : h.R.Bundle)
  {A : O.B} (p : h.Cut P.gen A)

private def cyl (A : O.B) : RankHom P.Cut (h.obj P A).Cut :=
  (WireSys.ofCategory h.R.G).rankCyl (h.F A)

private def tower (A : O.B) : Score (h.obj P A).Cut :=
  (h.cyl P A).mapScore P.hn

private theorem tower_l1 (A : O.B) : (h.tower P A).L1 :=
  P.degree.hn_l1.mapScore _

private abbrev μ : Measure ℝ :=
  (h.tower P A).cutLaw p

private theorem intμ : Integrable (fun t => t) (h.μ P p) :=
  (h.tower_l1 P A).integrable_cutLaw p

private theorem μ_le :
    h.μ P p ≤ ENNReal.ofReal (Bundle.rank A) • P.slope := by
  apply le_trans ((h.tower P A).cutLaw_le p)
  have e : (h.cyl P A).scale = Bundle.rank A :=
    (Sb.rk_top (h.F A)).trans (h.m.rank_eq _)
  rw [tower, RankHom.law_mapScore, e]

private theorem tower_ge (r : EReal) :
    (h.tower P A).geE r = h.high P A r := by
  induction r with
  | bot => rw [high, Score.geE_bot, Score.geE_bot, AF.sub_top]
  | top => rw [high, Score.geE_top, Score.geE_top, AF.sub_bot]
  | coe => rfl

private theorem cells_eq (s : Slab) : h.cells P s p = (h.μ P p).real s.bin := by
  rw [cells, μ, Score.cutLaw_bin]
  congr 1
  ext r
  rw [tail, tower_ge, inf_comm]

private theorem pair_eq : h.pair P p = ∫ t, t ∂(h.μ P p) := by
  rw [μ, ← Score.pair_ind, (Score.pair_ind_by_layer (h.tower_l1 P A) _).2]
  apply integral_congr_ae
  have hn : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff]
  filter_upwards [hn] with t ht
  simp only [le_iff_lt_or_eq, or_iff_left ht]
  rfl

@[expose] public def partialValue (r : EReal) : ℝ :=
  (h.d P (p ⊓ h.high P A r)).toReal

private def limitAt (r : EReal) : ℝ :=
  h.partialValue P p r - ∫ t in Slab.upper r, t ∂(h.μ P p)

private theorem diff_limit (s : Slab) :
    s.diff (h.limitAt P p) = s.diff (h.partialValue P p) - ∫ t in s.bin, t ∂(h.μ P p) := by
  rw [s.integral_bin (h.intμ P p)]
  exact sub_sub_sub_comm ..

private theorem total :
    Slab.whole.diff (h.limitAt P p) = (h.d P p).toReal - h.pair P p := by
  rw [diff_limit, Slab.bin_whole, Measure.restrict_univ, ← pair_eq, Slab.diff]
  rw [partialValue, partialValue, high, high, Slab.whole_a, Slab.whole_b,
    Score.geE_bot, Score.geE_top, AF.sub_top, AF.sub_bot, inf_top_eq, inf_bot_eq]
  unfold d
  rw [Bundle.d_bot, EReal.toReal_zero, sub_zero]

private theorem zero (s : Slab) (hs : h.mass P s = 0) :
    s.diff (h.limitAt P p) = 0 := by
  have e := eq_of_le_of_rk_ge (P.hn.geE_antitone s.le) (sub_eq_zero.mp hs).le
  have hz : (h.μ P p).real s.bin = 0 := by
    rw [← cells_eq, cells, Slab.diff, tail, tail, high, high, e, sub_self]
  rw [diff_limit, Measure.restrict_eq_zero.mpr ((measureReal_eq_zero_iff _).mp hz),
    integral_zero_measure, sub_zero, Slab.diff, partialValue, partialValue, high, high, e,
    sub_self]
  exact measure_ne_top _ _

/-- Our account. -/
public def purse : h.Account P where
  reserve q := h.limitAt P q
  total q _ := (h.total P q).ge
  null s hs _ q _ := (h.zero P q s hs).le

@[expose] public def cost (s : Slab) (y : ℝ) : ℝ :=
  ∫ t in s.bin, |t - y| ∂P.slope

private theorem int_slope : Integrable (fun t => t) P.slope := P.degree.hn_l1

private theorem int_abs (y : ℝ) : Integrable (fun t => |t - y|) P.slope :=
  ((h.int_slope P).sub (integrable_const y)).abs

private theorem error (s : Slab) (y : ℝ) :
    y * h.cells P s p - ∫ t in s.bin, t ∂(h.μ P p) ≤ h.cost P s y * Bundle.rank A := by
  let L := ENNReal.ofReal (Bundle.rank A)
  calc
    _ = ∫ t in s.bin, y - t ∂(h.μ P p) := by
        rw [integral_sub (integrable_const y) (h.intμ P p).restrict,
          setIntegral_const, smul_eq_mul, cells_eq, mul_comm y]
    _ ≤ ∫ t in s.bin, |t - y| ∂(h.μ P p) :=
        integral_mono ((integrable_const y).sub (h.intμ P p).restrict)
          ((h.intμ P p).restrict.sub (integrable_const y)).abs
          (fun t => (le_abs_self (y-t)).trans (abs_sub_comm y t).le)
    _ ≤ ∫ t in s.bin, |t - y| ∂(L • P.slope) :=
        integral_mono_measure (Measure.restrict_mono le_rfl (h.μ_le P p))
          (.of_forall fun _ => abs_nonneg _)
          ((h.int_abs P y).smul_measure ENNReal.ofReal_ne_top).restrict
    _ = _ := by
        unfold L
        rw [Measure.restrict_smul, integral_smul_measure, smul_eq_mul,
          ENNReal.toReal_ofReal (show 0 ≤ Bundle.rank A from O.rank_nonneg _), cost, mul_comm]

public theorem purse_bound (s : Slab) (y : ℝ) :
    s.diff ((h.purse P).reserve p) - h.cost P s y * Bundle.rank A ≤
      s.diff (h.partialValue P p) - y * h.cells P s p := by
  change s.diff (h.limitAt P p) - _ ≤ _
  rw [diff_limit, sub_sub]
  exact sub_le_sub_left (by linarith only [h.error P p s y]) _

variable {h P} {I : O.B → Type} {x : Run I} {f : Tile.Sheet h.F I P.gen}

/-- Arbitrary precision from a single-slab construction. -/
public theorem draw_small
    (single : ∀ s y, Draw (h.purse P) x f s (h.cost P s y))
    (s : Slab) (ε : ℝ) (he : 0 < ε) :
    Draw (h.purse P) x f s ε := by
  obtain ⟨a, ha⟩ := Slab.exists_allowance (h.int_slope P) he
  have main (t : Slab) : Draw (h.purse P) x f t (∫ z in t.bin, a.cost z ∂P.slope) := by
    apply a.induction _ _ t
    · exact fun v y hy => (single v y).mono
        (setIntegral_mono_on (h.int_abs P y).integrableOn a.integrable.integrableOn
          v.measurableSet_bin hy)
    · intro u v e hu hv
      rw [Slab.integral_concat u v e a.integrable]
      exact hu.concat hv e
  exact (main s).mono ((setIntegral_le_integral a.integrable (.of_forall a.nonneg)).trans ha)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Hub
