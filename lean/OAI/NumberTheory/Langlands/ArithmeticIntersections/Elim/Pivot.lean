module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Criterion
public import OAI.NumberTheory.Langlands.WireSys.Correction
public import OAI.NumberTheory.Langlands.SlabIntegral
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Pricing.Rational
import OAI.NumberTheory.Langlands.Degree.DegreeSlice
import OAI.NumberTheory.Langlands.WireSys.Orthogonal
import OAI.NumberTheory.Langlands.Degree.HNMean
import OAI.NumberTheory.Langlands.Score.PairLayer
import OAI.NumberTheory.Langlands.RankHomGrid

/-!
# Accounting for a pivot

Mass, bins and pairing are integrals against the slope law and
its cut versions. For a left cylinder (cut tensored on the left
with the pivot wire), the correction to the grading budget is
governed by discrepancies against pivot references and slope levels.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim

open scoped Ac
open MeasureTheory

variable {C : Ac.{0}} [Tensor C] {S : Symbols C} {I : C → Type}
variable {W : WireSys C} [W.Complete] {A B : C} {T : Trial S I W}

/-- Cylinder estimate with a tilt (on the other factor). -/
theorem Pricing.le_tilt_lcyl (P : Pricing S W) (x : S.sym A) (y : S.sym B)
    (J : CutTilt (W.pred B)) (u : W.pred A) (hu : P.Rational u) :
    W.mass B * (P.degree x u).toReal + (P.tilt y J).total * rk u +
        W.tiltCorrection u J ≤
      (P.tilt (S.tensor y x) (J.refMap (W.ten.cyl A)) (W.ten.lcyl B u)).toReal := by
  let D := P.degree (S.tensor y x)
  have hfin : D (W.ten.lcyl B u) ≠ ⊥ := (hu.lcyl B).ne_bot _
  have h := P.le_lcyl y x u (hu.ne_bot x)
  rw [← (P.degree x).coe_of_ne_bot (hu.ne_bot x), ← (P.degree y).coe_total,
    ← D.coe_of_ne_bot hfin, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at h
  rw [Pricing.tilt, Degree.total_add, CutTilt.total_degree, Pricing.tilt,
    Degree.add_apply, CutTilt.degree_apply, W.bonus_lcyl,
    ← D.coe_of_ne_bot hfin, ← EReal.coe_add, EReal.toReal_coe]
  linarith only [h]

namespace Pivot

variable (p : Pivot T B)

theorem l1 : p.slope.L1 := p.degree.hn_l1

theorem mean : p.slope.mean = p.degree.total := p.degree.mean_hn

theorem mem_ge (t : ℝ) : T.compat.mem (p.slope.ge t) := T.hn_mem _ _ p.uses t

theorem mem_geE (r : EReal) : T.compat.mem (p.slope.geE r) := by
  induction r with
  | bot => exact T.compat.top
  | top => exact T.compat.bot
  | coe t => exact p.mem_ge t

theorem mass_eq (s : Slab) : p.mass s = p.slope.law.real s.bin :=
  (p.slope.law_bin s).symm

theorem mass_nonneg (s : Slab) : 0 ≤ p.mass s := by
  rw [p.mass_eq]
  exact measureReal_nonneg

@[simp] theorem mass_whole : p.mass Slab.whole = W.mass B := by simp [p.mass_eq]

@[simp] theorem mass_concat (s t : Slab) (h) :
    p.mass (s.concat t h) = p.mass s + p.mass t := s.diff_concat ..

/-- Slope tensored with an extra wire. -/
def flag (A : C) : Score (W.pred (B ⊗ₒ A)) :=
  (W.rankCyl A).mapScore p.slope

theorem flag_l1 (A : C) : (p.flag A).L1 := p.l1.mapScore _

@[simp] theorem flag_ge (A : C) (t : ℝ) :
    (p.flag A).ge t = W.ten.cyl A (p.slope.ge t) := rfl

@[simp] theorem flag_geE (A : C) (r : EReal) :
    (p.flag A).geE r = W.ten.cyl A (p.slope.geE r) := by
  induction r <;> simp [W.ten.cyl_top, W.ten.cyl_bot]

theorem flag_law (A : C) :
    (p.flag A).law = ENNReal.ofReal (W.mass A) • p.slope.law :=
  (W.rankCyl A).law_mapScore _

variable (z : W.pred (B ⊗ₒ A))

/-- Slope law inside a cut on the product. -/
abbrev cut : Measure ℝ := (p.flag A).cutLaw z

theorem cut_le :
    p.cut z ≤ ENNReal.ofReal (W.mass A) • p.slope.law := by
  rw [← p.flag_law]
  exact (p.flag A).cutLaw_le z

theorem integrable_cut :
    Integrable (fun x => x) (p.cut z) :=
  (p.flag_l1 A).integrable_cutLaw z

theorem tail_eq (r : EReal) : p.tail z r = (p.cut z).real (Slab.upper r) := by
  rw [tail, cut, Score.cutLaw_upper, p.flag_geE, inf_comm]

theorem bin_eq (s : Slab) : p.bin s z = (p.cut z).real s.bin := by
  simp only [bin, Slab.measureReal_bin, funext (p.tail_eq z)]

@[simp] theorem tail_bot : p.tail z ⊥ = rk z := by simp [p.tail_eq, cut]
@[simp] theorem tail_top : p.tail z ⊤ = 0 := by simp [p.tail_eq]

@[simp] theorem bin_whole : p.bin Slab.whole z = rk z := by simp [bin, Slab.diff]

@[simp] theorem bin_concat (s t : Slab) (h) :
    p.bin (s.concat t h) z = p.bin s z + p.bin t z := s.diff_concat ..

theorem bin_nonneg (s : Slab) : 0 ≤ p.bin s z := by
  rw [p.bin_eq]
  exact measureReal_nonneg

theorem bin_le (s : Slab) : p.bin s z ≤ p.mass s * W.mass A := by
  rw [p.bin_eq, p.mass_eq]
  calc
    _ ≤ (p.flag A).law.real s.bin :=
        ENNReal.toReal_mono (measure_ne_top _ _) ((p.flag A).cutLaw_le z _)
    _ = _ := by
        rw [p.flag_law, Measure.real, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (W.mass_nonneg A), mul_comm]
        rfl

theorem bin_zero (s : Slab) (h : p.mass s = 0) : p.bin s z = 0 := by
  simpa only [h, zero_mul] using (p.bin_le z s).antisymm
    (by rw [h, zero_mul]; exact p.bin_nonneg z s)

theorem pair_eq_flag : p.pair z = (p.flag A).pair (.ind z) := by
  rw [pair, (Score.pair_ind_by_layer (p.flag_l1 A) z).2]
  apply integral_congr_ae
  have hn : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff]
  filter_upwards [hn] with t ht
  simp only [le_iff_lt_or_eq, or_iff_left ht]
  rfl

theorem pair_eq : p.pair z = ∫ t, t ∂(p.cut z) := by
  rw [p.pair_eq_flag, Score.pair_ind]

theorem pair_lcyl (u : W.pred A) :
    p.pair (W.ten.lcyl B u) =
      p.degree.total * rk u + W.flagCorrection u p.slope := by
  rw [p.pair_eq_flag, ← p.mean]
  exact W.pair_lcyl u p.l1

theorem degree_total :
    p.degree.total = (T.price.degree p.label).total + p.tilt.bonus ⊤ := by
  rw [degree, Pricing.tilt, Degree.total_add, CutTilt.total_degree]

theorem cylDegree_toReal (x : S.sym A) (hz : T.price.Rational z) :
    (p.cylDegree x z).toReal = (T.price.degree (S.tensor p.label x) z).toReal +
      (p.tilt.refMap (W.ten.cyl A)).bonus z := by
  rw [cylDegree, Pricing.tilt, Degree.add_apply, CutTilt.degree_apply,
    ← (T.price.degree _).coe_of_ne_bot (hz.ne_bot _), ← EReal.coe_add,
    EReal.toReal_coe, EReal.toReal_coe]

/-- Correction balance. -/
def gain (u : W.pred A) : ℝ :=
  W.tiltCorrection u p.tilt - W.flagCorrection u p.slope

theorem gain_le (x : S.sym A) (u : W.pred A) (hu : T.price.Rational u) :
    W.mass B * (T.price.degree x u).toReal + p.gain u ≤
      (p.cylDegree x (W.ten.lcyl B u)).toReal - p.pair (W.ten.lcyl B u) := by
  rw [gain, p.pair_lcyl, degree, cylDegree]
  linarith only [T.price.le_tilt_lcyl x p.label p.tilt u hu]

theorem Budget.total_lcyl {p : Pivot T B} (d : p.Budget)
    (x : S.sym A) (u : W.pred A) (hu : T.price.Rational u) :
    W.mass B * (T.price.degree x u).toReal + p.gain u ≤
      Slab.whole.diff (d.reserve x (W.ten.lcyl B u)) :=
  (p.gain_le x u hu).trans (d.total _ _ (hu.lcyl B))

/-- Excess graded mass of a cylinder. -/
def excess (u : W.pred A) (s : Slab) : ℝ :=
  p.bin s (W.ten.lcyl B u) - p.mass s * rk u

theorem excess_eq (u : W.pred A) (s : Slab) :
    p.excess u s = s.diff (fun r => W.discrepancy u (p.slope.geE r)) := by
  simp only [excess, bin, tail, W.rk_lcyl_inf_cyl, mass, Slab.diff]
  ring

theorem excess_upper (u : W.pred A) (r : EReal) :
    p.excess u ⟨r, ⊤, le_top⟩ = W.discrepancy u (p.slope.geE r) := by
  simp [p.excess_eq, Slab.diff]

end Pivot
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim
