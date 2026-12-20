module

public import OAI.NumberTheory.BSD.RADCOM.C08.Core.Internal
import OAI.NumberTheory.BSD.RADCOM.C08.Core.ActionBasic
import OAI.NumberTheory.BSD.RADCOM.C08.Core.AtlasAPI
import OAI.NumberTheory.BSD.RADCOM.C08.Core.Action
import OAI.NumberTheory.BSD.RADCOM.ST.ZFacts
import OAI.NumberTheory.BSD.RADCOM.ST.Germ

/-!
# Collapse criterion & agreement for thin profiles
-/

set_option maxHeartbeats 60000
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.HeckeWeil.AR Filter Topology

namespace Rotor
open Atlas

variable {W : Coh} {G : QGroup} {R : Rotor W G} [R.Atlas]
variable {A B : W.C.Ob} {X Y : W.G.Cut} {x y : ℝ → W.G.Cut}

omit [R.Atlas] in
lemma Collapse.seq (hx : R.Collapse A x X) : W.VisibleSeq A x := hx.visible

lemma collapse_tr [R.action.Basic] (h : R.action.Core A X) :
    R.Collapse A (fun n => R.action.tr A X (Z.tau (-n))) X := by
  have v : W.VisibleSeq A (fun n => R.action.tr A X (Z.tau (-n))) :=
    fun _ => (h.tr _).visible
  refine ⟨v, h.visible, fun g hg => ?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hd, hm⟩ := Family.matching h.orbit _ (half_pos hε)
  filter_upwards [Ioc_mem_nhdsGT hd] with b hb
  specialize hm g 1 b hb.1 (by rw [Z.R_one, mul_one]; exact hb.2)
  simp only [h.tr_one, hg, inv_one, one_mul, miss] at hm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (leak_nonneg g hb.1 v h.visible.seq) hb.1.le),
    div_lt_iff₀ hb.1]
  linarith only [hm, leak_nonneg g hb.1 h.visible.seq v, mul_pos hε hb.1]

lemma collapse_cyl [W.Core] [R.Passage] (hx : R.Collapse A x X) (hy : R.Collapse B y Y) :
    R.Collapse (A * B) (cylSeq W A B x y) (W.cyl A B X Y) := by
  have v := hx.seq.cyl hy.seq
  have v' := hx.target.seq.cyl hy.target.seq
  refine ⟨v, v' 0, fun g hg => ?_⟩
  have h := ((hx.leak g hg).const_mul (W.r B)).add ((hy.leak g hg).const_mul (W.r A))
  rw [mul_zero, mul_zero, add_zero] at h
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [self_mem_nhdsWithin] with b hb
    exact div_nonneg (leak_nonneg g hb v v') (le_of_lt hb)
  · filter_upwards [self_mem_nhdsWithin] with b hb
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right
      (leak_cyl_le g hb hx.seq hy.seq hx.target.seq hy.target.seq) (le_of_lt hb)

lemma collapse_gap_le [R.Law] [R.Audit] {ε : ℝ} (hy : R.Collapse A y Y) (h : W.Visible A X)
    (hle : ∀ᶠ n in atTop, gap X (y n) ≤ ε) : gap X Y ≤ ε := by
  obtain ⟨g, -, hg⟩ := (Law.haar (R:=R)).exists_germ (Ultrafilter.of_le atTop) 1
  rw [← sub_nonpos]
  apply ge_of_tendsto (hy.leak g hg)
  filter_upwards [self_mem_nhdsWithin] with b hb
  change 0 < b at hb
  rw [le_div_iff₀' hb, mul_sub, ← gap_pin_const g hb h hy.target,
    ← gap_pin g hb hy.seq hy.target.seq, sub_le_iff_le_add']
  exact (gap_triangle _ (pin g b A y) _).trans <| add_le_add
    ((gap_pin_le g hb h.seq hy.seq).trans <| mul_le_mul_of_nonneg_left
      (le_of_tendsto (h.seq.tendsto_ugap hy.seq g.U) (hle.filter_mono g.U_le)) hb.le) le_rfl

variable [R.action.Basic]

lemma agree_len (hy : R.action.Core A Y) (hx : W.Visible A X) (F P) :
    R.Agree A F P X Y (len X) := by
  refine ⟨hx, hy, Cut.len_nonneg _, fun g u b _ _ hb _ => ?_⟩
  rw [← gap_pin g hb hx.seq (fun _ => (hy.tr _).visible), ← len_pin_const g hb hx, gap_eq]
  exact sub_le_self _ (len_nonneg _)

lemma agree_thin (h : R.action.Core A Y) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ ⦃z y : Z G⦄ ⦃X : W.G.Cut⦄ ⦃F P : Profile G⦄,
        W.Visible A X → X ≤ R.action.tr A Y z →
        F.ThinAt z δ → P.ThinAt y δ →
        R.Agree A F P X (R.action.tr A Y y) ε := by
  have h3 : 0 < ε / 3 := by positivity
  obtain ⟨r, hr, hr'⟩ := Family.matching h.orbit _ h3
  obtain ⟨s, hs, hs'⟩ := Metric.uniformContinuous_iff.mp h.uniformContinuous _ h3
  refine ⟨min (r/2) (s/2), lt_min (half_pos hr) (half_pos hs), ?_⟩
  intro z y X F P hx le f p
  refine ⟨hx, h.tr y, hε.le, fun g u b hP hF hb hf => ?_⟩
  let hi a (_ : ℝ) := R.action.tr A Y a
  let lo a n := R.action.tr A Y (a * Z.tau (-n))
  have vh a : W.VisibleSeq A (hi a) := (h.tr a).visible.seq
  have vl a : W.VisibleSeq A (lo a) := fun n => (h.tr _).visible
  simp only [h.tr_tr]
  rw [← gap_pin g hb hx.seq (vl y)]
  refine (gap_mono_left (pin_mono g hb hx.seq (vh z) (fun _ => le)) _).trans ?_
  apply (gap_le_d1 ..).trans
  rw [← dist_eq_d1]
  apply (dist_triangle4 _ (pin g b A (hi (u * g.z))) (pin g b A (lo u)) _).trans
  rw [show b * ε = b * (ε/3) + (ε/3)*b + b * (ε/3) by ring]
  have lt := (min_le_right (r/2) (s/2)).trans_lt (half_lt_self hs)
  refine add_le_add (add_le_add ?_ ?_) ?_
  · refine dist_pin_le_of_bound g hb (vh z) (vh _) (.of_forall fun _ => ?_)
    exact (hs' ((dist_comm ..).trans_le (f.dist_le hF) |>.trans_lt lt)).le
  · rw [dist_pin g hb (vh _) (vl _)]
    specialize hr' g (u * g.z) b hb (by
      rw [mul_comm]
      apply hf.le.trans
      refine mul_le_mul_of_nonneg_left ?_ (Z.R_pos _).le
      linarith only [min_le_left (r/2) (s/2), f.le (u*g.z), p.le u])
    simpa only [mul_inv_cancel_right] using hr'
  · refine dist_pin_le_of_bound g hb (vl u) (vl y) (.of_forall fun _ => ?_)
    exact (hs' ((dist_mul_right ..).trans_le (p.dist_le hP) |>.trans_lt lt)).le

end Rotor

public theorem actionTask : C08.CoreTasks.Action := by
  intro W _ G R _ _ _ _
  have h : R.action.Basic := Rotor.familyBasic
  exact ⟨h, Rotor.cancellation, Rotor.collapse_tr, Rotor.collapse_cyl,
    Rotor.collapse_gap_le, Rotor.agree_len, Rotor.agree_thin⟩

end OAI.NumberTheory.BSD.RADCOM
