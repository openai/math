module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Spectrum.BeamNet
public import OAI.NumberTheory.Langlands.BlochKato.SR.Linearity
public import OAI.NumberTheory.Langlands.BlochKato.SR.FlameConv
import OAI.NumberTheory.Langlands.BlochKato.SR.TailHull

/-!
# Whole-tile directional precision transfer

We apply singular transfer locally, using the strict matrix inequality.
The transfer bound patches, as the desired right hand side is additive.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Analysis.Langlands

open Filter Set _root_.MeasureTheory _root_.Matrix TimeGroup
open scoped Topology Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Spectrum

variable (R : Spectrum ι)

def beamMass (s r m : ℝ) : Age R.G →ₗ[ℝ] ℝ :=
  Real.exp s • Age.V + Real.exp r • Age.H - m • R.ray

lemma beamMass_def (s r m) (f) :
    R.beamMass s r m f = Real.exp s * Age.V f + Real.exp r * Age.H f - m * R.ray f := rfl

lemma beam_cont (s r m) : Continuous (R.beam s r m) :=
  (continuous_const.add (continuous_const.div Age.continuous_u
    (fun z => (Age.u_pos z).ne'))).sub (continuous_const.div Age.continuous_rt
      (fun z => (Age.rt_pos z).ne'))

lemma beam_le {s r m} {f : Age R.G} (hf : 0 ≤ f) {a} (h : ∀ z, f z ≠ 0 → R.beam s r m z ≤ a) :
    R.beamMass s r m f ≤ a * Age.V f := by
  have i := f.integrable_u.const_mul (Real.exp s)
  have j := f.integrable.const_mul (Real.exp r)
  have k := f.regular.integrable.const_mul m
  rw [beamMass_def, Age.V_def, Age.H_def, ray_def]
  simp only [← integral_const_mul]
  rw [← integral_add' i j, ← integral_sub (i.add j) k]
  apply integral_mono ((i.add j).sub k) (f.integrable_u.const_mul a)
  intro z
  simp only [Pi.add_apply, Pi.sub_apply, Age.sig_apply]
  by_cases hz : f z = 0
  · simp [hz]
  have w : Age.rt z ^ 2 = Age.u z := vol_sq _
  have w' := Age.rt_pos z
  convert mul_le_mul_of_nonneg_right (h z hz) (mul_nonneg (Age.u_pos z).le (show 0 ≤ f z from hf z)) using 1
  unfold beam
  rw [← w]
  field_simp

structure Paid (s r m) (P : MainCov ι) (z : R.Time) : Prop where
  range : R.beam s r m z ∈ Ioo 0 1
  gap : (R.net P z - R.beam s r m z • 1).PosDef

lemma Paid.room {s r m P z} (p : R.Paid s r m P z) :
    ∃ a, a < 0 ∧ R.beam s r m z < Real.exp a ∧
      (R.net P z - Real.exp a • 1).PosDef := by
  let v := R.beam s r m z
  have hn := Ink.eventually_posDef
    (show ContinuousAt (fun t : ℝ => R.net P z - t • 1) v from by fun_prop) p.gap
  obtain ⟨t, ht, pn⟩ := (((show ∀ᶠ t in 𝓝[>] v, t ∈ Ioo v 1 from Ioo_mem_nhdsGT p.range.2).and
    (hn.filter_mono nhdsWithin_le_nhds))).exists
  have pos := p.range.1.trans ht.1
  refine ⟨Real.log t, Real.log_neg pos ht.2, ?_⟩
  rw [Real.exp_log pos]
  refine ⟨ht.1, pn (?_)⟩
  have g : (R.net P z - v • 1).IsHermitian := p.gap.1
  simpa using ((g.add (isHermitian_one.smul (show IsSelfAdjoint v from rfl))).sub
    (isHermitian_one.smul (show IsSelfAdjoint t from rfl)))

end Spectrum

variable {R : Spectrum ι}

namespace Study

variable (S : Study R)

def Seen (s r m : ℝ) (P : MainCov ι) (f : Age R.G) : Prop :=
  Upper S.l (fun n => - (S.z n).balance f ((S.z n).view P)) (-(S.slope * R.beamMass s r m f))

lemma seen_zero (s r m P) : S.Seen s r m P 0 := by
  unfold Seen
  simpa [Shot.balance] using (Upper.const (l:=S.l) 0)

lemma seen_add {s r m P f g} (h : S.Seen s r m P f) (k : S.Seen s r m P g) :
    S.Seen s r m P (f+g) := by
  unfold Seen
  convert Upper.add h k using 1
  · ext n
    simp [Shot.balance, inner_add_left]; ring
  · rw [map_add]; ring

variable [Nonempty ι] {s r m : ℝ} {P : MainCov ι}

lemma seen_near (hp : S.Small P) {z} (p : R.Paid s r m P z) :
    ∃ N ∈ 𝓝 z, ∀ f, R.Tile f → (∀ y, f y ≠ 0 → y ∈ N) → S.Seen s r m P f := by
  obtain ⟨a,ha,lt,gap⟩ := p.room R
  obtain ⟨W,hW,h⟩ := S.singular hp ha gap
  refine ⟨W ∩ (R.beam s r m) ⁻¹' Iio (Real.exp a), inter_mem hW
    ((R.beam_cont ..).continuousAt (gt_mem_nhds lt)), ?_⟩
  intro f hf mem
  refine (h f hf (fun y hy => (mem y hy).1)).mono (neg_le_neg ?_)
  rw [(S.line ha ha).1, mul_comm (Age.V _), mul_assoc]
  exact mul_le_mul_of_nonneg_left (R.beam_le hf.nonneg fun y hy => le_of_lt (mem y hy).2)
    S.nn_slope

lemma seen_slide (hp : S.Small P) {a b} (x : Flame R a) (y : Flame R b)
    {K L : Set R.Time} (cK : IsCompact K) (cL : IsCompact L)
    (sa : Function.support (⇑a) ⊆ K) (sb : Function.support (⇑b) ⊆ L)
    (w : ℝ)
    (paid : ∀ u ∈ K, ∀ v ∈ L, R.Paid s r m P (R.shift w * (u*v))) :
    S.Seen s r m P ((a.convolve b).slide w) := by
  refine x.conv_local y cK cL sa sb (fun f => S.Seen s r m P (R.slideMap w f)) ?_ ?_ ?_
  · rw [map_zero]; apply seen_zero
  · intro f g _ _ h k
    rw [map_add]; exact S.seen_add h k
  intro u hu v hv
  obtain ⟨N,hN,h⟩ := S.seen_near hp (paid u hu v hv)
  have cont : ContinuousAt (fun t => R.shift w * (t.1*t.2)) (u,v) := by fun_prop
  obtain ⟨V,hV,W,hW,sub⟩ := mem_nhds_prod_iff.mp (cont hN)
  refine ⟨V,hV,W,hW,?_⟩
  intro f g hf hg sf sg
  refine h _ ((hf.tile hg).slide w) ?_
  intro z hz
  obtain ⟨i,j,hi,hj,e⟩ := hf.yields hg (slide_ne hz)
  rw [show z = R.shift w * (i*j) by rw [← e, mul_inv_cancel_left]]
  exact @sub (i,j) ⟨sf hi, sg hj⟩

end Study
end OAI.NumberTheory.Langlands.BlochKato.SR
