module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut.Banker
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Support with a gamma string
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut

open BSDSpec.Sonar MeasureTheory Filter
open scoped ENNReal Topology ComplexConjugate

variable {δ : ℝ} {m : ℂ → ℝ} {h : Shoal m δ} {F : ℝ → ℝ} {d : ℝ}

open Classical in
def Off (m : ℂ → ℝ) (d : ℝ) : Prop :=
  ∀ z : ℂ, z.re < 0 → m z = if (∃ n : ℕ, z = -(n+1:ℂ)) then d else 0

def logRay (d y : ℝ) := d * Real.log (1 - Real.exp (-y))

private lemma off_sum (h : Shoal m δ) (ho : Off m d) {y : ℝ} (hy : 0 < y) :
    HasSum (fun z => slice m z y - crest m z (phase y)) (logRay d y : ℂ) := by
  have inj : Function.Injective (fun n : ℕ => -(n+1:ℂ)) := by
    intro i j e; simpa using e
  rw [← inj.hasSum_iff]
  · have k := (Real.hasSum_pow_div_log_of_abs_lt_one
      (by simpa [abs_of_pos, Real.exp_pos] : |Real.exp (-y)| < 1)).neg.mul_left d
    rw [neg_neg] at k
    refine (Complex.hasSum_ofReal.mpr k).congr_fun ?_
    intro n
    have e : (-(n+1:ℂ)).re < 0 := by simp; linarith [(n.cast_nonneg : (0:ℝ) ≤ n)]
    rw [Function.comp_apply, crest_phase, _root_.ite_eq_right e.ne, sub_zero, slice,
      ho _ e, _root_.ite_eq_left ⟨n,rfl⟩, ← Real.exp_nat_mul]
    push_cast
    rw [neg_mul, mul_neg, div_neg]
    ring_nf
  · intro z hz
    rw [crest_phase]
    by_cases hm : m z = 0
    · simp [slice_zero hm]
    rcases (h.left z hm).eq_or_lt with e|e
    · simp [e]
    · exact (hm (by
        rw [ho z e, _root_.ite_eq_right]
        rintro ⟨n,rfl⟩
        exact hz ⟨n,rfl⟩)).elim

private lemma off_rib (h : Shoal m δ) (ho : Off m d) {y : ℝ} (hy : 0 < y) :
    HasSum (fun n => ∑ z ∈ h.rib n, (slice m z y - crest m z (phase y))) (logRay d y : ℂ) := by
  refine ((off_sum h ho hy).tsum_fiberwise shell).congr_fun (fun n => ?_)
  rw [tsum_subtype (shell ⁻¹' {n}) (fun z => slice m z y - crest m z (phase y)),
    tsum_eq_sum (s := h.rib n)]
  · exact Finset.sum_congr rfl (fun z hz =>
      (Set.indicator_of_mem (show z ∈ shell ⁻¹' {n} from (h.mem_rib.mp hz).1)
        (fun z => slice m z y - crest m z (phase y))).symm)
  · intro z hz
    by_cases g : z ∈ shell ⁻¹' {n}
    · have e : m z = 0 := by
        by_contra w
        exact hz (h.mem_rib.mpr ⟨g,w⟩)
      rw [Set.indicator_of_mem g, slice_zero e, crest_zero e, sub_self]
    · exact Set.indicator_of_notMem g _

lemma off_ocean (h : Shoal m δ) (ho : Off m d) :
    ∀ᵐ y ∂volume, 0 < y → h.ocean y = Z m (phase y) + logRay d y := by
  obtain ⟨C,b⟩ := h.current zero_lt_one
  filter_upwards [ae_all_iff.mpr (fun a : ℚ =>
    (ae_restrict_iff' measurableSet_Ioc).mp (b.night a).ae)] with y hy py
  obtain ⟨a,ha,ay⟩ := exists_rat_btwn (show y-1 < y by linarith)
  specialize hy a ⟨ay, by linarith⟩
  rw [← Complex.ofReal_inj, h.ocean_cast, Complex.ofReal_add, h.Z_cast]
  apply HasSum.tsum_eq
  refine (hy.add (off_rib h ho py)).congr_fun (fun n => ?_)
  rw [Finset.sum_sub_distrib]
  abel

lemma Banker.support (hf : Banker h F) (hq : Quiet F) (hd : 0 < d) (ho : Off m d) :
    Full (Z m) ∧ ∀ a : ℝ, 0 < a → Full (increment (Z m) a) := by
  let g y := if 0 < y then F y - logRay d y else 0
  let x y := g y - g (-y)
  have pos {y} (hy : 0 < y) : x y = F y - logRay d y := by simp [x,g,hy, hy.not_gt]
  have odd (y) : x (-y) = -x y := by simp [x]
  have hpos {y : ℝ} (hy : 0 < y) : 0 < 1 - Real.exp (-y) := by simpa [sub_pos]
  have cont {a : ℝ} (ha : 0 < a) : ContinuousAt (logRay d) a := by
    unfold logRay; fun_prop (disch := exact (hpos ha).ne')
  have e : ∀ᵐ y ∂volume, 0 < y → Z m (phase y) = x y := by
    filter_upwards [off_ocean h ho, hf.render] with y p q hy
    rw [pos hy, ← q hy, p hy, add_sub_cancel_right]
  have hread : ReadsAt ⊤ x (Z m) := by
    refine h.perfect.congr ?_ ?_
    · have mg : Measurable g :=
        .ite measurableSet_Ioi (hf.meas.sub (by unfold logRay; fun_prop)) measurable_const
      unfold x; fun_prop
    filter_upwards [e, (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae e,
      Measure.ae_ne volume 0] with y ep en ne
    rcases ne.lt_or_gt with hy|hy
    · simpa [phase_neg, Z_odd, odd] using en (neg_pos.mpr hy)
    · exact ep hy
  refine hread.full_of_spike ?_ ?_ odd ?_
  · have q := hq.sub (quiet_of_continuousAt
      ((eventually_gt_atTop 0).mono (fun _ ha => cont ha)))
    intro ε hε
    filter_upwards [eventually_gt_atTop 0, q ε hε] with t ht qt
    filter_upwards [qt, eventually_gt_nhds ht] with u qu hu
    rw [pos ht, pos hu]
    exact qu
  · have tl : Tendsto (logRay d) (𝓝[>] 0) atBot := by
      have e : Tendsto (fun y => 1 - Real.exp (-y)) (𝓝[>] 0) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · simpa [ContinuousWithinAt] using (show Continuous (fun y => 1 - Real.exp (-y)) by
            fun_prop).continuousWithinAt (x := 0) (s := Set.Ioi 0)
        · filter_upwards [self_mem_nhdsWithin] with y hy using hpos hy
      exact (Real.tendsto_log_nhdsGT_zero.comp e).const_mul_atBot hd
    obtain ⟨C,hC⟩ := hf.bdd 1
    refine tendsto_atTop.2 (fun B => ?_)
    filter_upwards [tl.eventually (eventually_le_atBot (-C-B)),
      Ioc_mem_nhdsGT zero_lt_one] with y hy ymem
    rw [pos ymem.1]
    linarith [(abs_le.mp (hC y ⟨ymem.1.le, ymem.2⟩)).1]
  · intro a ha
    obtain ⟨C,hC⟩ := hf.bdd (a+1)
    use C + (‖logRay d a‖+1)
    filter_upwards [Ioc_mem_nhds ha (by linarith : a < a+1),
      (cont ha).norm.eventually (ge_mem_nhds (by linarith : ‖logRay d a‖ < ‖logRay d a‖+1))]
      with y hy g
    rw [pos hy.1]
    exact (abs_sub ..).trans (add_le_add (hC y ⟨hy.1.le,hy.2⟩) g)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut
