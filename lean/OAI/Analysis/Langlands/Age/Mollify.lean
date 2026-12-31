module

public import OAI.Analysis.Langlands.Age.Bumps
import OAI.Analysis.Langlands.Age.Extend
public import OAI.Analysis.Langlands.Age.Atoms
public import OAI.Analysis.Langlands.Age.Fade
public import OAI.NumberTheory.Langlands.UnitaryDualUnit
import OAI.Analysis.Langlands.Age.Note
import OAI.Analysis.Langlands.Age.Playback
import OAI.Analysis.Langlands.Age.Convolve
import OAI.Analysis.Langlands.Age.Tuned.TunedTrig
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectraTrivial
import OAI.NumberTheory.Langlands.LieInstance
import Mathlib.Topology.UrysohnsLemma

/-!
# Approximate identity: finite modes
-/

public section
noncomputable section

open MeasureTheory Filter Multiplicative Set
open scoped Topology

namespace OAI.Analysis.Langlands.Age

open MeasureTheory.Langlands NumberTheory.Langlands
open TimeGroup

variable {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
  [MeasurableSpace G] [BorelSpace G]

variable {f g : Age G}

/-- Sample support in finitely many modes. -/
@[expose] def Short (f : Age G) : Prop :=
  ∃ s : Set (UDual G), s.Finite ∧ ∀ ρ, ρ ∉ s → ∀ t, f.sample ρ t = 0


theorem Scalar.sample_trivial (hf : f.Scalar) {ρ : UDual G} (hr : ρ ≠ 1) (t) :
    f.sample ρ t = 0 := by
  classical
  let g : ℝ → ℝ := fun x => f.sig (ofAdd x, 1)
  have e : f.sig = (g <| ·.1.toAdd) := funext fun z => congrArg (rt z * ·) (hf z)
  have ig : Integrable g := (pitch_preserving.integrable_comp
    ((f.regular.measurable.comp (by fun_prop)).aestronglyMeasurable)).mp
    (e ▸ f.regular.integrable)
  rw [sample,e]
  exact (_root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.sample_scalar ig.ofReal ρ t).trans (ite_eq_right hr)

theorem Scalar.short (hf : f.Scalar) : f.Short :=
  ⟨{1},finite_singleton _,fun _ => hf.sample_trivial⟩

theorem short_tuned {h : ℝ → ℝ} (ih : Integrable h)
    {l : G → ℝ} (hl : Tuned l) (e : ∀ z, f.sig z = h z.1.toAdd * l z.2) : f.Short := by
  let c : C(G,ℂ) := ⟨fun g => l g, Complex.continuous_ofReal.comp hl.continuous⟩
  refine ⟨_,Tuned.fourier_finite c hl.ofReal,fun ρ hr t => ?_⟩
  simp only [sample,e,Complex.ofReal_mul]
  exact (_root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.sample_sep ih.ofReal (integrable_haarProb_continuous hl.continuous).ofReal ρ t).trans
    (smul_eq_zero_of_right _ (show ρ.fourier c = 0 from not_ne_iff.mp hr))

theorem Short.convolve (h : f.Short) (hf : f.Compact) (hg : g.Compact) :
    (f.convolve g).Short := by
  obtain ⟨s,hs,r⟩ := h
  exact ⟨s,hs,fun ρ hr t => by rw [sample_convolve hf hg,r ρ hr,mul_zero]⟩


theorem exists_tuned_kernel {s} (hs : s ∈ 𝓝 (1 : G)) {ε : ℝ} (he : 0 < ε) :
    ∃ l : G → ℝ, Tuned l ∧ 0 ≤ l ∧ (∫ x, l x ∂haarProb G) = 1 ∧
      ∀ x, x ∉ s → l x ≤ ε := by
  obtain ⟨f,hf,e,b⟩ := exists_continuous_zero_one_of_isClosed isOpen_interior.isClosed_compl
    isClosed_singleton
    (disjoint_singleton_right.mpr (not_not.mpr (mem_interior_iff_mem_nhds.mpr hs)))
  let c := ∫ x, f x ∂haarProb G
  have if_ := integrable_haarProb_continuous f.continuous
  have cp : 0 < c := integral_pos_of_integrable_nonneg_nonzero f.continuous if_
    (fun x => (b x).1) (show f 1 ≠ 0 by rw [show f 1 = 1 from e rfl]; exact one_ne_zero)
  obtain ⟨l,hl,h⟩ := exists_tuned_approx f.continuous (half_pos (mul_pos he cp))
  let a x := l x + ε*c/2
  have ha : Tuned a := hl.add (Tuned.const _)
  have fa : ⇑f ≤ a := fun x => by dsimp [a]; linarith [(abs_lt.mp (h x)).1]
  let d := ∫ x, a x ∂haarProb G
  have cd : c ≤ d := integral_mono if_ (integrable_haarProb_continuous ha.continuous) fa
  have dp := cp.trans_le cd
  refine ⟨_,ha.mul (Tuned.const d⁻¹), (fun x => mul_nonneg ((b x).1.trans (fa x)) (by positivity)),
    by rw [integral_mul_const]; exact mul_inv_cancel₀ dp.ne', fun x hx => ?_⟩
  rw [← div_eq_mul_inv, div_le_iff₀ dp]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left cd he.le)
  dsimp [a]
  have hz : f x = 0 := hf (fun hi => hx (interior_subset hi))
  linarith [(abs_lt.mp (h x)).2]

private structure Pulse (f : Age G) : Prop where
  support : f.InPitch (Icc (-1) 1)
  short : f.Short
  pos : 0 ≤ f.sig
  norm : (∫ z, f.sig z ∂kappa G) = 1

private def Tight (s : Set (TimeGroup G)) (ε : ℝ) (f : Age G) : Prop :=
  ∃ u : TimeGroup G → ℝ, Integrable u (kappa G) ∧ 0 ≤ u ∧
    (∫ z, u z ∂kappa G) = ε ∧ ∀ z, z ∉ (s : Set (TimeGroup G)) → f.sig z ≤ u z

private theorem exists_pulse {s} (hs : s ∈ 𝓝 (1 : TimeGroup G)) {ε : ℝ} (he : 0 < ε) :
    ∃ f : Age G, Pulse f ∧ Tight s ε f := by
  obtain ⟨u,hu,v,hv,h⟩ := mem_nhds_prod_iff.mp hs
  obtain ⟨l,hl,lp,ln,lt⟩ := exists_tuned_kernel hv he
  have hood : {x : ℝ | ofAdd x ∈ u} ∩ Icc (-1) 1 ∈ 𝓝 (0 : ℝ) :=
    inter_mem hu (Icc_mem_nhds (by norm_num) zero_lt_one)
  obtain ⟨r,rp,hr⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hood
  have sub : Ioc 0 r ⊆ Metric.closedBall 0 r := by
    rw [Real.closedBall_eq_Icc]
    exact fun x hx => ⟨by linarith [hx.1],by simpa using hx.2⟩
  let q := (Ioc 0 r).indicator fun _ => r⁻¹
  have iq : Integrable q := (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc
  have qp : 0 ≤ q := fun _ => indicator_nonneg (fun _ _ => by positivity) _
  have qn : (∫ t, q t) = 1 := by
    simp [q, integral_indicator measurableSet_Ioc, rp.le, rp.ne']
  obtain ⟨f,ef⟩ := exists_mul_tuned (r⁻¹ • box 0 0 r) hl
  have e (z) : f.sig z = q z.1.toAdd * l z.2 := by
    rw [sig_apply,ef,← mul_assoc,← sig_apply,sig_smul,Pi.smul_apply,sig_box]
    split <;> rename_i hz <;> simp [q,hz]
  refine ⟨f,⟨inPitch_iff_sig.mpr (fun z hz => ?_), short_tuned iq hl e,
    (fun z => (e z).symm ▸ mul_nonneg (qp _) (lp _)), ?_⟩, ?_⟩
  · have ht : z.1.toAdd ∉ Ioc 0 r := fun h => hz (hr (sub h)).2
    simp [e,q,ht]
  · simp_rw [e]
    rw [kappa, integral_prod_mul (fun x => q (toAdd x)) l, ln, mul_one,
      int_mp preserving_toAdd iq.aestronglyMeasurable,qn]
  · refine ⟨fun z => q z.1.toAdd * ε,
      (pitch_preserving.integrable_comp_of_integrable iq).mul_const ε,
      (fun z => mul_nonneg (qp _) he.le), ?_,fun z hz => ?_⟩
    · rw [integral_mul_const, int_mp pitch_preserving iq.aestronglyMeasurable,qn,one_mul]
    · rw [e]
      by_cases ht : z.1.toAdd ∈ Ioc 0 r
      · exact mul_le_mul_of_nonneg_left (lt _ (fun hv => hz (h ⟨(hr (sub ht)).1,hv⟩))) (qp _)
      · simp [q,ht]

private theorem Pulse.compact (h : Pulse f) : f.Compact := ⟨_,h.support⟩

private theorem Pulse.modulus (h : Pulse f) (hg : g.Compact)
    {P : Path G} {B : ℝ} (hm : Modulus g.sig P B) : Modulus (f.convolve g).sig P B := by
  exact modulus_conv_prob h.compact h.pos h.norm hg hm


/-- Our exponential weight on signals. -/
@[expose] def tailwt (z : TimeGroup G) := (barrier G).sig z

theorem tail_pos (z : TimeGroup G) : 0 < tailwt z := by simp [tailwt]; exact Real.exp_pos _

theorem tail_le_one (z : TimeGroup G) : tailwt z ≤ 1 := by simp [tailwt]

@[fun_prop] theorem continuous_tail : Continuous (tailwt (G := G)) := by
  unfold tailwt
  simp only [sig_barrier]
  fun_prop

theorem tail_shift (y z : TimeGroup G) :
    tailwt (y⁻¹*z) ≤ Real.exp |y.1.toAdd| * tailwt z := by
  simpa [tailwt] using env_shift (-y.1.toAdd) z.1.toAdd

theorem abs_le_barrier_iff {C : ℝ} :
    |g| ≤ C • barrier G ↔ ∀ z, |g.sig z| ≤ C * tailwt z := by
  rw [← sig_le_sig,sig_abs,sig_smul]
  exact Iff.rfl

theorem Compact.uniform_move (hg : g.Compact) (cg : Continuous g) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ y in 𝓝 (1 : TimeGroup G), ∀ z,
      |g.sig (y⁻¹*z) - g.sig z| ≤ ε * tailwt z := by
  have cs := (continuous_sig_iff _).mpr cg
  obtain ⟨R,hR⟩ := hg
  let t : Set (TimeGroup G) := {z | |z.1.toAdd| ≤ 1+R}
  have ct : IsCompact t := by
    rw [show t = (show Set (Multiplicative ℝ) from
      (show Set ℝ from Icc (-(1+R)) (1+R))) ×ˢ univ from
      Set.ext fun z => (abs_le (a := z.1.toAdd) (b := 1+R)).trans (and_iff_left (mem_univ z.2)).symm]
    exact (show IsCompact _ from isCompact_Icc).prod isCompact_univ
  have op : IsOpen {p : TimeGroup G × TimeGroup G |
      |g.sig (p.1⁻¹*p.2) - g.sig p.2| < ε * tailwt p.2} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  obtain ⟨u,v,ou,-,iu,iv,h⟩ := generalized_tube_lemma (isCompact_singleton (x := 1)) ct op
    (by rintro ⟨y,z⟩ ⟨rfl : y = 1,_⟩; simpa using mul_pos he (tail_pos z))
  filter_upwards [ou.mem_nhds (iu rfl), continuous_fst.toAdd.abs.continuousAt.eventually
    (gt_mem_nhds (a := 1) (by simp))] with y hy h1 z
  by_cases hz : z ∈ t
  · exact le_of_lt (h (a := (y,z)) ⟨hy,iv hz⟩)
  have hyz : (y⁻¹*z).1.toAdd ∉ Icc (-R) R := fun m => hz (by
    have l := (abs_add_le ..).trans (add_le_add h1.le (abs_le.mpr m))
    simpa [t] using l)
  rw [hR.sig _ hyz,hR.sig _ (fun m => hz ((abs_le.mpr m).trans (by linarith))),
    sub_zero,abs_zero]
  exact (mul_pos he (tail_pos z)).le


theorem Compact.mollifying_seq (hg : g.Compact) :
    ∃ a : ℕ → Age G, (∀ n, (a n).Short ∧ (a n).Compact ∧ Continuous (⇑(a n))) ∧
      Fades (fun n => a n - g) ∧
      (Continuous g → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, |a n - g| ≤ ε • barrier G) := by
  obtain ⟨s,hs⟩ := (𝓝 (1 : TimeGroup G)).exists_antitone_basis
  obtain ⟨e,he,pe,le⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose f hf ht using fun n => exists_pulse (hs.mem n) (pe n)
  let a n := (f n).convolve g
  obtain ⟨C,nc,b⟩ := g.abs_le_barrier
  rw [abs_le_barrier_iff] at b
  let D := C * Real.exp 1 + C
  have nd : 0 ≤ D := by unfold D; positivity
  let small (n : ℕ) (z : TimeGroup G) (δ : ℝ) := ∀ y ∈ s n, (f n).sig y ≠ 0 →
    |g.sig (y⁻¹*z) - g.sig z| ≤ δ * tailwt z
  have rough n z y (hy : (f n).sig y ≠ 0) :
      |g.sig (y⁻¹*z) - g.sig z| ≤ D * tailwt z := by
    unfold D
    rw [add_mul,mul_assoc]
    refine (abs_sub _ _).trans (add_le_add ((b _).trans (mul_le_mul_of_nonneg_left
      ((tail_shift ..).trans ?_) nc)) (b z))
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (abs_le.mpr (not_not.mp (mt ((hf n).support.sig y) hy)))) (tail_pos z).le
  have estimate n z {δ} (hd : 0 ≤ δ) (sm : small n z δ) :
      |(a n - g).sig z| ≤ (δ + e n * D) * tailwt z := by
    obtain ⟨u,iu,nu,eu,h⟩ := ht n
    obtain ⟨B,-,bg⟩ := g.regular.bounded
    have i := (f n).regular.integrable
    rw [sig_sub,Pi.sub_apply,sig_convolve (hf n).compact hg,conv,
      show g.sig z = ∫ y, (f n).sig y * g.sig z ∂kappa G by rw [integral_mul_const,(hf n).norm,one_mul],
      ← integral_sub (conv_integrable i g.regular.measurable bg z) (i.mul_const _)]
    have j := i.mul_const (δ * tailwt z)
    have k := iu.mul_const (D * tailwt z)
    calc
      _ ≤ ∫ y, (f n).sig y * (δ * tailwt z) + u y * (D * tailwt z) ∂kappa G := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le (j.add k) (ae_of_all _ fun y => ?_)
        have py : 0 ≤ (f n).sig y := (hf n).pos y
        have ww := (tail_pos z).le
        have l := mul_nonneg py (mul_nonneg hd ww)
        have m := mul_nonneg (show 0 ≤ u y from nu y) (mul_nonneg nd ww)
        rw [← mul_sub, norm_mul, Real.norm_of_nonneg py]
        by_cases hy : (f n).sig y = 0
        · simpa [hy] using m
        by_cases hm : y ∈ s n
        · exact (mul_le_mul_of_nonneg_left (sm y hm hy) py).trans (le_add_of_nonneg_right m)
        · exact (mul_le_mul (h y hm) (rough n z y hy) (abs_nonneg _) (nu y)).trans
            (le_add_of_nonneg_left l)
      _ = _ := by rw [integral_add j k,integral_mul_const,integral_mul_const,(hf n).norm,eu]; ring

  have fine {ε : ℝ} (ep : 0 < ε) : ∀ᶠ n in atTop, ∀ z, small n z (ε/2) →
      |(a n - g).sig z| < ε * tailwt z := by
    filter_upwards [(le.mul_const D).eventually
      (gt_mem_nhds (show 0 * D < ε/2 by rw [zero_mul]; positivity))] with n hn z sm
    exact (estimate n z (half_pos ep).le sm).trans_lt
      (mul_lt_mul_of_pos_right (by linarith) (tail_pos z))

  refine ⟨a, (fun n => ⟨(hf n).short.convolve (hf n).compact hg,
    (hf n).compact.convolve hg, continuous_convolve (hf n).compact hg⟩),
    ⟨⟨?_,?_⟩,?_⟩,?_⟩
  · refine ⟨(D + e 0 * D) • barrier G, fun n => abs_le_barrier_iff.mpr fun z => ?_⟩
    exact (estimate n z nd (fun y _ => rough n z y)).trans (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (he.antitone (Nat.zero_le _)) nd)) (tail_pos z).le)
  · intro P
    obtain ⟨B,-,h⟩ := g.regular.modulus P
    obtain ⟨L,-,l⟩ := (-g).regular.modulus P
    exact ⟨B+L, fun n => by
      rw [sub_eq_add_neg,sig_add]
      exact ((hf n).modulus hg h).add l (a n).regular.integrable (-g).regular.integrable⟩
  · filter_upwards [g.regular.ae_cont] with z hz
    simp_rw [apply_eq (a _ - g) z]
    suffices t : Tendsto (fun n => (a n - g).sig z) atTop (𝓝 0) by
      simpa only [mul_zero] using t.const_mul (rt z)⁻¹
    refine Metric.tendsto_nhds.mpr fun ε ep => ?_
    have c : Tendsto (fun y => y⁻¹*z) (𝓝 1) (𝓝 z) := by
      simpa using (tendsto_id (x := 𝓝 (1 : TimeGroup G))).inv.mul_const z
    obtain ⟨m,hm⟩ := hs.mem_iff.mp ((hz.tendsto.comp c)
      (Metric.closedBall_mem_nhds _ (mul_pos (half_pos ep) (tail_pos z))))
    filter_upwards [eventually_ge_atTop m, fine ep] with n hn h
    rw [Real.dist_eq, sub_zero]
    refine (h z (fun y hy _ => ?_)).trans_le (mul_le_of_le_one_right ep.le (tail_le_one z))
    rw [← Real.dist_eq]
    exact hm (hs.antitone hn hy)
  · intro cg ε ep
    obtain ⟨m,hm⟩ := hs.mem_iff.mp (hg.uniform_move cg (half_pos ep))
    filter_upwards [eventually_ge_atTop m, fine ep] with n hn h
    exact abs_le_barrier_iff.mpr fun z => (h z (fun _ hy _ => hm (hs.antitone hn hy) z)).le

end OAI.Analysis.Langlands.Age
