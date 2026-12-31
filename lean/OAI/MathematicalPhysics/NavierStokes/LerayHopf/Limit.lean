module

public import OAI.MathematicalPhysics.NavierStokes.LerayHopf.Common
import OAI.MathematicalPhysics.NavierStokes.LerayHopf.Approximation
import OAI.MathematicalPhysics.NavierStokes.LerayHopf.Forms
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Module.WeakDual


open OAI.Analysis.Fourier.WeightedSobolev OAI.Analysis.HeatKernel OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
open Set Filter _root_.MeasureTheory TopologicalSpace
open scoped ENNReal RealInnerProductSpace Topology

namespace LerayHopf.Limit
open scoped FastVector FastLp FastSob

/-! ## Sequential weak limits in real Hilbert spaces -/

section

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def WeakLimit (u : ℕ → E) (x : E) : Prop :=
  ∀ y, Tendsto (fun n => ⟪u n, y⟫) atTop (𝓝 ⟪x, y⟫)

namespace WeakLimit

variable {u : ℕ → E} {x y : E} {M : ℝ}

lemma of_tendsto (h : Tendsto u atTop (𝓝 x)) : WeakLimit u x :=
  fun _ => h.inner tendsto_const_nhds

lemma unique (hx : WeakLimit u x) (hy : WeakLimit u y) : x = y :=
  ext_inner_right ℝ fun z => tendsto_nhds_unique (hx z) (hy z)

lemma map [CompleteSpace E] [CompleteSpace F] (hx : WeakLimit u x) (L : E →L[ℝ] F) :
    WeakLimit (fun n => L (u n)) (L x) := by
  intro z
  simp_rw [← L.adjoint_inner_right]
  exact hx _

lemma subseq (hx : WeakLimit u x) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    WeakLimit (u ∘ φ) x :=
  fun z => (hx z).comp hφ.tendsto_atTop

lemma tendsto (hx : WeakLimit u x) (h : Tendsto (fun n => ‖u n‖ ^ 2) atTop (𝓝 (‖x‖ ^ 2))) :
    Tendsto u atTop (𝓝 x) := by
  have t := ((h.sub ((hx x).const_mul 2)).add_const (‖x‖ ^ 2)).sqrt
  rw [real_inner_self_eq_norm_sq, show ‖x‖ ^ 2 - 2 *
    ‖x‖ ^ 2 + ‖x‖ ^ 2 = 0 by ring, Real.sqrt_zero] at t
  simp_rw [← norm_sub_sq_real, Real.sqrt_sq (norm_nonneg _)] at t
  exact tendsto_iff_norm_sub_tendsto_zero.mpr t

/-- LSC: an explicit minorant converging to the squared norm of the weak limit. -/
lemma lsc (hx : WeakLimit u x) :
    ∃ g, (∀ n, g n ≤ ‖u n‖ ^ 2) ∧ Tendsto g atTop (𝓝 (‖x‖ ^ 2)) := by
  refine ⟨fun n => 2 * ⟪u n, x⟫ - ‖x‖ ^ 2, fun n => ?_, ?_⟩
  · have h := sq_nonneg ‖u n - x‖
    rw [norm_sub_sq_real] at h
    linarith
  · have t := ((hx x).const_mul 2).sub_const (‖x‖ ^ 2)
    rw [real_inner_self_eq_norm_sq, two_mul, add_sub_cancel_right] at t
    exact t

variable [CompleteSpace E] [SeparableSpace E]

/-- Sequential weak compactness, simultaneously for countably many sequences.
Use Banach–Alaoglu and Riesz representation. -/
lemma pi_subseq {ι : Type*} [Countable ι] {v : ℕ → ι → E} (h : ∀ n i, ‖v n i‖ ≤ M) :
    ∃ φ, StrictMono φ ∧ ∀ i, ∃ x, WeakLimit (fun n => v (φ n) i) x := by
  let K : Set (WeakDual ℝ E) := WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 M
  have hk : IsCompact K := WeakDual.isCompact_closedBall _ _
  have := isCompact_iff_compactSpace.mp hk
  have := WeakDual.metrizable_of_isCompact _ _ _ hk
  let L := InnerProductSpace.toDual ℝ E
  let pts (n : ℕ) (i : ι) : K := ⟨StrongDual.toWeakDual (L (v n i)), by
    change L (v n i) ∈ Metric.closedBall 0 M
    rw [Metric.mem_closedBall, dist_zero_right, L.norm_map]
    exact h n i⟩
  obtain ⟨g, φ, hφ, hg⟩ := CompactSpace.tendsto_subseq pts
  refine ⟨φ, hφ, fun i => ?_⟩
  obtain ⟨x, hx⟩ := L.surjective (WeakDual.toStrongDual (g i).val)
  refine ⟨x, fun z => ?_⟩
  change Tendsto _ _ (𝓝 (L x z))
  rw [hx]
  exact ((WeakDual.eval_continuous z).tendsto _).comp
    ((continuous_subtype_val.tendsto _).comp (tendsto_pi_nhds.mp hg i))

lemma exists_subseq (h : ∀ n, ‖u n‖ ≤ M) :
    ∃ φ, StrictMono φ ∧ ∃ x, WeakLimit (u ∘ φ) x := by
  obtain ⟨φ, hφ, g⟩ := pi_subseq (v := fun n (_ : Unit) => u n) fun n _ => h n
  exact ⟨φ, hφ, g ()⟩

end WeakLimit

/-! ### Weak paths -/

variable {T : Type*} [TopologicalSpace T] [SeparableSpace T] [Nonempty T]

lemma cauchy {f : ℕ → T → ℝ} {t : T} (he : EquicontinuousAt f t)
    (hc : ∀ i, CauchySeq fun n => f n (denseSeq T i)) : CauchySeq fun n => f n t := by
  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  have ev := Metric.equicontinuousAt_iff_right.mp he (ε / 3) (by positivity)
  obtain ⟨-, ⟨i, rfl⟩, hi⟩ := ((mem_closure_iff_frequently.mp
    (denseRange_denseSeq T t)).and_eventually ev).exists
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hc i) (ε / 3) (by positivity)
  refine ⟨N, fun m hm n hn => ?_⟩
  exact (dist_triangle4_right _ _ _ _).trans_lt
    ((add_lt_add (add_lt_add (hi m) (hi n)) (hN m hm n hn)).trans_eq (by ring))

/-- On bounded equicontinuous weak paths, select a weak subsequence on a
countable dense time set. It converges everywhere by equicontinuity. -/
lemma path_subseq [CompleteSpace E] [SeparableSpace E] {M : ℝ} {v : ℕ → T → E}
    (bound : ∀ n t, ‖v n t‖ ≤ M) (equi : ∀ y, Equicontinuous fun n t => ⟪v n t, y⟫) :
    ∃ φ, StrictMono φ ∧ ∃ u : T → E, (∀ t, WeakLimit (fun n => v (φ n) t) (u t)) ∧
      (∀ y, Continuous fun t => ⟪u t, y⟫) := by
  obtain ⟨φ, hφ, h⟩ := WeakLimit.pi_subseq (v := fun n i => v n (denseSeq T i))
    fun _ _ => bound _ _
  have he (y) : Equicontinuous fun n t => ⟪v (φ n) t, y⟫ := (equi y).comp φ
  have hw (t : T) : ∃ x, WeakLimit (fun n => v (φ n) t) x := by
    obtain ⟨ψ, hψ, x, hx⟩ := WeakLimit.exists_subseq (fun n => bound (φ n) t)
    refine ⟨x, fun y => tendsto_nhds_of_cauchySeq_of_subseq
      (cauchy (he y t) ?_) hψ.tendsto_atTop (hx y)⟩
    intro i
    obtain ⟨z, hz⟩ := h i
    exact (hz y).cauchySeq
  choose u hu using hw
  exact ⟨φ, hφ, u, hu, fun y => Tendsto.continuous_of_equicontinuous
    (tendsto_pi_nhds.mpr fun t => hu t y) (he y)⟩

end

/-! ## Time compactness -/

section

/-- Helly selection: choose convergence on rationals; elsewhere the
possible gaps between liminf and limsup are pairwise disjoint. -/
lemma helly {e : ℕ → ℝ → ℝ≥0∞} (h : ∀ n, Antitone (e n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ t ∂volume, ∃ x, Tendsto (fun n => e (φ n) t) atTop (𝓝 x) := by
  obtain ⟨x, φ, hφ, hx⟩ := CompactSpace.tendsto_subseq (fun n (q : ℚ) => e n q)
  let m t := liminf (fun n => e (φ n) t) atTop
  let M t := limsup (fun n => e (φ n) t) atTop
  have split {a b} (hab : a < b) : Disjoint (Ioo (m a) (M a)) (Ioo (m b) (M b)) := by
    obtain ⟨q, ha, hb⟩ := exists_rat_btwn hab
    have c : Tendsto (fun n => e (φ n) q) atTop (𝓝 (x q)) := tendsto_pi_nhds.mp hx q
    have le : M b ≤ m a := calc
      _ ≤ M q := limsup_le_limsup (.of_forall fun _ => h _ hb.le)
      _ = m q := c.limsup_eq.trans c.liminf_eq.symm
      _ ≤ _ := liminf_le_liminf (.of_forall fun _ => h _ ha.le)
    exact disjoint_left.mpr fun y h₁ h₂ => not_lt_of_ge le (h₁.1.trans h₂.2)
  have pair : {t | m t < M t}.PairwiseDisjoint (fun t => Ioo (m t) (M t)) :=
    fun _ _ _ _ ne => ne.lt_or_gt.elim split (fun l => (split l).symm)
  have cnt := pair.countable_of_isOpen (fun _ _ => isOpen_Ioo) (fun _ ht => nonempty_Ioo.mpr ht)
  have ae : ∀ᵐ t ∂volume, ¬ m t < M t := compl_mem_ae_iff.mpr (cnt.measure_zero volume)
  exact ⟨φ, hφ, ae.mono fun t ht =>
    ⟨m t, tendsto_of_le_liminf_of_limsup_le le_rfl (le_of_not_gt ht)⟩⟩

variable {ν : ℝ} {f : H0} {v : ℕ → ℝ → H1}

lemma subseq (hv : Approx ν f v) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Approx ν f (v ∘ φ) where
  init := hv.init.comp hφ.tendsto_atTop
  cont n := hv.cont _
  sol n := hv.sol _
  energy n := hv.energy _
  lipschitz hg := by
    obtain ⟨C, c, h⟩ := hv.lipschitz hg
    exact ⟨C, c, fun _ => h _⟩
  residual hg t ht := (hv.residual hg t ht).comp hφ.tendsto_atTop
  tight t ht ε hε := by
    obtain ⟨R, r, h⟩ := hv.tight t ht ε hε
    exact ⟨R, r, hφ.tendsto_atTop.eventually h⟩

lemma decay (hν : 0 < ν) (hv : Approx ν f v) (n : ℕ) {s t : ℝ}
    (hs : 0 ≤ s) (ht : s ≤ t) :
    ‖toH0 (v n t)‖ ≤ ‖toH0 (v n s)‖ :=
  kinetic_le hν ht (fun _ => gradSq_nonneg _) (hv.energy n hs ht)

lemma bound (hν : 0 < ν) (hv : Approx ν f v) :
    ∃ M, ∀ n t, 0 ≤ t → ‖toH0 (v n t)‖ ≤ M := by
  obtain ⟨M, h⟩ := hv.init.norm.bddAbove_range
  exact ⟨M, fun n _ ht => (decay hν hv n le_rfl ht).trans (h (mem_range_self n))⟩

lemma fixed (hv : Approx ν f v) (n : ℕ) {t} (ht : 0 ≤ t) :
    HartleySpace.leray (toH0 (v n t)) = toH0 (v n t) := by
  rw [← HartleySpace.solenoidal_iff, toH0_coe]
  exact hv.sol n t ht

lemma equi (hν : 0 < ν) (hv : Approx ν f v) (g : H0) :
    Equicontinuous fun n t => ⟪toH0 (v n (max 0 t)), g⟫ := by
  intro t
  refine Metric.equicontinuousAt_iff_right.mpr fun ε hε => ?_
  obtain ⟨M, hb⟩ := bound hν hv
  -- Approximate projected test.
  obtain ⟨φ, hφ, h⟩ := approx_H3 (u := HartleySpace.leray g) (by decide)
    ((HartleySpace.solenoidal_iff _).mpr (HartleySpace.leray_leray g))
  have lim : Tendsto (fun i => M * ‖HartleySpace.leray g - toH0 (φ i)‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero, mul_zero] using
      ((tendsto_const_nhds (x := HartleySpace.leray g)).sub h).norm.const_mul M
  obtain ⟨i, hi⟩ := (lim.eventually (gt_mem_nhds (show 0 < ε / 3 by positivity))).exists
  let a n s := toH0 (v n s)
  have gap (n) {s} (hs : 0 ≤ s) : dist ⟪a n s, g⟫ ⟪a n s, toH0 (φ i)⟫ < ε / 3 := by
    have eq := HartleySpace.inner_leray_real (toH0 (v n s)) g
    rw [fixed hv n hs] at eq
    rw [eq, Real.dist_eq, ← inner_sub_right]
    exact (abs_real_inner_le_norm _ _).trans_lt ((mul_le_mul_of_nonneg_right
      (hb n s hs) (norm_nonneg _)).trans_lt hi)
  obtain ⟨C, -, hC⟩ := hv.lipschitz (hφ i)
  let b n s := ⟪a n s, toH0 (φ i)⟫
  have lip (n) {s r} (hs : 0 ≤ s) (hr : s ≤ r) :
      dist (b n s) (b n r) ≤ C * dist s r := by
    rw [dist_comm s, Real.dist_eq r, abs_of_nonneg (sub_nonneg.mpr hr),
      dist_comm, Real.dist_eq]
    exact hC n s hs r hr
  have c : Continuous (fun r => C * dist (max 0 t) (max 0 r)) := by fun_prop
  filter_upwards [(c.tendsto t).eventually (gt_mem_nhds (a := ε / 3) (by
    rw [dist_self, mul_zero]; positivity))] with r hr n
  have near : dist (b n (max 0 t)) (b n (max 0 r)) < ε / 3 := by
    refine lt_of_le_of_lt ?_ hr
    rcases le_total (max 0 t) (max 0 r) with h | h
    · exact lip n (le_max_left ..) h
    · rw [dist_comm, dist_comm (max ..)]
      exact lip n (le_max_left ..) h
  exact (dist_triangle4_right _ _ _ _).trans_lt
    ((add_lt_add (add_lt_add (gap n (le_max_left ..)) (gap n (le_max_left ..))) near).trans_eq
      (by ring))

/-- Data after subsequence selection. -/
structure Selected (ν : ℝ) (f : H0) (v : ℕ → ℝ → H1) (u : ℝ → H0) : Prop where
  pos : 0 < ν
  approx : Approx ν f v
  weak (t : ℝ) (ht : 0 ≤ t) : WeakLimit (fun n => toH0 (v n t)) (u t)
  cont : ∀ g, ContinuousOn (fun t => ⟪u t, g⟫) (Ici 0)
  energies : ∀ᵐ t ∂(volume.restrict (Ioi 0)), ∃ x,
    Tendsto (fun n => ENNReal.ofReal (‖toH0 (v n t)‖ ^ 2)) atTop (𝓝 x)

lemma select (hν : 0 < ν) (hf : Solenoidal f) : ∃ v u, Selected ν f v u := by
  obtain ⟨v, hv⟩ := LerayHopf.construct hν hf
  obtain ⟨M, hb⟩ := bound hν hv
  obtain ⟨φ, hφ, u, hw, hc⟩ := path_subseq
    (fun n t => hb n _ (le_max_left 0 t)) (equi hν hv)
  obtain ⟨ψ, hψ, he⟩ := helly
    (e := fun n t => ENNReal.ofReal (‖toH0 (v (φ n) (max 0 t))‖ ^ 2))
    (fun n _ _ h => ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (norm_nonneg _)
        (decay hν hv _ (le_max_left ..) (max_le_max le_rfl h)) _))
  have ha := subseq hv (hφ.comp hψ)
  refine ⟨_, u, hν, ha, fun t ht => ?_, fun g => (hc g).continuousOn, ?_⟩
  · have h := (hw t).subseq hψ
    rw [max_eq_right ht] at h
    exact h
  · rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [he] with t h ht
    rw [max_eq_right (le_of_lt ht)] at h
    exact h

variable {u : ℝ → H0}

lemma Selected.init (h : Selected ν f v u) : u 0 = f :=
  (h.weak 0 le_rfl).unique (.of_tendsto h.approx.init)

lemma Selected.sol (h : Selected ν f v u) (t) (ht : 0 ≤ t) : Solenoidal (u t) := by
  have hw := (h.weak t ht).map HartleySpace.leray
  simp_rw [fun n => fixed h.approx n ht] at hw
  exact (HartleySpace.solenoidal_iff _).mpr (hw.unique (h.weak t ht))

end

/-! ## Rellich by heat mollification -/

section

open scoped BoundedContinuousFunction

def inside (R : ℝ) (f : H0) : ℝ :=
  ∫ x in Metric.closedBall 0 R, ‖f x‖ ^ 2

lemma weak_R3 {v : ℕ → R3} {u} (h : WeakLimit v u) :
    Tendsto v atTop (𝓝 u) := by
  let b := stdOrthonormalBasis ℝ R3
  have c (y : R3) : Tendsto (fun n => ⟪y, v n⟫) atTop (𝓝 ⟪y, u⟫) := by
    simp_rw [← real_inner_comm y]
    exact h y
  simpa only [b.sum_repr'] using
    tendsto_finsetSum Finset.univ (fun i _ => (c (b i)).smul (tendsto_const_nhds (x := b i)))

lemma young {δ : ℝ} (hδ : 0 < δ) (f g : R3) :
    ‖f‖ ^ 2 ≤ ‖g‖ ^ 2 + δ * ‖f‖ ^ 2 + δ⁻¹ * ‖g - f‖ ^ 2 := by
  -- |f|² − |g|² ≤ 2|f||g−f|; absorb.
  have h : ‖f‖ - ‖g‖ ≤ ‖g - f‖ := by
    rw [norm_sub_rev]
    exact norm_sub_norm_le _ _
  have h' : ‖f‖ ^ 2 - ‖g‖ ^ 2 ≤ 2 * ‖f‖ * ‖g - f‖ := by
    linarith only [sq_nonneg (‖f‖ - ‖g‖), mul_le_mul_of_nonneg_left h (norm_nonneg f)]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h' hδ.le, sq_nonneg (δ * ‖f‖ - ‖g - f‖)]

lemma heat_inside {f : ℕ → H0} {g : H0} {M t : ℝ}
    (weak : WeakLimit f g) (bound : ∀ n, ‖f n‖ ≤ M) (ht : 0 < t) (R : ℝ) :
    Tendsto (fun n => inside R (HartleySpace.heat t (f n))) atTop
      (𝓝 (inside R (HartleySpace.heat t g))) := by
  let L : H0 →L[ℝ] (R3 →ᵇ R3) := HartleySpace.toBoundedContinuous.comp (smoothTo t)
  have eq (a : H0) : (HartleySpace.heat t a : R3 → R3) = L a := by
    rw [← smoothTo_eq (by decide) ht, toH0_coe]
    exact funext fun x => (HartleySpace.toBoundedContinuous_apply (by decide) _ x).symm
  simp_rw [inside, eq]
  apply tendsto_integral_of_dominated_convergence (fun _ => (‖L‖ * M) ^ 2)
  · exact fun n => ((L (f n)).continuous.norm.pow 2).aestronglyMeasurable
  · exact integrableOn_const (isCompact_closedBall ..).measure_lt_top.ne
  · refine fun n => .of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((BoundedContinuousFunction.norm_coe_le_norm ..).trans
      (L.le_of_opNorm_le_of_le le_rfl (bound n))) 2
  · exact .of_forall fun x =>
      (weak_R3 (weak.map ((BoundedContinuousFunction.evalCLM ℝ x).comp L))).norm.pow 2

lemma split (R) (f : H0) : ‖f‖ ^ 2 = inside R f + tailMass R f := by
  have eq : {x : R3 | R < ‖x‖} = (Metric.closedBall 0 R)ᶜ := by ext; simp
  rw [mass, tailMass, eq]
  exact (integral_add_compl measurableSet_closedBall (mass_integrable f)).symm

lemma inside_le (R) (f : H0) : inside R f ≤ ‖f‖ ^ 2 := by
  rw [split R]
  exact le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)

lemma sub_ae (f g : H0) : (f - g : H0) =ᵐ[volume] fun x => f x - g x := by
  refine (HartleySpace.toL2_ae _).symm.trans ?_
  rw [map_sub]
  exact (Lp.coeFn_sub ..).trans (f.toL2_ae.sub g.toL2_ae)

lemma compare (R) (f g : H0) {δ : ℝ} (hδ : 0 < δ) :
    inside R f ≤ inside R g + δ * ‖f‖ ^ 2 + δ⁻¹ * ‖g - f‖ ^ 2 := by
  refine le_trans (b := inside R g + δ * inside R f + δ⁻¹ * inside R (g - f)) ?_ ?_
  · have h (v : H0) : Integrable (fun x => ‖v x‖ ^ 2) (volume.restrict (Metric.closedBall 0 R)) :=
      (mass_integrable v).integrableOn
    have h₁ := (h f).const_mul δ
    have h₂ := (h (g - f)).const_mul δ⁻¹
    unfold inside
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add' (h g) h₁,
      ← integral_add' ((h g).add h₁) h₂]
    refine integral_mono_ae (h f) (((h g).add h₁).add h₂) (ae_restrict_of_ae ?_)
    filter_upwards [sub_ae g f] with x hx
    simp only [Pi.add_apply, hx]
    exact young hδ _ _
  · gcongr <;> exact inside_le ..

lemma unsmooth (R) (v : H1) {δ M : ℝ} (hδ : 0 < δ) (h : ‖v‖ ≤ M) :
    inside R (toH0 v) ≤ inside R (HartleySpace.heat (δ ^ 2) (toH0 v)) + (2 * M ^ 2) * δ := by
  have err : ‖HartleySpace.heat (δ ^ 2) (toH0 v) - toH0 v‖ ≤ δ * M := by
    have hw : Weight.polynomial 0 ≤ Weight.polynomial 1 := Weight.polynomial_mono (by decide)
    have eq := HartleySpace.heatTo_add (u := .polynomial 0) (sq_nonneg δ) le_rfl (fun _ => le_rfl)
      (fun _ => hw) v
    rw [add_zero, HartleySpace.heatTo_zero hw] at eq
    have est : ‖HartleySpace.heatTo (.polynomial 0) (δ ^ 2) v - toH0 v‖ ≤ Real.sqrt (δ ^ 2) * ‖v‖ :=
      HartleySpace.norm_heatTo_sub_le (.polynomial 0) (sq_nonneg δ) v
    rw [Real.sqrt_sq hδ.le, eq] at est
    exact est.trans (mul_le_mul_of_nonneg_left h hδ.le)
  refine (compare R _ (HartleySpace.heat (δ ^ 2) (toH0 v)) hδ).trans ?_
  calc
    _ ≤ inside R (HartleySpace.heat (δ ^ 2) (toH0 v)) + δ * M ^ 2 + δ⁻¹ * (δ * M) ^ 2 := by
      have := (norm_toH0_le v).trans h
      gcongr
    _ = _ := by field_simp; ring

/-- At fixed time, a tight weakly convergent sequence bounded in H¹
has convergence of L² norms. For the upper bound, tightness reduces to
a ball; compare there to the mollified energies. -/
lemma rellich {v : ℕ → H1} {f : H0} {M : ℝ}
    (weak : WeakLimit (fun n => toH0 (v n)) f)
    (tight : ∀ δ : ℝ, 0 < δ → ∃ R, ∀ᶠ n in atTop, tailMass R (toH0 (v n)) ≤ δ)
    (bound : ∀ n, ‖v n‖ ≤ M) :
    Tendsto (fun n => ‖toH0 (v n)‖ ^ 2) atTop (𝓝 (‖f‖ ^ 2)) := by
  rw [tendsto_order]
  constructor
  · obtain ⟨g, hg, lim⟩ := weak.lsc
    exact fun _ ha => (lim.eventually (lt_mem_nhds ha)).mono fun n h => h.trans_le (hg n)
  intro b hb
  have lim : Tendsto (fun δ => ‖f‖ ^ 2 + (2 * M ^ 2) * δ + δ) (𝓝[>] 0) (𝓝 (‖f‖ ^ 2)) := by
    have c := (show Continuous (fun δ => ‖f‖ ^ 2 + (2 * M ^ 2) * δ + δ) by fun_prop).tendsto 0
    simpa only [mul_zero, add_zero] using c.mono_left nhdsWithin_le_nhds
  obtain ⟨δ, hδ, h⟩ := ((eventually_mem_nhdsWithin).and (lim.eventually (gt_mem_nhds hb))).exists
  change 0 < δ at hδ
  obtain ⟨R, ht⟩ := tight δ hδ
  have c := heat_inside weak (fun n => (norm_toH0_le _).trans (bound n))
    (show 0 < δ ^ 2 by positivity) R
  have bd : inside R (HartleySpace.heat (δ ^ 2) f) ≤ ‖f‖ ^ 2 := (inside_le ..).trans
    (pow_le_pow_left₀ (norm_nonneg _) (HartleySpace.norm_heat_le (sq_nonneg _) f) 2)
  have lt : inside R (HartleySpace.heat (δ ^ 2) f) + (2 * M ^ 2) * δ + δ < b :=
    (add_le_add_left (add_le_add_left bd _) _).trans_lt h
  filter_upwards [ht, ((c.add_const _).add_const _).eventually (gt_mem_nhds lt)] with n hn hn'
  rw [split R]
  exact (add_le_add (unsmooth R _ hδ (bound n)) hn).trans_lt hn'

end

/-! ## At a time where the dissipation liminf is finite -/

def lower (v : ℕ → ℝ → H1) (t : ℝ) : ℝ≥0∞ :=
  liminf (fun n => ENNReal.ofReal (gradSq (v n t))) atTop

section

variable {ν : ℝ} {f : H0} {v : ℕ → ℝ → H1} {u : ℝ → H0}

lemma Selected.slice (h : Selected ν f v u) {t} (ht : 0 ≤ t) (fin : lower v t ≠ ∞)
    {x} (lim : Tendsto (fun n => ENNReal.ofReal (‖toH0 (v n t)‖ ^ 2)) atTop (𝓝 x)) :
    Tendsto (fun n => toH0 (v n t)) atTop (𝓝 (u t)) ∧
    toH0 (liftH1 (u t)) = u t ∧ ENNReal.ofReal (diss (u t)) ≤ lower v t := by
  -- Choose a subsequence attaining the liminf. This gives bounded H¹,
  -- hence identifying our energy limit by Rellich.
  have cl : MapClusterPt (lower v t) atTop (fun n => ENNReal.ofReal (gradSq (v n t))) :=
    MapClusterPt.liminf
  obtain ⟨φ, hφ, hd⟩ := cl.tendsto_subseq
  let z n := v (φ n) t
  have d : Tendsto (fun n => gradSq (z n)) atTop (𝓝 (lower v t).toReal) := by
    simpa only [Function.comp_def, ENNReal.toReal_ofReal (gradSq_nonneg _)]
      using (ENNReal.tendsto_toReal fin).comp hd
  obtain ⟨B, hb⟩ := bound h.pos h.approx
  obtain ⟨C, hc⟩ := d.bddAbove_range
  have b (n) : ‖z n‖ ≤ Real.sqrt (B ^ 2 + C) := by
    apply Real.le_sqrt_of_sq_le
    rw [norm_H1_sq]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hb _ _ ht) 2) (hc (mem_range_self n))
  have wk : WeakLimit (fun n => toH0 (z n)) (u t) := (h.weak t ht).subseq hφ
  have c := rellich wk (fun ε hε => by
    obtain ⟨R, -, hR⟩ := h.approx.tight t ht ε hε
    exact ⟨R, hφ.tendsto_atTop.eventually hR⟩) b
  have eq := tendsto_nhds_unique (lim.comp hφ.tendsto_atTop) (ENNReal.tendsto_ofReal c)
  constructor
  · apply (h.weak t ht).tendsto
    rw [eq] at lim
    simpa only [Function.comp_def, ENNReal.toReal_ofReal (sq_nonneg _)]
      using (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp lim

  -- Weak H¹ subsequence identifies the lift. By lower semicontinuity
  -- and energy convergence it pays at least the limiting field's dissipation.
  obtain ⟨ψ, hψ, g, hg⟩ := WeakLimit.exists_subseq b
  have val := (hg.map toH0).unique (wk.subseq hψ)
  obtain ⟨a, ha, ta⟩ := hg.lsc
  have le : ‖g‖ ^ 2 ≤ ‖u t‖ ^ 2 + (lower v t).toReal :=
    le_of_tendsto_of_tendsto' ta ((c.add d).comp hψ.tendsto_atTop)
      (fun n => (ha n).trans_eq (norm_H1_sq _))
  rw [norm_H1_sq, val] at le
  rw [← val, liftH1_toH0, diss_toH0]
  exact ⟨rfl, (ENNReal.ofReal_le_ofReal (le_of_add_le_add_left le)).trans_eq
    (ENNReal.ofReal_toReal fin)⟩

end

/-! ## Passage to the limit -/

namespace Selected

variable {ν : ℝ} {f : H0} {v : ℕ → ℝ → H1} {u : ℝ → H0}
  (h : Selected ν f v u) {s t : ℝ}

include h

lemma initial : Tendsto (fun n => toH0 (v n 0)) atTop (𝓝 (u 0)) := by
  rw [h.init]
  exact h.approx.init

/-- Given convergence at the start, Fatou bounds the integral of
the dissipation liminf. Also return its finiteness a.e. here. -/
lemma fatou (hs : 0 ≤ s) (ht : s ≤ t)
    (lim : Tendsto (fun n => toH0 (v n s)) atTop (𝓝 (u s))) :
    0 ≤ (‖u s‖ ^ 2 - ‖u t‖ ^ 2) / (2 * ν) ∧
    (∫⁻ r in Ioc s t, lower v r) ≤ ENNReal.ofReal ((‖u s‖ ^ 2 - ‖u t‖ ^ 2) / (2 * ν)) ∧
    ∀ᵐ r ∂(volume.restrict (Ioc s t)), lower v r < ∞ := by
  obtain ⟨a, le, ta⟩ := (h.weak t (hs.trans ht)).lsc
  have bd (n) :
      (∫ r in Ioc s t, gradSq (v n r)) ≤ (‖toH0 (v n s)‖ ^ 2 - a n) / (2 * ν) := by
    rw [le_div_iff₀ (mul_pos (by norm_num) h.pos), mul_comm, le_sub_iff_add_le',
      ← intervalIntegral.integral_of_le ht]
    exact (add_le_add_left (le n) _).trans (h.approx.energy n hs ht)
  have tend := ((lim.norm.pow 2).sub ta).div_const (2 * ν)
  refine ⟨ge_of_tendsto' tend fun n =>
    (integral_nonneg fun r => gradSq_nonneg (v n r)).trans (bd n), ?_⟩
  have int (n) : Integrable (fun r => gradSq (v n r)) (volume.restrict (Ioc s t)) :=
    IntegrableOn.mono_set (((continuous_gradSq.comp_continuousOn (h.approx.cont n)).mono
      (fun _ hr => hs.trans hr.1)).integrableOn_Icc) Ioc_subset_Icc_self
  have meas (n) : AEMeasurable (fun r => ENNReal.ofReal (gradSq (v n r)))
      (volume.restrict (Ioc s t)) := (int n).aemeasurable.ennreal_ofReal
  have m : AEMeasurable (lower v) (volume.restrict (Ioc s t)) := by
    unfold lower
    simp_rw [liminf_eq_iSup_iInf_of_nat]
    exact .iSup fun _ => .iInf fun i => .iInf fun _ => meas i
  refine (fun b => ⟨b, ae_lt_top' m (b.trans_lt ENNReal.ofReal_lt_top).ne⟩) ?_
  rw [← (ENNReal.tendsto_ofReal tend).liminf_eq]
  refine (lintegral_liminf_le' meas).trans (liminf_le_liminf (.of_forall fun n => ?_))
  rw [← ofReal_integral_eq_lintegral_ofReal (int n) (.of_forall fun _ => gradSq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (bd n)

lemma almost :
    ∀ᵐ t ∂(volume.restrict (Ioi 0)),
      Tendsto (fun n => toH0 (v n t)) atTop (𝓝 (u t)) ∧
      toH0 (liftH1 (u t)) = u t ∧ ENNReal.ofReal (diss (u t)) ≤ lower v t := by
  have fin : ∀ᵐ t ∂(volume.restrict (Ioi 0)), lower v t < ∞ := by
    have eq : ⋃ n : ℕ, Ioc (0 : ℝ) n = Ioi 0 :=
      iUnion_Ioc_eq_Ioi_self_iff.mpr fun t _ => exists_nat_ge t
    rw [← eq, ae_restrict_iUnion_iff]
    exact fun n => (h.fatou le_rfl (Nat.cast_nonneg n) h.initial).2.2
  filter_upwards [h.energies, fin, ae_restrict_mem measurableSet_Ioi] with t e ft ht
  obtain ⟨_, lim⟩ := e
  exact h.slice (le_of_lt ht) ft.ne lim

lemma inequality (hs : 0 ≤ s) (ht : s ≤ t)
    (lim : Tendsto (fun n => toH0 (v n s)) atTop (𝓝 (u s))) :
    IntervalIntegrable (fun r => diss (u r)) volume s t ∧
    ‖u t‖ ^ 2 + 2 * ν * (∫ r in s..t, diss (u r)) ≤ ‖u s‖ ^ 2 := by
  obtain ⟨nn, bd, -⟩ := h.fatou hs ht lim
  have sub : Ioc s t ⊆ Ioi 0 := fun _ hr => hs.trans_lt hr.1
  have le : (fun r => ENNReal.ofReal (diss (u r))) ≤ᵐ[volume.restrict (Ioc s t)] lower v :=
    (h.almost.mono fun _ hr => hr.2.2).filter_mono
      (ae_mono (Measure.restrict_mono sub le_rfl))
  have b := (lintegral_mono_ae le).trans bd
  have pos : 0 ≤ᵐ[volume.restrict (Ioc s t)] fun r => diss (u r) :=
    .of_forall fun _ => diss_nonneg _
  have i : Integrable (fun r => diss (u r)) (volume.restrict (Ioc s t)) :=
    ⟨(measurable_diss.comp_aemeasurable ((meas_of_weak h.cont).mono_set
        (sub.trans Ioi_subset_Ici_self)).aemeasurable).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal pos).mpr (b.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr i, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal i pos, ENNReal.ofReal_le_ofReal_iff nn,
    le_div_iff₀ (mul_pos (by norm_num) h.pos), mul_comm, le_sub_iff_add_le'] at b
  rw [intervalIntegral.integral_of_le ht]
  exact b

lemma restart (hs : 0 ≤ s)
    (lim : Tendsto (fun n => toH0 (v n s)) atTop (𝓝 (u s))) :
    CanRestart ν u s :=
  ⟨hs, fun _ ht => (h.inequality hs ht lim).2⟩

/-- Weak right sides pass by dominated convergence now that we have
pointwise strong convergence a.e. -/
lemma integral_limit (φ : H3) (ht : 0 ≤ t) :
    Tendsto (fun n => ∫ s in 0..t, weakRhs ν 1 (toH0 (v n s)) φ) atTop
      (𝓝 (∫ s in 0..t, weakRhs ν 1 (u s) φ)) := by
  obtain ⟨M, hb⟩ := bound h.pos h.approx
  obtain ⟨K, -, hk⟩ := weak_bound ν 1 M
  have c : Continuous (fun x => weakRhs ν 1 x φ) := (weak_cont ν 1).uncurry_right φ
  simp only [intervalIntegral.integral_of_le ht]
  apply tendsto_integral_of_dominated_convergence (fun _ => K * ‖φ‖)
  · intro n
    exact ((c.comp toH0.continuous).comp_continuousOn
      ((h.approx.cont n).mono (fun _ hs => hs.1.le))).aestronglyMeasurable measurableSet_Ioc
  · exact integrableOn_const measure_Ioc_lt_top.ne
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_eq_abs]
    exact hk _ (hb n s hs.1.le) φ
  · exact (h.almost.mono fun s hs => (c.tendsto (u s)).comp hs.1).filter_mono
      (ae_mono (Measure.restrict_mono (fun _ hs => hs.1) le_rfl))

lemma solution : IsSolution ν f u where
  pos := h.pos
  init := h.init
  sol := h.sol
  weak := h.cont
  lifted := h.almost.mono fun _ ht => ht.2.1
  int_diss t ht := (h.inequality le_rfl ht h.initial).1
  energy := h.restart le_rfl h.initial
  ae_restart := by
    filter_upwards [h.almost, ae_restrict_mem measurableSet_Ioi] with t a ht
    exact h.restart (le_of_lt ht) a.1
  pde φ _ _ sol t ht := by
    rw [← h.init]
    exact sub_eq_zero.mp (tendsto_nhds_unique
      (((h.weak t ht _).sub (h.weak 0 le_rfl _)).sub (h.integral_limit φ ht))
      (h.approx.residual sol t ht))

end Selected

/-- Global existence of Leray–Hopf solutions. -/
public theorem _root_.OAI.MathematicalPhysics.NavierStokes.LerayHopf.exists_solution
    {ν : ℝ} (hν : 0 < ν) {f : H0} (hf : Solenoidal f) : ∃ u, IsSolution ν f u := by
  obtain ⟨_, _, h⟩ := select hν hf
  exact ⟨_, h.solution⟩

end LerayHopf.Limit

end

end OAI.MathematicalPhysics.NavierStokes
