module

public import OAI.Analysis.VectorCalculus.ScopedInstances
public import OAI.Analysis.PotentialTheory.BiotSavart.Newton
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalCalculus
public import OAI.Analysis.AsymptoticField.SmoothRepresentative.Euclid

/-! # Biot-Savart on smooth representatives, with a time parameter

Compact support, in a polynomially large ball, allows direct application
of the joint jet estimate.

Time set arbitrary: even the smooth-representation conclusion here
uses only the values and tameness hypotheses.
-/

open OAI.Analysis.AsymptoticField SmoothRepresentative
open OAI.Analysis.Calculus.JetBounds OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.Analysis.PotentialTheory

public section

namespace BiotSavart.NearlyInternal.BiotTransfer

open scoped FastNormed FastVector ContDiff Topology
open Set Metric Function Filter

section Real

variable {f : ℝ → R3 → R3} {d : ℝ}

structure Data (f : ℝ → R3 → R3) (d : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ (uncurry f)
  support : ∀ s, Function.support (f s) ⊆ closedBall 0 d

theorem Data.slice (h : Data f d) (s : ℝ) : ContDiff ℝ ∞ (f s) :=
  h.smooth.comp (contDiff_const.prodMk contDiff_id)

theorem Data.compact (h : Data f d) (s : ℝ) : HasCompactSupport (f s) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) (h.support s)

theorem Data.enlarge (h : Data f d) {D : ℝ} (hD : d ≤ D) : Data f D :=
  ⟨h.smooth, fun s => (h.support s).trans (closedBall_subset_closedBall hD)⟩

private theorem vacuum (h : Data f d) (s : ℝ) {x : R3} (hx : x ∉ closedBall 0 d) :
    uncurry f =ᶠ[𝓝 (s, x)] fun _ => 0 := by
  filter_upwards [continuous_snd.continuousAt
    (isClosed_closedBall.isOpen_compl.mem_nhds hx)] with p hp
  exact not_ne_iff.mp fun n => hp (h.support p.1 n)

variable [KernelTheory]

private noncomputable def cost (d A : ℝ) : ℝ :=
  shellC 3 * newtonC * ((3 * d)^3 / 1) * A

/-- Uniform joint jet estimate with cost controlled by a jet *at some point*.
The time set may be a singleton. -/
private theorem estimate (h : Data f d) (hd : 1 ≤ d) {T : Set ℝ}
    (hT : IsCompact T) (hne : T.Nonempty) (k : ℕ) :
    ∃ p ∈ T ×ˢ closedBall (0 : R3) d, ∀ s ∈ T, ∀ x,
      JetBoundAt k 1 1 (fun p => biotSavart 0 (f p.1) p.2)
        (s, x) (cost d (jetNorm k 1 1 (uncurry f) p)) := by
  have pos := zero_lt_one.trans_le hd
  have reg := h.smooth.of_le (nat_le_infty k)
  have c : Continuous (jetNorm k 1 1 (uncurry f)) :=
    continuous_iff_continuousAt.mpr fun _ => continuousAt_jetNorm_of_contDiffAt reg.contDiffAt
  obtain ⟨p, hp, peak⟩ := (hT.prod (isCompact_closedBall _ _)).exists_isMaxOn
    (hne.prod ⟨_, mem_closedBall_self pos.le⟩) c.continuousOn
  refine ⟨p, hp, fun s hs x => ?_⟩
  have hA y : JetBoundAt k 1 1 (uncurry f) (s, y) (jetNorm k 1 1 (uncurry f) p) := by
    by_cases hy : y ∈ closedBall 0 d
    · exact ⟨reg.contDiffAt, peak ⟨hs, hy⟩⟩
    · exact (JetBoundAt.zero.congr (vacuum h s hy)).weaken (jetNorm_nonneg ..)
  refine (bsKernel_bound.jetNorm_joint_decay zero_lt_one (by norm_num) reg pos
      h.support hA 0 x).weaken ?_
  refine div_le_self ?_ (Real.one_le_rpow (hd.trans (le_add_of_nonneg_right (norm_nonneg x)))
    (by norm_num))
  exact mul_nonneg (mul_nonneg (mul_nonneg shellC_pos.le newtonC_pos.le) (by positivity))
    (hA 0).nonneg

theorem Data.smooth_biotSavart (h : Data f d) :
    ContDiff ℝ ∞ (uncurry fun s => biotSavart 0 (f s)) := by
  refine contDiff_infty.mpr fun k => contDiff_iff_contDiffAt.mpr fun p => ?_
  obtain ⟨_, -, g⟩ := estimate (h.enlarge (le_max_left d 1)) (le_max_right ..)
    isCompact_singleton (singleton_nonempty p.1) k
  exact (g p.1 rfl p.2).1

theorem Data.bounded_biotSavart (h : Data f d) (a b : ℝ) :
    ∃ M, ∀ s ∈ Icc a b, ∀ x, ‖biotSavart 0 (f s) x‖ ≤ M := by
  obtain ⟨_, -, h⟩ := estimate (h.enlarge (le_max_left d 1)) (le_max_right ..)
    (T := uIcc a b) isCompact_uIcc nonempty_uIcc 0
  exact ⟨_, fun s hs x => (h s (Icc_subset_uIcc hs) x).norm_le⟩

end Real

variable [Scale]

private theorem poly_cost {d A : ℕ → ℝ} (hd : PolyGrowth d) (ha : PolyGrowth A) :
    PolyGrowth (fun i => cost (d i) (A i)) := by
  simp only [cost, div_one, pow_succ, pow_zero, one_mul]
  have p := (PolyGrowth.const 3).mul hd
  exact ((PolyGrowth.const (shellC 3 * newtonC)).mul ((p.mul p).mul p)).mul ha

variable {S : Set 𝓡} {f : ℕ → ℝ → R3 → R3}

private theorem tame [KernelTheory]
    (h : TameOn (fun i => uncurry (f i)) (S ×ˢ (univ : Set (CEu 3))))
    {d : ℕ → ℝ} (lb : ∀ i, 1 ≤ d i) (hd : PolyGrowth d)
    (hf : Ev i, Data (f i) (d i)) :
    TameOn (fun i => uncurry fun s => biotSavart 0 (f i s)) (S ×ˢ (univ : Set (CEu 3))) := by
  intro x z hz hx
  refine tameAt_iff_jetAt.mpr fun k => ?_
  obtain ⟨p, hp⟩ := holds_exists.mp (hf.mono fun i hi =>
    estimate hi (lb i) isCompact_singleton (singleton_nonempty (x i).1) k)
  have pp : PolyGrowth (fun i => (p i).2) := hd.mono (hp.mono fun i hi =>
    (mem_closedBall_zero_iff.mp hi.1.2).trans (le_abs_self _))
  obtain ⟨q, rep⟩ := (poly_iff_represents (X := CEu 3)).mp pp
  have rp : Represents p (z.1, q) := (hx.fst.congr (hp.mono fun i hi => Eq.symm hi.1.1)).prod rep
  have tame := h (z := (z.1, q)) ⟨hz.1, trivial⟩ rp
  exact ⟨_, poly_cost hd (tame.jetNorm k), hp.mono fun _ hi => hi.2 _ rfl _⟩

/-- Smooth representation of Biot-Savart, including all derivatives. -/
theorem smooth [KernelTheory] [ColKernelTheory]
    {v : 𝓡 → AsymptoticVector3 → AsymptoticVector3}
    (h : SMRepOn (fun i => uncurry (f i))
      (fun p : 𝓡 × CEu 3 => CEu.ofVc (v p.1 p.2.toVc)) (S ×ˢ univ))
    {a : ℝ} (hf : Ev i, Data (f i) (scalePower a i)) :
    SMRepOn (fun i => uncurry fun s => biotSavart 0 (f i s))
      (fun p : 𝓡 × CEu 3 => CEu.ofVc (cBs (v p.1) p.2.toVc)) (S ×ˢ univ) where
  tameOn := tame h.tameOn (d := fun i => scalePower a i + 1)
    (fun i => le_add_of_nonneg_left (scalePower_pos a i).le)
    ((polyGrowth_scalePower a).add (.const 1))
    (hf.mono fun _ hi => hi.enlarge (le_add_of_nonneg_right zero_le_one))
  repOn := by
    intro x z hz hx
    have slice : Conv.SpatialRepVec (fun i => f i (x i).1) (v z.1) := by
      intro y q _ hy
      exact h.repOn (z := (z.1, CEu.ofVc q)) ⟨hz.1, trivial⟩ (hx.fst.prod (Rep.toEuclid hy))
    have r := cBs_rep slice ⟨a, hf.mono fun _ hi => hi.support _⟩
      (hf.mono fun _ hi => (hi.slice _).continuous)
    exact r (mem_univ _) (Rep.ofEuclid hx.snd)

end BiotSavart.NearlyInternal.BiotTransfer

end

end OAI.Analysis.PotentialTheory
