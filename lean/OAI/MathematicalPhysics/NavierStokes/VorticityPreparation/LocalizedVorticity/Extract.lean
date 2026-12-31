module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.PackingEstimates
public import OAI.Analysis.DifferentialForms.SolenoidalCutoff.Bog.Theory
import OAI.Analysis.Analytic.BanachSpace.Holo.HolomorphicFamilies
import OAI.Analysis.Calculus.JetBounds.Basic

/-! # Reading a packet

Estimates for extracting the local profile by the solenoidal trim. `Port.localize`
just takes the coordinates; `extract` then applies `trim`.

In particular `Port.sup_extract_sub`: comparison to a model in cell coordinates,
assuming closeness inside and a small model tail outside.
-/

open OAI.Analysis.Analytic.BanachSpace OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.DifferentialForms.SolenoidalCutoff OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LocalizedVorticity

open Set Metric
open scoped FastNormed FastVector

def extractCost : ℝ := 8 * Bog.totalCost + 1

theorem extractCost_le : extractCost ≤ 1e41 := by
  unfold extractCost; linarith [Bog.totalCost_le]

theorem extractCost_one : 1 ≤ extractCost :=
  le_add_of_nonneg_left (mul_nonneg (by norm_num) (zero_le_one.trans Bog.one_le_totalCost))

theorem Sol.trim {f : VF} {r R : ℝ} (h : Sol f) (z : R3) (hr : 0 < r) (hR : r < R) :
    Sol (trim z r R f) where
  smooth := contDiff_iff_contDiffAt.mpr fun x =>
    (Bog.trim_full ℂ z hr hR).smooth le_rfl
      (fun _ _ => h.smooth.contDiffAt) x (mem_univ _)
  div := Bog.trim_solution hr hR
    (fun _ _ => h.smooth.contDiffAt.of_le (by simp))
    (fun _ _ => congrFun h.div _)

namespace Port

variable {R A : ℝ} {f g : VF} (d : Port)

def localize (d : Port) (f : VF) (x : R3) := f (d.center + d.h • x)

theorem localize_sol (hf : Sol f) : Sol (d.localize f) :=
  (hf.comp_add_left _).comp_smul _

theorem localize_cont (hf : Continuous f) : Continuous (d.localize f) :=
  hf.comp (continuous_const.add (continuous_id.const_smul d.h))

theorem extract_eq_trim (R : ℝ) (f : VF) :
    d.extract R f = trim 0 (R / 2) R (d.localize f) := rfl

theorem real_extract_of (hr : RealVF f) : RealVF (d.extract R f) := by
  let v (x) := reVec ℂ (d.localize f x)
  have e : d.localize f = fun x => ofRealVec ℂ (v x) :=
    funext fun _ => (ofRealVec_reVec (hr _)).symm
  rw [extract_eq_trim, e, Bog.trim_ofRealVec]
  exact fun _ => imVec_ofRealVec ..

variable (hR : 0 < R)
include hR

private theorem full :
    Bog.On ℂ (trim (𝕜 := ℂ) 0 (R / 2) R) (closedBall 0 R) univ
      (4 * Bog.totalCost) ((R / 2) / Bog.totalCost) := by
  have h := Bog.trim_full ℂ 0 (half_pos hR) (half_lt_self hR)
  rw [Bog.trimCost_half _ hR, sub_half] at h
  exact h

theorem extract_inside {x : R3} (hx : ‖x‖ ≤ R / 2) :
    d.extract R f x = d.localize f x :=
  Bog.trim_inside (half_pos hR) (half_lt_self hR) (mem_closedBall_zero_iff.mpr hx)

theorem extract_support {x : R3} (hx : R < ‖x‖) : d.extract R f x = 0 :=
  by_contra fun h => hx.not_ge (mem_closedBall_zero_iff.mp
    (Bog.trim_support (half_pos hR) (half_lt_self hR) h))

theorem extract_isPacket (hf : Sol f) : IsPacket R (d.extract R f) where
  toSol := (d.localize_sol hf).trim _ (half_pos hR) (half_lt_self hR)
  supp := fun _ hx => d.extract_support hR hx

-- Open up the definition and elaborate the term separately, to keep
-- def-eq from unfolding `trim` through its formula.
theorem extract_add (hf : Continuous f) (hg : Continuous g) :
    d.extract R (f + g) = d.extract R f + d.extract R g := by
  simp only [extract_eq_trim]
  have h := (eqOn_univ ..).mp
    ((full hR).add (d.localize_cont hf).continuousOn (d.localize_cont hg).continuousOn)
  exact h

theorem extract_smul (hf : Continuous f) (c : ℂ) :
    d.extract R (c • f) = c • d.extract R f := by
  simp only [extract_eq_trim]
  have h := (eqOn_univ ..).mp
    ((full hR).smul c (d.localize_cont hf).continuousOn)
  exact h

theorem extract_sub (hf : Continuous f) (hg : Continuous g) :
    d.extract R (f - g) = d.extract R f - d.extract R g := by
  rw [eq_sub_iff_add_eq, ← d.extract_add hR (hf.sub hg) hg, sub_add_cancel]

theorem sup_extract (hf : Continuous f)
    (hin : ∀ x, ‖x‖ ≤ R → ‖d.localize f x‖ ≤ A) :
    SupLe (d.extract R f) (4 * Bog.totalCost * A) := fun x => by
  rw [extract_eq_trim]
  exact (full hR).norm_le (d.localize_cont hf).continuousOn
    (fun _ hx => hin _ (mem_closedBall_zero_iff.mp hx)) x (mem_univ _)

theorem tail_extract (hf : Continuous f)
    (hin : ∀ x, ‖x‖ ≤ R → R / 2 ≤ ‖x‖ → ‖d.localize f x‖ ≤ A)
    (x : R3) (hx : R / 2 ≤ ‖x‖) :
    ‖d.extract R f x‖ ≤ 4 * Bog.totalCost * A := by
  rw [extract_eq_trim, ← Bog.trimCost_half _ hR]
  have h : Bog.On ℂ (trim (𝕜 := ℂ) 0 (R / 2) R) _ _ _ _ :=
    Bog.trim_tail ℂ 0 (half_pos hR) (half_lt_self hR)
  exact h.norm_le (f := d.localize f)
    (d.localize_cont hf).continuousOn
    (fun _ hy => hin _ (mem_closedBall_zero_iff.mp hy.1)
      (le_of_not_gt fun h => hy.2 (mem_ball_zero_iff.mpr h)))
    x (fun h => hx.not_gt (mem_ball_zero_iff.mp h))

theorem sup_extract_sub (hf : Continuous f)
    (hin : ∀ x, ‖x‖ ≤ R → ‖d.localize f x - g x‖ ≤ A)
    (hout : ∀ x, R / 2 ≤ ‖x‖ → ‖g x‖ ≤ A) :
    SupLe (d.extract R f - g) (extractCost * A) := fun x => by
  rw [Pi.sub_apply]
  rcases le_total ‖x‖ (R / 2) with hx | hx
  · rw [d.extract_inside hR hx]
    have hb := hin _ (hx.trans (half_lt_self hR).le)
    exact hb.trans (le_mul_of_one_le_left ((norm_nonneg _).trans hb) extractCost_one)
  · have hf' (y) (hy : ‖y‖ ≤ R) (hy' : R / 2 ≤ ‖y‖) : ‖d.localize f y‖ ≤ A + A :=
      (norm_le_norm_sub_add _ _).trans (add_le_add (hin y hy) (hout y hy'))
    exact (norm_sub_le _ _).trans
      ((add_le_add (d.tail_extract hR hf hf' x hx) (hout x hx)).trans_eq
        (by unfold extractCost; ring))

end Port

/-! ## Terminal cuts

If a field is small outside a number of well separated cores, then
replacing it by the collection of extracted packets works up to
small error. Conversely, an estimate against a model superposition
with tightly supported profiles gives estimates for each extracted
packet (and also suffices to control the discarded field). We
also give estimates for regularity costs and holomorphic
dependence through extraction.
-/

variable {ι : Type*} {p : Cell} {R : ℝ} {c : ι → R3} {s : Finset ι}

structure Patches (p : Cell) (R : ℝ) (c : ι → R3) (s : Finset ι) : Prop where
  pos : 0 < R
  period : 0 < p.L
  length : 0 < p.h
  fits (i) : i ∈ s → p.Fits (c i) R
  sep (i) : i ∈ s → ∀ j ∈ s, i ≠ j → 2 * (p.h * R) < dist (c i) (c j)

namespace Patches

def stack (p : Cell) (c : ι → R3) (s : Finset ι) (f : ι → VF) : VF :=
  ∑ i ∈ s, p.pack (c i) (f i)

def extract (p : Cell) (R : ℝ) (c : ι → R3) (f : VF) (i : ι) :=
  (p.port (c i)).extract R f

def Tail (p : Cell) (R : ℝ) (c : ι → R3) (s : Finset ι) (f : VF) (ε : ℝ) : Prop :=
  ∀ x ∈ perBox p.L, (∀ i ∈ s, p.h * (R / 2) ≤ dist x (c i)) → ‖f x‖ ≤ ε

theorem stack_per (p : Cell) (c : ι → R3) (s : Finset ι) (g) :
    IsPer p.L (stack p c s g) := by
  intro j x
  simp only [stack, Finset.sum_apply]
  exact Finset.sum_congr rfl fun _ _ => p.pack_per _ _ j x

variable (h : Patches p R c s) {x : R3} {i : ι} {g : ι → VF} {f : VF} {ε : ℝ}
include h

private theorem far (hi : i ∈ s) (hx : ‖x‖ ≤ R) {j}
    (hj : j ∈ s) (hji : j ≠ i) :
    p.h * R < dist (c i + p.h • x) (c j) := by
  have ht := (h.sep i hi j hj hji.symm).trans_le
    (dist_triangle (c i) (c i + p.h • x) (c j))
  rw [dist_comm (c i), Cell.dist_point h.length, two_mul] at ht
  exact lt_of_not_ge fun he => ht.not_ge
    (add_le_add (mul_le_mul_of_nonneg_left hx h.length.le) he)

theorem stack_point (hg : ∀ j ∈ s, Confined R (g j)) (hi : i ∈ s) (hx : ‖x‖ ≤ R) :
    stack p c s g (c i + p.h • x) = g i x := by
  rw [stack, Finset.sum_apply, Finset.sum_eq_single_of_mem i hi,
    (h.fits i hi).pack_point (hg i hi) hx]
  intro j hj hji
  apply (h.fits j hj).pack_eq_zero_box (hg j hj) ((h.fits i hi).point_mem hx)
  exact h.far hi hx hj hji

theorem stack_zero {r} (hr : r ≤ R) (hg : ∀ j ∈ s, Confined r (g j))
    (hx : x ∈ perBox p.L) (far : ∀ i ∈ s, p.h * r < dist x (c i)) :
    stack p c s g x = 0 := by
  rw [stack, Finset.sum_apply]
  exact Finset.sum_eq_zero fun i hi =>
    ((h.fits i hi).mono hr).pack_eq_zero_box (hg i hi) hx (far i hi)

theorem tail_of_model {r} (hr : r < R / 2)
    (hg : ∀ j ∈ s, Confined r (g j))
    (model : SupLe (f - stack p c s g) ε) :
    Tail p R c s f ε := by
  intro x hx far
  have hz := h.stack_zero (hr.trans (half_lt_self h.pos)).le hg hx fun i hi =>
    (mul_lt_mul_of_pos_left hr h.length).trans_le (far i hi)
  simpa only [Pi.sub_apply, hz, sub_zero] using model x

theorem extract_model {r} (hr : r < R / 2) (hf : Continuous f)
    (hg : ∀ j ∈ s, Confined r (g j))
    (model : SupLe (f - stack p c s g) ε) (hi : i ∈ s) :
    SupLe (extract p R c f i - g i) (extractCost * ε) := by
  refine Port.sup_extract_sub _ h.pos hf (fun x hx => ?_) (fun x hx => ?_)
  · rw [← h.stack_point (fun j hj => (hg j hj).mono
      (hr.trans (half_lt_self h.pos)).le) hi hx]
    exact model _
  · rw [hg i hi (hr.trans_le hx), norm_zero]
    exact model.nonneg

theorem extract_error (hf : Continuous f) (hε : 0 ≤ ε)
    (ht : Tail p R c s f ε) (hi : i ∈ s) (hx : ‖x‖ ≤ R) :
    ‖f (c i + p.h • x) - extract p R c f i x‖ ≤ extractCost * ε := by
  let a := (p.port (c i)).localize f
  have bound (y) (hy : ‖y‖ ≤ R) (hy' : R / 2 ≤ ‖y‖) : ‖a y‖ ≤ ε := by
    refine ht (c i + p.h • y) ((h.fits i hi).point_mem hy) (fun j hj => ?_)
    by_cases hji : j = i
    · subst j
      rw [Cell.dist_point h.length]
      exact mul_le_mul_of_nonneg_left hy' h.length.le
    exact (mul_le_mul_of_nonneg_left (half_lt_self h.pos).le h.length.le).trans
      (h.far hi hy hj hji).le
  rw [norm_sub_rev]
  let g (y) := if ‖y‖ ≤ R then a y else 0
  change ‖(p.port (c i)).extract R f x - a x‖ ≤ _
  rw [← show g x = a x from ite_eq_left hx]
  refine (p.port (c i)).sup_extract_sub (g := g) h.pos hf ?_ ?_ x
  · intro y hy
    rw [show g y = _ from ite_eq_left hy, sub_self, norm_zero]
    exact hε
  · intro y hy
    unfold g
    split
    · exact bound y ‹_› hy
    · rwa [norm_zero]

/-- Control of discarded field at a cut. -/
theorem discard (hf : Continuous f) (per : IsPer p.L f) (hε : 0 ≤ ε)
    (ht : Tail p R c s f ε) :
    SupLe (f - stack p c s (extract p R c f)) (extractCost * ε) := by
  have supp (i) (_ : i ∈ s) : Confined R (extract p R c f i) :=
    fun _ hx => Port.extract_support _ h.pos hx
  suffices box : ∀ x ∈ perBox p.L,
      ‖f x - stack p c s (extract p R c f) x‖ ≤ extractCost * ε by
    intro x
    obtain ⟨k, hk⟩ := exists_shift_mem_perBox h.period x
    rw [Pi.sub_apply, ← per.perShift x k, ← (stack_per p c s _).perShift x k]
    exact box _ hk
  intro x hx
  by_cases far : ∀ i ∈ s, p.h * R < dist x (c i)
  · rw [h.stack_zero le_rfl supp hx far, sub_zero]
    refine (ht x hx fun i hi => (mul_le_mul_of_nonneg_left
      (half_lt_self h.pos).le h.length.le).trans (far i hi).le).trans
      (le_mul_of_one_le_left hε extractCost_one)
  push Not at far
  obtain ⟨i, hi, hx'⟩ := far
  rw [← Cell.point_coord h.length (c i) x] at hx' ⊢
  rw [Cell.dist_point h.length, mul_le_mul_iff_right₀ h.length] at hx'
  rw [h.stack_point supp hi hx']
  exact h.extract_error hf hε ht hi hx'

end Patches

/-! ## Holomorphic dependence through extraction -/

section
open Filter
open scoped Topology

/-- Preserving pointwise holomorphy under a sup-bounded linear operation. -/
theorem hol_field_op {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : VF → E)
    (sub : ∀ ⦃f g⦄, Continuous f → Continuous g → T (f - g) = T f - T g)
    (smul : ∀ ⦃f⦄, Continuous f → ∀ a : ℂ, T (a • f) = a • T f)
    {C : ℝ} (bound : ∀ ⦃f A⦄, Continuous f → SupLe f A → ‖T f‖ ≤ C * A)
    {f : ℂ → VF} {U : Set ℂ} {A : ℝ} (hU : IsOpen U)
    (hc : ∀ z ∈ U, Continuous (f z))
    (hb : ∀ z ∈ U, SupLe (f z) A)
    (hd : ∀ x, DifferentiableOn ℂ (fun z => f z x) U) :
    DifferentiableOn ℂ (fun z => T (f z)) U := by
  intro z hz
  obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.mp hU z hz
  let q := slope f z
  let g : VF := fun x => deriv (fun w => f w x) z
  let err (w) := 2 * (2 * A / r) / r * dist w z
  have lim : Tendsto err (𝓝[≠] z) (𝓝 0) := by
    apply Tendsto.mono_left _ nhdsWithin_le_nhds
    have : Tendsto err (𝓝 z) (𝓝 (err z)) := (by unfold err; fun_prop : ContinuousAt err z)
    simpa [err] using this

  have ev : ∀ᶠ w in 𝓝[≠] z, w ∈ U ∧ Continuous (q w) ∧ SupLe (q w - g) (err w) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z hr), self_mem_nhdsWithin]
      with w hw ne
    refine ⟨h hw, ((hc _ (h hw)).sub (hc _ hz)).const_smul _, fun x => ?_⟩
    let v (w) := f w x
    have dv : DifferentiableOn ℂ v (ball z r) := (hd x).mono h
    have est := Holo.dist_dslope_le hr dv (fun _ hy => hb _ (h hy) x) hw
    rw [dslope_of_ne v (show w ≠ z from ne), dslope_same, dist_eq_norm] at est
    exact est
  have cg : Continuous g := by
    have unif : TendstoUniformly q g (𝓝[≠] z) := Metric.tendstoUniformly_iff.mpr fun ε he => by
      filter_upwards [ev, lim.eventually (gt_mem_nhds he)] with w hq he'
      intro x
      rw [dist_comm, dist_eq_norm]
      exact (hq.2.2 x).trans_lt he'
    exact unif.continuous (ev.mono fun _ hw => hw.2.1).frequently

  suffices HasDerivAt (fun w => T (f w)) (T g) z from
    this.differentiableAt.differentiableWithinAt
  rw [hasDerivAt_iff_tendsto_slope, tendsto_iff_dist_tendsto_zero]
  have lim' : Tendsto (fun w => C * err w) (𝓝[≠] z) (𝓝 0) := by
    simpa using lim.const_mul C
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ lim'
  filter_upwards [ev] with w hw
  have eq : slope (fun w => T (f w)) z w = T (q w) := by
    simp only [q, slope_def_module]
    rw [smul ((hc _ hw.1).sub (hc _ hz)), sub (hc _ hw.1) (hc _ hz)]
  rw [eq, dist_eq_norm, ← sub hw.2.1 cg]
  exact bound (hw.2.1.sub cg) hw.2.2

theorem Port.hol_extract (d : Port) (hR : 0 < R)
    {f : ℂ → VF} {U : Set ℂ} {A : ℝ} (hU : IsOpen U)
    (hc : ∀ z ∈ U, Continuous (f z))
    (hb : ∀ z ∈ U, SupLe (f z) A)
    (hd : ∀ x, DifferentiableOn ℂ (fun z => f z x) U)
    (x) : DifferentiableOn ℂ (fun z => d.extract R (f z) x) U :=
  hol_field_op (fun g => d.extract R g x)
    (fun _ _ h h' => congrFun (d.extract_sub hR h h') x)
    (fun _ h a => congrFun (d.extract_smul hR h a) x)
    (fun _ _ h b => d.sup_extract hR h (fun _ _ => b _) x)
    hU hc hb hd

end

/-! ## Regularity costs -/

section

variable {k : ℕ} {σ r A : ℝ} {f : VF}

private theorem dial {a s : ℝ} (ha : 0 < a)
    (hs : a * r ≤ s) (hf : JetBoundOn k σ s f univ A) :
    JetBoundOn k σ r (fun x => f (a • x)) univ A := fun _ _ =>
  (hf.everywhere _).precomp_smul ha.le hs

theorem Cell.Fits.pack_jet {c : R3} (h : p.Fits c R) (hf : Confined R f)
    (hf' : JetBoundOn k σ r f univ A) :
    JetBoundOn k σ (p.h * r) (p.pack c f) univ A := by
  rw [Cell.pack_eq]
  apply JetBoundOn.periodize h.L_pos h.small (h.raw_support hf)
  change JetBoundOn _ _ _ (fun x => f (p.h⁻¹ • (x - c))) _ _
  simp only [sub_eq_neg_add]
  exact (dial (inv_pos.mpr h.h_pos)
    (by rw [inv_mul_cancel_left₀ h.h_pos.ne']) hf').shift _

theorem Port.extract_jet (d : Port) (hh : 0 < d.h) (hR : 0 < R)
    (hσ : 2 ≤ σ) (hr : 0 ≤ r) (small : r ≤ (R / 2) / Bog.totalCost)
    (hf : JetBoundOn k σ (d.h * r) f univ A) :
    JetBoundOn k σ r (d.extract R f) univ (4 * Bog.totalCost * A) := by
  rw [extract_eq_trim]
  have h := Port.full hR
  have loc : JetBoundOn k σ r (d.localize f) univ A :=
    dial hh le_rfl (hf.shift d.center)
  exact h.jetOn hσ hr small (fun _ _ => loc.everywhere _)

private theorem switch {τ} (h : JetBoundOn 1 σ r f univ A) : JetBoundOn 1 τ r f univ A :=
  fun _ hx => ⟨(h _ hx).smooth, by simpa only [jetNorm_one] using (h _ hx).le⟩

/-- A coarse regularity bound for repacking extracted packets.
For convenience we assume the cell size small compared with the
fixed Bogovskiĭ cost. -/
theorem Cell.Fits.repack_jet_one {c : R3}
    (h : p.Fits c R) (hR : 1 ≤ R)
    (hh : p.h ≤ 1) (small : p.h ≤ (1 / 2) / Bog.totalCost)
    (hf : JetBoundOn 1 1 1 f univ A) :
    JetBoundOn 1 1 1 (p.pack c ((p.port c).extract R f)) univ
      ((p.h * p.h)⁻¹ * (4 * Bog.totalCost * A)) := by
  have pos : 0 < R := by positivity
  have b := Bog.one_le_totalCost
  have hs : p.h ≤ (R / 2) / Bog.totalCost := small.trans (by gcongr)
  have m := mul_pos h.h_pos h.h_pos
  have le : p.h * p.h ≤ 1 := ProductBound.le_one hh h.h_pos.le hh
  have he := (p.port c).extract_jet h.h_pos pos (le_refl 2) h.h_pos.le hs (switch (hf.shrink le))
  have hc : Confined R ((p.port c).extract R f) := fun _ hx => Port.extract_support _ pos hx
  generalize (p.port c).extract R f = g at he hc ⊢
  have hj := (h.pack_jet hc he).scale ((one_le_inv₀ m).mpr le)
  rw [inv_mul_cancel₀ m.ne', pow_one] at hj
  exact switch hj

end

end VorticityPreparation.LocalizedVorticity

end

end OAI.MathematicalPhysics.NavierStokes
