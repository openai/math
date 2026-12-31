module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CavityDisplay.Vantage
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalCalculus
public import OAI.Analysis.AsymptoticField.VectorRepresentation
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Exhibit
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import OAI.Analysis.Fourier.RectangularTorus.Lattice
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Shield.Kernel
import OAI.Analysis.AsymptoticField.SequenceGrowth.GrowthTac
import OAI.Analysis.AsymptoticField.VectorRepresentatives
import OAI.Analysis.Calculus.JetBounds.VectorCalculus
import OAI.Analysis.Calculus.JetBounds.CompositionDifference
import OAI.Analysis.Fourier.RectangularTorus.Periodize
import OAI.MathematicalPhysics.NavierStokes.StableCascade.CavityDisplay.Display

/-!
# Slicing and aperture tools

Here `peek` is the actual deleted velocity during activation; we collect
estimates on an individual frame. See also `CavityDisplay` (especially `BoxTheory`
for its construction).

* Comparison to the free Biot–Savart on a sharp slice. For the full
  chamber kernel, convergence within its footprint suffices; for
  `peek` we require clearance at deletion scale as well. (These
  statements double for the sharp replay itself.)
* Aperture reading against a row: an explicit kernel on smooth
  sources, both directly and against a momentum potential.
* Hence price actually through small moments (for vorticity replays).
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Tropical
open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.ProbeEstimates

open Set Filter Topology
open scoped FastVector ContDiff

open Analysis.AsymptoticField

open LayerGeneration PhysicalCascade CavityDisplay _root_.MeasureTheory Metric
open scoped FastCol

/-! ## The aperture and its footprint -/

@[expose] public section

variable [Scale] [p : Params]

abbrev reach : ℝ := Real.exp (p.S 219)
abbrev hole : ℝ := Real.exp (-p.B 350)

abbrev peek (i : ℕ) := fun w : VF => box (cash 218 i) (postRad i) w

abbrev looks (i : ℕ) (x : R3) := ‖x‖ ≤ reachL i / 100

lemma footprint {i x y} (hx : looks i x) (hy : y ∈ reachBall i x) :
    ‖y‖ ≤ 0.39 * reachL i :=
  Display.reach (hx.trans (by linarith only [reach_pos i])) hy

lemma reach_loc [HarmonicTransfer.FarApart]
    {Y : RepresentativeSequence R3} {y} (h : VRep Y y) (hy : ‖y‖ ≤ reach) :
    Ev i, looks i (Y i) := by
  unfold looks
  growth [h.norm_le_exp_iff.mp hy]

/-- The sharp slice is compact and convergence holds through 39%
of the chamber length. -/
structure Slice (w : RepresentativeSequence VF)
    (W : AsymptoticVector3 → AsymptoticVector3) : Prop where
  continuous : Ev i, Continuous (w i)
  matchRep : ∀ ⦃Y y⦄, VRep Y y → (Ev i, ‖Y i‖ ≤ 0.39 * cash 218 i) →
    VRep (fun i => w i (Y i)) (W y)
  support ⦃y⦄ : W y ≠ 0 → ‖y‖ ≤ reach

end

/-! ## Slicing through compact representatives -/

section slicing
variable [Scale]

lemma vzero_iff {Y : RepresentativeSequence R3} : VRep Y 0 ↔ Rapid Y := by
  rw [VRep.iff_represents, map_zero, represents_zero_iff]

lemma vanish_bs [KernelTheory] {L : RepresentativeSequence ℝ} (hp : PolyGrowth L) (hL : Ev i, 0 < L i)
    {Y : RepresentativeSequence R3} {w : RepresentativeSequence VF} (cw : Ev i, Continuous (w i))
    (h : ∀ z : RepresentativeSequence R3, (Ev i, z i ∈ closedBall (Y i) (3 * L i / 8)) →
      VRep (fun i => w i (z i)) 0) :
    VRep (fun i => biotSavart (L i) (w i) (Y i)) 0 := by
  have hm : Ev i, ∃ x ∈ closedBall (Y i) (3 * L i / 8),
      IsMaxOn (fun z => ‖w i z‖) (closedBall (Y i) (3 * L i / 8)) x := by
    internal i
    exact (isCompact_closedBall ..).exists_isMaxOn ⟨_, mem_closedBall_self (by positivity)⟩
      cw.norm.continuousOn
  obtain ⟨x, hx⟩ := holds_exists.mp hm
  have hx0 := vzero_iff.mp (h x (holds_and.mp hx).1)
  have bound : Ev i, ‖biotSavart (L i) (w i) (Y i)‖ ≤
      shellC 3 * newtonC * (3 * L i / 8) * ‖w i (x i)‖ := by
    internal i
    exact norm_biotSavart_seen (by positivity) (.inl ⟨hL, le_rfl⟩) (fun _ hz => hx.2 hz)
  apply vzero_iff.mpr
  growth [hp, hx0, bound]

variable [p : Params] {w : RepresentativeSequence VF} {W : AsymptoticVector3 → AsymptoticVector3}

lemma zone {Y Z : RepresentativeSequence R3} (hl : Ev i, looks i (Y i))
    (hz : Ev i, Z i ∈ reachBall i (Y i)) :
    (∃ z, VRep Z z) ∧ (Ev i, ‖Z i‖ ≤ 0.39 * reachL i) := by
  have he := (hl.and hz).mono fun _ h => footprint h.1 h.2
  exact ⟨VRep.of_poly (by growth [he]), he⟩

public structure Crop (L : ℝ) (w g : VF) : Prop where
  support : Function.support g ⊆ closedBall 0 (L / 5)
  center (x) : ‖x‖ ≤ L / 10 → g x = w x
  norm (x) : ‖g x‖ ≤ ‖w x‖

/-- Choose compact representatives by tapering around `L/5`. -/
public lemma Slice.compact [HarmonicTransfer.FarApart]
    [NearlyInternal.ColKernelTheory] (h : Slice w W) :
    ∃ g : RepresentativeSequence VF, (Ev i, Continuous (g i)) ∧
      (∀ i, Crop (cash 218 i) (w i) (g i)) ∧
      NearlyInternal.Conv.SpatialRepVec g W ∧
      NearlyInternal.Conv.SpatialRepVec (fun i => biotSavart 0 (g i)) (NearlyInternal.cBs W) := by
  let f (i : ℕ) : ContDiffBump (0 : R3) := ⟨reachL i / 10, reachL i / 5,
    by linarith [reach_pos i], by linarith [reach_pos i]⟩
  let g i x := f i x • w i x
  have cg : Ev i, Continuous (g i) :=
    h.continuous.mono fun i hc => (f i).continuous.smul hc
  have cut (i) : Crop (reachL i) (w i) (g i) := by
    constructor
    · refine (Function.support_smul_subset_left (f i) (w i)).trans ?_
      rw [(f i).support_eq]
      exact ball_subset_closedBall
    · intro x hx
      dsimp only [g]
      rw [(f i).one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hx), one_smul]
    · intro x
      rw [show g i x = f i x • w i x from rfl, norm_smul_of_nonneg (f i).nonneg]
      exact mul_le_of_le_one_left (norm_nonneg _) (f i).le_one
  have hs : NearlyInternal.Conv.PolySupport g := by
    refine ⟨p.S 218, holds_of_all fun i => (cut i).support.trans ?_⟩
    change _ ⊆ closedBall 0 (reachL i)
    exact closedBall_subset_closedBall (by linarith [reach_pos i])
  suffices rep : NearlyInternal.Conv.SpatialRepVec g W from
    ⟨g, cg, cut, rep, NearlyInternal.cBs_rep rep hs cg⟩
  intro X y _ hx
  let Y := fun i => WithLp.toLp 2 (X i)
  change VRep (fun i => g i (Y i)) (W y)
  have hy : VRep Y y := hx
  by_cases ha : ‖y‖ ≤ reach
  · have hl := reach_loc hy ha
    unfold looks at hl
    refine (h.matchRep hy ?_).congr ?_
    · exact hl.mono fun i hi => hi.trans (by linarith [reach_pos i])
    · internal i
      exact ((cut i).center _ (by linarith [reach_pos i])).symm
  have h0 : W y = 0 := not_ne_iff.mp fun hn => ha (h.support hn)
  rw [h0, vzero_iff]
  rcases holds_em (fun i => ‖Y i‖ ≤ 0.39 * reachL i) with hb | hb
  · have ht := h.matchRep hy hb
    rw [h0, vzero_iff] at ht
    exact ht.mono (holds_of_all fun i => (cut i).norm _)
  · exact Rapid.of_zero (hb.mono fun i hi => support_subset_closedBall_zero_iff.mp
      (cut i).support (by linarith [reach_pos i]))

variable [HarmonicTransfer.FarApart] [KernelTheory] [NearlyInternal.ColKernelTheory]

public lemma Slicing.whole (h : Slice w W) {Y y} (hy : VRep Y y) (hyl : ‖y‖ ≤ reach) :
    VRep (fun i => biotSavart (reachL i) (w i) (Y i)) (NearlyInternal.cBs W y) := by
  have hl := reach_loc hy hyl
  obtain ⟨g, cg, cut, match_g, free⟩ := h.compact

  -- Error supported where both versions are very small (in our ball).
  have cw := h.continuous
  have err : VRep (fun i => biotSavart (reachL i) (w i - g i) (Y i)) 0 := by
    refine vanish_bs (polyGrowth_scalePower _) (holds_of_all reach_pos) ?_ ?_
    · internal i; exact cw.sub cg
    · intro Z hZ
      obtain ⟨⟨z, hz⟩, hzl⟩ := zone hl hZ
      simpa only [Pi.sub_apply, sub_self] using (h.matchRep hz hzl).sub (match_g trivial hz)
  rw [← zero_add (NearlyInternal.cBs W y)]
  apply (err.add (free trivial hy)).congr
  internal i
  rw [biotSavart_sub cw cg (.inl (reach_pos i)),
    Pi.sub_apply, biotSavart_near (f := g i), sub_add_cancel]
  refine (cut i).support.trans (closedBall_subset_closedBall' ?_)
  rw [dist_zero_left]
  unfold looks at hl
  linarith [reach_pos i]

public lemma Slicing.peek (h : Slice w W) {Y y} (hy : VRep Y y) (hyl : ‖y‖ ≤ reach)
    (clear : ∀ z, ‖z - y‖ ≤ hole → W z = 0) :
    VRep (fun i => peek i (w i) (Y i)) (NearlyInternal.cBs W y) := by
  have near : VRep (fun i => biotSavart (postRad i) (w i) (Y i)) 0 := by
    refine vanish_bs (by growth) (holds_of_all post_pos) h.continuous ?_
    intro Z hZ
    have hb : Ev i, Z i ∈ reachBall i (Y i) := by
      internal i
      exact closedBall_subset_closedBall (by linarith [(usable i).small]) hZ
    obtain ⟨⟨z, hz⟩, hzl⟩ := zone (reach_loc hy hyl) hb
    have hd : ‖z - y‖ ≤ hole := (hz.sub hy).norm_le_exp_iff.mpr (by
      simp only [mem_closedBall, dist_eq_norm] at hZ
      growth [hZ])
    rw [← clear z hd]
    exact h.matchRep hz hzl
  rw [← sub_zero (NearlyInternal.cBs W y)]
  exact (Slicing.whole h hy hyl).sub near

end slicing

/-! ## Kernel rows; testing against momentum potential -/

section
variable [Scale] [p : Params]

structure Row (i : ℕ) (j : Fin 3) (φ : VF) : Prop where
  jet : JetBoundOn 4 1 1 φ univ (big 355 i)
  support : Function.support φ ⊆ reachBall i 0
  read {w : VF} (hw : Continuous w) (x) :
    peek i w x j = ∫ y, dot (w y) (φ (-x + y))
  torus {w : VF} (hw : Continuous w) (hp : IsPer (reachL i) w) (x) :
    peek i w x j =
      ∫ y in perBox (reachL i), dot (w y) (periodize (reachL i) φ (-x + y))

lemma Row.shift {i j φ} (h : Row i j φ) (x) :
    Function.support (fun y => φ (-x + y)) ⊆ reachBall i x := by
  intro y hy
  rw [reachBall, mem_closedBall, dist_eq_norm, sub_eq_add_neg, add_comm]
  exact mem_closedBall_zero_iff.mp (h.support hy)

lemma pane [KernelTheory] [HarmonicTransfer.FarApart] : Ev i, ∀ j, ∃ φ, Row i j φ := by
  have c := newtonKernel_bound.one_le
  filter_upwards [holds_le_scalePower (p.S_pos 220) newtonC, eventually_funded] with i cn _ j
  obtain ⟨φ, support, jet, read⟩ := LocalizedVorticity.Shield.row (post_pos i) (usable i).small j
  exact ⟨φ, fun y hy => (convert_jet (i := i) (jet 4 y hy) (by decide) (by bank [c, cn])).weaken
    (by bank [c, cn]), support, fun hw x => (read hw x).1,
    fun hw hp x => (read hw x).2 hp⟩

public structure Minted (i : ℕ) (x : R3) (j : Fin 3) (φ : VF) : Prop where
  jet : JetBoundOn 1 1 1 φ univ (big 356 i)
  support : Function.support φ ⊆ reachBall i x
  read {u : VF} (hu : ContDiff ℝ 1 u) : peek i (curl u) x j = ∫ y, dot (φ y) (u y)

public lemma Minted.on {i x j φ} (h : Minted i x j φ) {u : VF} (hu : ContDiff ℝ 1 u)
    {s} (hs : reachBall i x ⊆ s) :
    peek i (curl u) x j = ∫ y in s, dot (φ y) (u y) := by
  rw [h.read hu]
  symm
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
  rw [show φ y = 0 from not_not.mp (fun hφ => hy (hs (h.support hφ))), dot_zero_left]

variable [KernelTheory] [HarmonicTransfer.FarApart]

public lemma minted : Ev i, ∀ x j, ∃ φ, Minted i x j φ := by
  have fee : Ev i, 3 * pdCost 1 1 1 * big 355 i ≤ big 356 i := by growth
  filter_upwards [fee, pane] with i hf hp x j
  obtain ⟨φ, h⟩ := hp j
  let f := fun y => φ (-x + y)
  have j2 : JetBoundOn 2 1 1 f univ _ :=
    (h.jet.shift (-x)).order (by decide)
  refine ⟨curl f, (j2.curl zero_lt_one).weaken hf,
    curl_op.support_subset isClosed_closedBall (h.shift x), ?_⟩
  intro u hu
  have hc : HasCompactSupport f := .of_support_subset_isCompact (isCompact_closedBall ..) (h.shift x)
  have sm : ContDiff ℝ 1 f := j2.contDiff.of_le (by decide)
  rw [integral_curl_dot sm hc (fun _ _ => hu.contDiffAt),
    h.read (contDiff_curl hu (k := 0) (by simp)).continuous]
  simp_rw [dot_comm (f _)]
  rfl

end

/-! ## Moment-small vorticity to small velocity -/

section test
variable {L C A : ℝ} {w ψ : VF}

/-- Pay for a torus test. -/
lemma moment_test (h : MomentSmall L w C) (hA : 0 < A) (hp : IsPer L ψ)
    (hj : JetBoundOn 3 1 1 ψ univ A) :
    |∫ y in perBox L, dot (w y) (ψ y)| ≤ A * C := by
  have hscaled : JetBoundOn 3 1 1 (fun y => A⁻¹ • ψ y) univ 1 :=
    (hj.const_smul _).weaken (by simp [abs_of_pos hA, hA.ne'])
  have hh := h _ (hp.comp _) hscaled
  simp only [dot_smul_right, integral_const_mul, abs_mul, abs_inv, abs_of_pos hA] at hh
  exact (inv_mul_le_iff₀ hA).mp hh

lemma torus_price (h : MomentSmall L w C) (hw : Continuous w) (hA : 0 < A)
    (hp : IsPer L ψ) (hj : JetBoundOn 4 1 1 ψ univ A)
    {v : R3 → ℝ} (hv : ∀ x, v x = ∫ y in perBox L, dot (w y) (ψ (-x + y))) :
    (∀ x, |v x| ≤ A * C) ∧
    ∀ x z, |v x - v z| ≤ 4 * A * ‖x - z‖ * C := by
  constructor
  · intro x
    rw [hv]
    exact moment_test h hA (hp.comp_add_left _) ((hj.shift _).order (by decide))
  · intro x z
    by_cases hx : x = z
    · simp [hx]
    have hx' := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
    have hi (a) : IntegrableOn (fun y => dot (w y) (ψ (a + y))) (perBox L) volume := by
      simp_rw [dot_eq_inner]
      exact continuous_integrableOn_perBox L (hw.inner (hj.shift a).contDiff.continuous)
    rw [hv, hv, ← integral_sub (hi _) (hi _)]
    simp_rw [← dot_sub_right]
    apply moment_test h (by positivity) ((hp.comp_add_left _).sub (hp.comp_add_left _))
    convert hj.difference (-x) (-z) using 1
    rw [dist_neg_neg, dist_eq_norm]
    norm_num

public structure Small (w : VF) (C : ℝ) : Prop where
  bound (x) : ‖w x‖ ≤ C
  lip (x y) : ‖w x - w y‖ ≤ C * ‖x - y‖

variable [Scale] [Params]

public lemma moment_price [KernelTheory] [HarmonicTransfer.FarApart] :
    Ev i, ∀ (w : VF), Continuous w → IsPer (cash 218 i) w →
    ∀ {C}, MomentSmall (cash 218 i) w C →
    Small (peek i w) (big 360 i * C) := by
  have fee : Ev i, 12 * big 355 i ≤ big 360 i := by growth
  have row := pane
  internal i
  intro w hw hp C h
  have hC := (abs_nonneg _).trans (h 0 IsPer.zero
    (fun _ _ => JetBoundAt.zero.weaken zero_le_one))
  choose φ hr using row
  have cost j := torus_price h hw (scalePower_pos _ _) (isPer_periodize _ _)
    (JetBoundOn.periodize (hj := (hr j).jet) (reach_pos i) (by linarith [reach_pos i])
      (hr j).support)
    ((hr j).torus hw hp)
  constructor
  · intro x
    refine (norm_le_three_mul _ (fun j => (cost j).1 x)).trans ?_
    rw [← mul_assoc]
    have : 0 < big 355 i := scalePower_pos ..
    exact mul_le_mul_of_nonneg_right (by linarith) hC
  · intro x z
    refine (norm_le_three_mul _ (fun j => (cost j).2 x z)).trans ?_
    calc
      _ = 12 * big 355 i * C * ‖x - z‖ := by ring
      _ ≤ _ := by gcongr

end test

end StableCascade.ProbeEstimates

end

end OAI.MathematicalPhysics.NavierStokes
