module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GraphBarrier
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GraphSpeed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.Gauge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeSpeed
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSpaceIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManLinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Proofs: radial support, barriers and HJ gauges

See `Graph.{Speed, Barrier, Gauge}` and `Graph.Horizon`.

# BarrierAPI

We first give a uniform infinitesimal collar estimate by smoothness
of the radial speed. This yields the causal barrier properties via
an integrating factor in weak time tests, on either side of the graph.
Finally we prove rigidity on the graph, by chord tests
detecting drift of the generator labels.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph

set_option autoImplicit false

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix
section
namespace BarrierProof
open _root_.Set _root_.Filter RadGraph
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## Infinitesimal collar estimate -/

lemma lip {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {S : Set E}
    (hS : IsCompact S) (P : E → Prop)
    (hf : ∀ x ∈ S, ContDiffAt ℝ 1 f x ∧ ∀ᶠ y in 𝓝 x, P y) :
    ∃ C > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x ∈ S, ∀ y, dist y x < δ →
      P y ∧ dist (f y) (f x) ≤ C * dist y x := by
  have h : ∃ C : ℝ, ∀ᶠ z in 𝓝 (0 : E) ×ˢ 𝓝ˢ S, P (z.1 + z.2) ∧
      dist (f (z.1 + z.2)) (f z.2) ≤ C * dist (z.1 + z.2) z.2 := by
    apply hS.exists_uniform_bound
    · exact fun _ _ hb _ hz => ⟨hz.1, hz.2.trans (mul_le_mul_of_nonneg_right hb dist_nonneg)⟩
    intro x hx
    obtain ⟨K, t, ht, hfl⟩ := (hf x hx).1.exists_lipschitzOnWith
    use K
    have hadd : Tendsto (fun z => z.1 + z.2) (𝓝 0 ×ˢ 𝓝 x) (𝓝 (0 + x)) :=
      tendsto_fst.add tendsto_snd
    rw [zero_add] at hadd
    filter_upwards [hadd.eventually (hf x hx).2, hadd ht, tendsto_snd ht]
      with z hz hy hx
    exact ⟨hz, hfl.dist_le_mul _ hy _ hx⟩
  obtain ⟨C, hC⟩ := h
  obtain ⟨δ, hδ, he⟩ := Metric.eventually_nhds_iff.mp hC.all_of_nhdsSet
  refine ⟨max C 1, zero_lt_one.trans_le (le_max_right ..), δ, hδ, ?_⟩
  intro x hx y hy
  have hxy : dist (y - x) 0 < δ := by rwa [dist_zero_right, ← dist_eq_norm]
  have hw := he hxy x hx
  dsimp only at hw
  rw [sub_add_cancel] at hw
  exact ⟨hw.1, hw.2.trans (mul_le_mul_of_nonneg_right (le_max_left ..) dist_nonneg)⟩

variable {h : RadGraph} {g : V 4 → Mat 4 4} {I : Set ℝ} {p : V 4} {m : Mat 4 4}

def support (h : RadGraph) (a : V 4 × Mat 4 4) : ℝ :=
  speedAt a.2 (base a.1).2 (rad (sp a.1)) (fderiv ℝ h.r (base a.1))

lemma support_cd [SpeedAPI] (hr : h.Reg 2 I) (ht : p 0 ∈ I)
    (hp : sp p ≠ 0) (hs : Sliced m) :
    ContDiffAt ℝ 1 (support h) (p, m) := by
  have hx : rad (base p).2 = 1 := rad_angle _
  have hn : (base p).2 ≠ 0 := rad_pos_iff.mp (hx.symm ▸ zero_lt_one)
  have hb := cd_base (k := 1) hp
  have hd := (hr.cd ht hx).fderiv_right (m := 1) (by decide)
  have ha := (contDiffAt_rad (k := 1) hp).comp p (f := sp)
    (txCLE 3).symm.contDiff.contDiffAt.snd
  exact (speedAt_cd (k := 1) (by decide) hs hn (rad_pos_iff.mpr hp) _).comp (p, m)
    (f := fun z => (z.2, (base z.1).2, rad (sp z.1), fderiv ℝ h.r (base z.1)))
    (contDiffAt_snd.prodMk ((hb.snd.prodMk (ha.prodMk (hd.comp p hb))).comp (p, m) contDiffAt_fst))

lemma support_le [SpeedAPI] (hr : h.Reg 2 I) (ht : p 0 ∈ I)
    (hp : sp p ≠ 0) (hs : Sliced m) {s : ℝ} :
    support h (p, m) ≤ s ↔ ∀ v, (Cone.ofSlice m).causal v →
      -(s * v 0) ≤ fderiv ℝ h.gap p v := by
  have hx : rad (base p).2 = 1 := rad_angle _
  have hpos := rad_pos_iff.mpr hp
  have hd := (hr.cd ht hx).differentiableAt (by decide)
  have he := normal_gap hx hpos hd
  rw [place_base] at he
  have ho := optimalAt hs (base p).2 hpos (fderiv ℝ h.r (base p))
  constructor
  · intro hs v hv
    rw [← he, ← neg_mul]
    exact (mul_le_mul_of_nonneg_right (neg_le_neg hs) (ho.nonneg hv)).trans (ho.le hv)
  · intro H
    have hw := H _ ho.causal
    rw [ho.time, mul_one, ← he, ho.eq, neg_le_neg_iff] at hw
    exact hw

lemma eventually_sp (hp : sp p ≠ 0) : ∀ᶠ q in 𝓝 p, sp q ≠ 0 :=
  (txCLE 3).symm.continuous.continuousAt.snd.tendsto.eventually (eventually_ne_nhds hp)

lemma bound [SpeedAPI] (ho : h.Outflow g I) (hr : h.Reg 2 I) (hI : IsCompact I)
    (hc : ContinuousOn g {p : V 4 | p 0 ∈ I ∧ h.gap p = 0})
    (hs : ∀ p : V 4, p 0 ∈ I → h.gap p = 0 → Sliced (g p)) (A : ℝ) (hA : 0 ≤ A) :
    ∃ K > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ p : V 4, p 0 ∈ I → |h.gap p| < δ →
      ∀ m, Sliced m → dist m (g (h.proj p)) ≤ A * |h.gap p| →
      ∀ v, (Cone.ofSlice m).causal v →
      -(K * |h.gap p| * v 0) ≤ fderiv ℝ h.gap p v := by
  have hcomp := (hr.compact_zero hI).image_of_continuousOn (continuousOn_id.prodMk hc)
  obtain ⟨C, hC, δ, hδ, he⟩ := lip (f := support h) hcomp (fun z => sp z.1 ≠ 0) (by
    rintro _ ⟨x, ⟨ht, hx⟩, rfl⟩
    have hn := hr.sp_ne ht hx
    exact ⟨support_cd hr ht hn (hs _ ht hx), continuousAt_fst.tendsto.eventually
      (eventually_sp hn)⟩)
  have hpos := add_pos_of_nonneg_of_pos hA zero_lt_one
  refine ⟨C * (A + 1), mul_pos hC hpos, δ / (A + 1), div_pos hδ hpos, ?_⟩
  intro p ht hp m hm hd
  let q := h.proj p
  have hq : h.gap q = 0 := hr.gap_proj ht
  have hs0 : support h (q, g q) ≤ 0 := by
    have hqt : q 0 ∈ I := ht
    refine (support_le hr hqt (hr.sp_ne hqt hq) (hs _ hqt hq)).mpr fun _ hv => ?_
    rw [zero_mul, neg_zero]
    exact ho hqt hq hv
  have hd' : dist (p, m) (q, g q) ≤ (A + 1) * |h.gap p| := by
    rw [Prod.dist_eq, add_mul, one_mul]
    exact max_le ((h.dist_proj_le p).trans
      (le_add_of_nonneg_left (mul_nonneg hA (abs_nonneg _))))
      (hd.trans (le_add_of_nonneg_right (abs_nonneg _)))
  obtain ⟨hn, hs'⟩ := he (q, g q) ⟨q, ⟨ht, hq⟩, rfl⟩ (p, m)
    (hd'.trans_lt ((lt_div_iff₀' hpos).mp hp))
  apply (support_le hr ht hn hm).mp
  calc
    _ ≤ support h (p, m) - support h (q, g q) := le_sub_iff_add_le.mpr
      (add_le_of_nonpos_right hs0)
    _ ≤ C * dist (p, m) (q, g q) :=
      (le_abs_self _).trans (Real.dist_eq .. ▸ hs')
    _ ≤ C * (A + 1) * |h.gap p| := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hd' hC.le

/-! ## Causal barriers -/

structure Collar (h : RadGraph) (g : V 4 → Mat 4 4) (K : ℝ) (p : V 4) : Prop where
  cd : ContDiffAt ℝ 1 h.gap p
  le {v} (hv : (Cone.ofSlice (g p)).causal v) :
    -(K * |h.gap p| * v 0) ≤ fderiv ℝ h.gap p v

lemma exists_collar [SpeedAPI] (ho : h.Outflow g I) (hr : h.Reg 2 I)
    (hg : h.RegularNear g I) (hI : IsCompact I) :
    ∃ K : ℝ, ∃ δ > (0 : ℝ), ∀ p : V 4, p 0 ∈ I → |h.gap p| < δ → Collar h g K p := by
  obtain ⟨A, hA, δ, hδ, he⟩ := lip (f := g) (hr.compact_zero hI)
    (fun p => Sliced (g p) ∧ sp p ≠ 0) (by
      rintro p ⟨ht, hp⟩
      obtain ⟨hc, hs⟩ := hg _ ht hp
      exact ⟨hc, hs.and (eventually_sp (hr.sp_ne ht hp))⟩)
  obtain ⟨K, _, δ', hδ', hb⟩ := bound ho hr hI
    (fun _ hp => (hg _ hp.1 hp.2).1.continuousAt.continuousWithinAt)
    (fun _ ht hp => (hg _ ht hp).2.self_of_nhds) A hA.le
  refine ⟨K, min δ δ', lt_min hδ hδ', ?_⟩
  intro p ht hp
  have hd := h.dist_proj_le p
  obtain ⟨⟨hs, hn⟩, hd'⟩ := he (h.proj p) ⟨ht, hr.gap_proj ht⟩ p
    (hd.trans_lt (lt_min_iff.mp hp).1)
  exact ⟨(hr.cd_gap ht hn).of_le (by decide), fun hv => hb p ht (lt_min_iff.mp hp).2 _ hs
    (hd'.trans (mul_le_mul_of_nonneg_left hd hA.le)) _ hv⟩

def time : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0

variable {q : V 4} {W : Set (V 4)} {K : ℝ}

lemma test (hc : (Lor.ofSlice g).Causal W p q) (k : ℝ)
    (hw : ∀ a ∈ W, Collar h g K a ∧ k * h.gap a = K * |h.gap a|) :
    Real.exp (k * time p) * h.gap p ≤ Real.exp (k * time q) * h.gap q := by
  apply hc.test_le (f := fun a => Real.exp (k * time a) * h.gap a)
  intro a ha
  obtain ⟨hca, he⟩ := hw _ ha
  have hd := ((time.hasFDerivAt (x := a)).const_mul k).exp.fun_mul
    (hca.cd.differentiableAt one_ne_zero).hasFDerivAt
  constructor
  · exact (cdAt_iff_contDiffAt (flat 4) line).mpr
      (((contDiffAt_const.mul time.contDiff.contDiffAt).exp).mul hca.cd)
  intro v hv
  rw [jac_mulVec]
  change 0 ≤ fderiv ℝ (fun a => Real.exp (k * time a) * h.gap a) a v
  rw [hd.fderiv]
  change 0 ≤ Real.exp (k * time a) * fderiv ℝ h.gap a v +
    h.gap a * (Real.exp (k * time a) * (k * v 0))
  have hl := hca.le hv
  rw [← he] at hl
  rw [mul_left_comm (h.gap a), ← mul_add, ← mul_assoc (h.gap a), mul_comm (h.gap a)]
  exact mul_nonneg (Real.exp_pos _).le (neg_le_iff_add_nonneg.mp hl)

def Barrier (h : RadGraph) (p q : V 4) : Prop :=
  (h.gap q < 0 → h.gap p < 0) ∧ (h.gap q ≤ 0 → h.gap p ≤ 0)

lemma barrier_collar [Lor.PathTheory] (hc : (Lor.ofSlice g).Causal W p q)
    (hw : ∀ a ∈ W, Collar h g K a) : Barrier h p q := by
  -- The two signs use opposite integrating factors; work on a final
  -- strictly negative or initial strictly positive segment.
  let S := {a | h.gap a < 0}
  let T := {a | 0 < h.gap a}
  have neg (a) (ha : a ∈ W) (hn : h.gap a < 0) : S ∈ 𝓝 a :=
    (hw _ ha).cd.continuousAt.eventually (eventually_lt_nhds hn)
  have pos (a) (ha : a ∈ W) (hn : 0 < h.gap a) : T ∈ 𝓝 a :=
    (hw _ ha).cd.continuousAt.eventually (eventually_gt_nhds hn)
  have hd : Disjoint S T := disjoint_left.mpr fun a hn hp =>
    lt_asymm (show h.gap a < 0 from hn) hp
  constructor
  · intro hq
    by_contra hp
    obtain ⟨a, ha, _, hr⟩ := hc.enter (V := interior S) isOpen_interior
      (fun hp' => hp (show p ∈ S from interior_subset hp'))
      (mem_interior_iff_mem_nhds.mpr (neg _ hc.right_mem hq))
    rw [isOpen_interior.frontier_eq] at ha
    have hl := test (K := K) (h := h) hr (-K) (by
      rintro b ⟨hb, hb'⟩
      have hn : h.gap b ≤ 0 := by
        by_contra! hz
        obtain ⟨_, ht, hs⟩ := mem_closure_iff_nhds.mp hb' _ (pos b hb hz)
        exact disjoint_left.mp hd (interior_subset hs) ht
      exact ⟨hw _ hb, by rw [abs_of_nonpos hn, neg_mul, mul_neg]⟩)
    apply ha.2
    apply mem_interior_iff_mem_nhds.mpr
    apply neg _ hr.left_mem.1
    by_contra! hz
    exact (hl.trans_lt (mul_neg_of_pos_of_neg (Real.exp_pos _) hq)).not_ge
      (mul_nonneg (Real.exp_pos _).le hz)
  · intro hq
    by_contra! hp
    obtain ⟨a, ha, hr, _⟩ := hc.exit (V := interior T) isOpen_interior
      (mem_interior_iff_mem_nhds.mpr (pos _ hc.left_mem hp))
      (fun hq' => hq.not_gt (show q ∈ T from interior_subset hq'))
    rw [isOpen_interior.frontier_eq] at ha
    have hl := test (K := K) (h := h) hr K (by
      rintro b ⟨hb, hb'⟩
      have hn : 0 ≤ h.gap b := by
        by_contra! hz
        obtain ⟨_, hs, ht⟩ := mem_closure_iff_nhds.mp hb' _ (neg b hb hz)
        exact disjoint_left.mp hd hs (interior_subset ht)
      exact ⟨hw _ hb, by rw [abs_of_nonneg hn]⟩)
    apply ha.2
    apply mem_interior_iff_mem_nhds.mpr
    exact pos _ hr.right_mem.1 ((mul_pos_iff_of_pos_left (Real.exp_pos _)).mp
      ((mul_pos (Real.exp_pos _) hp).trans_le hl))

lemma barrier_compact [SpeedAPI] [Lor.PathTheory] (ho : h.Outflow g I) (hr : h.Reg 2 I)
    (hg : h.RegularNear g I) (hI : IsCompact I) (hw : ∀ p ∈ W, p 0 ∈ I)
    (hc : (Lor.ofSlice g).Causal W p q) : Barrier h p q := by
  obtain ⟨K, δ, hδ, he⟩ := exists_collar ho hr hg hI
  apply hc.of_local (Barrier h) (fun b c => ⟨fun h => b.1 (c.1 h), fun h => b.2 (c.2 h)⟩)
  intro a ha
  have ht := hw _ ha
  rcases lt_trichotomy (h.gap a) 0 with hn|hz|hp
  · refine ⟨{b | h.gap b < 0}, hr.eventually_neg ht hn, ?_⟩
    intro b c hbc
    have hb : h.gap b < 0 := hbc.left_mem.2
    exact ⟨fun _ => hb, fun _ => hb.le⟩
  · have hn : |h.gap a| < δ := by rwa [hz, abs_zero]
    refine ⟨{b | |h.gap b| < δ}, (hr.cd_gap_zero ht hz).continuousAt.abs.eventually
      (eventually_lt_nhds hn), fun _ _ hbc => ?_⟩
    exact barrier_collar hbc fun _ hd => he _ (hw _ hd.1) hd.2
  · refine ⟨{b | 0 < h.gap b}, hr.eventually_pos ht hp, ?_⟩
    intro b c hbc
    have hc : 0 < h.gap c := hbc.right_mem.2
    exact ⟨fun h => (hc.asymm h).elim, fun h => (hc.not_ge h).elim⟩

lemma time_compact (hw : ∀ p ∈ W, p 0 ∈ I) (hc : (Lor.ofSlice g).Causal W p q) :
    ∃ J ⊆ I, IsCompact J ∧ IsPreconnected J ∧
      (Lor.ofSlice g).Causal (W ∩ {a : V 4 | a 0 ∈ J}) p q := by
  obtain ⟨r, hr, hm, rfl, rfl⟩ := hc
  have ht : ContinuousOn (time ∘ r) (Icc 0 1) := time.continuous.comp_continuousOn hr.continuousOn
  exact ⟨_, image_subset_iff.mpr (fun _ hs => hw _ (hm hs)),
    isCompact_Icc.image_of_continuousOn ht, isPreconnected_Icc.image _ ht,
    r, hr, fun _ hs => ⟨hm hs, _, hs, rfl⟩, rfl, rfl⟩

lemma barrier [SpeedAPI] [Lor.PathTheory] (ho : h.Outflow g I) (hr : h.Reg 2 I)
    (hg : h.RegularNear g I) (hw : ∀ p ∈ W, p 0 ∈ I)
    (hc : (Lor.ofSlice g).Causal W p q) : Barrier h p q := by
  obtain ⟨_, hs, hJ, _, hc'⟩ := time_compact hw hc
  exact barrier_compact (ho.mono hs) (hr.mono hs) (fun _ ht => hg _ (hs ht))
    hJ (fun _ hp => hp.2) hc'

/-! ## Rigidity

Here is a test for monotonicity along paths on a level set. It
suffices for the differential to be positive on tangent nonzero
causal vectors. We use chord induction for causal paths, modifying
the within differential by a multiple of the conormal.
-/

lemma along {f : V 4 → ℝ} {v} {F : V 4 →L[ℝ] ℝ}
    (hd : HasFDerivWithinAt f F W p) (hp : 0 < F v) :
    Lor.HoldsAlong (M := flat 4) (fun x y => f x ≤ f y) W p v := by
  obtain ⟨ε, hε, he⟩ : ∃ ε > (0 : ℝ), ε * ‖v‖ < F v := by
    have h : ∀ᶠ t in 𝓝 (0 : ℝ), t * ‖v‖ < F v :=
      (continuousAt_id.mul continuousAt_const).eventually
        (eventually_lt_nhds (by simpa using hp))
    exact (frequently_gt_nhds 0 |>.and_eventually h).exists
  refine ⟨{w | ε * ‖w‖ < F w},
    (continuousAt_const.mul continuousAt_id.norm).eventually_lt F.continuous.continuousAt he,
    ?_⟩
  filter_upwards [hd.isLittleO.bound hε] with y hy c hc
  change ε * ‖c • (y - p)‖ < F (c • (y - p)) at hc
  have hb : |c * (f y - f p) - c * F (y - p)| ≤ ε * ‖c • (y - p)‖ := by
    rw [← mul_sub, abs_mul, norm_smul, mul_left_comm, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hy (abs_nonneg _)
  rw [map_smul, smul_eq_mul] at hc
  have hl : c * f p < c * f y := by
    have hl := (abs_lt.mp (hb.trans_lt hc)).1
    rwa [lt_sub_iff_add_lt, neg_add_cancel, mul_sub, sub_pos] at hl
  exact ⟨fun hp => (mul_lt_mul_iff_right₀ hp).mp hl |>.le,
    fun hn => (mul_lt_mul_left_of_neg hn).mp hl |>.le⟩

lemma monotone_test [Lor.PathTheory] {f g : V 4 → ℝ} {m : Lor (flat 4)}
    (hc : m.Causal W p q) (hm : m.GoodOn W) (hz : ∀ x ∈ W, g x = 0)
    (hf : ∀ x ∈ W, DifferentiableAt ℝ f x)
    (hg : ∀ x ∈ W, DifferentiableAt ℝ g x)
    (hp : ∀ x ∈ W, ∀ v, m.causal x v → v ≠ 0 →
      fderiv ℝ g x v = 0 → 0 < fderiv ℝ f x v) :
    f p ≤ f q := by
  rcases eq_or_ne p q with rfl|hne
  · exact le_rfl
  refine hc.of_chords hm hne (fun x y => f x ≤ f y) le_trans ?_
  intro x hx v hv hn
  by_cases he : fderiv ℝ g x v = 0
  · exact along (hf x hx).hasFDerivAt.hasFDerivWithinAt (hp x hx v hv hn he)
  let c := (1 - fderiv ℝ f x v) / (fderiv ℝ g x v)
  have hd := (hf x hx).hasFDerivAt.add ((hg x hx).hasFDerivAt.const_mul c)
  have hw : EqOn f (f + (fun y => c * g y)) W :=
    fun y hy => by rw [Pi.add_apply, hz y hy, mul_zero, add_zero]
  apply along (hd.hasFDerivWithinAt.congr hw (hw hx))
  change 0 < fderiv ℝ f x v + ((1 - _) / _) * fderiv ℝ g x v
  rw [div_mul_cancel₀ _ he, add_sub_cancel]
  exact zero_lt_one

lemma constant_test [Lor.PathTheory] {f : V 4 → V 3} {g : V 4 → ℝ} {m : Lor (flat 4)}
    (hc : m.Causal W p q) (hm : m.GoodOn W) (hz : ∀ x ∈ W, g x = 0)
    (ht : ∀ x ∈ W, ∀ v, m.causal x v → v ≠ 0 → 0 < time v)
    (hf : ∀ x ∈ W, DifferentiableAt ℝ f x)
    (hg : ∀ x ∈ W, DifferentiableAt ℝ g x)
    (hp : ∀ x ∈ W, ∀ v, m.causal x v →
      fderiv ℝ g x v = 0 → fderiv ℝ f x v = 0) : f p = f q := by
  have mono (L : V 3 →L[ℝ] ℝ) : time p + L (f p) ≤ time q + L (f q) := by
    have hd (x) (hx : x ∈ W) :=
      time.hasFDerivAt.add (L.hasFDerivAt.comp x (hf x hx).hasFDerivAt)
    apply monotone_test hc hm hz (fun x hx => (hd x hx).differentiableAt) hg
    intro x hx v hv hn he
    rw [(hd x hx).fderiv]
    change 0 < time v + L (fderiv ℝ f x v)
    rw [hp x hx v hv he, map_zero, add_zero]
    exact ht x hx v hv hn
  funext i
  by_contra h
  let c := (time q - time p + 1) / (f p i - f q i)
  have hi : time p + c * f p i ≤ time q + c * f q i :=
    mono (c • ContinuousLinearMap.proj i)
  have he : c * f p i - c * f q i = time q - time p + 1 := by
    rw [← mul_sub]
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr h)
  linarith only [hi, he]

lemma on_level [SpeedAPI] [Lor.PathTheory] (ho : h.Outflow g I) (hr : h.Reg 2 I)
    (hg : h.RegularNear g I) (hw : ∀ p ∈ W, p 0 ∈ I)
    (hc : (Lor.ofSlice g).Causal W p q) (hp : h.gap p = 0) (hq : h.gap q = 0) :
    (Lor.ofSlice g).Causal (W ∩ {p | h.gap p = 0}) p q := by
  obtain ⟨r, hc, hm, rfl, rfl⟩ := hc
  refine ⟨r, hc, ?_, rfl, rfl⟩
  intro s hs
  have hleft := hc.causal_of_le hm hs.1 (Icc_subset_Icc le_rfl hs.2)
  have hright := hc.causal_of_le hm hs.2 (Icc_subset_Icc hs.1 le_rfl)
  exact ⟨hm hs, le_antisymm ((barrier ho hr hg hw hright).2 hq.le)
    (not_lt.mp fun hn => ((barrier ho hr hg hw hleft).1 hn).ne hp)⟩

/-! Tangent directions. By outflow and transversality every timelike
vector points strictly out. Thus any tangent causal vector must be a
multiple of the ruling derivative by strict convexity of the cone. -/

lemma time_pos (ho : h.Outflow g I) (hr : h.Reg 1 I) (ht : p 0 ∈ I)
    (hp : h.gap p = 0) (hs : Sliced (g p)) {v}
    (hv : (Cone.ofSlice (g p)).time v) :
    0 < fderiv ℝ h.gap p v := by
  have hx : rad (base p).2 = 1 := rad_angle _
  have hn := rad_pos_iff.mpr (hr.sp_ne ht hp)
  have he := normal_gap hx hn ((hr.cd ht hx).differentiableAt one_ne_zero)
  rw [place_base] at he
  rw [← he]
  refine hs.good.mono_dot_pos ?_ ?_ hv
  · intro w hw
    rw [he]
    exact ho ht hp hw
  · intro hz
    have hh := normal_ray (base p).2 hn (fderiv ℝ h.r (base p))
    rw [hz, zero_dotProduct] at hh
    exact zero_ne_one hh

lemma tangent {h : Horizon} (hn : h.Null g I) (hb : h.Basic 2 I)
    (hu : UniqueDiffOn ℝ I) (ht : p 0 ∈ I) (hp : h.gap p = 0)
    (hs : Sliced (g p)) {v} (hv : (Cone.ofSlice (g p)).causal v)
    (hz : fderiv ℝ h.gap p v = 0) :
    fderiv ℝ h.mark p v = 0 := by
  let w := deriv (fun s => h.cyl (s, h.mark p)) (p 0)
  have hx := hb.rad_mark ht
  have he := hb.cyl_mark ht hp
  have h2 : (2 : ℕ∞ω) ≠ 0 := by decide
  have ht' : w 0 = 1 := hb.deriv_cyl_time h2 ht hx
  have hw := hn.causal ht hx
  have hg := hb.deriv_gap_cyl h2 hu ht hx
  have hm := hb.deriv_mark_cyl h2 hu ht hx
  rw [he] at hw hg hm
  have hnt : ¬ (Cone.ofSlice (g p)).time (w + v) := by
    intro ht'
    have hl := time_pos hn.outflow (hb.reg.of_le (by decide)) ht hp hs ht'
    rw [map_add, hg, hz, add_zero] at hl
    exact lt_irrefl _ hl
  have hne : w ≠ 0 := fun e => zero_ne_one ((congrFun e 0).symm.trans ht')
  obtain ⟨r, _, hv⟩ := hs.good.eq_smul hw hne hv
    (hs.good.bil_zero_of_not_time_add hw hv hnt)
  rw [hv, map_smul, hm, smul_zero]

lemma rigidity [Lor.PathTheory] {h : Horizon} (hn : h.Null g I)
    (hb : h.Basic 2 I) (hg : h.RegularNear g I) (hI : IsPreconnected I)
    (hw : ∀ p ∈ W, p 0 ∈ I) (hz : ∀ p ∈ W, h.gap p = 0)
    (hc : (Lor.ofSlice g).Causal W p q) : h.mark p = h.mark q := by
  rcases eq_or_ne p q with rfl|hne
  · rfl
  have hs : ∀ a ∈ W, Sliced (g a) := fun a ha =>
    (hg a (hw a ha) (hz a ha)).2.self_of_nhds
  have hcont : ContinuousOn g W := fun a ha =>
    (hg a (hw a ha) (hz a ha)).1.continuousAt.continuousWithinAt
  have hm : (Lor.ofSlice g).GoodOn W :=
    Lor.goodOn_flat.mpr ⟨fun a ha => (hs a ha).good, hcont.cone_ofSlice hs⟩
  have ht : (Lor.ofSlice g).TemporalOn time W := by
    intro a ha
    constructor
    · exact (cdAt_iff_contDiffAt (flat 4) line).mpr time.contDiff.contDiffAt
    intro v hv hv'
    rw [jac_mulVec]
    change 0 < fderiv ℝ (⇑time) a v
    rw [time.hasFDerivAt.fderiv]
    exact (hs a ha).causal_pos hv hv'
  have hu : UniqueDiffOn ℝ I := by
    -- Distinct endpoints see strictly positive time lapse,
    -- so there is a time interval to differentiate on.
    have hlt := hc.temporal_lt hm ht hne
    apply uniqueDiffOn_convex hI.ordConnected.convex
    apply Nonempty.mono (interior_mono
      (hI.ordConnected.out (hw _ hc.left_mem) (hw _ hc.right_mem)))
    rw [interior_Icc, nonempty_Ioo]
    exact hlt
  apply constant_test hc hm hz
  · exact fun a ha v hv hv' => (hs a ha).causal_pos hv hv'
  · exact fun a ha => (hb.cd_mark (hw a ha)
      (hb.reg.sp_ne (hw a ha) (hz a ha))).differentiableAt (by decide)
  · exact fun a ha => (hb.reg.cd_gap_zero (hw a ha) (hz a ha)).differentiableAt (by decide)
  · exact fun a ha _ => tangent hn hb hu (hw a ha) (hz a ha) (hs a ha)

lemma mark_eq [SpeedAPI] [Lor.PathTheory] {h : Horizon} (hn : h.Null g I)
    (hb : h.Basic 2 I) (hg : h.RegularNear g I) (hw : ∀ p ∈ W, p 0 ∈ I)
    (hc : (Lor.ofSlice g).Causal W p q) (hp : h.gap p = 0) (hq : h.gap q = 0) :
    h.mark p = h.mark q := by
  have hz := on_level hn.outflow hb.reg hg hw hc hp hq
  obtain ⟨_, hs, _, hI, hc'⟩ := time_compact (fun _ ha => hw _ ha.1) hz
  exact rigidity (hn.mono hs) (hb.mono hs) (fun _ ht => hg _ (hs ht)) hI
    (fun _ ha => ha.2) (fun _ ha => ha.1.2) hc'

end BarrierProof

public theorem makeBarrierAPI [SpeedAPI] [Lor.PathTheory] : BarrierAPI where
  time_pos ho hr _ ht hp hs _ hv := BarrierProof.time_pos ho hr ht hp hs hv
  bound := BarrierProof.bound
  causal_gap ho hr hg _ hw _ _ hc := BarrierProof.barrier ho hr hg hw hc
  mark_eq hn hb hg _ hw _ _ hc hp hq := BarrierProof.mark_eq hn hb hg hw hc hp hq

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Graph.makeBarrierAPI

end

/-!
# From HJ gauges to radial graphs

Provides `GaugeAPI`. For brief past we use the finite launches:
a path ending strictly pre to the ancient solution will end strictly
pre also to some launched graph. Thus any traversal across the launch
time was beyond the height layer, giving a duration bound. This
argument works locally uniformly with respect to the endpoint;
together with the shrinking width it gives the required uniform bound.
-/

section
open _root_.Set _root_.Filter RadGraph World
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

namespace Gauge

structure Patch (s : Gauge) (g : V 4 → Mat 4 4) (o τ : ℝ) (H : ℝ × V 3 × HJ.Fiber (V 3) → ℝ)
    (J : ℕ) (R : ℝ) (u : ℝ × V 3 → HJ.Fiber (V 3)) (I : Set ℝ) : Prop where
  hs : s.Valid g o τ H
  hg : ∀ p ∈ chamber (Iio o), ContDiffAt ℝ 1 g p ∧ ∀ᶠ q in 𝓝 p, Sliced (g q)
  hr : HJ.Reg τ H
  hJ : 2 ≤ J
  sub : I ⊆ Iio o
  hu : HJ.Strong τ H J R u I

variable {s : Gauge} {g : V 4 → Mat 4 4} {o τ : ℝ} {H : ℝ × V 3 × HJ.Fiber (V 3) → ℝ}
  {J : ℕ} {R : ℝ} {u : ℝ × V 3 → HJ.Fiber (V 3)} {I : Set ℝ}

lemma norm_small {x : V 3} (hx : rad x = 1) : ‖x‖ < 10 :=
  ((norm_le_rad x).trans_eq hx).trans_lt (by norm_num)

/-- If a fixed angular velocity v gives the support, it equals the
momentum characteristic field by touching from below. -/
lemma touch (hr : HJ.Reg τ H) {t : ℝ} {x : V 3} {z c : ℝ}
    {p : V 3 →L[ℝ] ℝ} {v : V 3}
    (hle : ∀ q : V 3 →L[ℝ] ℝ, c - τ⁻¹ * q v ≤ H (t, x, z, q))
    (he : c - τ⁻¹ * p v = H (t, x, z, p)) :
    (HJ.char τ H (t, x, z, p)).1 = v := by
  funext i
  let d : V 3 →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let f (a : ℝ) := H (t, x, z, p + a • d) + a * (τ⁻¹ * d v)
  have hm : IsLocalMin f 0 := by
    apply Eventually.of_forall
    intro a
    change f 0 ≤ f a
    have h := hle (p + a • d)
    rw [add_apply, smul_apply, smul_eq_mul] at h
    dsimp only [f]
    rw [zero_smul, add_zero, ← he]
    linarith only [h]
  have hl : HasDerivAt (fun a : ℝ => (t, x, z, p + a • d)) (0, 0, 0, d) 0 := by
    apply (hasDerivAt_const _ _).prodMk
    apply (hasDerivAt_const _ _).prodMk
    apply (hasDerivAt_const _ _).prodMk
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add p)
  have hd := ((hr.cd.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt 0 hl).add
    ((hasDerivAt_id' (0 : ℝ)).mul_const (τ⁻¹ * d v))
  have h0 := hm.hasDerivAt_eq_zero hd
  change d (HJ.char τ H (t, x, z, p)).1 = d v
  simp only [zero_smul, add_zero, one_mul] at h0
  rw [HJ.char_p, eq_neg_of_add_eq_zero_left h0, neg_mul_neg, mul_inv_cancel_left₀ hr.pos.ne']

namespace Patch

variable (h : Patch s g o τ H J R u I)
include h

lemma width {q : ℝ × V 3} (ht : q.1 ∈ I) (hx : rad q.2 = 1) :
    (s.front u).r q ∈ Ioo rim stop :=
  h.hs.width (h.sub ht) hx (h.hu.height ht (norm_small hx))

lemma reg : (s.front u).Reg J I where
  pos ht hx := rim_pos.trans (h.width ht hx).1
  cd ht hx :=
    have hk : (J : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    front_cd (h.hs.center_cd.of_le hk).contDiffAt (h.hs.scale_cd.of_le hk).contDiffAt
      (h.hu.cd ht (norm_small hx))

lemma reg₂ : (s.front u).Reg 2 I :=
  h.reg.of_le (by exact_mod_cast h.hJ)

lemma reg₁ : (s.front u).Reg 1 I := h.reg₂.of_le (by norm_num)

lemma near : (s.front u).RegularNear g I := by
  intro p ht hp
  apply h.hg p
  refine ⟨h.sub ht, ?_⟩
  rw [mem_annulus, sub_eq_zero.mp hp]
  exact Ioo_subset_Icc_self (h.width ht (rad_angle _))

lemma sliced {q : ℝ × V 3} (ht : q.1 ∈ I) (hx : rad q.2 = 1) :
    Sliced (g ((s.front u).pt q)) :=
  (h.near _ ht (h.reg.gap_pt ht hx)).2.self_of_nhds

/-- Gap differential in terms of HJ. Written for unit-time velocities. -/
lemma differential {p : V 4} (ht : p 0 ∈ I) (hp : (s.front u).gap p = 0)
    {v : V 4} (hv : v 0 = 1) :
    fderiv ℝ (s.front u).gap p v = s.scale (base p) *
      (H ((base p).1, (base p).2, u (base p)) -
       (fderiv ℝ s.height p v - τ⁻¹ * (u (base p)).2 (fderiv ℝ base p v).2)) := by
  have hs := (h.hs.pos (base p)).ne'
  have hn := h.reg.sp_ne ht hp
  have hb := (cd_base hn).differentiableAt one_ne_zero
  have hu : HJ.SolAt τ H u (base p) := h.hu.sol ht (norm_small (rad_angle _))
  unfold HJ.SolAt at hu
  have hi : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hz :=
    (height_cd hn h.hs.center_cd.contDiffAt h.hs.scale_cd.contDiffAt hs).differentiableAt hi
  have hk := (h.hs.scale_cd.differentiable hi _).hasFDerivAt.comp p hb.hasFDerivAt
  have hm := hk.mul ((hu.comp p hb.hasFDerivAt).sub hz.hasFDerivAt)
  have he : (s.front u).gap = fun q => s.scale (base q) * ((u (base q)).1 - s.height q) :=
    funext fun _ => front_gap u (h.hs.pos _).ne'
  rw [front_gap u hs] at hp
  have hz' := (mul_eq_zero.mp hp).resolve_left hs
  have ht' : (fderiv ℝ base p v).1 = 1 := by
    have hb' := fderiv_base_place (base p) (rad_pos_iff.mpr hn) v
    rw [place_base] at hb'
    rw [hb', hv]
  have hm' := hm.fderiv
  change fderiv ℝ (fun q => s.scale (base q) * ((u (base q)).1 - s.height q)) p = _ at hm'
  rw [he, hm']
  simp [hz', ht', sub_sub_eq_add_sub]

variable [SpeedAPI]

/-- Compare the two support problems at a point on the front. -/
lemma speed_char {q : ℝ × V 3} (ht : q.1 ∈ I) (hx : rad q.2 = 1) :
    speed g ((s.front u).jet q) = 0 ∧
    (HJ.char τ H (q.1, q.2, u q)).1 = angular g ((s.front u).jet q) := by
  let P := (s.front u).pt q
  let W := {v : V 4 | (Cone.ofSlice (g P)).causal v ∧ v 0 = 1}
  let a := u q
  let score (l : V 3 →L[ℝ] ℝ) (v : V 4) :=
    fderiv ℝ s.height P v - τ⁻¹ * l (fderiv ℝ base P v).2
  have hs (l : V 3 →L[ℝ] ℝ) :
      IsGreatest (score l '' W) (H (q.1, q.2, a.1, l)) :=
    h.hs.support _ _ _ l (h.sub ht) hx (h.hu.height ht (norm_small hx))
  let j := (s.front u).jet q
  let n := normal q.2 j.2.1 j.2.2
  have hd := (h.reg₁.cd ht hx).differentiableAt one_ne_zero
  have hp := h.reg.pos ht hx
  have he (v) (hv : v ∈ W) :
      n ⬝ᵥ v = s.scale q * (H (q.1, q.2, a.1, a.2) - score a.2 v) := by
    have e := normal_gap hx hp hd v
    rw [place_pt _ hx, h.differential ht (h.reg.gap_pt ht hx) hv.2, h.reg.base_pt ht hx] at e
    exact e
  have ho := optimal_jet hx hp (h.sliced ht hx)
  let w := velocity g j
  have hw : w ∈ W := ⟨ho.causal, ho.time⟩
  have hew : -speed g j = _ := ho.eq.symm.trans (he w hw)
  have hn : -speed g j = 0 := by
    apply le_antisymm
    · obtain ⟨v, hv, hv'⟩ := (hs a.2).1
      have hle : -speed g j * v 0 ≤ n ⬝ᵥ v := ho.le hv.1
      rwa [he v hv, hv', sub_self, mul_zero, hv.2, mul_one] at hle
    · rw [hew]
      exact mul_nonneg (h.hs.pos _).le (sub_nonneg.mpr ((hs a.2).2 ⟨w, hw, rfl⟩))
  have heq := sub_eq_zero.mp ((mul_eq_zero.mp (hew.symm.trans hn)).resolve_left (h.hs.pos q).ne')
  have hc : (HJ.char τ H (q.1, q.2, a)).1 = (fderiv ℝ base P w).2 :=
    touch h.hr (fun l => (hs l).2 ⟨w, hw, rfl⟩) heq.symm
  have hvel := fderiv_base_place q hp w
  rw [place_pt _ hx] at hvel
  exact ⟨neg_eq_zero.mp hn, hc.trans (congrArg Prod.snd hvel)⟩

lemma outflow : (s.front u).Outflow g I :=
  (outflow_iff h.reg₁ (fun _ => h.sliced)).mpr (fun _ ht hx => (h.speed_char ht hx).1.le)

lemma tangent {q : ℝ × V 3} (ht : q.1 ∈ I) (hx : rad q.2 = 1) :
    q.2 ⬝ᵥ (HJ.char τ H (q.1, q.2, u q)).1 = 0 := by
  rw [(h.speed_char ht hx).2]
  conv_lhs => lhs; rw [← angle_eq hx]
  exact angular_tangent g ((s.front u).jet q)

lemma causal {q : ℝ × V 3} (ht : q.1 ∈ I) (hx : rad q.2 = 1) :
    (Cone.ofSlice (g ((s.front u).pt q))).causal
      (fderiv ℝ (s.front u).pt q (1, (HJ.char τ H (q.1, q.2, u q)).1)) := by
  have hp := h.reg.pos ht hx
  have hs := h.sliced ht hx
  have hd := (h.reg₁.cd ht hx).differentiableAt one_ne_zero
  obtain ⟨hz, hc⟩ := h.speed_char ht hx
  rw [hc, lift_angular hx hp hd hs hz]
  exact (optimal_jet hx hp hs).causal

end Patch

/-! ## Brief past -/

lemma last_cross {p q : V 4} {b : ℝ}
    (hc : (Lor.ofSlice g).Causal (chamber (Iio o)) q p) (hq : q 0 ≤ b) (hp : b ≤ p 0) :
    ∃ z : V 4, z 0 = b ∧ (Lor.ofSlice g).Causal (chamber (Iio o)) q z ∧
      (Lor.ofSlice g).Causal (chamber (Ico b o)) z p := by
  obtain ⟨x, hx, hm, rfl, rfl⟩ := hc
  let f (t : ℝ) := (x t : V 4) 0
  have hf : ContinuousOn f (Icc 0 1) := (continuous_apply 0).comp_continuousOn hx.continuousOn
  have hK : IsCompact (Icc 0 1 ∩ f ⁻¹' {b}) :=
    isCompact_Icc.of_isClosed_subset (hf.preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨t, ht, ht'⟩ := intermediate_value_Icc zero_le_one hf ⟨hq, hp⟩
  obtain ⟨a, ha⟩ := hK.exists_isGreatest ⟨t, ht, ht'⟩
  have ha0 : a ∈ Icc 0 1 := ha.1.1
  have ha1 : f a = b := ha.1.2
  have hl : Icc 0 a ⊆ Icc 0 1 := Icc_subset_Icc le_rfl ha0.2
  have hr : Icc a 1 ⊆ Icc 0 1 := Icc_subset_Icc ha0.1 le_rfl
  refine ⟨x a, ha1, (hx.mono hl).causal ha0.1 (hm.mono_left hl), (hx.mono hr).causal ha0.2 ?_⟩
  intro v hv
  have hmem := hm (hr hv)
  refine ⟨⟨?_, hmem.1⟩, hmem.2⟩
  change b ≤ f v
  rcases le_total b (f v) with hb|hb
  · exact hb
  have hv' : Icc v 1 ⊆ Icc 0 1 := Icc_subset_Icc (hr hv).1 le_rfl
  obtain ⟨c, hc, hc'⟩ := intermediate_value_Icc hv.2 (hf.mono hv') ⟨hb, hp⟩
  have he : v = a := (hc.1.trans (ha.2 ⟨hv' hc, hc'⟩)).antisymm hv.1
  exact (he.symm ▸ ha1.symm.le)

/-- For a launch, a uniform bound on how early a path to a
strictly pre endpoint can start. -/
lemma launch [SpeedAPI] [BarrierAPI] {b : ℝ}
    (h : Patch s g o τ H J R u (Ico b o))
    (hu : ∀ x, ‖x‖ < 10 → (u (b, x)).1 = 1) :
    ∃ D, ∀ p q, (Lor.ofSlice g).Causal (chamber (Iio o)) q p →
      b ≤ p 0 → (s.front u).gap p < 0 → p 0 - q 0 ≤ D := by
  let f (x : V 3) := s.scale (b, x)
  have hf : Continuous f := h.hs.scale_cd.continuous.comp (continuous_const.prodMk continuous_id')
  obtain ⟨δ, hδ, hmin⟩ := (isCompact_rad_eq (n := 3) 1).exists_forall_le' hf.continuousOn
    (fun x _ => h.hs.pos (b, x))
  obtain ⟨D, hD⟩ := h.hs.far δ hδ
  refine ⟨o - b + |D|, fun p q hc hp hg => ?_⟩
  have ho : p 0 < o := hc.right_mem.1
  suffices b - q 0 ≤ |D| by linarith only [this, ho]
  rcases le_total b (q 0) with hq|hq
  · exact (sub_nonpos.mpr hq).trans (abs_nonneg _)
  obtain ⟨z, hz, h1, h2⟩ := last_cross hc hq hp
  have hg' := h.outflow.causal_neg h.reg₂ h.near (fun _ hw => hw.1) h2 hg
  have hx := rad_angle (sp z)
  have hzpos := h.hs.pos (base z)
  have hgt : 1 < s.height z := by
    have he := (front_gap_neg u hzpos).mp hg'
    rwa [base, hz, hu _ (norm_small hx)] at he
  have hm : δ ≤ s.scale (base z) := by rw [base, hz]; exact hmin _ hx
  have hdev : s.scale (base z) < s.center (base z) - rad (sp z) :=
    (one_lt_div hzpos).mp hgt
  rw [← hz]
  exact (hD z q h1 hgt (hm.trans hdev.le)).trans (le_abs_self _)

/-- Local uniformity on a compact time interval. -/
lemma compact [SpeedAPI] [BarrierAPI] {T : ℝ} {cap : Set (V 3)}
    (h : Patch s g o τ H J R u (Iio o))
    (hout : HJ.Output τ H J T cap R u) (ho : o ≤ T)
    {a b ε : ℝ} (hb : b < o) (hε : 0 < ε) :
    ∃ D, ∀ p q, (Lor.ofSlice g).Causal (chamber (Iio o)) q p →
      p 0 ∈ Icc a b → (s.front u).gap p ≤ -ε → p 0 - q 0 ≤ D := by
  let K : Set (ℝ × V 3) := Icc a b ×ˢ {x | rad x = 1}
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_rad_eq 1)
  suffices ∀ᶠ z in atTop ×ˢ 𝓝ˢ K, ∀ p q,
      (Lor.ofSlice g).Causal (chamber (Iio o)) q p →
      base p = z.2 → (s.front u).gap p ≤ -ε → p 0 - q 0 ≤ z.1 by
    obtain ⟨D, hD⟩ := this.curry.exists
    exact ⟨D, fun p q hc hp => hD.self_of_nhdsSet (base p) ⟨hp, rad_angle _⟩ p q hc rfl⟩
  simp only [hK.prod_nhdsSet_eq_biSup, eventually_iSup]
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  have ht' : t < o := ht.2.trans_lt hb
  have hs := h.hs.pos (t, x)
  -- Choose a launch whose graph radius here is bigger than the final radius minus ε.
  obtain ⟨c, -, hct, v, hv, hi, he⟩ := hout.approx (ht'.trans_le ho) (norm_small hx)
    (lt_add_of_pos_right _ (div_pos hε hs)) t
  have hw : Patch s g o τ H J R v (Ico c o) := { h with
    sub := fun _ ht => ht.2
    hu := hv.mono (Ico_subset_Ico_right ho) }
  obtain ⟨D, hD⟩ := launch hw hi
  have hslt : (s.front u).r (t, x) - ε < (s.front v).r (t, x) := by
    change s.center (t, x) - s.scale (t, x) * _ - ε < s.center (t, x) - s.scale (t, x) * _
    have he' := mul_lt_mul_of_pos_left he hs
    rw [mul_add, mul_div_cancel₀ _ hs.ne'] at he'
    linarith only [he']
  have hlt := ((h.reg.cd ht' hx).continuousAt.sub_const ε).eventually_lt
    (hw.reg.cd ⟨hct.le, ht'⟩ hx).continuousAt hslt
  have htime : ∀ᶠ y : ℝ × V 3 in 𝓝 (t, x), c < y.1 :=
    continuousAt_fst.eventually (eventually_gt_nhds hct)
  filter_upwards [(eventually_ge_atTop D).prod_mk (htime.and hlt)] with z hz
  intro p q hc heq hg
  obtain ⟨hzD, hzt, hzl⟩ := hz
  rw [← heq] at hzt hzl
  apply (hD p q hc hzt.le ?_).trans hzD
  rw [gap] at hg ⊢
  linarith only [hzl, hg]

lemma brief [SpeedAPI] [BarrierAPI] {T : ℝ} {cap : Set (V 3)}
    (h : Patch s g o τ H J R u (Iio o))
    (hout : HJ.Output τ H J T cap R u) (ho : o ≤ T) :
    (s.front u).BriefPast g (Iio o) := by
  intro b hb ε hε
  obtain ⟨a, ha⟩ := eventually_atBot.1 (h.hs.shrinks (ε / 3) (by positivity))
  obtain ⟨D, hD⟩ := h.hs.far (ε / 2) (by positivity)
  obtain ⟨D', hD'⟩ := compact h hout ho (a := a) hb hε
  refine ⟨max D D', fun p q hc ht hg => ?_⟩
  rcases le_total a (p 0) with hp|hp
  · exact (hD' p q hc ⟨hp, ht⟩ hg).trans (le_max_right ..)
  have hsmall : s.scale (base p) ≤ ε / 3 := ha _ hp _ (rad_angle _)
  have hz : -1 ≤ (u (base p)).1 :=
    (abs_le.mp (h.hu.height hc.right_mem.1 (norm_small (rad_angle _)))).1
  have hs := h.hs.pos (base p)
  have hdev : ε / 2 ≤ s.center (base p) - rad (sp p) := by
    change _ - (s.center (base p) - s.scale (base p) * (u (base p)).1) ≤ _ at hg
    linarith only [hsmall, hg, hε, mul_le_mul_of_nonneg_left hz hs.le]
  have hgt : 1 < s.height p := (one_lt_div hs).mpr (by linarith only [hsmall, hdev, hε])
  exact (hD p q hc hgt hdev).trans (le_max_left ..)

end Gauge

public theorem makeGaugeAPI [SpeedAPI] [BarrierAPI] : GaugeAPI where
  transfer {s g o τ H J _ _ R u} hs hg hout ho hJ hr :=
    have h : Gauge.Patch s g o τ H J R u (Iio o) :=
      ⟨hs, hg, hr, hJ, subset_rfl, hout.toStrong.mono (Iio_subset_Iio ho)⟩
    ⟨h.reg, h.outflow, Gauge.brief h hout ho,
     fun {t x} => h.tangent (q := (t, x)), fun {t x} => h.causal (q := (t, x))⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Graph.makeGaugeAPI

end

/-! # SpeedAPI -/

open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise

private lemma speedData {m : Mat 4 4} (hs : Sliced m) (x : V 3) {r : ℝ}
    (hr : 0 < r) (j : Slope) :
    SpeedData m (Pi.single 0 1) (normal x r j) :=
  hs.speedData_of_dot (v := tx 0 (angle x)) rfl
    (ne_of_eq_of_ne (normal_ray x hr j) one_ne_zero)

public theorem makeSpeedAPI : SpeedAPI where
  optimalAt {m} hs x {r} hr j := by
    let h := speedData hs x hr j
    have e : cov x r j (speedAt m x r j) = -minCov m (Pi.single 0 1) (normal x r j) := by
      rw [cov, speedAt, minCov, neg_smul, neg_sub, sub_neg_eq_add, add_comm]
      rfl
    refine ⟨?_, ?_, fun hv => hs.causal_nonneg hv, h.minVel_zero, h.minVel_slice_causal,
      h.minVel_null, ?_, ?_, ?_⟩
    · intro v hv
      rw [speedAt, neg_neg]
      exact hs.minSpeed_le _ hv
    · rw [speedAt, neg_neg]; exact h.minVel_dot
    · rw [e, bil_neg_neg]; exact h.minCov_null
    · rw [e, Matrix.mulVec_neg, Pi.neg_apply]
      exact neg_pos.mpr h.minCov_neg_zero
    · rw [e, Matrix.mulVec_neg, Pi.neg_apply, neg_smul]
      exact congrArg Neg.neg h.minCov_raise_zero
  speedAt_cd {_} _ {m} hs {x} hx {r} hr j :=
    (contDiffAt_fst.minSpeed contDiffAt_const
      ((normal_cd hx hr j).comp (m, x, r, j) contDiffAt_snd) (speedData hs _ hr j)).neg
  velocityAt_cd {_} _ {m} hs {x} hx {r} hr j :=
    contDiffAt_fst.minVel contDiffAt_const
      ((normal_cd hx hr j).comp (m, x, r, j) contDiffAt_snd) (speedData hs _ hr j)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Graph.makeSpeedAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph
