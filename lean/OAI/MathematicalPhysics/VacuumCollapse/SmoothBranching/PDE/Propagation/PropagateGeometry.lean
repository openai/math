module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateStep
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.SlabDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Dependence geometry

* `Step`: uniformly treat past and future.
* Straight cones using coarse speed bounds. Construct domains of
  dependence for local uniqueness and periodic slab uniqueness.
* Stability of domains under thickening. We allow radius growth
  towards the data to compensate cone drift; exponential suffices
  for C¹ metrics.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Propagation

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

noncomputable section

open SmoothBranching.Extensions

open Set _root_.Filter Topology
open scoped Matrix.Norms.Elementwise

/-- Compact-set Lipschitz bound using C¹ on a neighborhood. -/
public lemma lipschitz_of_c1
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → G}
    (hk : IsCompact K) (hf : ∀ x ∈ K, ContDiffAt ℝ 1 f x) :
    ∃ L, LipschitzOnWith L f K := by
  refine LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hk fun x hx => ?_
  obtain ⟨L, U, hx, hU⟩ := (hf x hx).exists_lipschitzOnWith
  exact ⟨L, U, nhdsWithin_le_nhds hx, hU⟩

variable {g : V 4 → Mat 4 4} {K B : Set (V 4)} {x : V 4} {s : ℝ}

/-- `s=1`: future; `s=-1`: past. -/
@[expose] public def Step (s : ℝ) (g : V 4 → Mat 4 4) (K : Set (V 4)) (x : V 4) : Prop :=
  ∀ v, (Cone.ofSlice (g x)).time v → ∀ᶠ h in 𝓝[>] (0 : ℝ), x + h • (s • v) ∈ K

public lemma step_pos : Step 1 g K x ↔ FutureStep g K x := by
  simp only [Step, one_smul]
  exact ⟨fun h v ht hv => h v ⟨hv, ht⟩, fun h v hv => h v hv.2 hv.1⟩

public lemma step_neg : Step (-1) g K x ↔ PastStep g K x := by
  simp only [Step, neg_smul, one_smul, smul_neg, ← sub_eq_add_neg]
  exact ⟨fun h v ht hv => h v ⟨hv, ht⟩, fun h v hv => h v hv.2 hv.1⟩

public lemma oriented_piece (h : Depends g K B) (hx : x ∈ K) :
    ∃ L, IsCompact L ∧ x ∈ L ∧ L ⊆ K ∧
      ∃ s : ℝ, |s| = 1 ∧ ∀ y ∈ L, Step s g L y ∨ y ∈ B := by
  obtain ⟨k, hk, hx, hsub, a, hs⟩ := h x hx
  rcases le_total (x 0) a with hxa | hax
  · refine ⟨k ∩ {y | y 0 ≤ a}, hk.inter_right (isClosed_le (continuous_apply 0) continuous_const),
      ⟨hx, hxa⟩, inter_subset_left.trans hsub, 1, abs_one, fun y hy => ?_⟩
    refine (hs y hy.1).imp_left fun h => step_pos.mpr ?_
    obtain ⟨hya, hy⟩ := h.resolve_left fun he => he.1.not_ge hy.2
    exact hy.inter (.of_mem_nhds <| (continuous_apply 0).continuousAt (ge_mem_nhds hya))
  · refine ⟨k ∩ {y | a ≤ y 0}, hk.inter_right (isClosed_le continuous_const (continuous_apply 0)),
      ⟨hx, hax⟩, inter_subset_left.trans hsub, -1, by simp, fun y hy => ?_⟩
    refine (hs y hy.1).imp_left fun h => step_neg.mpr ?_
    obtain ⟨hay, hy⟩ := h.resolve_right fun he => he.1.not_ge hy.2
    exact hy.inter (.of_mem_nhds <| (continuous_apply 0).continuousAt (le_mem_nhds hay))

public lemma depends_step (hs : |s| = 1) (hk : IsCompact K)
    (h : ∀ y ∈ K, Step s g K y ∨ y ∈ B) : Depends g K B := by
  rcases (abs_eq zero_le_one).mp hs with rfl | rfl
  · exact .backward hk fun y hy => (h y hy).imp_left step_pos.mp
  · exact .forward hk fun y hy => (h y hy).imp_left step_neg.mp

private lemma uniform_radius {E' : Type} [MetricSpace E'] {k U : Set E'}
    (hk : IsCompact k) (h : ∀ x ∈ k, U ∈ 𝓝 x) :
    ∃ ε > 0, ∀ x ∈ k, ∀ y, dist y x ≤ ε → y ∈ U := by
  obtain ⟨ε, hε, hsub⟩ := hk.exists_cthickening_subset_open isOpen_interior
    (show k ⊆ interior U from fun x hx => mem_interior_iff_mem_nhds.mpr (h x hx))
  exact ⟨ε, hε, fun x hx y hd => interior_subset
    (hsub (Metric.mem_cthickening_of_dist_le _ _ _ _ hx hd))⟩

/-! ## Coarse cones

`tent C x a R` uses a separate center x and slice time a.
-/

variable {y : V 4} {a C R : ℝ} {I : Set ℝ}

private def tent (C : ℝ) (x : V 4) (a R : ℝ) : Set (V 4) :=
  {y | dist y x + C * |y 0 - a| ≤ R}

private lemma tent_subset (hC : 0 ≤ C) : tent C x a R ⊆ Metric.closedBall x R :=
  fun _ hy => (le_add_of_nonneg_right (mul_nonneg hC (abs_nonneg _))).trans hy

private lemma compact_tent (hC : 0 ≤ C) : IsCompact (tent C x a R) :=
  (isCompact_closedBall x R).of_isClosed_subset
    (isClosed_le (by fun_prop) continuous_const) (tent_subset hC)

private lemma tent_mem (hR : 0 < R) : tent C x (x 0) R ∈ 𝓝 x :=
  (show ContinuousAt (fun y => dist y x + C * |y 0 - x 0|) x by fun_prop)
    (ge_mem_nhds (by simpa using hR))

private def Speed (C : ℝ) (g : Mat 4 4) : Prop :=
  ∀ v, (Cone.ofSlice g).time v → ‖v‖ ≤ C * v 0

private lemma compact_speed {S : Set (Mat 4 4)} (hS : IsCompact S)
    (h : ∀ G ∈ S, Sliced G) :
    ∃ C ≥ 0, ∃ η > 0, ∀ G ∈ S, ∀ b, dist b G ≤ η → Speed C b := by
  obtain ⟨C, hC, hc⟩ := exists_uniform_speed hS h
  refine ⟨C, hC.le, uniform_radius (U := {b | Speed C b}) hS fun G hG => ?_⟩
  refine nhds_le_nhdsSet hG (hc.mono fun b hb v hv => ?_)
  simpa only [abs_of_pos hv.2] using hb v hv.1.le

private lemma step_time {t v : ℝ} (hs : |s| = 1) (ht : s * t < s * a) (hv : 0 < v) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ),
      (t + h * (s * v) ∈ uIcc t a) ∧ |t + h * (s * v) - a| = |t - a| - h * v := by
  have small : ∀ᶠ h in 𝓝 (0 : ℝ), h * v < s * a - s * t :=
    (continuous_id.mul continuous_const).continuousAt.eventually
      (gt_mem_nhds (by simpa using sub_pos.mpr ht))
  filter_upwards [small.filter_mono nhdsWithin_le_nhds, eventually_mem_nhdsWithin] with h hh hpos
  have hnon := (mul_pos (show 0 < h from hpos) hv).le
  rw [mem_uIcc]
  rcases (abs_eq zero_le_one).mp hs with rfl | rfl
  · simp only [one_mul] at ht hh ⊢
    have he := (lt_sub_iff_add_lt').mp hh
    rw [abs_of_neg (sub_neg.mpr he), abs_of_neg (sub_neg.mpr ht)]
    exact ⟨.inl ⟨le_add_of_nonneg_right hnon, he.le⟩, by ring⟩
  · simp only [neg_mul, one_mul, neg_lt_neg_iff, neg_sub_neg, mul_neg, ← sub_eq_add_neg] at ht hh ⊢
    have he := lt_sub_comm.mp hh
    rw [abs_of_pos (sub_pos.mpr he), abs_of_pos (sub_pos.mpr ht)]
    exact ⟨.inr ⟨he.le, sub_le_self _ hnon⟩, by ring⟩

private lemma step_tent (hs : |s| = 1) (hy : y ∈ tent C x a R)
    (ht : s * y 0 < s * a) (hv : Speed C (g y)) :
    Step s g (tent C x a R) y := by
  intro v hv'
  filter_upwards [step_time hs ht hv'.2, eventually_mem_nhdsWithin] with h he hh
  have hd : dist (y + h • s • v) x ≤ h * (C * v 0) + dist y x := by
    refine (dist_triangle _ y _).trans ?_
    rw [add_comm y, dist_add_self_left, norm_smul, norm_smul,
      Real.norm_of_nonneg (le_of_lt hh), Real.norm_eq_abs, hs, one_mul]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (hv v hv') (le_of_lt hh)) _
  change dist _ _ + C * |y 0 + h * (s * v 0) - a| ≤ _
  rw [he.2]
  calc
    _ ≤ _ := add_le_add_left hd _
    _ = dist y x + C * |y 0 - a| := by ring
    _ ≤ R := hy

public lemma step_slab (hs : |s| = 1) (hI : I.OrdConnected) (ha : a ∈ I)
    (hy : y ∈ slab I) (ht : s * y 0 < s * a) :
    Step s g (slab I) y :=
  fun _ hv => (step_time hs ht hv.2).mono fun _ h => hI.uIcc_subset hy ha h.1

public lemma Step.inter {L : Set (V 4)} (hk : Step s g K x) (hl : Step s g L x) :
    Step s g (K ∩ L) x :=
  fun v hv => (hk v hv).and (hl v hv)

private lemma slice_or (h : ∀ s : ℝ, |s| = 1 → s * x 0 < s * a → Step s g K x) :
    SliceStep a g K x ∨ x 0 = a := by
  rcases lt_trichotomy (x 0) a with ht | ht | ht
  · exact .inl (.inr ⟨ht, step_pos.mp (h 1 abs_one (by simpa using ht))⟩)
  · exact .inr ht
  · exact .inl (.inl ⟨ht, step_neg.mp (h (-1) (by simp) (by simpa using ht))⟩)

/-- A compact piece connecting the given point back to initial time. -/
public lemma slab_piece
    (hI : I.OrdConnected) (ha : a ∈ I)
    (hg : ContinuousOn g (slab I))
    (hs : ∀ x ∈ slab I, Sliced (g x))
    (hp : ∀ t ∈ I, IsPeriodic (slice g t))
    (hx : x ∈ slab I) :
    ∃ L, IsCompact L ∧ x ∈ L ∧ L ⊆ slab (uIcc a (x 0)) ∧
      ∀ y ∈ L, SliceStep a g L y ∨ y 0 = a := by
  let J := uIcc a (x 0)
  have hJ : J ⊆ I := hI.uIcc_subset ha hx
  have himg : IsCompact (g '' slab J) :=
    (PerOn.mono hp hJ).isCompact_image isCompact_uIcc (hg.mono (slab_mono hJ))
  obtain ⟨C, hC, η, hη, hc⟩ := compact_speed himg (by
    rintro _ ⟨y, hy, rfl⟩
    exact hs y (hJ hy))
  refine ⟨tent C x a (C * |x 0 - a|) ∩ slab J,
    (compact_tent hC).inter_right (isClosed_slab isCompact_uIcc.isClosed),
    ⟨by simp [tent], right_mem_uIcc⟩, inter_subset_right, ?_⟩
  intro y hy
  have hv := hc _ (mem_image_of_mem g hy.2) _ (by rw [dist_self]; exact hη.le)
  exact slice_or fun _ hs ht => (step_tent hs hy.1 ht hv).inter
    (step_slab hs ordConnected_uIcc left_mem_uIcc hy.2 ht)

public lemma slab_depends
    (hI : I.OrdConnected) (ha : a ∈ I)
    (hg : ContinuousOn g (slab I))
    (hs : ∀ x ∈ slab I, Sliced (g x))
    (hp : ∀ t ∈ I, IsPeriodic (slice g t)) :
    Depends g (slab I) {x | x 0 = a} := by
  intro x hx
  obtain ⟨L, hL, hxL, hsub, hstep⟩ := slab_piece hI ha hg hs hp hx
  exact ⟨L, hL, hxL, hsub.trans (slab_mono (hI.uIcc_subset ha hx)), a, hstep⟩

/-- Apply slab uniqueness inside a closed region of dependence. -/
public lemma slab_forward
    (hI : I.OrdConnected) (ha : a ∈ I)
    (hg : ContinuousOn g (slab I))
    (hs : ∀ x ∈ slab I, Sliced (g x))
    (hp : ∀ t ∈ I, IsPeriodic (slice g t))
    (hk : IsClosed K) (hsub : K ⊆ slab I)
    (hle : ∀ x ∈ K, a ≤ x 0)
    (hstep : ∀ x ∈ K, a < x 0 → PastStep g K x) :
    Depends g K {x | x 0 = a} := by
  intro x hx
  obtain ⟨L, hL, hxL, -, hs⟩ := slab_piece hI ha hg hs hp (hsub hx)
  refine ⟨L ∩ K, hL.inter_right hk, ⟨hxL, hx⟩, inter_subset_right, a, fun y hy => ?_⟩
  refine (hs y hy.1).imp_left fun h => .inl ?_
  obtain ⟨hay, hL⟩ := h.resolve_right fun h => h.1.not_ge (hle y hy.2)
  exact ⟨hay, hL.inter (hstep y hy.2 hay)⟩

private lemma germ_speed (hg : ContinuousAt g x) (hs : Sliced (g x)) :
    ∃ C ≥ 0, ∀ᶠ y in 𝓝 x, Speed C (g y) := by
  obtain ⟨C, hC, hc⟩ := hs.eventually_speed
  exact ⟨C, hC.le, (hg.eventually hc).mono fun _ hy v hv => hy v hv.2.le hv.1.le⟩

public lemma germ (hg : ContinuousAt g x) (hs : Sliced (g x))
    {U : Set (V 4)} (hU : U ∈ 𝓝 x) :
    ∃ K ∈ 𝓝 x, K ⊆ U ∧ Depends g K {y | y 0 = x 0} := by
  obtain ⟨C, hC, hc⟩ := germ_speed hg hs
  obtain ⟨R, hR, hR'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hU hc)
  have ht := (tent_subset (a := x 0) hC).trans hR'
  exact ⟨_, tent_mem hR, ht.trans inter_subset_left, .compact (compact_tent hC) (x 0)
    (fun _ hy => slice_or fun _ hs h => step_tent hs hy h (ht hy).2)⟩

public lemma localize
    (hK : IsClosed K) (hx : x ∈ K)
    (hg : ContinuousAt g x) (hs : Sliced (g x))
    (hp : ∀ᶠ y in 𝓝 x, y ∈ K → PastStep g K y)
    {U : Set (V 4)} (hU : U ∈ 𝓝 x) :
    ∀ᶠ a in 𝓝[<] (x 0), ∃ L, IsCompact L ∧ x ∈ L ∧ L ⊆ K ∩ U ∧ Depends g L {y | y 0 = a} := by
  obtain ⟨C, hC, hc⟩ := germ_speed hg hs
  obtain ⟨R, hR, hR'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem hU (hc.and hp))
  have hxt : ∀ᶠ a in 𝓝 (x 0), x ∈ tent C x a R :=
    (show ContinuousAt (fun a => dist x x + C * |x 0 - a|) (x 0) by fun_prop).eventually
      (ge_mem_nhds (by simpa using hR))
  filter_upwards [hxt.filter_mono nhdsWithin_le_nhds, eventually_mem_nhdsWithin] with a hxt ha
  have ht := (tent_subset (a := a) hC).trans hR'
  let L := tent C x a R ∩ K ∩ slab (Ici a)
  have hL : IsCompact L :=
    ((compact_tent hC).inter_right hK).inter_right (isClosed_slab isClosed_Ici)
  have ha' : a ≤ x 0 := le_of_lt ha
  refine ⟨L, hL, ⟨⟨hxt, hx⟩, ha'⟩, fun y hy => ⟨hy.1.2, (ht hy.1.1).1⟩, .forward hL ?_⟩
  rintro y ⟨⟨hyt, hy⟩, hya⟩
  rcases (show a ≤ y 0 from hya).eq_or_lt with he | he
  · exact .inr he.symm
  · have hs : |(-1 : ℝ)| = 1 := by simp
    have hv := step_neg.mp (step_tent hs hyt (by simpa using he) (ht hyt).2.1)
    exact .inl ((hv.inter ((ht hyt).2.2 hy)).inter (.of_mem_nhds
      ((continuous_apply 0).continuousAt (le_mem_nhds he))))

/-! ## Moving tents

For stability (in particular to propagate *germ* equalities), thicken a
compact piece K to the union of tents centered at all x in K. To verify
the step property at y in the tent centered at x, usually we step x too;
the new y remains in the new tent if the radius grows fast enough and
the step vectors are close (`move`). The cone comparison (`adjust`)
costs a rate controlled by metric Lipschitz norm.

It is important that data localized on a time slice can still suffice:
when the center is already at data and y has further to go, y can step
*without* moving the center, thanks to the tent shape (`step_tent`).
-/

variable {r : V 4 → ℝ} {D : ℝ}

/-- Radius grows at relative rate `D` in oriented time. -/
private def Grows (s D : ℝ) (r : V 4 → ℝ) :=
  ∀ (x w : V 4) (h : ℝ), r x + h * D * r x * w 0 ≤ r (x + h • s • w)

private lemma exists_radius (hk : IsCompact K) (hs : |s| = 1)
    (D : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r, Continuous r ∧ Grows s D r ∧ (∀ x, 0 < r x) ∧ ∀ x ∈ K, r x ≤ δ := by
  obtain ⟨M, hM⟩ := (hk.image ((continuous_const (y := s * D)).mul
    (continuous_apply 0))).bddAbove
  let r (x : V 4) := δ * Real.exp (s * D * x 0 - M)
  have hp (x) : 0 < r x := mul_pos hδ (Real.exp_pos _)
  refine ⟨r, by unfold r; fun_prop, ?_, hp, ?_⟩
  · intro x w h
    have he : r (x + h • s • w) = r x * Real.exp (h * D * w 0) := by
      unfold r
      rw [mul_assoc δ, ← Real.exp_add]
      congr 2
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rcases (abs_eq zero_le_one).mp hs with rfl | rfl <;> ring
    calc
      _ = r x * (h * D * w 0 + 1) := by ring
      _ ≤ _ := he.symm ▸ mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (hp x).le
  · intro x hx
    have hx' : s * D * x 0 ≤ M := hM (mem_image_of_mem _ hx)
    exact mul_le_of_le_one_right hδ.le (Real.exp_le_one_iff.mpr (sub_nonpos.mpr hx'))

/-- A step in direction `v` fits within the moving tent if its center
can step in sufficiently close direction `w`. -/
private lemma move {v w : V 4} {h : ℝ}
    (hs : |s| = 1) (hC : 0 ≤ C)
    (hr : Grows s ((1 + C) * D) r)
    (hy : y ∈ tent C x (x 0) (r x))
    (he : dist v w ≤ D * r x * w 0)
    (hh : 0 ≤ h) :
    let z := x + h • s • w
    y + h • s • v ∈ tent C z (z 0) (r z) := by
  let dv := h • s • v
  let dw := h • s • w
  have hd : dist dv dw ≤ h * (D * r x * w 0) := by
    unfold dv dw
    rw [dist_smul₀, dist_smul₀, Real.norm_of_nonneg hh, Real.norm_eq_abs, hs, one_mul]
    exact mul_le_mul_of_nonneg_left he hh
  change dist y x + C * dist (y 0) (x 0) ≤ _ at hy
  change dist (y + dv) (x + dw) + C * dist (y 0 + dv 0) (x 0 + dw 0) ≤ _
  calc
    _ ≤ (dist y x + dist dv dw) + C * (dist (y 0) (x 0) + dist dv dw) :=
      add_le_add (dist_add_add_le ..) (mul_le_mul_of_nonneg_left
        ((dist_add_add_le ..).trans (add_le_add_right (dist_le_pi_dist ..) _)) hC)
    _ = (dist y x + C * dist (y 0) (x 0)) + (1 + C) * dist dv dw := by ring
    _ ≤ r x + (1 + C) * (h * (D * r x * w 0)) :=
      add_le_add hy (mul_le_mul_of_nonneg_left hd (add_nonneg zero_le_one hC))
    _ = r x + h * ((1 + C) * D) * r x * w 0 := by ring
    _ ≤ _ := hr x w h

private def inflate (K : Set (V 4)) (C : ℝ) (r : V 4 → ℝ) : Set (V 4) :=
  {y | ∃ x ∈ K, y ∈ tent C x (x 0) (r x)}

private lemma compact_inflate (hk : IsCompact K) (hC : 0 ≤ C)
    (hr : Continuous r) : IsCompact (inflate K C r) := by
  obtain ⟨R, hR⟩ := (hk.image hr).bddAbove
  let T : Set (V 4 × V 4) := {p | p.2 ∈ tent C p.1 (p.1 0) (r p.1)}
  have ht : IsClosed T := isClosed_le (by fun_prop) (hr.comp continuous_fst)
  have he : inflate K C r = Prod.snd '' ((K ×ˢ Metric.cthickening R K) ∩ T) := by
    ext y
    constructor
    · rintro ⟨x, hx, hy⟩
      have hdist : dist y x ≤ R :=
        (Metric.mem_closedBall.mp (tent_subset hC hy)).trans (hR (mem_image_of_mem r hx))
      exact ⟨(x, y), ⟨⟨hx, Metric.mem_cthickening_of_dist_le _ _ _ _ hx hdist⟩, hy⟩, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.1, hp.1.1, hp.2⟩
  rw [he]
  exact ((hk.prod hk.cthickening).inter_right ht).image continuous_snd

/-- Adjust a direction by adding a small multiple of the slice-normal. -/
private lemma adjust {G b : Mat 4 4} (h : Sliced G) (hc : Speed C b)
    {L M : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R) (he : dist G b ≤ L * R)
    (hM : ‖G⁻¹‖ ≤ M) (v : V 4) (hv : (Cone.ofSlice b).time v) :
    ∃ w, (Cone.ofSlice G).time w ∧
      dist v w ≤ (4 ^ 2 * C ^ 2 * L * M) * R * w 0 := by
  let N := -G⁻¹.col 0
  have hn : (Cone.ofSlice G).time N := h.inv_col_time
  have hv0 : 0 < v 0 := hv.2
  let r := (4 ^ 2 * C ^ 2 * L) * R * v 0
  have hr : 0 ≤ r := by unfold r; positivity
  have htime : v 0 ≤ (v + r • N) 0 :=
    le_add_of_nonneg_right (mul_nonneg hr hn.2.le)
  refine ⟨v + r • N, ⟨?_, hv0.trans_le htime⟩, ?_⟩
  · have hbound : bil (G - b) v v ≤ r * v 0 := by
      have hc' := hc v hv
      rw [dist_eq_norm] at he
      calc
        _ ≤ _ := (le_abs_self _).trans (abs_bil_le (G - b) v v)
        _ ≤ (4 : ℝ) ^ 2 * (L * R) * (C * v 0) * (C * v 0) := by
          have hcv := (norm_nonneg _).trans hc'
          norm_num
          gcongr
        _ = r * v 0 := by unfold r; ring
    rw [sub_bil] at hbound
    have hstrict : bil G v v < r * v 0 := by
      linarith only [hbound, show bil b v v < 0 from hv.1]
    have hnormal : bil G v N = -v 0 := by
      unfold N
      rw [bil_neg_right, ← Matrix.mulVec_single_one,
        h.toLorentz.bil_raise_right, single_dotProduct, one_mul]
    rw [bil_add_self h.isSymm, bil_smul_smul, bil_smul_right, hnormal]
    linarith only [hstrict, mul_nonneg hr hv0.le,
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r) hn.1.le]
  · have hM' := (norm_nonneg _).trans hM
    rw [add_comm v, dist_add_self_right, norm_smul, Real.norm_of_nonneg hr, add_comm _ v]
    calc
      _ ≤ r * M := mul_le_mul_of_nonneg_left (by
        unfold N
        rw [norm_neg]
        exact (norm_col_le ..).trans hM) hr
      _ = (4 ^ 2 * C ^ 2 * L * M) * R * v 0 := by unfold r; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left htime (by positivity)

private lemma comparison (hk : IsCompact K)
    (hg : ∀ x ∈ K, ContDiffAt ℝ 1 g x) (hsl : ∀ x ∈ K, Sliced (g x)) :
    ∃ δ > (0 : ℝ), ∃ C ≥ 0, ∃ D : ℝ,
      ∀ x ∈ K, ∀ R ≤ δ, ∀ y, dist y x ≤ R → ∀ b, dist b (g y) ≤ R →
        Speed C b ∧ ∀ v, (Cone.ofSlice b).time v →
          ∃ w, (Cone.ofSlice (g x)).time w ∧ dist v w ≤ D * R * w 0 := by
  have hg' : ContinuousOn g K := fun x hx => (hg x hx).continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := hk.exists_bound_of_continuousOn
    (hg'.matrix_inv fun x hx => (hsl x hx).toLorentz.det_ne)
  obtain ⟨C, hC, η, hη, hc⟩ := compact_speed (hk.image_of_continuousOn hg') (by
    rintro _ ⟨x, hx, rfl⟩
    exact hsl x hx)
  have hopen : IsOpen {x | ContDiffAt ℝ 1 g x} :=
    isOpen_iff_mem_nhds.mpr fun x hx => ContDiffAt.eventually hx (by simp)
  obtain ⟨K', hk', hsub, hreg⟩ := exists_compact_between hk hopen (fun x hx => hg x hx)
  obtain ⟨δ, hδ, hnear⟩ := uniform_radius hk fun x hx =>
    mem_interior_iff_mem_nhds.mp (hsub hx)
  obtain ⟨L, hL⟩ := lipschitz_of_c1 hk' (f := g) fun _ hx => hreg hx
  have hpos : (0 : ℝ) < 1 + L := by positivity
  refine ⟨min δ (η / (1 + L)), lt_min hδ (div_pos hη hpos), C, hC,
    4 ^ 2 * C ^ 2 * (1 + L) * M, ?_⟩
  intro x hx R hR y hy b hb
  obtain ⟨hδ', hη'⟩ := le_min_iff.mp hR
  have he : dist b (g x) ≤ (1 + L) * R := by
    rw [add_mul, one_mul]
    refine (dist_triangle _ (g y) _).trans (add_le_add hb ?_)
    exact (hL.dist_le_mul y (hnear x hx y (hy.trans hδ')) x (interior_subset (hsub hx))).trans
      (mul_le_mul_of_nonneg_left hy L.coe_nonneg)
  have hv := hc _ (mem_image_of_mem _ hx) _ (he.trans ((le_div_iff₀' hpos).mp hη'))
  rw [dist_comm] at he
  exact ⟨hv, adjust (hsl x hx) hv hpos.le (dist_nonneg.trans hy) he (hM x hx)⟩

/-- Thickening, with quantitative information on where step can fail.
The new bad points are close to and further towards data than an old bad
point. Robust under metric perturbation. -/
public lemma stable
    (hk : IsCompact K) (hs : |s| = 1)
    (hg : ∀ x ∈ K, ContDiffAt ℝ 1 g x) (hsl : ∀ x ∈ K, Sliced (g x))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L, IsCompact L ∧ (∀ x ∈ K, L ∈ 𝓝 x) ∧
      (∀ y ∈ L, ∃ x ∈ K, dist y x ≤ ε) ∧
      ∃ η > 0, ∀ (g' : V 4 → Mat 4 4), ∀ y ∈ L, dist (g' y) (g y) ≤ η →
        Step s g' L y ∨ ∃ x ∈ K, dist y x ≤ ε ∧ s * x 0 ≤ s * y 0 ∧ ¬ Step s g K x := by
  obtain ⟨δ, hδ, C, hC, D, hcmp⟩ := comparison hk hg hsl
  obtain ⟨r, hr, hgrow, hp, hu⟩ := exists_radius hk hs ((1 + C) * D) (lt_min hδ hε)
  obtain ⟨η, hη, hlo⟩ := hk.exists_forall_le' hr.continuousOn fun x _ => hp x
  refine ⟨inflate K C r, compact_inflate hk hC hr, ?_, ?_, η, hη, ?_⟩
  · exact fun x hx => mem_of_superset (tent_mem (C := C) (hp x)) fun _ hy => ⟨x, hx, hy⟩
  · rintro y ⟨x, hx, hy⟩
    exact ⟨x, hx, (Metric.mem_closedBall.mp (tent_subset hC hy)).trans
      (le_min_iff.mp (hu x hx)).2⟩
  rintro g' y ⟨x, hx, hy⟩ he
  obtain ⟨hδ', hε'⟩ := le_min_iff.mp (hu x hx)
  have hd : dist y x ≤ r x := tent_subset hC hy
  obtain ⟨hv, hw⟩ := hcmp x hx _ hδ' y hd (g' y) (he.trans (hlo x hx))
  rcases lt_or_ge (s * y 0) (s * x 0) with ht | ht
  · -- y can step without moving the center.
    left
    intro v vtim
    exact (step_tent hs hy ht hv v vtim).mono fun _ hy' => ⟨x, hx, hy'⟩
  by_cases hstep : Step s g K x
  · left
    intro v vtim
    obtain ⟨w, wtim, hdist⟩ := hw v vtim
    filter_upwards [hstep w wtim, eventually_mem_nhdsWithin] with h hstep hh
    exact ⟨_, hstep, move hs hC hgrow hy hdist (le_of_lt hh)⟩
  · exact .inr ⟨x, hx, hd.trans hε', ht, hstep⟩

public lemma depends_nhds
    (h : Depends g K B) (hB : IsClosed B)
    (hg : ∀ x ∈ K, ContDiffAt ℝ 1 g x)
    (hs : ∀ x ∈ K, Sliced (g x))
    {U V' : Set (V 4)} (hU : ∀ x ∈ K, U ∈ 𝓝 x) (hV : ∀ x ∈ K ∩ B, V' ∈ 𝓝 x) :
    ∃ L, (∀ x ∈ K, L ∈ 𝓝 x) ∧ L ⊆ U ∧ Depends g L V' := by
  let S := {L | L ⊆ U ∧ Depends g L V'}
  refine ⟨⋃₀ S, ?_, sUnion_subset fun _ h => h.1, ?_⟩
  · intro x hx
    obtain ⟨k, hk, hx, hsub, s, hs', hstep⟩ := oriented_piece h hx
    obtain ⟨δ, hδ, hu⟩ := uniform_radius hk (fun y hy => hU y (hsub hy))
    obtain ⟨ε, hε, hv⟩ := uniform_radius (hk.inter_right hB)
      (fun y hy => hV y ⟨hsub hy.1, hy.2⟩)
    obtain ⟨L, hL, hn, hd, η, hη, hst⟩ := stable hk hs'
      (fun y hy => hg y (hsub hy)) (fun y hy => hs y (hsub hy)) (lt_min hδ hε)
    have hlu : L ⊆ U := by
      intro y hy
      obtain ⟨z, hz, he⟩ := hd y hy
      exact hu z hz y (le_min_iff.mp he).1
    have hdep : Depends g L V' := by
      refine depends_step hs' hL fun y hy =>
        (hst g y hy (by rw [dist_self]; exact hη.le)).imp_right ?_
      rintro ⟨z, hz, he, -, hbad⟩
      exact hv z ⟨hz, (hstep z hz).resolve_left hbad⟩ y (le_min_iff.mp he).2
    exact mem_of_superset (hn x hx) (subset_sUnion_of_mem (show L ∈ S from ⟨hlu, hdep⟩))
  · rintro x ⟨L, hL, hx⟩
    obtain ⟨k, hk, hx, hsub, hs⟩ := hL.2 x hx
    exact ⟨k, hk, hx, hsub.trans (subset_sUnion_of_mem hL), hs⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Propagation
