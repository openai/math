module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Page
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Single.Fourier

/-!
# Symbol profiles

Proof of the part on profiles in the single-scale calculus (see
ADS for background and `SnapAPI` for setting).
These have finite Schwartz bounds in the frame frequency variable,
uniform with Lipschitz dependence in the base point. In the enhanced
case (`2 ≤ k`) we use a type of C¹¹ regularity in that dependence.

We give:
* Criteria for testing these properties in local coordinates, in
  terms of joint derivatives, under gluing across the wall.
* Product and derivative rules. In particular base derivatives
  in the enhanced case again have Lipschitz dependence.
* Preservation under Fourier transform and passage to chart
  frequencies; see also `Panel` for such operations locally.

Standard analysis, with some care about the finite orders. No
regularity of order higher than two in the base is needed here in
the algebra or the Fourier estimates. (The optional joint derivative
criterion asks for more.)

Guide:
* `panel` and `profile_mk` to test in charts.
* `frame_profile` to estimate frame derivatives in the enhanced
  case. We appeal to the local result on base derivatives of
  `Panel`, which followed from comparing order-two Taylor
  estimates at nearby points (see `CapSys.Fourier`). From that
  we also obtain continuity of the derivative; `profile_cm`.
* `ift_profile` and `ift_frame` for inverse Fourier transforms.
* `glue_profile`: matching signs or splitting the segment through
  an intermediate point on the wall. Taylor estimates across this
  point use the matching derivatives and their Lipschitz bounds.
* `profile_of_jet`: Taylor via segment averaging as in
  `jet_taylor`.
* `profile_bilinear` and `with_base` for products.
* `chart_panel`: implements also the passage from frame to chart
  frequency, via `Panel.feed`. Costs two orders of regularity
  and decay.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Single

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open Micro Ultra
open scoped ContDiff Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open scoped FastInstances.Normed
open Filter MeasureTheory
open scoped Ultra.Grow

variable {b : Budget} {A B r : Hy ℝ} {m n k : ℕ}
variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
variable {E F G : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
variable {d : Page} {s : Hy d.Chart} {x y : Hy d.Vec} {a : Hy (d.M → d.Vec → E)}

lemma dim_le (d : Page) : d.dim ≤ 4 := by cases d <;> decide

/-! ## Testing in charts -/

section
variable [LocalGeoAPI]

lemma cover (p : Hy d.M) : ∃ (s : Hy d.Chart) (x : Hy d.Vec),
    Ev (‖x‖ ≤ 1/16) ∧ Ev (d.pt s x = p) := by
  have h : Ev (∃ (s : d.Chart) (x : d.Vec), ‖x‖ ≤ 1/16 ∧ d.pt s x = p) :=
    .of_forall (d.cover p)
  simpa only [ev_exists, ev_and] using h

omit [LocalGeoAPI] in
lemma small_of_half {x : Hy (V m)} (hx : Ev (‖x‖ ≤ 1/16)) : Small x :=
  hx.mono fun hx => hx.trans (by norm_num)

variable [HPeriod]

lemma cdist_pt (b : Budget) (s : Hy d.Chart) (hx : Wide x) (hy : Wide y) :
    d.cdist (d.pt s x) (d.pt s y) ≐[b] ‖x-y‖ := by
  obtain ⟨C,_,h⟩ := d.dist_pt
  constructor
  · apply Budget.Bound.trans (y := C * ‖x-y‖) _ (by ugrow [])
    apply Budget.Bound.of_le (.of_forall (d.cdist_nonneg ..))
    exact (hx.and hy).mono fun hh => (h s x y hh.1 hh.2).1
  · apply Budget.Bound.trans (y := C * d.cdist (d.pt s x) (d.pt s y)) _ (by ugrow [])
    apply b_le
    exact (hx.and hy).mono fun hh => (h s x y hh.1 hh.2).2

/-- Either the points are uniformly separated or one chart covers both. -/
lemma near_or_far (b : Budget) (s : Hy d.Chart) {c r : ℝ} (hc : c ≤ 25/64) (hr : c < r)
    (hx : Ev (‖x‖ ≤ c)) (q : Hy d.M) :
    Ev (d.valid s q ∧ ‖d.focus s q‖ < r) ∨ 1 ≲[b] d.cdist (d.pt s x) q := by
  obtain ⟨ε,hε,h⟩ := d.near_pt hc hr
  by_cases hq : Ev (d.cdist (d.pt s x) q ≤ ε)
  · exact .inl ((hx.and hq).mono fun hh => h s x hh.1 q hh.2)
  · right
    ugrow [ev_not.mpr hq, hε]

end

/-- Base pullback, keeping frame frequency. -/
abbrev here {E : Type} (s : d.Chart) (a : d.M → E) (x : d.Vec) : E :=
  a (d.pt s x)

section
variable [LocalGeoAPI] [HPeriod] [NormedSpace ℝ E]

lemma panel (h : Profile d b A r n k a) (s : Hy d.Chart) :
    Panel b A r n k (here s a) where
  fleet _ := h.fleet _
  lip hx hy := (h.lip _ _).mono (by ugrow [cdist_pt b s hx hy])
  quad hk hx hy := by
    simp only [tailX, Pi.sub_def, dx, dex]
    exact h.quad hk s _ _ hx hy
  diff hk hx := ((h.diff hk).and hx).mono fun hh => hh.1 s _ hh.2

/-- Enough to check Fleet and Lipschitz in chart coordinates on the
smaller cube, for periodic symbols. -/
lemma profile_mk [BaseAPI] (hr : Ev (1 ≤ r)) (hp : Ev (d.Per a))
    (hf : ∀ (s : Hy d.Chart) (x : Hy d.Vec), Small x → Fleet b A n (here s a x))
    (hl : ∀ (s : Hy d.Chart) (x y : Hy d.Vec), Small x → Small y →
      Fleet b (A * r * ‖x-y‖) n (here s a x - here s a y))
    (hq : 2 ≤ k → ∀ (s : Hy d.Chart) (x y : Hy d.Vec), Small x → Small y →
      Fleet b (A*r^2*‖y-x‖^2) n (tailX (here s a) x y))
    (hd : 2 ≤ k → ∀ (s : Hy d.Chart) (x : Hy d.Vec), Small x →
      Ev (∀ ξ, DifferentiableAt ℝ (fun y => here s a y ξ) x)) :
    Profile d b A r n k a := by
  have f (p : Hy d.M) : Fleet b A n (a p) := by
    obtain ⟨s,x,hx,h⟩ := cover p
    exact (hf s x (small_of_half hx)).congr (h.mono fun h => congrArg a h)
  refine ⟨f, fun p q => ?_, ?_, ?_⟩
  · obtain ⟨s,x,hx,he⟩ := cover p
    have sx := small_of_half hx
    rcases near_or_far b s (r := 1/8) (by norm_num) (by norm_num) hx q with h | h
    · let y : Hy d.Vec := d.focus s q
      have sy : Small y := h.mono fun h => h.2.le
      have hy : Ev (d.cdist (d.pt s y) q = 0) := h.mono fun h => d.pt_focus s h.1
      refine ((hl s x y sx sy).congr ?_).mono (.mul .rfl ?_)
      · filter_upwards [hp, he, hy] with _ hp he hy
        exact congrArg₂ (· - ·) (congrArg a he) (hp.eq_of_cdist d hy)
      · refine (cdist_pt b s (widen sx) (widen sy)).2.trans (.of_ev_eq ?_)
        filter_upwards [he,hy] with _ he hy
        rw [he]
        exact (d.per_cdist p).eq_of_cdist d hy
    · have g : 1 ≲[b] d.cdist p q :=
        h.trans (.of_ev_eq (he.mono fun he => by rw [he]))
      exact ((f p).sub (f q)).mono (by ugrow [g, hr])
  · simp only [tailX, Pi.sub_def, dx, dex] at hq
    exact hq
  · exact fun hk => ev_forall.mpr fun s => ev_forall.mpr fun x => ev_imp.mpr (hd hk s x)

end

section
variable [LocalGeoAPI] [HPeriod] [NormedSpace ℝ E]

lemma continuous_per (h : Profile d b A r n k a) :
    Ev (Continuous (Function.uncurry a) ∧ d.Per a) := by
  obtain ⟨C,_,_,hh⟩ := uni (fun z : d.M × d.M × d.Vec => a z.1 z.2.2 - a z.2.1 z.2.2)
    (fun z => A * r * d.cdist z.1 z.2.1) (fun _ => (h.lip _ _).val' _)
  have hc : Ev (∀ p, Continuous (a p)) := ev_forall.mpr fun p => (h.fleet p).continuous
  filter_upwards [hh,hc] with _ hh hc
  have key (p q ξ) : dist (a p ξ) (a q ξ) ≤ C * |A*r*d.cdist p q| := by
    rw [dist_eq_norm]; exact hh (p,q,ξ)
  constructor
  · apply continuous_iff_continuousAt.mpr
    rintro ⟨q,ξ⟩
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have hd : Continuous (fun z : d.M × d.Vec => d.cdist z.1 q) :=
      d.continuous_cdist.comp (continuous_fst.prodMk continuous_const)
    have hg : ContinuousAt (fun z : d.M × d.Vec =>
        C * |A*r*d.cdist z.1 q| + dist (a q z.2) (a q ξ)) (q,ξ) :=
      ((continuous_const.mul (continuous_const.mul hd).abs).add
        (((hc q).comp continuous_snd).dist continuous_const)).continuousAt
    filter_upwards [hg.eventually (gt_mem_nhds (a := ε) (by simpa [d.cdist_self]))] with z hz
    exact lt_of_le_of_lt ((dist_triangle ..).trans (add_le_add_left (key ..) _)) hz
  · apply d.per_of_eq_of_cdist
    intro p q hpq
    funext ξ
    have h := key p q ξ
    rw [hpq, mul_zero, abs_zero, mul_zero] at h
    exact dist_eq_zero.mp (le_antisymm h dist_nonneg)

end

/-! ## Base derivatives -/

section
variable [NormedSpace ℝ E]

lemma Panel.cd {a : Hy (V m → V m → E)} (h : Panel b A r n k a) (hk : 2 ≤ k) :
    Ev (∀ ξ x, ‖x‖ < 1/8 → ContDiffAt ℝ 1 (fun y => a y ξ) x) := by
  refine ev_forall.mpr fun ξ => ?_
  let s := {x : V m | ‖x‖ < 1/8}
  have hs : IsOpen s := isOpen_lt continuous_norm continuous_const
  have sm {x : Hy (V m)} (hx : Ev (x ∈ s)) : Small x := hx.mono fun hx => le_of_lt hx
  have hd : Ev (∀ x ∈ s,
      DifferentiableAt ℝ (fun y => a y ξ) x ∧ ContinuousAt (fun y => dex a y ξ) x) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx =>
      ev_and.mpr ⟨(h.diff hk (sm hx)).mono (fun h => h ξ), ?_⟩
    exact continuous_lip (hx.mono fun hx => hs.mem_nhds hx)
      (fun _ hy => (h.dex_lip hk (sm hy) (sm hx)).val' ξ)
  filter_upwards [hd] with _ hd x hx
  apply contDiffAt_one_iff.mpr
  refine ⟨(fun y => dex a y ξ), s, hs.mem_nhds hx,
    fun y hy => (hd y hy).2.continuousWithinAt, fun y hy => ?_⟩
  simp only [dex]
  exact (hd y hy).1.hasFDerivAt

variable [LocalGeoAPI]

lemma smooth_of_here (f : d.M → E)
    (h : ∀ s x, ‖x‖ < 1/8 → ContDiffAt ℝ 1 (here s f) x) : d.Smoothness 1 f := by
  have k : (1 : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  cases d
  · intro p
    obtain ⟨s,x,hx,rfl⟩ := SPatch.cover p
    exact (SPatch.cmAt_pt s k).mpr (h s x (lt_of_le_of_lt hx (by norm_num)))
  · intro p
    obtain ⟨s,x,hx,rfl⟩ := Patch.cover p
    exact (Patch.cmAt_pt s k).mpr (h s x (lt_of_le_of_lt hx (by norm_num)))

lemma profile_cm [HPeriod] (h : Profile d b A r n k a) (hk : 2 ≤ k) :
    Ev (∀ ξ, d.Smoothness 1 (fun x => a x ξ)) := by
  have hh : Ev (∀ s ξ x, ‖x‖ < 1/8 → ContDiffAt ℝ 1 (fun y => here s a y ξ) x) :=
    ev_forall.mpr fun s => (panel h s).cd hk
  exact hh.mono fun hh ξ => smooth_of_here _ fun s => hh s ξ

omit [LocalGeoAPI] in
lemma coord_exp (T : V m →L[ℝ] E) (x : V m) :
    T x = ∑ j, x j • T (Pi.single j 1) := by
  simp_rw [← map_smul, ← map_sum]
  congr 1
  simpa [← Pi.single_smul] using (Finset.univ_sum_single x).symm

/-- Symbol of base derivatives. -/
def frame (a : d.M → d.Vec → E) (i : Fin d.dim) (p : d.M) (ξ : d.Vec) :=
  d.frameD i (fun y => a y ξ) p

lemma frame_eq {a : d.M → d.Vec → E} (h : ∀ ξ, d.Smoothness 1 (fun x => a x ξ))
    (i : Fin d.dim) (s : d.Chart) (x : d.Vec) :
    frame a i (d.pt s x) = dx (here s a) x (d.freq s x i) := by
  funext ξ
  rw [dx, dex, coord_exp]
  cases d
  · exact SPatch.deriv_pt s (h ξ _) i
  · exact Patch.deriv_pt s (h ξ _) i

lemma dx_eq {a : d.M → d.Vec → E} (h : ∀ ξ, d.Smoothness 1 (fun x => a x ξ))
    (s : d.Chart) (x ξ : d.Vec) (j : Fin d.dim) :
    dex (here s a) x ξ (Pi.single j 1) =
      ∑ i, d.cot s x j i • frame a i (d.pt s x) ξ := by
  rw [dex]
  cases d
  · exact SPatch.fderiv_pt s (h ξ _) j
  · exact Patch.fderiv_pt s (h ξ _) j

omit [LocalGeoAPI] in
lemma per_frame [BaseAPI] [Period] {a : d.M → d.Vec → E} (hp : d.Per a)
    (h : ∀ ξ, d.Smoothness 1 (fun x => a x ξ))
    (i : Fin d.dim) : d.Per (frame a i) := by
  cases d
  · trivial
  · exact fun p => funext fun ξ => Per.ederiv (fun q => congrFun (hp q) ξ) (h ξ) i p

end

section
variable [LocalGeoAPI]

lemma row_jet (b : Budget) (s : Hy d.Chart) (hx : Wide x) (i : Fin d.dim) :
    AllJetAt b 1 (fun y => d.freq s y i) x :=
  fun k => JetAt.apply (W := fun _ => d.Vec) (d.jet_freq s b hx k) i

variable [NormedSpace ℝ E] [BaseAPI] [HPeriod]

lemma frame_profile (h : Profile d b A r n k a) (hk : 2 ≤ k) (hr : Ev (1 ≤ r)) (i) :
    Profile d b (A*r) r n 1 (frame a i) := by
  have hc := profile_cm h hk
  refine profile_mk hr ?_ ?_ ?_ (by omega) (by omega)
  · filter_upwards [hc, continuous_per h] with _ hc hp
    exact per_frame hp.2 hc i
  · intro s x hx
    refine (((panel h s).dx_bound hk hr hx (d.freq s x i)).mono ?_).congr ?_
    · ugrow [(row_jet b s (widen hx) i 0).val]
    · exact hc.mono fun g => (frame_eq g i s x).symm
  · intro s x y hx hy
    have ey := (panel h s).dx_bound hk hr hy (d.freq s x i - d.freq s y i)
    have ex := (panel h s).dx_lip hk hx hy (d.freq s x i)
    have er : ‖d.freq s x i - d.freq s y i‖ ≲[b] 1 * ‖x-y‖ :=
      mvt (g := fun z => d.freq s z i)
        (fun _ hz => row_jet b s (widen (small_segment hy hx hz)) i 1)
    refine ((ex.mono ?_).add (ey.mono ?_)).congr ?_
    · ugrow [(row_jet b s (widen hx) i 0).val]
    · ugrow [er, hr]
    · filter_upwards [hc] with _ hc
      change _ = frame a i (d.pt s x) - frame a i (d.pt s y)
      rw [frame_eq hc, frame_eq hc]
      funext ξ
      simp only [dx, Pi.add_apply, Pi.sub_apply, map_sub, sub_add_sub_cancel]

end

/-! ## Inverse Fourier transform -/

section
variable [LocalGeoAPI] [HPeriod] [NormedSpace ℂ E]

lemma ift_profile (h : Profile d b A r (n+8) k a) (hr : Ev (1 ≤ r)) :
    Profile d b A r n k (fun p => kernelIFT (a p)) := by
  have hm := dim_le d
  have hn : d.dim < n+8 := by omega
  have hp (s : Hy d.Chart) : Panel b A r n k (fun x => kernelIFT (a (d.pt s x))) := by
    have hh := (panel h s).transform_panel hr hm
    unfold transform at hh
    exact hh
  refine ⟨fun p => fleet_ift (h.fleet p) hm, ?_, ?_, ?_⟩
  · exact fun p q => fleet_transform_sub (h.lip p q) hm
      (fleet_integ (h.fleet p) hn) (fleet_integ (h.fleet q) hn)
  · intro hk s x y hx hy
    have hh := (hp s).quad hk hx hy
    simp only [tailX, Pi.sub_def, dx, dex] at hh
    exact hh
  · exact fun hk => ev_forall.mpr fun s => ev_forall.mpr fun _ => ev_imp.mpr ((hp s).diff hk)

lemma ift_frame (h : Profile d b A r n k a) (hk : 2 ≤ k) (hr : Ev (1 ≤ r)) (hn : 8 ≤ n) :
    Ev (∀ i p, frame (fun x => kernelIFT (a x)) i p = kernelIFT (frame a i p)) := by
  have h8 := ift_profile (n := 0) (h.lower hn) hr
  have hm : d.dim < n := lt_of_lt_of_le (by have := dim_le d; omega : d.dim < 8) hn
  refine ev_forall.mpr fun i => ev_forall.mpr fun p => ?_
  obtain ⟨s,x,hx,he⟩ := cover p
  filter_upwards [he, profile_cm h hk, profile_cm h8 hk,
    (panel h s).d_transform hk hr hm (small_of_half hx)] with _ he hc hc' g
  rw [← he, frame_eq hc, frame_eq hc']
  unfold transform at g
  exact funext fun z => (g z).2 _

end

lemma kernelsAPI [LocalGeoAPI] : SnapAPI.ProfileKernels where
  ift := ift_profile
  frame_kernelIFT h hr hn :=
    (ift_frame h le_rfl hr hn).mono fun hh i p z => congrFun (hh i p) z

/-! ## Gluing -/

section

private lemma continuous_z (d : Page) : Continuous d.z := by
  cases d
  · exact (S3.cm_z (k := 1)).continuous
  · exact (S3.cm_z (k := 1)).continuous.comp continuous_snd

private def pick {α : Type} (u v : α) (p : d.M) := if 0 ≤ d.z p then u else v

private lemma bridge [LocalGeoAPI] {α : Type} (u v : α) (s : d.Chart) (x y : d.Vec) :
    ∃ z ∈ segment ℝ x y, d.z (d.pt s z) = 0 ∨ pick u v (d.pt s x) = pick u v (d.pt s y) := by
  have hx := left_mem_segment ℝ x y
  have hy := right_mem_segment ℝ x y
  have hi := (convex_segment (𝕜 := ℝ) x y).isPreconnected
  have hc := ((continuous_z d).comp (d.continuous_pt s)).continuousOn (s := segment ℝ x y)
  unfold pick
  by_cases hl : 0 ≤ d.z (d.pt s x)
  · by_cases hr : 0 ≤ d.z (d.pt s y)
    · exact ⟨x, hx, .inr ((ite_eq_left hl).trans (ite_eq_left hr).symm)⟩
    obtain ⟨z,hz,he⟩ := hi.intermediate_value hy hx hc ⟨le_of_not_ge hr, hl⟩
    exact ⟨z, hz, .inl he⟩
  · by_cases hr : 0 ≤ d.z (d.pt s y)
    · obtain ⟨z,hz,he⟩ := hi.intermediate_value hx hy hc ⟨le_of_not_ge hl, hr⟩
      exact ⟨z, hz, .inl he⟩
    exact ⟨x, hx, .inr ((ite_eq_right hl).trans (ite_eq_right hr).symm)⟩

private lemma match_pick {α β : Type} {u v : α} {p q z : d.M} (T : α → β)
    (hc : d.z z = 0 ∨ pick u v p = pick u v q) (he : d.z z = 0 → T u = T v) :
    T (pick u v p) = T (pick u v q) := by
  rcases hc with h | h
  · simp only [pick, apply_ite T, he h, ite_self]
  · rw [h]

private def seam {α : Type} (u v : d.M → α) (p : d.M) := pick u v p p

private lemma per_seam [Period] {α : Type} {u v : d.M → α}
    (hu : d.Per u) (hv : d.Per v) : d.Per (seam u v) := by
  cases d
  · trivial
  · intro p
    change pick (d := .cyl) u v p ((p.1 + Period.len), p.2) = pick (d := .cyl) u v p p
    unfold pick
    split
    · exact hu p
    · exact hv p

variable [NormedSpace ℝ E]

private lemma diff_seam [LocalGeoAPI] {a a' : d.M → d.Vec → E}
    (s : d.Chart) (x ξ : d.Vec)
    (hu : DifferentiableAt ℝ (fun y => here s a y ξ) x)
    (hv : DifferentiableAt ℝ (fun y => here s a' y ξ) x)
    (hm : d.z (d.pt s x) = 0 →
      here s a x = here s a' x ∧ dex (here s a) x = dex (here s a') x) :
    HasFDerivAt (fun y => here s (seam a a') y ξ)
      (dex (here s (pick a a' (d.pt s x))) x ξ) x := by
  unfold dex here seam pick at *
  have hc := ((continuous_z d).comp (d.continuous_pt s)).continuousAt (x := x)
  rcases lt_trichotomy 0 (d.z (d.pt s x)) with h|h|h
  · rw [ite_eq_left h.le]
    apply hu.hasFDerivAt.congr_of_eventuallyEq
    filter_upwards [hc.eventually (le_mem_nhds h)] with y hy
    dsimp only [Function.comp_apply] at hy
    rw [ite_eq_left hy]
  · rw [ite_eq_left h.le]
    let w := {y | 0 ≤ d.z (d.pt s y)}
    rw [← hasFDerivWithinAt_univ, ← Set.union_compl_self w]
    apply HasFDerivWithinAt.union
    · apply hu.hasFDerivAt.hasFDerivWithinAt.congr
      · intro y hy
        change 0 ≤ d.z (d.pt s y) at hy
        simp only [ite_eq_left hy]
      · rw [ite_eq_left h.le]
    · obtain ⟨e,f⟩ := hm h.symm
      rw [congrFun f ξ]
      apply hv.hasFDerivAt.hasFDerivWithinAt.congr
      · intro y hy
        change ¬ 0 ≤ d.z (d.pt s y) at hy
        simp only [ite_eq_right hy]
      · rw [ite_eq_left h.le,e]
  · rw [ite_eq_right (not_le.mpr h)]
    apply hv.hasFDerivAt.congr_of_eventuallyEq
    filter_upwards [hc.eventually (gt_mem_nhds h)] with y hy
    dsimp only [Function.comp_apply] at hy
    rw [ite_eq_right (not_le.mpr hy)]

end

section
variable [NormedSpace ℝ E]

lemma segment_gap (b : Budget) {x y z : Hy E} (hz : Ev (z ∈ segment ℝ x y)) :
    (‖z-x‖ ≲[b] ‖y-x‖) ∧ (‖y-z‖ ≲[b] ‖y-x‖) := by
  refine ⟨b_le (hz.mono fun h => norm_sub_le_of_mem_segment h), b_le ?_⟩
  filter_upwards [hz] with _ hz
  rw [segment_symm] at hz
  rw [norm_sub_rev, norm_sub_rev y]
  exact norm_sub_le_of_mem_segment hz

private lemma tail_split {x y z : V m} {a u v : V m → V m → E}
    (hx : a x = u x) (hy : a y = v y) (hd : dex a x = dex u x)
    (he : u z = v z) (hm : dex u z = dex v z) :
    tailX a x y =
      tailX u x z + tailX v z y + (dx u z (y-z) - dx u x (y-z)) := by
  funext ξ
  simp only [tailX, Pi.add_apply, Pi.sub_apply, hx, hy, he, dx, hd, ← hm]
  rw [show y-x = (z-x)+(y-z) by abel, map_add]
  abel

private lemma match_deriv [LocalGeoAPI] {s : d.Chart} {z : d.Vec}
    {a a' : d.M → d.Vec → E}
    (hu : ∀ ξ, d.Smoothness 1 (fun y => a y ξ))
    (hv : ∀ ξ, d.Smoothness 1 (fun y => a' y ξ))
    (h : ∀ i ξ, frame a i (d.pt s z) ξ = frame a' i (d.pt s z) ξ) :
    dex (here s a) z = dex (here s a') z := by
  funext ξ
  apply ContinuousLinearMap.ext
  intro v
  rw [coord_exp _ v, coord_exp (dex (here s a') z ξ) v]
  simp only [dx_eq hu, dx_eq hv, h]

lemma glue_profile [LocalGeoAPI] [BaseAPI] [HPeriod] {a' : Hy (d.M → d.Vec → E)}
    (h : Profile d b A r n k a) (g : Profile d b A r n k a')
    (hr : Ev (1 ≤ r)) (hm : Ev (∀ x, d.z x = 0 → a x = a' x))
    (hd : 2 ≤ k → Ev (∀ p, d.z p = 0 → ∀ i ξ, frame a i p ξ = frame a' i p ξ)) :
    Profile d b A r n k (fun x => if 0 ≤ d.z x then a x else a' x) := by
  have hp (p : Hy d.M) : Profile d b A r n k (pick a a' p) := by
    by_cases e : Ev (0 ≤ d.z p)
    · exact h.congr (e.mono fun e => (ite_eq_left e).symm)
    · exact g.congr ((ev_not.mpr e).mono fun e => (ite_eq_right e).symm)
  have hd' (hk : 2 ≤ k) : Ev (∀ s x, d.z (d.pt s x) = 0 →
      dex (here s a) x = dex (here s a') x) := by
    filter_upwards [hd hk, profile_cm h hk, profile_cm g hk] with _ hd hu hv s x e
    exact match_deriv hu hv (hd _ e)
  suffices hf : Profile d b A r n k (seam a a') by
    refine hf.congr (.of_forall ?_)
    intro
    funext x
    simp only [seam, pick, ite_apply]
  have hf (hk : 2 ≤ k) (s : Hy d.Chart) (x : Hy d.Vec) (hx : Small x) :
      Ev (∀ ξ, HasFDerivAt (fun y => here s (seam a a') y ξ)
        (dex (here s (pick a a' (d.pt s x))) x ξ) x) := by
    filter_upwards [h.diff hk, g.diff hk, hx, hm, hd' hk] with _ u v hx hm hd ξ
    exact diff_seam s x ξ (u s x hx ξ) (v s x hx ξ) (fun e => ⟨hm _ e,hd _ _ e⟩)
  refine profile_mk hr ?_ (fun s x _ => (hp (d.pt s x)).fleet _) ?_ ?_
    (fun hk s x hx => (hf hk s x hx).mono fun g ξ => (g ξ).differentiableAt)
  · filter_upwards [continuous_per h, continuous_per g] with _ u v
    exact per_seam u.2 v.2
  · intro s x y hx hy
    obtain ⟨z,hz⟩ := ev_exists.mp (.of_forall (bridge a a' s y x))
    have sz := small_segment hy hx (ev_and.mp hz).1
    obtain ⟨gz, gz'⟩ := segment_gap b (ev_and.mp hz).1
    have l₁ := (panel (hp (d.pt s x)) s).lip (widen hx) (widen sz)
    have l₂ := (panel (hp (d.pt s y)) s).lip (widen sz) (widen hy)
    refine ((l₁.mono (.mul .rfl gz')).add (l₂.mono (.mul .rfl gz))).congr ?_
    filter_upwards [hz,hm] with _ hz hm
    rw [match_pick (fun c => here s c z) hz.2 (hm _), sub_add_sub_cancel]
    rfl
  · intro hk s x y hx hy
    obtain ⟨z,hz⟩ := ev_exists.mp (.of_forall (bridge a a' s x y))
    have sz := small_segment hx hy (ev_and.mp hz).1
    obtain ⟨gz, gz'⟩ := segment_gap b (ev_and.mp hz).1
    have l₁ := panel (hp (d.pt s x)) s
    have l₂ := panel (hp (d.pt s y)) s
    refine ((((l₁.quad hk hx sz).mono (.mul .rfl (gz.pow 2))).add
      ((l₂.quad hk sz hy).mono (.mul .rfl (gz'.pow 2)))).add
      ((l₁.dx_lip hk sz hx (y-z)).mono (by ugrow [gz, gz']))).congr ?_
    filter_upwards [hz,hm,hd' hk,hf hk s x hx] with _ hz hm hd hf
    refine (tail_split (a := here s (seam a a')) (x := x) (y := y)
      (u := here s (pick a a' (d.pt s x))) (v := here s (pick a a' (d.pt s y)))
      rfl rfl ?_ (match_pick (fun c => here s c z) hz.2 (hm _))
      (match_pick (fun c => dex (here s c) z) hz.2 (hd s z))).symm
    funext ξ
    rw [dex]
    exact (hf ξ).fderiv

end

/-! ## Criterion in joint jets -/

section
variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]

lemma jet_slot (b : Budget) (n : ℕ) (x : Hy E) (ξ : Hy F) :
    JetAt b n 1 (fun η => (x,η) - (x,ξ)) ξ := by
  change JetAt _ _ _ (fun η => (x-x,η-ξ)) _
  simp only [sub_self]
  exact JetAt.zero.prodMk
    (jetAt_centered_clm (L := ContinuousLinearMap.id ℝ F) (.const _))

lemma jet_slot_diff (b : Budget) (n : ℕ) (x y : Hy E) (ξ : Hy F) :
    JetAt b n ‖x-y‖ (fun η => (x,η) - (y,η)) ξ := by
  change JetAt _ _ _ (fun η => (x-y,η-η)) _
  simp only [sub_self]
  exact (JetAt.const .rfl).prodMk JetAt.zero

lemma slot_deriv {f : E × F → G} {x : E} {ξ : F} (h : DifferentiableAt ℝ f (x,ξ)) :
    DifferentiableAt ℝ (fun y => f (y,ξ)) x ∧
      ∀ v, fderiv ℝ f (x,ξ) (v,0) = fderiv ℝ (fun y => f (y,ξ)) x v := by
  have hd := h.hasFDerivAt.comp (f := fun y => (id y, ξ)) x
    ((hasFDerivAt_id x).prodMk (hasFDerivAt_const ξ x))
  refine ⟨hd.differentiableAt, fun v => ?_⟩
  simp only [Function.comp_def, id_eq] at hd
  rw [hd.fderiv]
  rfl

lemma segment_slot {x y : E} {ξ : F} {z : E × F}
    (hz : z ∈ segment ℝ (x,ξ) (y,ξ)) : z.1 ∈ segment ℝ x y ∧ z.2 = ξ :=
  ((convex_segment (𝕜 := ℝ) x y).prod (convex_singleton ξ)).segment_subset
    (x := (x,ξ)) (y := (y,ξ)) ⟨left_mem_segment ℝ x y, rfl⟩ ⟨right_mem_segment ℝ x y, rfl⟩ hz

lemma profile_of_jet [CompleteSpace E] [BaseAPI] [LocalGeoAPI] [HPeriod]
    (hp : Ev (d.Per a))
    (h : ∀ (s : Hy d.Chart) (x : Hy d.Vec), Small x → ∀ ξ : Hy d.Vec,
      JetAt b (n+2) (A / (1 + ‖ξ‖)^n)
        (fun z : d.Vec × d.Vec => a (d.pt s z.1) z.2) (x,ξ)) :
    Profile d b A 1 n k a := by
  have seg (s : Hy d.Chart) {x y : Hy d.Vec} (hx : Small x) (hy : Small y)
      (ξ : Hy d.Vec) (z : Hy (d.Vec × d.Vec))
      (hz : Ev (z ∈ segment ℝ (x,ξ) (y,ξ))) :
      JetAt b (n+2) (A / (1 + ‖ξ‖)^n)
        (fun w : d.Vec × d.Vec => a (d.pt s w.1) w.2) z := by
    have hh : Ev (z.1 ∈ segment ℝ x y ∧ z.2 = ξ) :=
      hz.mono fun hz => segment_slot hz
    exact (h s z.1 (small_segment hx hy (ev_and.mp hh).1) z.2).mono
      (.of_ev_eq (hh.mono fun hh => by rw [hh.2]))
  have hd (s : Hy d.Chart) {x : Hy d.Vec} (hx : Small x) :
      Ev (∀ ξ, DifferentiableAt ℝ
        (fun z : d.Vec × d.Vec => a (d.pt s z.1) z.2) (x,ξ)) :=
    ev_forall.mpr fun ξ => (h s x hx ξ).cd.mono fun h => h.differentiableAt (by simp)
  refine profile_mk (.of_forall le_rfl) hp ?_ ?_ ?_ ?_
  · intro s x hx ξ
    exact ((h s x hx ξ).comp_centered (f := fun η => (x,η)) (jet_slot ..)
      (.const _)).of_le (.of_forall (Nat.le_add_right n _))
  · intro s x y hx hy ξ
    refine (JetAt.comp_sub_centered (f := fun η => (x,η)) (g := fun η => (y,η))
      (jet_slot_diff ..) (jet_slot ..) (jet_slot ..)
      (fun z hz => (seg s hx hy ξ z hz).of_le (.of_forall (Nat.le_succ _)))
      (.const _)).mono ?_
    exact .of_ev_eq (.of_forall (by intro; simp only [mul_one, div_mul_eq_mul_div]))
  · intro _ s x y hx hy ξ
    have j := jet_taylor (f := fun η => (y,η)) (g := fun η => (x,η))
      (jet_slot_diff b n y x ξ) (jet_slot ..) (jet_slot ..) (seg s hy hx ξ)
    refine (j.mono (.of_ev_eq (.of_forall ?_))).congr ?_
    · intro; simp only [one_pow, mul_one, div_mul_eq_mul_div]
    · filter_upwards [hd s hx] with _ hd
      refine Eventually.of_forall fun η => ?_
      simp only [tailX, Pi.sub_apply, dx, dex,
        show (y,η) - (x,η) = (y-x,0) from Prod.ext rfl (sub_self _)]
      rw [(slot_deriv (hd η)).2]
  · exact fun _ s _ hx => (hd s hx).mono fun h ξ => (slot_deriv (h ξ)).1

end

/-! ## Frequency -/

section
variable [NormedSpace ℝ E]

lemma fleet_compact {f : V m → E} (hf : ContDiff ℝ n f)
    (hs : HasCompactSupport f) : Fleet b 1 n f := by
  intro ξ
  by_cases h : Ev (ξ ∈ tsupport f)
  · obtain ⟨C,hC⟩ := hs.isCompact.exists_bound_of_continuousOn (f := id) continuousOn_id
    have hx : ‖ξ‖ ≲[b] 1 := (b_le (h.mono fun h => hC ξ h)).trans (.const C)
    refine (JetAt.of_compact hs.isCompact (fun _ _ => hf.contDiffAt) h).mono ?_
    have hp : (1 + ‖ξ‖)^n ≲[b] 1 := by simpa only [one_pow] using
      ((Budget.Bound.refl 1).add hx).pow n
    have he : Ev (0 < (1 + ‖ξ‖)^n) := .of_forall (by intro; positivity)
    ugrow [hp, he]
  · exact JetAt.zero.congr ((ev_not.mpr h).mono fun h =>
      notMem_tsupport_iff_eventuallyEq.mp h)

variable [HPeriod]

lemma profile_freq {f : d.Vec → E} (hf : ContDiff ℝ n f)
    (hs : HasCompactSupport f) : Profile d b 1 r n k (fun _ => f) where
  fleet _ := fleet_compact hf hs
  lip _ _ := by simp only [sub_self]; exact .zero
  quad _ _ _ _ _ _ := by
    simp only [sub_self, fderiv_fun_const, Pi.zero_apply, zero_apply]
    exact Fleet.zero (E := E)
  diff _ := .of_forall fun _ _ _ _ => differentiableAt_const _

lemma profile_freq_pd (h : Profile d b A r (n+1) 1 a) (i : Fin d.dim) :
    Profile d b A r n 1 (fun p => pd i (a p)) where
  fleet p := (h.fleet p).pd i
  lip p q := by
    refine ((h.lip p q).pd i).congr ?_
    filter_upwards [(h.fleet p).contDiff, (h.fleet q).contDiff] with _ hp hq
    funext ξ
    simp only [pd, Pi.sub_apply, fderiv_sub ((hp.differentiable (by simp)) ξ)
      ((hq.differentiable (by simp)) ξ), sub_apply]
  quad hk := by omega
  diff hk := by omega

end

/-! ## Products -/

section
variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
variable (T : E →L[ℝ] F →L[ℝ] G)

lemma bi_sub (a b : E) (c d : F) :
    T (a-b) c + T b (c-d) = T a c - T b d := by
  rw [map_sub, sub_apply, map_sub, sub_add_sub_cancel]

lemma bi_tail {x : V m} (y : V m) {a : V m → E} {f : V m → F}
    (ha : DifferentiableAt ℝ a x) (hf : DifferentiableAt ℝ f x) :
    T (a x) (f y - f x - fderiv ℝ f x (y-x)) +
      T (a y - a x - fderiv ℝ a x (y-x)) (f x) + T (a y - a x) (f y - f x) =
    T (a y) (f y) - T (a x) (f x) - fderiv ℝ (fun z => T (a z) (f z)) x (y-x) := by
  rw [(T.hasFDerivAt_of_bilinear ha.hasFDerivAt hf.hasFDerivAt).fderiv]
  change _ = T (a y) (f y) - T (a x) (f x) -
    (T (a x) (fderiv ℝ f x (y-x)) + T (fderiv ℝ a x (y-x)) (f x))
  simp only [map_sub, sub_apply]
  abel

variable [HPeriod] {f : Hy (d.M → d.Vec → F)}

lemma profile_bilinear [LocalGeoAPI] (h : Profile d b A r n k a) (g : Profile d b B r n k f) :
    Profile d b (A * B) r n k (fun x ξ => T (a x ξ) (f x ξ)) where
  fleet p := (h.fleet p).bilinear T (g.fleet p)
  lip p q :=
    (((h.lip p q).bilinear T (g.fleet p)).mono (by ugrow []) |>.add
      (((h.fleet q).bilinear T (g.lip p q)).mono (by ugrow []))).congr
       (.of_forall (funext fun _ => bi_sub T ..))
  diff hk := by
    filter_upwards [h.diff hk, g.diff hk] with _ u v s x hx ξ
    exact (T.hasFDerivAt_of_bilinear (u s x hx ξ).hasFDerivAt
      (v s x hx ξ).hasFDerivAt).differentiableAt
  quad hk s x y hx hy := by
    have u := (panel h s).lip (widen hy) (widen hx)
    have v := (panel g s).lip (widen hy) (widen hx)
    refine (((h.fleet (d.pt s x)).bilinear T (g.quad hk s x y hx hy)).mono (by ugrow [])
      |>.add (((h.quad hk s x y hx hy).bilinear T (g.fleet (d.pt s x))).mono (by ugrow []))
      |>.add ((u.bilinear T v).mono (by ugrow []))).congr ?_
    filter_upwards [h.diff hk, g.diff hk,hx] with _ g₁ g₂ hx
    exact funext fun ξ => bi_tail T y (g₁ s x hx ξ) (g₂ s x hx ξ)

lemma with_lip {v : Hy (d.M → E)}
    (h : Profile d b A r n 1 f) (hv : ∀ p : Hy d.M, ‖v p‖ ≲[b] B)
    (hl : ∀ p q : Hy d.M, ‖v p - v q‖ ≲[b] B * r * d.cdist p q) :
    Profile d b (B * A) r n 1 (fun x ξ => T (v x) (f x ξ)) where
  fleet p := (h.fleet p).bilinear_const T (hv p)
  lip p q :=
    (((h.fleet p).bilinear_const T (hl p q)).mono (by ugrow []) |>.add
      (((h.lip p q).bilinear_const T (hv q)).mono (by ugrow []))).congr
       (.of_forall (funext fun _ => bi_sub T ..))
  diff hk := by omega
  quad hk := by omega

end

section
variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
variable (T : E →L[ℝ] F →L[ℝ] G)

lemma with_base [CompleteSpace E] [LocalGeoAPI] [BaseAPI] [HPeriod]
    {v : Hy (d.M → E)} {f : Hy (d.M → d.Vec → F)}
    (h : Profile d b A r n k f) (hr : Ev (1 ≤ r)) (hp : Ev (d.Per v))
    (hv : ∀ (s : Hy d.Chart) (x : Hy d.Vec), Small x → JetAt b 2 B (here s v) x) :
    Profile d b (B*A) r n k (fun x ξ => T (v x) (f x ξ)) := by
  have hl (s : Hy d.Chart) {x y : Hy d.Vec} (hx : Small x) (hy : Small y) :
      ‖here s v x - here s v y‖ ≲[b] B * ‖x-y‖ :=
    mvt (fun _ hz => (hv s _ (small_segment hy hx hz)).of_le (.of_forall (by intro; decide)))
  have hd (s : Hy d.Chart) {x : Hy d.Vec} (hx : Small x) :
      Ev (DifferentiableAt ℝ (here s v) x) :=
    (hv s x hx).cd.mono fun h => h.differentiableAt (by simp)
  apply profile_mk hr
  · filter_upwards [hp,continuous_per h] with _ hp g
    apply d.per_of_eq_of_cdist
    intro p q e
    rw [hp.eq_of_cdist d e, g.2.eq_of_cdist d e]
  · exact fun s x hx => (h.fleet (d.pt s x)).bilinear_const T (hv s x hx).val
  · intro s x y hx hy
    have u := (panel h s).lip (widen hx) (widen hy)
    exact (((h.fleet (d.pt s x)).bilinear_const T (hl s hx hy)).mono (by ugrow [hr])
      |>.add ((u.bilinear_const T (hv s y hy).val).mono (by ugrow []))).congr
      (.of_forall (funext fun _ => bi_sub T ..))
  · intro hk s x y hx hy
    have e := b_taylor (x := y) (y := x) (fun _ hz => hv s _ (small_segment hy hx hz))
    have u := (panel h s).lip (widen hy) (widen hx)
    refine (((h.quad hk s x y hx hy).bilinear_const T (hv s x hx).val).mono (by ugrow [])
      |>.add (((h.fleet (d.pt s x)).bilinear_const T e).mono (by ugrow [hr]))
      |>.add ((u.bilinear_const T (hl s hy hx)).mono (by ugrow [hr]))).congr ?_
    filter_upwards [hd s hx, (panel h s).diff hk hx] with _ g₁ g₂
    funext ξ
    simp only [tailX, Pi.sub_apply, dx, dex]
    exact bi_tail T y g₁ (g₂ ξ)
  · intro hk s x hx
    filter_upwards [hd s hx, (panel h s).diff hk hx] with _ g₁ g₂ ξ
    exact (T.hasFDerivAt_of_bilinear g₁.hasFDerivAt (g₂ ξ).hasFDerivAt).differentiableAt

lemma smooth_space [LocalGeoAPI] {v : S3 → E} (hv : Cm S3 2 v)
    (s : Hy SPatch) (x : Hy (V 3)) (hx : Small x) :
    JetAt b 2 1 (fun y => v (s.pt y)) x := by
  have e : Ev (s = (⟨true⟩ : SPatch) ∨ s = (⟨false⟩ : SPatch)) := by
    apply Ev.of_forall
    intro
    rcases s with ⟨_|_⟩
    · exact .inr rfl
    · exact .inl rfl
  obtain ⟨t,ht⟩ : ∃ t : SPatch, Ev (s = t) := (ev_or.mp e).elim (fun e => ⟨_,e⟩) fun e => ⟨_,e⟩
  have h : JetAt b 2 1 (fun y => v (t.pt y)) x := by
    apply JetAt.of_compact (isCompact_closedBall (0:V 3) (1/8))
    · intro y _
      exact (SPatch.cmAt_pt t (n := 2) (WithTop.coe_le_coe.mpr le_top)).mp (hv _)
    · exact hx.mono fun hx => by simpa [Metric.mem_closedBall] using hx
  exact h.congr (ht.mono fun ht => by rw [ht])

end

/-- Rectangular matrix multiplication as a continuous bilinear map. -/
def mm (𝕜 : Type) [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedSpace 𝕜 ℂ]
    [IsScalarTower 𝕜 ℂ ℂ] [SMulCommClass 𝕜 ℂ ℂ] [FiniteDimensional 𝕜 ℂ] :
    Matrix J I ℂ →L[𝕜] Matrix I L ℂ →L[𝕜] Matrix J L ℂ :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp
    (LinearMap.mk₂ 𝕜 (fun x y => x * y)
      Matrix.add_mul Matrix.smul_mul Matrix.mul_add (fun c x y => Matrix.mul_smul x c y)))

lemma mm_real (x : Matrix J I ℂ) (y : Matrix I L ℂ) : mm ℝ x y = x * y := rfl

lemma mm_complex (x : Matrix J I ℂ) (y : Matrix I L ℂ) : mm ℂ x y = x * y := rfl

lemma profilesAPI [BaseAPI] [LocalGeoAPI] : SnapAPI.Profiles where
  per h := (ev_and.mp (continuous_per h)).2
  cont h := (ev_and.mp (continuous_per h)).1
  frame h := frame_profile h le_rfl
  cm h _ := profile_cm h le_rfl
  freq_pd := profile_freq_pd
  of_jet := profile_of_jet
  glue := glue_profile
  bilinear T := profile_bilinear T
  mat_mul h g := profile_bilinear (mm ℝ) h g
  with_smooth T _ h hr v hv := by
    simpa only [one_mul] using with_base (v := v) T h hr (.of_forall trivial) (smooth_space hv)
  of_freq := profile_freq
  with_lip T _ h := with_lip T h

attribute [irreducible] mm

/-! ## Chart frequency and principal kernels -/

def mv : Mat m m →L[ℝ] V m →L[ℝ] V m :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp Matrix.toLin'.toLinearMap)

lemma b_map [NormedSpace ℝ E] [NormedSpace ℝ F] (T : E →L[ℝ] F)
    {x : Hy E} (hx : ‖x‖ ≲[b] A) : ‖T x‖ ≲[b] A := by
  simpa only [one_mul] using b_apply (L := T) (.const _) hx

lemma b_mv {M : Hy (Mat m m)} {ξ : Hy (V m)}
    (h : ‖M‖ ≲[b] A) (g : ‖ξ‖ ≲[b] B) :
    ‖M *ᵥ ξ‖ ≲[b] A*B := b_apply (b_map mv h) g

lemma tempered_mv {M N : Hy (Mat m m)} (h : ‖M‖ ≲[b] 1) (g : ‖N‖ ≲[b] 1)
    (he : Ev (N * M = 1)) : Tempered b (mv M) := by
  refine ⟨b_map mv h, fun ξ => ?_⟩
  have k := b_mv (ξ := M *ᵥ ξ) g .rfl
  simp only [one_mul] at k
  exact b_congr (he.mono fun he => by rw [Matrix.mulVec_mulVec, he, Matrix.one_mulVec]) k

section
variable [LocalGeoAPI]

lemma refr_freq (b : Budget) (s : Hy d.Chart) : Reframe b (fun x => mv (d.freq s x)) where
  jet hx := (d.jet_freq s b hx 2).map mv
  tame hx := tempered_mv (d.jet_freq s b hx 0).val (d.jet_cot s b hx 0).val
    (.of_forall (d.cot_freq ..))

lemma refr_cot (b : Budget) (s : Hy d.Chart) : Reframe b (fun x => mv (d.cot s x)) where
  jet hx := (d.jet_cot s b hx 2).map mv
  tame hx := tempered_mv (d.jet_cot s b hx 0).val (d.jet_freq s b hx 0).val
    (.of_forall (d.freq_cot ..))

lemma chart_fleet [NormedSpace ℝ E] [HPeriod] (h : Profile d b A r n k a)
    (s : Hy d.Chart) (hx : Wide x) :
    Fleet b A n (d.chartSym s a x) :=
  ((refr_freq b s).tame hx).feed (h.fleet (d.pt s x))

lemma chart_panel [NormedSpace ℝ E] [CompleteSpace E] [HPeriod]
    (h : Profile d b A r (n+2) k a) (hr : Ev (1 ≤ r)) (s : Hy d.Chart) :
    Panel b A r n k (d.chartSym s a) :=
  (panel h s).feed hr (refr_freq b s)

end

section
variable [NormedSpace ℂ E]

/-- Principal kernel expression, at scaled displacement `z`. -/
def principal (s : d.Chart) (a : d.M → d.Vec → E) (x z : d.Vec) :=
  kernelIFT (d.chartSym s a x) z

variable [LocalGeoAPI]

lemma principal_eq (s : d.Chart) (a : d.M → d.Vec → E) (x z : d.Vec) :
    principal s a x z =
      (d.half s x)^2 • kernelIFT (a (d.pt s x)) ((d.cot s x)ᵀ *ᵥ z) := by
  have hd : (d.freq s x).det⁻¹ = (d.cot s x).det :=
    inv_eq_of_mul_eq_one_left (by rw [← Matrix.det_mul, d.cot_freq, Matrix.det_one])
  unfold principal Page.chartSym
  simpa only [hd, d.det_cot] using kift_cov (d.cot_freq s x) (a (d.pt s x)) z

variable [HPeriod]

lemma principal_fleet (h : Profile d b A r (n+8) k a) (s : Hy d.Chart) (hx : Wide x) :
    Fleet b A n (principal s a x) :=
  fleet_ift (chart_fleet h s hx) (dim_le d)

lemma principal_panel [CompleteSpace E] (h : Profile d b A r (n+10) k a)
    (hr : Ev (1 ≤ r)) (s : Hy d.Chart) :
    Panel b A r n k (principal s a) := by
  have hh := (chart_panel (n := n+8) h hr s).transform_panel hr (dim_le d)
  unfold transform at hh
  exact hh

attribute [irreducible] principal

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Single
