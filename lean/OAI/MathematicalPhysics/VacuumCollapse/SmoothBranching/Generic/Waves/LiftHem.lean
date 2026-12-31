module

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Field
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Smooth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral

/-!
# Transfer of quietness through pointwise decoding

Square-free probes at a hyperpoint:

* `Meld` through germ jets: two modest cubes that agree to tiny error.
  `Plain` is the case where the second cube is constant. `Meld.smooth`:
  push through a smooth function (if root value converges).
* `Bias`: plain except that the top coefficient is approximately the
  given vector. `Bias.smooth`: the discrepancy changes by the derivative.

This is used pointwise for decoding wave variables into metric variables:
the interaction signals and protected regions are checked on relatively
low metric jets, whereas the comparison argument gives control of
(high-order) solution jets in wave variables.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves

set_option autoImplicit false

@[expose] public section
section
open SmoothBranching.Extensions

open _root_.Filter Finset Ultra
open scoped Topology _root_.ContDiff FastInstances FastInstances.Normed

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {s t : Finset ℕ} {m : ℕ} {x : Hy E} {f g : HC (E → F)} {a : F} {φ : F → G}

/-- Two fields that agree on spacetime jets to tiny accuracy,
including on square-free probe coefficients. -/
structure Meld (s : Finset ℕ) (m : ℕ) (f g : HC (E → F)) (x : Hy E) : Prop where
  left : JRegular s m f x
  err : JZero s m (f - g) x

abbrev Plain (s : Finset ℕ) (m : ℕ) (f : HC (E → F)) := Meld s m f (vertex ∅ f)

lemma jBound_of_cost {p : Prop} (h : ∀ t ⊆ s, JAt p m (coef t f) x) : JBound p s m f x where
  cost := h
  cd := by
    have hc : Ev (∀ t ∈ s.powerset, ContDiffAt ℝ m (coef t f) x) :=
      (eventually_all_finset _).mpr fun _ ht => (h _ (mem_powerset.mp ht)).cd
    refine hc.mono fun hc i hi => ?_
    beta_reduce
    rw [←vertex_bits f, ←sum_cdif, sum_fn]
    refine ContDiffAt.sum fun t ht => ?_
    simpa only [coef_eq, Pi.smul_apply, smul_inv_smul₀ (pow_ne_zero _ step_pos.ne')] using
      (hc t (mem_powerset.mpr ((mem_powerset.mp ht).trans hi))).const_smul (step ^ t.card)

lemma plain_of (h : JRegular s m f x)
    (h' : ∀ t ⊆ s, t.Nonempty → JSmall m (coef t f) x) : Plain s m f x := by
  refine ⟨h, jBound_of_cost fun t ht => ?_⟩
  simp only [coef_sub]
  rcases t.eq_empty_or_nonempty with rfl | he
  · simpa only [coef_empty, vertex_const, sub_self] using (JAt.zero (x := x) (F := F) (m := m) (p := True))
  · simpa only [coef_const, he, sub_zero] using h' t ht he

namespace Meld

lemma small (h : Plain s m f x) (ht : t ⊆ s) (he : t.Nonempty) : JSmall m (coef t f) x := by
  simpa only [coef_sub, coef_const, he, sub_zero] using h.err.tiny t ht

lemma right (h : Meld s m f g x) : JRegular s m g x := by
  simpa only [sub_sub_cancel] using h.left.sub h.err.regular

lemma refl (h : JRegular s m f x) : Meld s m f f x :=
  ⟨h, by simp only [sub_self]; exact .of_JAt .zero⟩

lemma app {L L' : HC (E → F →L[ℝ] G)} (hL : Meld s m L L' x) (h : Meld s m f g x) :
    Meld s m (fun y => L y (f y)) (fun y => L' y (g y)) x := by
  refine ⟨hL.left.app h.left, ((hL.left.app_right h.err).add (hL.err.app h.right)).congr ?_⟩
  exact .of_forall fun _ => Eventually.of_forall fun y => by simp

lemma map (h : Meld s m f g x) (L : F →L[ℝ] G) :
    Meld s m (fun y => L (f y)) (fun y => L (g y)) x := by
  refine ⟨h.left.map L, (h.err.map L).congr ?_⟩
  exact .of_forall fun _ => Eventually.of_forall fun y => (map_sub L _ _).symm

lemma smul {a b : HC (E → ℝ)} (ha : Meld s m a b x) (h : Meld s m f g x) :
    Meld s m (fun y => a y • f y) (fun y => b y • g y) x :=
  (ha.map (ContinuousLinearMap.lsmul ℝ ℝ)).app h

lemma zero : Meld (F := F) s m 0 0 x := refl (.of_JAt .zero)

lemma add {f' g' : HC (E → F)} (h : Meld s m f g x) (h' : Meld s m f' g' x) :
    Meld s m (f + f') (g + g') x := by
  refine ⟨h.left.add h'.left, ?_⟩
  simpa only [sub_add_sub_comm] using h.err.add h'.err

lemma sum {ι : Type} {f g : ι → HC (E → F)} {S : Finset ι}
    (h : ∀ i ∈ S, Meld s m (f i) (g i) x) :
    Meld s m (∑ i ∈ S, f i) (∑ i ∈ S, g i) x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty]; exact zero
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun _ hi => h _ (mem_insert_of_mem hi))

lemma congr {f' g' : HC (E → F)} (h : Meld s m f g x)
    (hf : Ev (OnCube s (f' =ᶠ[𝓝 x] f))) (hg : Ev (OnCube s (g' =ᶠ[𝓝 x] g))) :
    Meld s m f' g' x :=
  ⟨h.left.congr hf, h.err.congr ((hf.and hg).mono fun e _ hi => (e.1 hi).sub (e.2 hi))⟩

end Meld

omit [NormedSpace ℝ F] in
private lemma near_close {u v : Hy F} (hn : Near (𝓝 a) u) (he : Close u v) :
    Near (𝓝 a) v := by
  have e : Near (𝓝 0) (u - v) := Close.tendsto (close_zero.mpr he)
  simpa only [sub_zero, sub_sub_cancel] using hn.sub e

lemma jat_near {φ : F → G} (hc : ContDiffAt ℝ m φ a) {u : Hy F} (hn : Near (𝓝 a) u) :
    JAt False m φ u := by
  refine .of_jet (JetAt.of_bound (.const (jnorm m φ a + 1)) ?_)
  exact hn.mem ((hc.eventually (by simp)).and (hc.continuousAt_jnorm.eventually
    (ge_mem_nhds (lt_add_one _))))

lemma smooth_regular (hf : JRegular s m f x) (hn : Near (𝓝 a) (vertex ∅ f x))
    (hc : ContDiff ℝ ∞ φ) : JRegular s m (φ ∘ f) x :=
  hf.comp (.const fun _ e => jat_near ((hc.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt) (near_close hn e.symm))

private lemma cd_seg (hc : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (fun z : F × F => segDeriv φ z.1 z.2) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  exact (tendsCAt_fst.segDeriv (l := pure ()) tendsCAt_snd
    (fun _ _ => hc.contDiffAt.tendsCAt) (by simp) (by simp)).contDiffAt

private lemma regular_seg (hf : JRegular s m f x) (hg : JRegular s m g x)
    (hn : Near (𝓝 a) (vertex ∅ f x)) (hn' : Near (𝓝 a) (vertex ∅ g x))
    (hc : ContDiff ℝ ∞ φ) :
    JRegular s m (fun y => segDeriv φ (g y) (f y)) x :=
  smooth_regular (hg.pair hf) (hn'.prodMk hn) (cd_seg hc)

lemma Meld.smooth [CompleteSpace G] (h : Meld s m f g x) (hn : Near (𝓝 a) (vertex ∅ f x))
    (hc : ContDiff ℝ ∞ φ) : Meld s m (φ ∘ f) (φ ∘ g) x := by
  refine ⟨smooth_regular h.left hn hc, ?_⟩
  have hn' : Near (𝓝 a) (vertex ∅ g x) := near_close hn (h.err.base.value.2 trivial)
  refine ((regular_seg h.left h.right hn hn' hc).app_right h.err).congr ?_
  exact .of_forall fun _ => Eventually.of_forall fun _ =>
    (segDeriv_apply_sub (fun _ _ => hc.contDiffAt.of_le (by simp))).symm

private lemma insert_ss {i : ℕ} (hi : i ∉ s) (ht : t ⊂ s) :
    insert i t ⊂ insert i s :=
  ⟨insert_subset_insert i ht.1, fun h => ht.2 fun j hj =>
    (mem_insert.mp (h (mem_insert_of_mem hj))).resolve_left (by rintro rfl; contradiction)⟩

/-- Product rule: if all strict lower coefficients of the inner field
are tiny, only the value-at-root × top term need be kept. -/
lemma coef_app_top {L : HC (E → F →L[ℝ] G)} (hL : JRegular s m L x)
    (hf : JRegular s m f x) (h : ∀ t, t ⊂ s → JZero t m f x) :
    JSmall m (coef s (fun y => L y (f y)) -
      (fun y => vertex ∅ L y (coef s f y))) x := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
      simp only [coef_empty, vertex, sub_self]
      exact JAt.zero
  | @insert i s hi ih =>
      have hs := ((hL.delta_pass hi hf (h s (ssubset_insert hi))).tiny s (Subset.refl _)).add
        (ih (hL.subset (subset_insert ..)) (hf.diff hi)
          (fun t ht => (h _ (insert_ss hi ht)).diff (fun e => hi (ht.1 e))))
      simp only [coef_sub, sub_add_sub_cancel] at hs
      refine hs.congr (.of_forall ?_)
      intro
      apply EventuallyEq.of_eq
      rw [coef_insert hi, coef_insert hi]

/-- Quietness except for prescribed top coefficient. -/
structure Bias (s : Finset ℕ) (m : ℕ) (f : HC (E → F)) (d : Hy (E → F)) (x : Hy E) : Prop where
  regular : JRegular s m f x
  lower : ∀ t, t ⊂ s → t.Nonempty → JSmall m (coef t f) x
  top : JSmall m (coef s f - d) x

namespace Bias
variable {d : Hy (E → F)}

lemma plain (h : Bias s m f d x) (ht : t ⊂ s) : Plain t m f x :=
  plain_of (h.regular.subset ht.1) fun _ hu => h.lower _ ⟨hu.trans ht.1, fun e => ht.2 (e.trans hu)⟩

lemma congr {d' : Hy (E → F)} (h : Bias s m f d x)
    (e : Ev (d' =ᶠ[𝓝 x] d)) : Bias s m f d' x :=
  ⟨h.regular, h.lower, h.top.congr (e.mono fun he => EventuallyEq.rfl.sub he)⟩

lemma smooth [CompleteSpace G] (h : Bias s m f d x) (hs : s.Nonempty)
    (hn : Near (𝓝 a) (vertex ∅ f x)) (hc : ContDiff ℝ ∞ φ) :
    Bias s m (φ ∘ f) (fun y => fderiv ℝ φ (vertex ∅ f y) (d y)) x := by
  refine ⟨smooth_regular h.regular hn hc, ?_, ?_⟩
  · intro t ht he
    exact Meld.small (f := φ ∘ f) ((h.plain ht).smooth hn hc) (Subset.refl _) he
  let L : HC (E → F →L[ℝ] G) := fun y => segDeriv φ (vertex ∅ f y) (f y)
  have b : JRegular s m (vertex ∅ f) x := .of_JAt h.regular.base
  have hL : JRegular s m L x := regular_seg h.regular b hn hn hc
  have e := coef_app_top hL (h.regular.sub b) (fun _ ht => (h.plain ht).err)
  refine (e.add ((hL.base.app h.top).weaken Or.inr)).congr (.of_forall ?_)
  intro
  have id : OnCube s ((fun y => L y ((f - vertex ∅ f) y)) = φ ∘ f - φ ∘ vertex ∅ f) :=
    fun _ _ => funext fun _ => segDeriv_apply_sub (fun _ _ => hc.contDiffAt.of_le (by simp))
  apply EventuallyEq.of_eq
  rw [coef_congr id, coef_sub, coef_sub, coef_const hs, coef_const hs, sub_zero, sub_zero]
  funext y
  simp only [Pi.add_apply, Pi.sub_apply, map_sub, sub_add_sub_cancel, L, vertex, segDeriv_self]

end Bias

end

/-! ## Splicing into exact quiet tubes -/

noncomputable section

open scoped Extensions.Matrix

open Ultra Bichar Filter Set Metric
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

sb_fix_matrix

/-- Agreement of local wave model and actual probe.

* The actual probe has tiny perturbations on the protected set; the model
  is exactly quiet on the intersection with the model window.
* They agree on coefficients to tiny error throughout the window.
-/
structure Spool (P : ℝ) (m : ℕ) (s : Finset ℕ) (g : Met) (S U : Set (V 4))
    (v f : HC Met) : Prop where
  periodic (x : V 4) : x ∈ S ↔ x + tx P 0 ∈ S
  dim : DimField P m s g S v
  model : Tube s g (S ∩ U) f
  symm : Ev (OnCube s (∀ x, (f x).IsSymm))
  compare (x : Hy (V 4)) : Ev (x ∈ U) → JZero s m (f - v) x

namespace Spool

variable {P r : ℝ} {e : V 4} {m : ℕ} {s : Finset ℕ} {g : Met} {S : Set (V 4)}
  {v f : HC Met}

private def Hit (P r : ℝ) (e x : V 4) :=
  ∃ k : ℤ, x + k • tx P 0 ∈ ball e r

open Classical in
private def piece (P r : ℝ) (e : V 4) (a : Met) (x : V 4) : Mat 4 4 :=
  if h : Hit P r e x then a (x + h.choose • tx P 0) else 0

private lemma loc (hp : P = 0 ∨ 2*r ≤ P) {x : V 4} {k : ℤ}
    (hx : x + k • tx P 0 ∈ ball e r) (a : Met) :
    piece P r e a x = a (x + k • tx P 0) := by
  have h : Hit P r e x := ⟨_, hx⟩
  rw [piece, dite_eq_left h]
  rcases hp with rfl | hp
  · simp only [show (tx 0 0 : V 4) = 0 by ext i; cases i using Fin.cases <;> simp, smul_zero]
  have d := (dist_triangle_right _ _ _).trans_lt (add_lt_add (mem_ball.mp h.choose_spec) (mem_ball.mp hx))
  rw [dist_add_left, dist_eq_norm, ←sub_smul, norm_zsmul ℝ, Real.norm_eq_abs] at d
  have q : P ≤ ‖(tx P 0 : V 4)‖ :=
    (le_abs_self _).trans (by simpa using norm_le_pi_norm (tx P 0 : V 4) 0)
  suffices h.choose = k from by rw [this]
  by_contra hn
  have n : (1:ℝ) ≤ |((h.choose - k : ℤ) : ℝ)| := by
    exact_mod_cast (show 1 ≤ |h.choose - k| by have := abs_pos.mpr (sub_ne_zero.mpr hn); omega)
  exact (d.trans_le (by rw [←two_mul]; exact hp.trans q)).not_ge
    (le_mul_of_one_le_left (norm_nonneg _) n)

private lemma loc_germ (hp : P = 0 ∨ 2*r ≤ P) {x : V 4} {k : ℤ}
    (hx : x + k • tx P 0 ∈ ball e r) (a : Met) :
    piece P r e a =ᶠ[𝓝 x] a ∘ (· + k • tx P 0) :=
  ((tendsto_id.add_const _).eventually (isOpen_ball.eventually_mem hx)).mono
    fun _ hy => loc hp hy _

private lemma shape (hp : P = 0 ∨ 2*r ≤ P) {a : Met}
    (ha : ∀ x, (a x).IsSymm) : Shape P (piece P r e a) := by
  refine ⟨fun x => ?_, funext fun x => ?_⟩
  · rw [piece]; split
    · exact ha _
    · rfl
  unfold shift
  by_cases h : Hit P r e x
  · obtain ⟨k, hk⟩ := h
    have m : x + tx P 0 + (k-1) • tx P 0 = x + k • tx P 0 := by
      rw [sub_smul, one_smul]; abel
    rw [loc hp hk, loc hp (k := k-1) (by rwa [m]), m]
  · have h' : ¬Hit P r e (x + tx P 0) := by
      rintro ⟨k, hk⟩
      exact h ⟨1+k, by rwa [add_smul, one_smul, ←add_assoc]⟩
    rw [piece, dite_eq_right h', piece, dite_eq_right h]

private def bump (e : V 4) (hr : 0 < r) : ContDiffBump e :=
  ⟨r/4, r/2, by positivity, by linarith⟩

private def paste (P : ℝ) (e : V 4) (hr : 0 < r) (a : Met) : Met :=
  piece P r e (fun y => bump e hr y • a y)

private lemma miss (hr : 0 < r) {x : V 4} (hx : ¬Hit P r e x) (a : Met) :
    paste P e hr a =ᶠ[𝓝 x] 0 := by
  filter_upwards [ball_mem_nhds x (half_pos hr)] with y hy
  rw [Pi.zero_apply, paste, piece]
  split
  case isFalse => rfl
  rw [ContDiffBump.zero_of_le_dist, zero_smul]
  change r/2 ≤ _
  by_contra! h
  apply hx
  rename_i H
  refine ⟨H.choose, mem_ball.mpr ((dist_triangle _ (y + H.choose • tx P 0) _).trans_lt ?_)⟩
  rw [dist_add_right]
  simpa using add_lt_add (show dist x y < r/2 by rwa [dist_comm]) h

private lemma jet (hp : P = 0 ∨ 2*r ≤ P) (hr : 0 < r) {a : HC Met}
    (ha : ∀ x : Hy (V 4), Ev (x ∈ ball e r) → JZero s m a x)
    (x : Hy (V 4)) : JZero s m (paste P e hr a) x := by
  by_cases h : Ev (Hit P r e x)
  swap
  · exact JBound.congr (.of_JAt .zero) ((ev_not.mpr h).mono fun h _ _ => miss hr h _)
  obtain ⟨k, hk⟩ := ev_exists.mp h
  let v : Hy (V 4) := k • tx P 0
  have hx : Ev (x + v ∈ closedBall e r) := hk.mono fun h => ball_subset_closedBall h
  have b : JRegular s m (bump e hr) (x + v) :=
    .of_JAt (.of_jet (AllJetAt.of_compact (isCompact_closedBall ..)
      (fun _ _ => (bump e hr).contDiff.contDiffAt) hx m))
  have j : AllJetAt poly 1 id (v + x) :=
    AllJetAt.of_compact (isCompact_closedBall e r) (fun _ _ => contDiffAt_id)
      (hx.mono fun h => (add_comm x v) ▸ h)
  have t : JetAt poly m 1 (· + v) x :=
    (j.comp_add_left v m).congr (.of_forall (.of_forall fun _ => add_comm _ _))
  exact (((b.smul_or (ha _ hk)).weaken Or.inr).precomp (f := (· + v)) t).congr
    (hk.mono fun h _ _ => loc_germ hp h _)

private lemma captureTiny {a : HC Met} (ha : Ev (OnCube s (Shape P a)))
    (h : ∀ x, JZero s m a x) :
    Match s (capture P m a) 0 ∧ Ev (OnCube s ((capture P m a).met = a)) := by
  have h' (t) (ht : t ⊆ s) :
      Close (capture P m (coef t a)) 0 ∧ Ev ((capture P m (coef t a)).met = coef t a) := by
    have c : Ev (∀ x, ContDiffAt ℝ m (coef t a) x) :=
      ev_forall.mpr fun x => ((h x).tiny t ht).cd
    obtain ⟨B, hB, _, b⟩ := poly.uniform_little (fun _ => True) (jnorm m (coef t a)) (fun _ => 1)
      (fun x _ => ((h x).tiny t ht).small.little)
    simp only [abs_one, mul_one, true_implies] at b
    have d : Ev ((capture P m (coef t a)).met = coef t a ∧ ‖capture P m (coef t a)‖ ≤ B) := by
      filter_upwards [ha, c, b] with _ hs hc hb
      exact (Shape.coef (hs.subset ht)).capture (contDiff_iff_contDiffAt.mpr hc)
        (fun x => (le_abs_self _).trans (hb x))
    exact ⟨.of_bound hB (d.mono fun h => by simpa using h.2), d.mono And.left⟩
  exact ⟨fun t ht => by simpa only [coef_map, coef_zero] using (h' t ht).1,
    coef_ext fun t ht => by simpa only [coef_met, coef_map] using (h' t ht).2⟩

private lemma matchJet {x : Hy (V 4)} {a b : HC (Tensor P m)} (h : Match s a b) :
    JZero s m (a-b).met x := by
  refine jBound_of_cost fun t ht => ?_
  simp only [coef_met, coef_sub]
  refine ⟨.of_forall (Tensor.cd _).contDiffAt, ?_⟩
  exact AtMost.of_le ⟨(h t ht).bound, fun _ => h t ht⟩
    (.of_forall (jnorm_nonneg ..)) (.of_forall (Tensor.bound ..))

/-- Strengthen `Generic.DimField.cut` with exact realization of the local
model on a sub-window. -/
lemma splice (h : Spool P m s g S (ball e r) v f) (hp : P = 0 ∨ 2*r ≤ P) (hr : 0 < r) :
    ∃ w : HC (Tensor P m), Match s w (capture P m v) ∧ Regular s w ∧ Tube s g S w.met ∧
      Ev (OnCube s (EqOn w.met f (ball e (r/4)))) := by
  obtain ⟨z, b, _, t⟩ := h.dim.cut
  let a : HC Met := paste P e hr (f - z.met)
  have sh : Ev (OnCube s (Shape P a)) :=
    h.symm.mono fun h _ hi => shape hp fun y => ((h hi y).sub (z.shape.symm y)).smul _
  obtain ⟨bz, cz⟩ := captureTiny (m := m) sh (jet hp hr fun x hx =>
    ((h.compare x hx).add (matchJet b.symm)).congr (h.dim.captured.mono fun e _ hi =>
      EventuallyEq.of_eq (by rw [Tensor.met_sub, e hi, sub_add_sub_cancel])))
  let w : HC (Tensor P m) := z + capture P m a
  have hw : Match s w (capture P m v) := by simpa only [add_zero] using b.add bz
  refine ⟨w, hw, hw.regular h.dim.regular, ⟨?_, ?_⟩, ?_⟩
  · filter_upwards [t.root, h.model.root] with _ h1 h2
    change (vertex ∅ z + capture P m (paste P e hr (vertex ∅ f - (vertex ∅ z).met))).met = _
    change (vertex ∅ z).met = g at h1
    have zz : paste P e hr 0 = 0 := by funext y; rw [paste, piece]; split <;> simp
    rw [h1, h2, sub_self, zz, map_zero, add_zero, h1]
  · have pe : Function.Periodic (· ∈ S) (tx P 0) := fun x => propext (h.periodic x).symm
    filter_upwards [t.agrees, h.model.agrees, cz] with _ h1 h2 c
    intro _ hi x hx
    have d : a =ᶠ[𝓝 x] 0 := by
      by_cases q : Hit P r e x
      swap
      · exact miss hr q _
      obtain ⟨k, hk⟩ := q
      have hs : x + k • tx P 0 ∈ S := (pe.zsmul k x).symm ▸ hx
      refine (loc_germ hp hk _).trans ?_
      have ha := (h2 hi _ ⟨hs, hk⟩).trans (h1 hi _ hs).symm
      filter_upwards [(tendsto_id.add_const _).eventually ha] with y hy
      dsimp only [Function.comp_apply, id_eq, Pi.sub_apply, Pi.zero_apply] at hy ⊢
      rw [hy, sub_self, smul_zero]
    rw [show w.met = z.met + a by rw [←c hi]; exact Tensor.met_add ..]
    simpa only [add_zero] using (h1 hi _ hx).add d
  · filter_upwards [cz] with _ c
    intro _ hi x hx
    have l := loc hp (x := x) (k := 0) (e := e) (by simpa using ball_subset_ball (by linarith) hx)
    dsimp only [w]; rw [Tensor.met_add, c hi, Pi.add_apply]
    simp only [a, paste, l, zero_smul, add_zero,
      (bump e hr).one_of_mem_closedBall (ball_subset_closedBall hx),
      one_smul, Pi.sub_apply, add_sub_cancel]

end Spool

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves
