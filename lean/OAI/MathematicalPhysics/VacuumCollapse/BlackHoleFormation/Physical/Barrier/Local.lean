module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Barrier.LocalAPI
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cone
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManLinear
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Barrier.Tools

/-!
# Local obstruction proof

Take a test with past timelike gradient and negative Hessian trace
on all 2-planes in its level. It can't have a strict local minimum on
the weak-limit set. Indeed we'd get minima nearby, where we also have
the negative trace condition by stability. But there this contradicts
the trap condition.

For stability and test construction it's useful to pose the negative
trace condition on a compact projectivized set of frames, allowing
even degenerate frames while constructing the test in the sheet case.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Barrier

set_option autoImplicit false

noncomputable section

open scoped SmoothBranching.FastInstances
open Set Filter Topology
open scoped Matrix ContDiff

attribute [local irreducible] SmoothBranching.CdWithinAt SmoothBranching.HasJacWithinAt SmoothBranching.UniqueJacWithinAt

section
open SmoothBranching

open SmoothBranching.Lor SmoothBranching.Coord

variable {ι : Type} {l : Ultrafilter ι}

abbrev Pair := Fin 2 → V 4

def tr (H : Mat 4 4) (e : Pair) := ∑ i, bil H (e i) (e i)

structure Frame (A : Mat 4 4) (d : V 4 →L[ℝ] ℝ) (e : Pair) : Prop where
  norm : ‖e‖ = 1
  ortho : ∀ i j, bil A (e i) (e j) = if i = j then bil A (e 0) (e 0) else 0
  ker : ∀ i, d (e i) = 0

def Negative (A : Mat 4 4) (d : V 4 →L[ℝ] ℝ) (H : Mat 4 4) : Prop :=
  ∀ e, Frame A d e → tr H e < 0

section Frames
open SmoothBranching.Extensions

variable {A H : Mat 4 4} {d : V 4 →L[ℝ] ℝ} {e : Pair}

lemma tr_smul (r : ℝ) : tr H (r • e) = r ^ 2 * tr H e := by
  simp only [tr, Pi.smul_apply, bil_smul_left, bil_smul_right, sq, Finset.mul_sum, mul_assoc]

lemma tr_neg_of_smul {r : ℝ} (h : tr H (r • e) < 0) : tr H e < 0 := by
  rw [tr_smul] at h
  exact lt_of_not_ge fun hn => h.not_ge (mul_nonneg (sq_nonneg _) hn)

lemma Negative.apply (h : Negative A d H)
    (ho : ∀ i j, bil A (e i) (e j) = if i = j then 1 else 0)
    (he : ∀ i, d (e i) = 0) : tr H e < 0 := by
  have hn : ‖e‖ ≠ 0 := norm_ne_zero_iff.mpr (by
    rintro rfl
    simpa [bil_zero_left] using ho 0 0)
  refine tr_neg_of_smul (r := ‖e‖⁻¹) (h _ ⟨?_, ?_, ?_⟩)
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hn]
  · intro i j
    simp [bil_smul_left, bil_smul_right, ho, mul_ite]
  · intro i
    simp [he]

lemma Frame.nonzero (h : Frame A d e) : ∃ i, e i ≠ 0 := by
  by_contra! hn
  simpa [show e = 0 from funext hn] using h.norm

lemma Frame.normalize (h : Frame A d e)
    (hp : ∀ i, e i ≠ 0 → 0 < bil A (e i) (e i)) :
    ∃ r : ℝ, ∀ i j, bil A (r • e i) (r • e j) = if i = j then 1 else 0 := by
  let a := bil A (e 0) (e 0)
  obtain ⟨i, hi⟩ := h.nonzero
  have ha := hp i hi
  rw [h.ortho i i, ite_eq_left rfl] at ha
  refine ⟨(√a)⁻¹, fun i j => ?_⟩
  rw [bil_smul_left, bil_smul_right, ← mul_assoc, ← sq, inv_pow, Real.sq_sqrt ha.le,
    h.ortho i j]
  split
  · exact inv_mul_cancel₀ ha.ne'
  · exact mul_zero _

lemma tendsto_tr {Q : ι → Mat 4 4} {E : ι → Pair} (hq : Tendsto Q l (𝓝 H))
    (he : Tendsto E l (𝓝 e)) :
    Tendsto (fun i => tr (Q i) (E i)) l (𝓝 (tr H e)) := by
  have ht := tendsto_pi_nhds.mp he
  exact tendsto_finsetSum _ fun j _ => hq.bil (ht j) (ht j)

lemma negative_of_limit {G Q : ι → Mat 4 4} {f : ι → V 4 →L[ℝ] ℝ}
    (hg : Tendsto G l (𝓝 A)) (hd : Tendsto f l (𝓝 d))
    (h : ∀ (e : Pair), Frame A d e → ∀ E, Tendsto E l (𝓝 e) →
      ∀ᶠ i in l, tr (Q i) (E i) < 0) :
    ∀ᶠ i in l, Negative (G i) (f i) (Q i) := by
  unfold Negative
  by_contra! hf
  have ha : ∀ᶠ i in l, ∃ e ∈ Metric.sphere 0 1,
      Frame (G i) (f i) e ∧ 0 ≤ tr (Q i) e := by
    filter_upwards [hf] with i hi
    obtain ⟨e, h₁, h₂⟩ := hi
    exact ⟨e, by simpa using h₁.norm, h₁, h₂⟩
  obtain ⟨e, he, E, ht, hp⟩ := compact_select (isCompact_sphere _ _) ha
  have hE := tendsto_pi_nhds.mp ht
  have ker_lim (j) : Tendsto (fun i => f i (E i j)) l (𝓝 (d (e j))) :=
    ((continuous_fst.clm_apply continuous_snd).tendsto (d, e j)).comp
      (hd.prodMk_nhds (hE j))
  have fr : Frame A d e := by
    refine ⟨by simpa using he, ?_, fun i =>
      tendsto_nhds_unique_of_eventuallyEq (ker_lim i) tendsto_const_nhds
        (hp.mono fun _ h => h.1.ker i)⟩
    intro i j
    refine tendsto_nhds_unique_of_eventuallyEq (hg.bil (hE i) (hE j)) ?_
      (hp.mono fun _ h => h.1.ortho i j)
    split
    · exact hg.bil (hE 0) (hE 0)
    · exact tendsto_const_nhds
  obtain ⟨_, hn, _, hs⟩ := ((h e fr E ht).and hp).exists
  exact hn.not_ge hs

end Frames

lemma second_nonneg {f : ℝ → ℝ} {d : ℝ}
    (hm : IsLocalMin f 0) (hc : ContinuousAt f 0)
    (hd : HasDerivAt (deriv f) d 0) : 0 ≤ d := by
  by_contra! hn
  have h : ∀ᶠ t in 𝓝[>] 0, deriv f t < 0 ∧ f 0 ≤ f t := by
    filter_upwards [hd.tendsto_slope_zero_right.eventually (gt_mem_nhds hn),
      self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hm] with t ht ht0 hm'
    rw [zero_add, hm.deriv_eq_zero, sub_zero, smul_eq_mul] at ht
    have hp : 0 < t := ht0
    exact ⟨lt_of_not_ge fun he => ht.not_ge (mul_nonneg (inv_pos.mpr hp).le he), hm'⟩
  obtain ⟨t, ht, hs⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp h
  have hanti : StrictAntiOn f (Icc 0 t) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc ..) ?_ ?_
    · intro s hs'
      rcases hs'.1.eq_or_lt with e | e
      · exact e ▸ hc.continuousWithinAt
      · exact (differentiableAt_of_deriv_ne_zero (hs ⟨e, hs'.2⟩).1.ne).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      exact fun s h => (hs ⟨h.1, h.2.le⟩).1
  have ht' : 0 ≤ t := le_of_lt ht
  exact (hanti ⟨le_rfl, ht'⟩ ⟨ht', le_rfl⟩ ht).not_ge (hs ⟨ht, le_rfl⟩).2

variable {g : Lor (flat 4)} {f : V 4 → ℝ} {x : V 4}

structure Test (g : Lor (flat 4)) (x : V 4) (f : V 4 → ℝ) : Prop where
  cd : ContDiffAt ℝ 2 f x
  time : (g.cone x).temporal (row (fderiv ℝ f x))
  neg : Negative (g.mat x) (fderiv ℝ f x) (hessian g.mat f x)

lemma Test.increase [PathTheory] (h : Test g x f)
    (hg : ∃ U, x ∈ U ∧ g.Regular 1 U) :
    ∃ U ∈ 𝓝 x, ∀ y z, y ≠ z → g.Causal U y z → f y < f z := by
  obtain ⟨W, hx, hg⟩ := hg
  have t : g.TemporalAt f x := by
    refine ⟨(cdAt_iff_contDiffAt (flat 4) line).mpr (h.cd.of_le (by decide)), ?_⟩
    intro v hv hn
    rw [jac_mulVec]
    have := h.time v hv hn
    rw [row_dot] at this
    exact this
  have hx' := hg.isOpen.mem_nhds hx
  have near := t.eventually hg.toGoodOn hx
  rw [nhdsWithin_eq_nhds.mpr hx'] at near
  refine ⟨W ∩ {p | g.TemporalAt f p}, inter_mem hx' near, ?_⟩
  intro y z hn c
  exact c.temporal_lt (hg.toGoodOn.mono inter_subset_left) (fun _ hp => hp.2) hn

lemma Test.noMin [ConnectAPI] [PathTheory] {S : Set (V 4)}
    (h : Test g x f) (hg : ∃ U, x ∈ U ∧ g.Regular 1 U)
    (hw : WeakAt g S x) (hm : IsLocalMinOn f S x) : False := by
  have mn : ∀ᶠ y in 𝓝 x, y ∈ S → f x ≤ f y := eventually_nhdsWithin_iff.mp hm
  rcases hw with ⟨c, hc⟩ | hp
  case inr =>
    obtain ⟨U, hU, hu⟩ := h.increase hg
    obtain ⟨y, hy, hn, c⟩ := hp _ (inter_mem hU mn)
    exact (hu y x hn (c.mono inter_subset_left)).not_ge (c.left_mem.2 hy)
  let C := g.cone x
  have good : C.Good := by
    obtain ⟨_, hx, hg⟩ := hg
    exact hg.good _ hx
  let k := -(C.g⁻¹ *ᵥ row (fderiv ℝ f x))
  let e i := vel (flat 4) (c i) 0
  let a i := (flat 4).accel g.mat (c i) 0
  let H := hessian g.mat f x
  have dual (v) : bil C.g k v = -fderiv ℝ f x v := by
    unfold k
    rw [bil_neg_left, good.bil_raise_left, row_dot]
  have one (i) : fderiv ℝ f x (e i) = 0 ∧ bil C.g k (a i) ≤ bil H (e i) (e i) := by
    have base := hc.base i
    have loc : IsLocalMin (f ∘ c i) 0 := by
      have ct : Tendsto (c i) (𝓝 0) (𝓝 x) := base ▸ (hc.cd i).continuousAt
      filter_upwards [ct.eventually mn, hc.mem i] with t ht hs
      rw [Function.comp_apply, base]
      exact ht hs
    have cf : ContDiffAt ℝ 2 f (c i 0) := base.symm ▸ h.cd
    have hd := along_flat (g := g.mat) (hc.cd i) cf
    rw [base] at hd
    refine ⟨loc.hasDerivAt_eq_zero hd.1, ?_⟩
    rw [dual]
    exact neg_le_iff_add_nonneg.mpr (second_nonneg loc hd.1.continuousAt hd.2)
  have ker (i) : bil C.g k (e i) = 0 := by rw [dual, (one i).1, neg_zero]
  have ht : tr H e < 0 := h.neg.apply hc.orth (fun i => (one i).1)
  apply ht.not_ge
  refine le_trans (b := bil C.g k (∑ i, a i)) ?_ ?_
  · apply time_test good (good.temporal_iff.mp h.time) ker
    intro l hl hn h0 he
    rw [bil_sum_right]
    exact hc.trap l hl hn h0 he
  · rw [bil_sum_right]
    exact Finset.sum_le_sum fun i _ => (one i).2

variable {G : ι → Lor (flat 4)} {S : ι → Set (V 4)}

lemma Test.stable (h : Test g x f) {y : ι → V 4} (hy : Tendsto y l (𝓝 x))
    (hg : Tendsto (fun i => (G i).cone (y i)) l (𝓝 (g.cone x)))
    (hc : Tendsto (fun i => christ (G i).mat (y i)) l (𝓝 (christ g.mat x))) :
    ∀ᶠ i in l, Test (G i) (y i) f := by
  have hd := (h.cd.continuousAt_fderiv (by decide)).tendsto.comp hy
  have ht := (hg.prodMk_nhds ((row.continuous.tendsto _).comp hd)).eventually h.time.eventually
  have hn : ∀ᶠ i in l, Negative ((G i).mat (y i)) (fderiv ℝ f (y i))
      (hessian (G i).mat f (y i)) := by
    apply negative_of_limit ((Cone.continuous_g.tendsto _).comp hg) hd
    intro e he E hE
    exact (tendsto_tr (tendsto_hess hy h.cd hc) hE).eventually (gt_mem_nhds (h.neg _ he))
  filter_upwards [hy.eventually (h.cd.eventually (by decide)), ht, hn] with i cd t n
  exact ⟨cd, t, n⟩

lemma Limit.noMin [ConnectAPI] [PathTheory] (h : Limit l G S g x) (hf : Test g x f)
    (hm : ∀ᶠ z in 𝓝[cluster l S] x, z ≠ x → f x < f z) : False := by
  obtain ⟨w, hw, hmem⟩ := h.mem
  obtain ⟨U, hU, hc⟩ := h.closed
  obtain ⟨K, ⟨hK, hKc⟩, hgood⟩ := (compact_basis_nhds x).mem_iff.mp
    (inter_mem hU (inter_mem (hf.cd.eventually (by decide)) (eventually_nhdsWithin_iff.mp hm)))
  have cf (z) (hz : z ∈ K) : ContinuousAt f z :=
    (show ContDiffAt ℝ 2 f z from (hgood hz).2.1).continuousAt
  have e : ∀ᶠ i in l, ∃ z ∈ K, z ∈ S i ∧ f z ≤ f (w i) ∧ IsMinOn f (K ∩ S i) z := by
    filter_upwards [hc, hw hK, hmem] with i closed wk ws
    have w' : w i ∈ K ∩ closure (S i) := ⟨wk, subset_closure ws⟩
    obtain ⟨z, ⟨zk, zs⟩, mn⟩ := (hKc.inter_right isClosed_closure).exists_isMinOn
      ⟨_, w'⟩ (fun _ p => (cf _ p.1).continuousWithinAt)
    exact ⟨z, zk, closed ⟨zs, (hgood zk).1⟩, mn w',
      isMinOn_iff.mpr fun _ p => mn ⟨p.1, subset_closure p.2⟩⟩
  obtain ⟨z, zk, y, hy, mn⟩ := compact_select hKc e
  have ys := mn.mono fun _ p => p.1
  have le : f z ≤ f x :=
    le_of_tendsto_of_tendsto ((cf _ zk).tendsto.comp hy) (hf.cd.continuousAt.tendsto.comp hw)
      (mn.mono fun _ p => p.2.1)
  have eq : z = x := by
    by_contra ne
    exact ((hgood zk).2.2 ⟨y, hy, ys⟩ ne).not_ge le
  subst z
  obtain ⟨hg, hc, he⟩ := h.conv y hy ys
  have stable := hf.stable hy hg hc
  have near : ∀ᶠ i in l, K ∈ 𝓝 (y i) := hy.eventually (eventually_eventually_nhds.mpr hK)
  obtain ⟨i, htest, hki, hmn, hwk, hreg⟩ := (stable.and (near.and (mn.and he))).exists
  exact htest.noMin hreg hwk (eventually_nhdsWithin_iff.mpr
    (mem_of_superset hki fun _ k s => hmn.2.2 ⟨k, s⟩))

/-! ## Constructing the tests -/

lemma tr_combo {u : V 4 → ℝ} (hf : ContDiffAt ℝ 2 f x)
    (hu : ContDiffAt ℝ 2 u x) (a : ℝ) (e : Pair) :
    tr (hessian g.mat (f + a • u) x) e =
      tr (hessian g.mat f x) e + a * tr (hessian g.mat u x) e := by
  simp only [tr, hess_combo hf hu, Finset.sum_add_distrib, Finset.mul_sum]

/-- Make the gradient strictly temporal with a small multiple of `u`, and
force the negative trace condition by subtracting a large multiple of `p`.
The penalty has zero derivative and positive semidefinite Hessian.
It's enough to have negative trace originally on frames on which the penalty's
Hessian vanishes. -/
lemma build {u p : V 4 → ℝ} (hf : ContDiffAt ℝ 2 f x)
    (hu : ContDiffAt ℝ 2 u x) (hp : ContDiffAt ℝ 2 p x) (dp : fderiv ℝ p x = 0)
    (nn : ∀ v, 0 ≤ bil (hessian g.mat p x) v v)
    (time : ∀ᶠ t : ℝ in 𝓝[>] 0,
      (g.cone x).temporal (row (fderiv ℝ f x) + t • row (fderiv ℝ u x)))
    (neg : ∀ e, Frame (g.mat x) (fderiv ℝ f x) e →
      (∀ i, bil (hessian g.mat p x) (e i) (e i) = 0) → tr (hessian g.mat f x) e < 0) :
    ∃ t : ℝ, 0 < t ∧ Test g x ((f + t • u) + -t⁻¹ • p) := by
  let F (t : ℝ) := (f + t • u) + -t⁻¹ • p
  let d (t : ℝ) := fderiv ℝ f x + t • fderiv ℝ u x
  have de (t : ℝ) : fderiv ℝ (F t) x = d t := by
    unfold F d
    rw [d_combo (cd_combo hf hu t) hp, d_combo hf hu, dp, smul_zero, add_zero]
  let j := Ultrafilter.of (𝓝[>] (0 : ℝ))
  have hj : (j : Filter ℝ) ≤ 𝓝[>] 0 := Ultrafilter.of_le _
  have hpos : ∀ᶠ t : ℝ in j, 0 < t := hj self_mem_nhdsWithin
  have ht : Tendsto (fun t => t) j (𝓝 (0 : ℝ)) :=
    tendsto_id.mono_left (hj.trans nhdsWithin_le_nhds)
  have hd : Tendsto d j (𝓝 (fderiv ℝ f x)) := by
    simpa only [zero_smul, add_zero] using
      (tendsto_const_nhds (x := fderiv ℝ f x)).add
        (ht.smul (tendsto_const_nhds (x := fderiv ℝ u x)))
  suffices hn : ∀ᶠ t : ℝ in j, Negative (g.mat x) (d t) (hessian g.mat (F t) x) by
    obtain ⟨t, ht, tm, hn⟩ := (hpos.and ((time.filter_mono hj).and hn)).exists
    refine ⟨t, ht, cd_combo (cd_combo hf hu _) hp _, ?_, (de t).symm ▸ hn⟩
    change (g.cone x).temporal (row (fderiv ℝ (F t) x))
    rw [de]
    unfold d
    rw [map_add, map_smul]
    exact tm
  apply negative_of_limit tendsto_const_nhds hd
  intro e he E hE
  let q (t) := tr (hessian g.mat (f + t • u) x) (E t)
  let H := hessian g.mat p x
  have hq : Tendsto q j (𝓝 (tr (hessian g.mat f x) e)) := by
    have b (A : Mat 4 4) := tendsto_tr (tendsto_const_nhds (x := A)) hE
    simp only [q, tr_combo hf hu]
    simpa only [zero_mul, add_zero] using
      (b (hessian g.mat f x)).add (ht.mul (b (hessian g.mat u x)))
  suffices hevt : ∀ᶠ t : ℝ in j, t * q t < tr H (E t) by
    filter_upwards [hpos, hevt] with t ht he
    rw [tr_combo (cd_combo hf hu t) hp, neg_mul, ← sub_eq_add_neg, sub_neg, lt_inv_mul_iff₀ ht]
    exact he
  have nn' (e) : 0 ≤ tr H e := Finset.sum_nonneg fun _ _ => nn _
  rcases (nn' e).eq_or_lt with h0 | h0
  · have v := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => nn (e i))).mp h0.symm
    filter_upwards [hpos, hq.eventually (gt_mem_nhds (neg e he
      (fun i => v i (Finset.mem_univ i))))] with t ht h
    exact (mul_neg_of_pos_of_neg ht h).trans_le (nn' _)
  · exact (ht.mul hq).eventually_lt (tendsto_tr tendsto_const_nhds hE)
      (by simpa only [zero_mul] using h0)

lemma ray [PathTheory] [ConnectAPI] (h : Limit l G S g x)
    (hg : ∃ U, x ∈ U ∧ g.Regular 1 U)
    (hr : ∀ U ∈ 𝓝 x, ∀ᶠ y in 𝓝[cluster l S] x, g.Causal U x y) : False := by
  obtain ⟨p, hp⟩ := h.good.exists_temporal
  let d := dot p
  have eq : row d = p := row_ext (fun v => (dot_apply p v).symm)
  have nn (v) : 0 ≤ bil (hessian g.mat (cost x) x) v v := by
    rw [hess_cost]
    exact (sq_nonneg _).trans (norm_sq_le _)
  obtain ⟨_, _, hf⟩ := build d.contDiff.contDiffAt (contDiffAt_const (c := (0 : ℝ)))
    cd_cost.contDiffAt d_cost_self nn
    (Eventually.of_forall fun _ => by
      simpa only [fderiv_fun_const, Pi.zero_apply,
        d.fderiv, eq, map_zero, smul_zero, add_zero] using hp)
    (by
      intro e he hv
      obtain ⟨i, hi⟩ := he.nonzero
      have := hv i
      rw [hess_cost] at this
      exact ((dot_pos hi).ne' this).elim)
  obtain ⟨U, hU, hu⟩ := hf.increase hg
  exact h.noMin hf ((hr U hU).mono fun y c hn => hu _ y hn.symm c)

lemma sheet [PathTheory] [ConnectAPI] {z τ : V 4 → ℝ}
    (h : Limit l G S g x) (s : Expanding g x z τ)
    (hm : ∀ᶠ y in 𝓝[cluster l S] x, z y = z x ∧ τ x ≤ τ y) : False := by
  let C := g.cone x
  have good : C.Good := h.good
  let p := row (fderiv ℝ z x)
  let q := row (fderiv ℝ τ x)
  have mono : C.mono p := good.mono_iff.mpr s.future
  have null : bil C.g⁻¹ p p = 0 := by
    rw [← good.bil_raise]
    exact s.null
  have cross : bil C.g⁻¹ q p < 0 := by
    have pos := s.pos
    rw [map_neg, neg_pos] at pos
    unfold q
    rw [bil, row_dot]
    exact pos
  let u := τ + (1 : ℝ) • cost x
  have cu := cd_combo s.ct (cd_cost (x := x)).contDiffAt (1 : ℝ)
  have time : ∀ᶠ t : ℝ in 𝓝[>] 0, C.temporal (p + t • row (fderiv ℝ u x)) := by
    unfold u
    rw [d_combo s.ct cd_cost.contDiffAt, d_cost_self, smul_zero, add_zero]
    exact dual_temporal good null mono cross
  let b := penalty τ (τ x)
  have db : fderiv ℝ b x = 0 := by
    rw [d_penalty s.ct, sub_self, mul_zero, zero_smul]
  have hb (v) : bil (hessian g.mat b x) v v = 2 * fderiv ℝ τ x v ^ 2 := by
    rw [hess_penalty s.ct, sub_self, mul_zero, zero_mul, zero_add]
  obtain ⟨t, ht, hf⟩ := build (g := g) s.cz cu (cd_penalty s.ct _) db
    (fun v => by rw [hb]; positivity) time
    (by
      intro e he hv
      have ker (i) : fderiv ℝ τ x (e i) = 0 := by simpa using (hb (e i)).symm.trans (hv i)
      obtain ⟨r, hr⟩ := he.normalize fun i =>
        dual_pos good.toLorentz null cross ((row_dot _ _).trans (he.ker i))
          ((row_dot _ _).trans (ker i))
      exact tr_neg_of_smul (s.trace (r • e) hr (by simp [he.ker]) (by simp [ker])))
  apply h.noMin hf
  have cont : ContinuousAt (fun y => t⁻¹ * (τ y - τ x)) x :=
    continuousAt_const.mul (s.ct.continuousAt.sub continuousAt_const)
  have near := cont.eventually (gt_mem_nhds (by simpa using ht))
  filter_upwards [hm, near.filter_mono nhdsWithin_le_nhds] with y hy hsmall hyx
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, penalty, hy.1, cost_self]
  have prod := mul_nonneg (sub_nonneg.mpr hsmall.le) (sub_nonneg.mpr hy.2)
  linarith only [prod, mul_pos ht (cost_pos hyx)]

public theorem localAPI [PathTheory] [ConnectAPI] : LocalAPI where
  enlarge := enlarge
  pull := weak_pull
  ray := ray
  sheet := sheet

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Main] attribute [instance] BlackHoleFormation.Physical.Barrier.localAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Barrier
