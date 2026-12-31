module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord.ManTendsMetric
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Timelike displacement (Id3.1)

An elementary variation lemma, also used at Ik1 to exclude center
differences via achronality.

Suppose we have paths in graph form `(t, x(t))`, `a ≤ t ≤ b`. We
want to perturb so that a strict differential inequality
`F(t, x(t), x'(t)) < 0` holds everywhere (in the application, `F`
is metric energy). And we want to prescribe the endpoint perturbation.
We assume given near trajectories approaching the limit trajectory,
also allowing small perturbations to `F`. Sufficient conditions are:

* unperturbed paths satisfy equality up to `o(d)`, where `d → 0⁺`
  is the scale of the endpoint displacement;
* the velocity derivative of `F` is continuous and nonzero along the
  limit trajectory;
* it pairs strictly negatively at time `b` with the limiting
  displacement direction.

As in Id3.1 we use a variation vanishing at `a` with strictly negative
pairing at `b`. Here we arrange strict improvement everywhere by
choosing a smooth transverse vector field, and multiplying it by an
exponentially increasing weight (so no need to mention affine
parameter or even geodesics).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease.Guide

set_option autoImplicit false

noncomputable section
open SmoothBranching.Extensions

open _root_.Filter _root_.Set Topology

section

/-! ## Variation for general scalar differential inequality -/

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {a b : ℝ}

private theorem transverse
    {s : Set ℝ} (hs : IsClosed s) {b : ℝ} (hb : b ∈ s)
    (A : ℝ → X →L[ℝ] ℝ) (hA : ∀ v, ContinuousOn (fun t => A t v) s)
    (hn : ∀ t ∈ s, ∃ v, A t v < 0)
    (w : X) (hw : A b w < 0) :
    ∃ V : ℝ → X, ContDiff ℝ 1 V ∧ V b = w ∧ ∀ t ∈ s, A t (V t) < 0 := by
  classical
  -- Selection in convex sets via a smooth partition of unity.
  let U (t : ℝ) := if t = b then {w} else if t ∈ s then {v | A t v < 0} else univ
  have mem (t : ℝ) (v : X) (hv : t ∈ s → A t v < 0) (he : t = b → v = w) : v ∈ U t := by
    unfold U
    split
    · exact he ‹_›
    · split
      · exact hv ‹_›
      · exact mem_univ _
  have hc (t : ℝ) : Convex ℝ (U t) := by
    unfold U
    split
    · exact convex_singleton _
    · split
      · exact convex_halfSpace_lt ⟨map_add _, map_smul _⟩ _
      · exact convex_univ
  have he {t : ℝ} {v : X} (ht : t ∈ s) (hv : A t v < 0) :
      ∀ᶠ t' in 𝓝 t, t' ∈ s → A t' v < 0 :=
    eventually_nhdsWithin_iff.mp ((hA v t ht).tendsto.eventually (gt_mem_nhds hv))
  have step (t : ℝ) : ∃ v, ∀ᶠ t' in 𝓝 t, v ∈ U t' := by
    by_cases e : t = b
    · subst t
      exact ⟨w, (he hb hw).mono fun _ h => mem _ _ h fun _ => rfl⟩
    by_cases ht : t ∈ s
    · obtain ⟨v, hv⟩ := hn t ht
      exact ⟨v, ((he ht hv).and (eventually_ne_nhds e)).mono
        fun _ ⟨h, h'⟩ => mem _ _ h fun e' => (h' e').elim⟩
    · exact ⟨w, eventually_of_mem (hs.isOpen_compl.mem_nhds ht) fun _ h =>
        mem _ _ (fun h' => (h h').elim) fun _ => rfl⟩
  obtain ⟨V, hV⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const
    (modelWithCornersSelf ℝ ℝ) (n := 1) hc step
  have eq : V b = w := by simpa only [U, ite_true, mem_singleton_iff] using hV b
  refine ⟨V, contMDiff_iff_contDiff.mp V.contMDiff, eq, fun t ht => ?_⟩
  by_cases e : t = b
  · subst t
    exact eq.symm ▸ hw
  · simpa only [U, ite_eq_right e, ite_eq_left ht, mem_ofPred_eq] using hV t

private theorem weight (hab : a < b) (K : ℝ) :
    ∃ r : ℝ → ℝ, ContDiff ℝ 1 r ∧ r a = 0 ∧ r b = 1 ∧
      ∀ t ∈ Icc a b, 0 ≤ r t ∧ K * r t < deriv r t := by
  let c := max K 1
  have hc : 0 < c := one_pos.trans_le (le_max_right _ _)
  let d := Real.exp (c * (b - a)) - 1
  have hd : 0 < d :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hc (sub_pos.mpr hab)))
  let r (t : ℝ) := (Real.exp (c * (t - a)) - 1) / d
  refine ⟨r, ?_, by simp [r], div_self hd.ne', fun t ht => ?_⟩
  · exact ((((contDiff_const.mul (contDiff_id.sub contDiff_const)).exp).sub
      contDiff_const).div_const _)
  · have hp : 0 ≤ r t :=
      div_nonneg (sub_nonneg.mpr (Real.one_le_exp
        (mul_nonneg hc.le (sub_nonneg.mpr ht.1)))) hd.le
    refine ⟨hp, lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (le_max_left K 1) hp) ?_⟩
    have hr : HasDerivAt r ((Real.exp (c * (t - a)) * (c * 1)) / d) t :=
      (((((hasDerivAt_id t).sub_const _).const_mul _).exp).sub_const _).div_const _
    rw [hr.deriv, mul_one]
    change c * ((Real.exp _ - 1) / d) < _
    rw [← mul_div_assoc, mul_comm c]
    exact div_lt_div_of_pos_right
      ((mul_lt_mul_iff_of_pos_right hc).mpr (sub_lt_self _ one_pos)) hd

-- Apply the increasing exponential weight. Negativity persists in spite of
-- arbitrary continuous first-order terms involving the position.

private theorem variation (hab : a < b)
    (G : ℝ → ℝ × X × X →L[ℝ] ℝ) (hG : ContinuousOn G (Icc a b))
    (hn : ∀ t ∈ Icc a b, ∃ v, G t (0, 0, v) < 0)
    (w : X) (hw : G b (0, 0, w) < 0) :
    ∃ W : ℝ → X, ContDiff ℝ 1 W ∧ W a = 0 ∧ W b = w ∧
      ∀ t ∈ Icc a b, G t (0, W t, deriv W t) < 0 := by
  let A (t : ℝ) := (G t).comp ((ContinuousLinearMap.inr ℝ ℝ (X × X)).comp
    (ContinuousLinearMap.inr ℝ X X))
  have hA (v : X) : ContinuousOn (fun t => A t v) (Icc a b) :=
    show ContinuousOn (fun t => G t (0, 0, v)) _ from hG.clm_apply continuousOn_const
  obtain ⟨V, hV, Vend, Vneg⟩ := transverse isClosed_Icc (right_mem_Icc.mpr hab.le)
    A hA hn w hw
  let D t := G t (0, V t, deriv V t)
  let E t := G t (0, 0, V t)
  change ∀ t ∈ Icc a b, E t < 0 at Vneg
  have hD : ContinuousOn D (Icc a b) := hG.clm_apply (continuousOn_const.prodMk
    (hV.continuous.continuousOn.prodMk ((hV.continuous_deriv le_rfl).continuousOn)))
  have hE : ContinuousOn E (Icc a b) := hG.clm_apply (continuousOn_const.prodMk
    (continuousOn_const.prodMk hV.continuous.continuousOn))
  obtain ⟨K, hK⟩ := isCompact_Icc.bddAbove_image (hD.neg.div hE fun t ht => (Vneg t ht).ne)
  obtain ⟨r, hr, ra, rb, rder⟩ := weight hab K
  refine ⟨r • V, hr.smul hV, by simp [ra], by simp [rb, Vend], fun t ht => ?_⟩
  have hV' := (hV.differentiable one_ne_zero t).hasDerivAt
  have hr' := (hr.differentiable one_ne_zero t).hasDerivAt
  have eq : ((0 : ℝ), (r • V) t, deriv (r • V) t) =
      r t • (0, V t, deriv V t) + deriv r t • (0, 0, V t) := by
    simp [(hr'.smul hV').deriv, Prod.smul_mk]
  rw [eq, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have he := Vneg t ht
  obtain ⟨h, h'⟩ := rder t ht
  have hk : K * E t ≤ -D t := (div_le_iff_of_neg he).mp (hK ⟨t, ht, rfl⟩)
  apply (lt_neg_iff_add_neg').mp
  change deriv r t * E t < -(r t * D t)
  calc
    _ < K * r t * E t := mul_lt_mul_of_neg_right h' he
    _ = r t * (K * E t) := by rw [mul_comm K, mul_assoc]
    _ ≤ -(r t * D t) := by rw [← mul_neg]; exact mul_le_mul_of_nonneg_left hk h

-- The actual endpoint vector varies slightly. We interpolate the discrepancy
-- by a vanishingly small correction to the chosen variation.

private theorem adjust
    {ι : Type} {l : Filter ι} (hab : a < b)
    {w : ι → X} {v : X} (h : Tendsto w l (𝓝 v))
    {W : ℝ → X} (hW : ContDiff ℝ 1 W) (ha : W a = 0) (hb : W b = v) :
    ∃ J : ι → ℝ → X, (∀ i, ContDiff ℝ 1 (J i) ∧ J i a = 0 ∧ J i b = w i) ∧
      ∀ t (f : Filter ℝ), f ≤ 𝓝 t →
        Tendsto (fun p => (J p.1 p.2, deriv (J p.1) p.2))
          (l ×ˢ f) (𝓝 (W t, deriv W t)) := by
  obtain ⟨r, hr, ra, rb, -⟩ := weight hab 0
  let J (i : ι) (t : ℝ) := W t + r t • (w i - v)
  refine ⟨J, fun i => ⟨hW.add (hr.smul contDiff_const),
    by simp [J, ha, ra], by simp [J, hb, rb]⟩, fun t f hf => ?_⟩
  have dw : Tendsto (fun p => w p.1 - v) (l ×ˢ f) (𝓝 0) := by
    simpa only [sub_self, Function.comp_apply] using
      (h.comp tendsto_fst).sub (tendsto_const_nhds (x := v))
  have dt : Tendsto Prod.snd (l ×ˢ f) (𝓝 t) := tendsto_snd.mono_right hf
  apply Tendsto.prodMk_nhds
  · simpa only [smul_zero, add_zero, Function.comp_apply] using
      ((hW.continuous.tendsto t).comp dt).add (((hr.continuous.tendsto t).comp dt).smul dw)
  · have dj (i : ι) (s : ℝ) : deriv (J i) s = deriv W s + deriv r s • (w i - v) :=
      ((hW.differentiable one_ne_zero s).hasDerivAt.add
        ((hr.differentiable one_ne_zero s).hasDerivAt.smul_const _)).deriv
    simpa only [dj, smul_zero, add_zero, Function.comp_apply] using
      (((hW.continuous_deriv le_rfl).tendsto t).comp dt).add
        ((((hr.continuous_deriv le_rfl).tendsto t).comp dt).smul dw)

/-- Displacement in graph form. In addition to the strict differential inequality the
perturbed path can be required to stay in an arbitrary fixed open spatial region. -/
public theorem displacement
    {ι : Type} {l : Filter ι} (hab : a < b)
    (F : ι → ℝ × X × X → ℝ) (F₀ : ℝ × X × X → ℝ)
    (pin : ℝ → X × X) (hp : ContinuousOn pin (Icc a b))
    (hF : ∀ t ∈ Icc a b, TendsCAt 1 l F F₀ (t, pin t))
    (hn : ∀ t ∈ Icc a b, ∃ v, fderiv ℝ F₀ (t, pin t) (0, 0, v) < 0)
    (U : Set X) (hU : ∀ t ∈ Icc a b, U ∈ 𝓝 (pin t).1)
    (d : ι → ℝ) (hd : Tendsto d l (𝓝[>] 0))
    (p : ι → ℝ → X)
    (pcd : ∀ᶠ i in l, ∀ t ∈ Icc a b, ContDiffAt ℝ 1 (p i) t)
    (plim : ∀ t ∈ Icc a b, Tendsto
      (fun z => (p z.1 z.2, deriv (p z.1) z.2)) (l ×ˢ 𝓝[Icc a b] t) (𝓝 (pin t)))
    (perr : ∀ t ∈ Icc a b, Tendsto
      (fun z => (d z.1)⁻¹ * F z.1 (z.2, p z.1 z.2, deriv (p z.1) z.2))
      (l ×ˢ 𝓝[Icc a b] t) (𝓝 0))
    (w : ι → X) (v : X) (hw : Tendsto w l (𝓝 v))
    (hv : fderiv ℝ F₀ (b, pin b) (0, 0, v) < 0) :
    ∃ q : ι → ℝ → X,
      (∀ t ∈ Icc a b, Tendsto
        (fun z => (q z.1 z.2, deriv (q z.1) z.2)) (l ×ˢ 𝓝[Icc a b] t) (𝓝 (pin t))) ∧
      ∀ᶠ i in l, q i a = p i a ∧ q i b = p i b + d i • w i ∧
      ∀ t ∈ Icc a b, ContDiffAt ℝ 1 (q i) t ∧
        q i t ∈ U ∧ F i (t, q i t, deriv (q i) t) < 0 := by
  let G t := fderiv ℝ F₀ (t, pin t)
  have hG : ContinuousOn G (Icc a b) := by
    intro t ht
    have h := ((hF t ht).contDiffAt.fderiv_right (m := 0) (by simp)).continuousAt
    exact h.tendsto.comp ((continuousWithinAt_id.prodMk (hp t ht)).tendsto)
  -- Choose a variation strictly improving the constraint everywhere.
  -- Adjust it to the actual endpoint vector.
  obtain ⟨W, hW, Wa, Wb, Wneg⟩ := variation hab G hG hn v hv
  obtain ⟨J, Jcd, Jlim⟩ := adjust hab hw hW Wa Wb
  let q i t := p i t + d i • J i t
  let δ (z : ι × ℝ) := d z.1
  let y (z : ι × ℝ) := (z.2, p z.1 z.2, deriv (p z.1) z.2)
  let j (z : ι × ℝ) := ((0 : ℝ), J z.1 z.2, deriv (J z.1) z.2)
  let jet (z : ι × ℝ) := (q z.1 z.2, deriv (q z.1) z.2)
  let ok i t := q i t ∈ U ∧ F i (t, q i t, deriv (q i) t) < 0
  suffices step : ∀ t ∈ Icc a b, Tendsto jet (l ×ˢ 𝓝[Icc a b] t) (𝓝 (pin t)) ∧
      ∀ᶠ z in l ×ˢ 𝓝[Icc a b] t, ok z.1 z.2 by
    have good : ∀ᶠ i in l, ∀ t ∈ Icc a b, ok i t :=
      isCompact_Icc.eventually_forall_within (fun t ht => (step t ht).2)
    refine ⟨q, fun t ht => (step t ht).1, ?_⟩
    filter_upwards [pcd, good] with i hi ho
    obtain ⟨hj, ja, jb⟩ := Jcd i
    exact ⟨by simp [q, ja], by simp [q, jb], fun t ht =>
      ⟨(hi t ht).add (contDiffAt_const.smul hj.contDiffAt), ho t ht⟩⟩
  intro t ht
  let L := l ×ˢ 𝓝[Icc a b] t
  have ti : Tendsto Prod.fst L l := tendsto_fst
  have hd' : Tendsto δ L (𝓝[>] 0) := hd.comp ti
  have hy : Tendsto y L (𝓝 (t, pin t)) :=
    (tendsto_snd.mono_right nhdsWithin_le_nhds).prodMk_nhds (plim t ht)
  have hj : Tendsto j L (𝓝 (0, W t, deriv W t)) :=
    tendsto_const_nhds.prodMk_nhds (Jlim t _ nhdsWithin_le_nhds)
  -- Difference quotient in direction of the variation (in position and velocity).
  have slope := ((hF t ht).reindex ti).tendsto_slope hy hj
    (hd'.mono_right (nhdsWithin_mono _ (fun _ h => (ne_of_gt h))))
  have he : Tendsto (fun z => (δ z)⁻¹ * F z.1 (y z)) L (𝓝 0) := perr t ht
  -- Since the original error is o(d), we can drop the unperturbed term
  -- and the limit is still strictly negative.
  have lim : Tendsto (fun z => (δ z)⁻¹ * F z.1 (y z + δ z • j z)) L
      (𝓝 (G t (0, W t, deriv W t))) := by
    simpa only [smul_eq_mul, mul_sub, sub_add_cancel, add_zero] using slope.add he
  have eq : ∀ᶠ z in L, (z.2, jet z) = y z + δ z • j z := by
    filter_upwards [ti.eventually pcd, tendsto_snd.eventually self_mem_nhdsWithin] with z hpz hz
    have hp' := ((hpz _ hz).differentiableAt one_ne_zero).hasDerivAt
    have hj' := ((Jcd z.1).1.differentiable one_ne_zero z.2).hasDerivAt
    have dq : deriv (q z.1) z.2 = deriv (p z.1) z.2 + d z.1 • deriv (J z.1) z.2 :=
      (hp'.add (hj'.const_smul _)).deriv
    unfold jet
    rw [dq]
    simp only [q, y, δ, j, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero]
  have path : Tendsto jet L (𝓝 (pin t)) := by
    have h := hy.add ((hd'.mono_right nhdsWithin_le_nhds).smul hj)
    rw [zero_smul, add_zero] at h
    exact (h.congr' (EventuallyEq.symm eq)).snd_nhds
  refine ⟨path, ?_⟩
  filter_upwards [eq, path.fst_nhds.eventually (hU t ht), hd'.eventually self_mem_nhdsWithin,
    lim.eventually (gt_mem_nhds (Wneg t ht))] with z eqz pathz hdz negz
  refine ⟨pathz, ?_⟩
  rw [← eqz] at negz
  exact neg_of_mul_neg_right negz (inv_pos.mpr hdz).le

end

/-! ## Displacement in temporal charts -/

open scoped _root_.Matrix Matrix.Norms.Elementwise

/-- Energy in time-parametrized coordinates. -/
@[expose] public def energy (g : V 4 → Mat 4 4) (t : ℝ) (x v : V 3) : ℝ :=
  bil (g (tx t x)) (tx 1 v) (tx 1 v)

variable {ι : Type}

/-- Test data for the timelike displacement lemma in a chamber. The interval
`[a,b]` describes one comparison window, starting at time `s i + a` of the
actual metric `g i`. We write everything in window time `t`.

* `pin`: limiting state trajectory (position, velocity).
* `p`: approximate paths, converging in `C¹`.
* `d`: step size tending to zero, with null defect `o(d)` in window scale.
* `d i • w i`: spatial displacement at the endpoint; the limiting
coefficient `v` pairs strictly negatively with the final pin velocity.
-/
public structure Test (l : Filter ι)
    (a b : ℝ) (K : Set (V 3))
    (g₀ : V 4 → Mat 4 4) (pin : ℝ → V 3 × V 3)
    (g : ι → V 4 → Mat 4 4) (s L : ι → ℝ)
    (p : ι → ℝ → V 3) (d : ι → ℝ) (w : ι → V 3) (v : V 3) : Prop where
  gap : a < b
  cont : ContinuousOn pin (Icc a b)
  stays : ∀ t ∈ Icc a b, (pin t).1 ∈ interior K
  null : ∀ t ∈ Icc a b, energy g₀ t (pin t).1 (pin t).2 = 0
  lorentz : ∀ t ∈ Icc a b, Lorentz (g₀ (tx t (pin t).1))
  tends : ∀ t ∈ Icc a b, TendsCAt 1 l
    (fun i => Coord.window (g i) (s i) (L i)) g₀ (tx t (pin t).1)
  cd : ∀ᶠ i in l, ∀ t ∈ Icc a b, ContDiffAt ℝ 1 (p i) t
  path : ∀ t ∈ Icc a b, Tendsto
    (fun z => (p z.1 z.2, deriv (p z.1) z.2)) (l ×ˢ 𝓝[Icc a b] t) (𝓝 (pin t))
  defect : ∀ t ∈ Icc a b, Tendsto
    (fun z => (d z.1)⁻¹ * energy (Coord.window (g z.1) (s z.1) (L z.1))
      z.2 (p z.1 z.2) (deriv (p z.1) z.2))
    (l ×ˢ 𝓝[Icc a b] t) (𝓝 0)
  size : Tendsto d l (𝓝[>] 0)
  direction : Tendsto w l (𝓝 v)
  neg : bil (g₀ (tx b (pin b).1)) (tx 1 (pin b).2) (tx 0 v) < 0

variable {l : Filter ι}
    {a b : ℝ} {K : Set (V 3)}
    {g₀ : V 4 → Mat 4 4} {pin : ℝ → V 3 × V 3}
    {g : ι → V 4 → Mat 4 4} {s L : ι → ℝ}
    {p : ι → ℝ → V 3} {d : ι → ℝ} {w : ι → V 3} {v : V 3}

private theorem Test.energy_tends
    (h : Test l a b K g₀ pin g s L p d w v)
    {t : ℝ} (ht : t ∈ Icc a b) :
    TendsCAt 1 l
      (fun i z => energy (Coord.window (g i) (s i) (L i)) z.1 z.2.1 z.2.2)
      (fun z => energy g₀ z.1 z.2.1 z.2.2)
      (t, pin t) := by
  let x (z : ℝ × V 3 × V 3) := tx z.1 z.2.1
  have hx : ContDiff ℝ 1 x := (txCLE 3).contDiff.comp
    (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
  have hg := hx.contDiffAt.tendsCAt.andThen (x := (t, pin t)) (h.tends t ht)
  let v (z : ℝ × V 3 × V 3) := tx 1 z.2.2
  have hv : ContDiff ℝ 1 v := (txCLE 3).contDiff.comp
    (contDiff_const.prodMk (contDiff_snd.comp contDiff_snd))
  have hb : ContDiff ℝ 1 (fun z : Mat 4 4 × V 4 => bil z.1 z.2 z.2) := by
    exact contDiff_snd.dotProduct (contDiff_fst.matrix_mulVec contDiff_snd)
  exact (hg.prodMk hv.contDiffAt.tendsCAt).andThen hb.contDiffAt.tendsCAt

private theorem Test.velocity
    (h : Test l a b K g₀ pin g s L p d w v)
    {t : ℝ} (ht : t ∈ Icc a b) (u : V 3) :
    fderiv ℝ (fun z : ℝ × V 3 × V 3 => energy g₀ z.1 z.2.1 z.2.2) (t, pin t) (0, 0, u) =
      2 * bil (g₀ (tx t (pin t).1)) (tx 1 (pin t).2) (tx 0 u) := by
  let vel (r : ℝ) := (pin t).2 + r • u
  have hv : HasDerivAt vel u 0 := by
    simpa only [one_smul, id_eq] using
      ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add (pin t).2
  let z (r : ℝ) := (t, (pin t).1, vel r)
  have hz : HasDerivAt z (0, 0, u) 0 :=
    (hasDerivAt_const ..).prodMk ((hasDerivAt_const ..).prodMk hv)
  have hp := ((h.energy_tends ht).contDiffAt.differentiableAt one_ne_zero).hasFDerivAt
  rw [← show z 0 = (t, pin t) by simp [z, vel]] at hp ⊢
  refine (hp.comp_hasDerivAt 0 hz).unique ?_
  have hv4 : HasDerivAt (fun r => tx 1 (vel r)) (tx 0 u) 0 :=
    (txCLE 3).hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_const ..).prodMk hv)
  let m := g₀ (tx t (pin t).1)
  have dmv := (mulVecB m).hasFDerivAt.comp_hasDerivAt 0 hv4
  have he : HasDerivAt (fun r => bil m (tx 1 (vel r)) (tx 1 (vel r)))
      (bil m (tx 1 (vel 0)) (tx 0 u) + bil m (tx 0 u) (tx 1 (vel 0))) 0 :=
    ContinuousLinearMap.hasDerivAt_of_bilinear (B := dotProductB)
      (fun _ => hv4) (fun _ => dmv)
  have hm : m.IsSymm := (h.lorentz _ ht).isSymm
  rw [hm.bil_comm (tx 0 u), ← two_mul, show vel 0 = (pin t).2 by simp [vel]] at he
  exact he

private theorem neg_dir {m : Mat 4 4} (hm : Lorentz m)
    {v : V 3} (hv : bil m (tx 1 v) (tx 1 v) = 0) :
    ∃ u : V 3, bil m (tx 1 v) (tx 0 u) < 0 := by
  let X := tx 1 v
  have hx : X ≠ 0 := fun he => one_ne_zero (congrFun he 0)
  obtain ⟨Y, hY⟩ := hm.exists_neg
  have hne : bil m X Y ≠ 0 := by
    rw [hm.isSymm.bil_comm]
    exact fun e => (hm.perp_pos hY e hx).ne' hv
  obtain ⟨Z, hZ⟩ : ∃ Z : V 4, bil m X Z < 0 := by
    rcases hne.lt_or_gt with h | h
    · exact ⟨Y, h⟩
    · exact ⟨-Y, by rw [bil_neg_right]; exact neg_neg_of_pos h⟩
  let W := Z - Z 0 • X
  refine ⟨sp W, ?_⟩
  have h0 : W 0 = 0 := by simp [W, X]
  have eq : tx 0 (sp W) = W := by rw [← h0, tx_sp]
  rw [eq]
  change bil m X (Z - Z 0 • X) < 0
  rw [bil_sub_right, bil_smul_right, show bil m X X = 0 from hv, mul_zero, sub_zero]
  exact hZ

/-- Id3.1 displacement, producing timelike arcs with the desired endpoints. -/
public theorem Test.arc
    (h : Test l a b K g₀ pin g s L p d w v) :
    ∃ q : ι → ℝ → V 3,
      (∀ t ∈ Icc a b, Tendsto (fun z => (q z.1 z.2, deriv (q z.1) z.2))
        (l ×ˢ 𝓝[Icc a b] t) (𝓝 (pin t))) ∧
      ∀ᶠ i in l, q i a = p i a ∧ q i b = p i b + d i • w i ∧
      ∀ t ∈ Icc a b, ContDiffAt ℝ 1 (q i) t ∧ q i t ∈ interior K ∧
        energy (g i) (s i + t) (q i t) (deriv (q i) t) < 0 := by
  let F i (z : ℝ × V 3 × V 3) :=
    energy (Coord.window (g i) (s i) (L i)) z.1 z.2.1 z.2.2
  let F₀ (z : ℝ × V 3 × V 3) := energy g₀ z.1 z.2.1 z.2.2
  have step {t : ℝ} (ht : t ∈ Icc a b) (u : V 3)
      (hu : bil (g₀ (tx t (pin t).1)) (tx 1 (pin t).2) (tx 0 u) < 0) :
      fderiv ℝ F₀ (t, pin t) (0, 0, u) < 0 := by
    unfold F₀
    rw [h.velocity ht]
    exact mul_neg_of_pos_of_neg two_pos hu
  have transv : ∀ t ∈ Icc a b, ∃ u, fderiv ℝ F₀ (t, pin t) (0, 0, u) < 0 := by
    intro t ht
    obtain ⟨u, hu⟩ := neg_dir (h.lorentz _ ht) (h.null _ ht)
    exact ⟨u, step ht u hu⟩
  have disp := displacement h.gap F F₀ pin h.cont (fun _ ht => h.energy_tends ht)
    transv (interior K) (fun _ ht => isOpen_interior.mem_nhds (h.stays _ ht))
    d h.size p h.cd h.path h.defect w v h.direction
    (step (right_mem_Icc.mpr h.gap.le) _ h.neg)
  obtain ⟨q, tends, good⟩ := disp
  refine ⟨q, tends, ?_⟩
  filter_upwards [good] with i hi
  refine ⟨hi.1, hi.2.1, fun t ht => ?_⟩
  obtain ⟨cd, mem, neg⟩ := hi.2.2 t ht
  refine ⟨cd, mem, ?_⟩
  have heq : tx (s i) 0 + tx t (q i t) = tx (s i + t) (q i t) := by
    have eq := map_add (txCLE 3) (s i, 0) (t, q i t)
    rw [Prod.mk_add_mk, zero_add] at eq
    exact eq.symm
  change bil ((L i ^ 2)⁻¹ • g i (tx (s i) 0 + tx t (q i t)))
    (tx 1 (deriv (q i) t)) (tx 1 (deriv (q i) t)) < 0 at neg
  rw [smul_bil, heq] at neg
  exact neg_of_mul_neg_right neg (inv_nonneg.mpr (sq_nonneg _))

/-- A timelike arc in time-parametrized coordinates realizes chronology. -/
public theorem chron_of_energy [Lor.PathTheory]
    {m : V 4 → Mat 4 4} {s : ℝ} {U : Set (V 4)} {q : ℝ → V 3}
    (hab : a < b)
    (h : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 q t ∧ tx (s + t) (q t) ∈ U ∧
      energy m (s + t) (q t) (deriv q t) < 0) :
    (Lor.ofSlice m).Chron U (tx (s + a) (q a)) (tx (s + b) (q b)) := by
  let path t := tx (s + t) (q t)
  refine Lor.Chron.of_deriv (q := path) hab ?_ (fun t ht => (h t ht).2.1) ?_
  · exact fun t ht => (txCLE 3).contDiff.contDiffAt.comp t
      ((contDiffAt_const.add contDiffAt_id).prodMk (h t ht).1)
  · intro t ht
    obtain ⟨cd, -, neg⟩ := h t ht
    have hd : HasDerivAt path (tx 1 (deriv q t)) t :=
      (txCLE 3).hasFDerivAt.comp_hasDerivAt _
        (((hasDerivAt_id t).const_add _).prodMk (cd.differentiableAt one_ne_zero).hasDerivAt)
    rw [hd.deriv]
    exact ⟨neg, show (0 : ℝ) < 1 from one_pos⟩

/-- Id3.1 displacement gives chronological access. -/
public theorem Test.chron [Lor.PathTheory]
    (h : Test l a b K g₀ pin g s L p d w v)
    (U : ι → Set (V 4))
    (hU : ∀ᶠ i in l, ∀ t ∈ Icc a b, ∀ x ∈ interior K, tx (s i + t) x ∈ U i) :
    ∀ᶠ i in l, (Lor.ofSlice (g i)).Chron (U i)
      (tx (s i + a) (p i a)) (tx (s i + b) (p i b + d i • w i)) := by
  obtain ⟨q, -, good⟩ := h.arc
  filter_upwards [hU, good] with i hi hq
  obtain ⟨qa, qb, ok⟩ := hq
  rw [← qa, ← qb]
  apply chron_of_energy h.gap
  intro t ht
  obtain ⟨cd, mem, neg⟩ := ok t ht
  exact ⟨cd, hi _ ht _ mem, neg⟩

/-! ## Guide property (Id3.2, deep end) -/

/-- The guide we need in the expanding chamber. For all late launches `n`,
a chain of points near the pin, communicating from seam to seam. Seam `k`
is at `t = -(k * P)` (larger `k` means deeper). -/
@[expose] public def HasChain (K : Set (V 3)) (P : ℝ)
    (x : V 3) (m : ℕ → V 4 → Mat 4 4) : Prop :=
  ∀ S : Set (V 4), (∀ t ≤ 0, ∀ y ∈ K, tx t y ∈ S) →
    ∀ U ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : ℕ → V 3, ∀ k, q k ∈ U ∧
      (Lor.ofSlice (m n)).Chron S
        (tx (-(((k + 1 : ℕ) : ℝ) * P)) (q (k + 1))) (tx (-(k * P)) (q k))

public theorem HasChain.mul [Lor.PathTheory]
    {P : ℝ} {x : V 3} {m : ℕ → V 4 → Mat 4 4} (h : HasChain K P x m)
    (N : ℕ) (hN : 0 < N) :
    HasChain K (N * P) x m := by
  intro S hS U hU
  filter_upwards [h S hS U hU] with n hn
  obtain ⟨q, hq⟩ := hn
  let pt (k : ℕ) := tx (-(k * P)) (q k)
  have chain {k l : ℕ} (hkl : k + 1 ≤ l) : (Lor.ofSlice (m n)).Chron S (pt l) (pt k) := by
    induction l, hkl using Nat.le_induction with
    | base => exact (hq k).2
    | succ l _ ih => exact (hq l).2.trans ih
  refine ⟨fun k => q (k * N), fun k => ⟨(hq _).1, ?_⟩⟩
  have hlt : k * N < (k + 1) * N :=
    Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self k) hN
  simpa only [pt, Nat.cast_mul, mul_assoc] using chain hlt

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease.Guide
