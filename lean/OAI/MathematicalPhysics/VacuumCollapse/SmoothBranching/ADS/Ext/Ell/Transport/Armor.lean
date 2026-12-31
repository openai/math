module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Transport.High
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorEllKerrBLAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Reference geometry

Metric families for small parameter have first jets in a viable compact
region. Here we derive that and the `Calm` hypothesis from X-smallness
about a fixed germ (later Schwarzschild). The same choice of threshold
stays valid for runaway zooms in unrelated scales.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Transport

set_option autoImplicit false

public section
noncomputable section

open scoped Extensions.Matrix Ultra.Grow
open Ax Cal EE.Spot Ultra Meridian Filter
open scoped Matrix Matrix.Norms.Elementwise ContDiff Topology Real
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

lemma body_cd {g : FieldM} (hg : Body g) {x} (hx : x ∈ belt) :
    ContDiffAt ℝ ∞ g x :=
  (stamp_cd (hg.metric _ hx).nice).fst

private lemma D_pd (i) (f : FieldM) : D i f = pd i f := by
  funext x
  exact D_real i f x

private lemma stamp_change {g u : FieldM} (hg : Body g) (hu : Body u)
    {α h C} (hs : X α h C (g - u)) {x} (hx : x ∈ belt) :
    dist (stamp g x) (stamp u x) ≤ 4 * C := by
  have hv := hs.bound x hx
  rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm, stamp, stamp]
  refine max_le (hv.trans (le_mul_of_one_le_left ((norm_nonneg _).trans hv) (by norm_num))) ?_
  dsimp only
  rw [← fderiv_sub ((body_cd hg hx).differentiableAt (by simp))
    ((body_cd hu hx).differentiableAt (by simp))]
  refine (norm_fderiv_le_sum_pd _ _).trans ((Finset.sum_le_sum
    (g := fun _ => C) fun i _ => ?_).trans (by simp))
  rw [← D_pd]; exact (hs.der i).bound x hx

private lemma pds_small {f : FieldM} {α h C} (hs : X α h C f) {x} (hx : x ∈ belt)
    (hr : 0 < radius h x) (l : List (Fin 4)) (hl : l.length ≤ 2) :
    ‖pds l f x‖ ≤ max C (C / √(radius h x)) := by
  match l with
  | [] => exact le_max_of_le_left (hs.bound x hx)
  | [i] =>
    rw [pds_cons, pds_nil, ← D_pd]
    exact le_max_of_le_left ((hs.der i).bound x hx)
  | [i,j] =>
    rw [pds_cons, pds_cons, pds_nil, ← D_pd j, ← D_pd i]
    refine le_max_of_le_right ((le_div_iff₀' (by positivity)).mpr ?_)
    exact ((hs.der j).der i).bound x hx
  | _::_::_::_ => simp at hl

lemma x_jet {α h C : Hy ℝ} {f : Hy FieldM} {x : Hy (V 4)}
    (hh : Ev (h ∈ Set.Ioc 0 1)) (hx : Ev (x ∈ belt))
    (hc : Ev (ContDiffAt ℝ ∞ f x))
    (hs : Ev (X α h C f)) (hu : C ≲[.base] 1) :
    JetAt .base 2 (radius h x)⁻¹ f x := by
  have hr := YCost.rad (hh.mono fun h => h.1) x
  refine JetAt.of_pds (hc.mono fun h => h.of_le (WithTop.coe_le_coe.mpr le_top)) ?_ (.const _)
  intro l hl
  refine (nb_le (B := max C (C / √(radius h x))) ?_).trans ?_
  · filter_upwards [hs, hx, hr, hl] with i hs hx hr hl using pds_small hs hx hr _ hl
  · apply Budget.Bound.max <;> ugrow [radius_bound hh hx, hr, hu]

/-- A fixed geometry with viable first jets. -/
structure Anchor (u : FieldM) : Prop where
  body : Body u
  shift (t x) : u (shiftT t x) = u x
  rad (x : V 4) : x ∈ belt → now x ⬝ᵥ lower u x tt ≠ 0

private def window := Metric.closedBall (0 : V 4) 6 ∩ belt

private lemma window_compact : IsCompact window :=
  (isCompact_closedBall ..).inter_right (isClosed_Icc.preimage continuous_srad)

private lemma now_window {x} (hx : x ∈ belt) : now x ∈ window :=
  ⟨mem_closedBall_zero_iff.mpr
    ((norm_now x).trans (hx.2.trans (by norm_num))),
    by simpa [belt, now_shift, srad_shiftT] using hx⟩

namespace Anchor

variable {u : FieldM} (hu : Anchor u)
include hu

lemma jet {k : ℕ} {x : Hy (V 4)} (hx : Ev (x ∈ belt)) :
    JetAt .base k 1 u x := by
  have j : JetAt .base k 1 u (now x) :=
    .of_compact window_compact
      (fun _ hy => (body_cd hu.body hy.2).of_le (WithTop.coe_le_coe.mpr le_top))
      (hx.mono fun h => now_window h)
  simpa only [now_shift, hu.shift] using (jet_now hx).comp_left j (.const _)

private lemma stamp_shift (x) : stamp u (now x) = stamp u x := by
  rw [now_shift]
  unfold stamp
  rw [hu.shift, shiftT_eq_add_smul, ← fderiv_comp_add_right]
  simp only [← shiftT_eq_add_smul, hu.shift]

private lemma compact_tube :
    ∃ S, IsCompact S ∧ S ⊆ viable ∧
      ∀ x ∈ belt, (now x, stamp u x) ∈ S := by
  refine ⟨(fun x => (now x, stamp u x)) '' window, window_compact.image_of_continuousOn
    (fun x hx => (now_continuous.continuousAt.prodMk
      (stamp_cd (hu.body.metric _ hx.2).nice).continuousAt).continuousWithinAt), ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hm := hu.body.metric _ hx.2
    exact ⟨hm.det_ne, lower_connect hm.nice ▸ hu.rad x hx.2⟩
  · exact fun _ hx => ⟨_, now_window hx, by beta_reduce; rw [hu.stamp_shift]; simp [now]⟩

omit hu in
private lemma fleet_of_compact {g : Hy FieldM} (hg : Ev (Body g))
    {S} (hc : IsCompact S) (hs : S ⊆ viable)
    (hm : Ev (∀ x ∈ belt, (now x, stamp g x) ∈ S)) : Fleet g := by
  refine ⟨hg, fun x hx => ?_⟩
  let y : Hy (V 4 × Stamp) := (now x, stamp g x)
  have hy : Ev (y ∈ S) := (hm.and hx).mono fun h => h.1 _ h.2
  obtain ⟨p, hp, hn⟩ := hc.ultrafilter_le_nhds (ultra.map @y) (le_principal_iff.mpr hy)
  exact ⟨p, hs hp, hn⟩

lemma fleet : Fleet u := by
  obtain ⟨_, hc, hs, hm⟩ := hu.compact_tube
  exact fleet_of_compact (.of_forall hu.body) hc hs (.of_forall hm)

omit hu in
private lemma calm_of_jet {g : Hy FieldM} (hg : Fleet g) {h : Hy ℝ}
    (hh : Ev (h ∈ Set.Ioc 0 1))
    (hj : ∀ x : Hy (V 4), Ev (x ∈ belt) → JetAt .base 2 (radius h x)⁻¹ g x) :
    Calm h g := by
  refine ⟨hg, hh, fun x hx => ?_⟩
  have hj := hj x hx
  have j : JetAt .base 1 (radius h x)⁻¹ (stamp g) x :=
    (hj.of_le (.of_forall (Nat.le_succ _))).prodMk hj.fderiv
  exact j.fderiv.val

private lemma jet_radius {h : Hy ℝ} (hh : Ev (h ∈ Set.Ioc 0 1))
    (x : Hy (V 4)) (hx : Ev (x ∈ belt)) :
    JetAt .base 2 (radius h x)⁻¹ u x :=
  (hu.jet hx).mono (by
    have hr := YCost.rad (hh.mono fun h => h.1) x
    ugrow [radius_bound hh hx, hr])

lemma calm {h : Hy ℝ} (hh : Ev (h ∈ Set.Ioc 0 1)) : Calm h u :=
  calm_of_jet hu.fleet hh (hu.jet_radius hh)

lemma robust :
    ∃ η : ℝ, 0 < η ∧ ∀ {g : Hy FieldM} {α h C : Hy ℝ},
      Ev (Body g) → Ev (h ∈ Set.Ioc 0 1) →
      Ev (C ∈ Set.Icc 0 η) → Ev (X α h C (g - u)) →
      Calm h g := by
  obtain ⟨S, hc, hs, hm⟩ := hu.compact_tube
  obtain ⟨δ, hd, ht⟩ := hc.exists_cthickening_subset_open viable_open hs
  refine ⟨δ/4, by positivity, fun {g α h C} hg hh hC hx => calm_of_jet
    (fleet_of_compact hg hc.cthickening ht ?_) hh ?_⟩
  · filter_upwards [hg, hC, hx] with i hg hC hx x he
    refine Metric.mem_cthickening_of_dist_le _ _ _ _ (hm x he) ?_
    simpa [Prod.dist_eq] using (stamp_change hg hu.body hx he).trans
      ((le_div_iff₀' (by norm_num)).mp hC.2)
  · intro x he
    refine ((x_jet hh he ?_ hx ?_).add (hu.jet_radius hh x he)).congr ?_
    · exact (hg.and he).mono fun h => (body_cd h.1 h.2).sub (body_cd hu.body h.2)
    · exact .trans (.of_le (hC.mono fun h => h.1) (hC.mono fun h => h.2)) (.const _)
    · exact .of_forall (.of_forall fun _ => (sub_add_cancel _ _).symm)

end Anchor

lemma near_huge {h : Hy ℝ} (hh : Near (𝓝[>] 0) h) : Huge 0 h⁻¹ := by
  intro x hx
  obtain ⟨r, hr⟩ := std_zero_iff.mp hx
  filter_upwards [hr, (hh.map tendsto_inv_nhdsGT_zero).ev (eventually_gt_atTop r)]
    with i e h using e.trans_lt h

lemma near_tiny {h : Hy ℝ} (hh : Near (𝓝[>] 0) h) : h ≺[.base] 1 := by
  have hi : 1 ≺[.base] h⁻¹ := fun e =>
    (near_huge hh).one_strict (e.mono (Budget.base_le _))
  ugrow [hi]

lemma y_nonneg {E : Type} [NormedAddCommGroup E] {f : V 4 → E} {α h C}
    (hY : Y α h C f) : 0 ≤ C :=
  (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)).trans
    (hY.bound _ (ann_belt (ann 0)))

/-- Transfer a low-norm bound, absorbing a cost into the real allowance. -/
lemma absorb_y {E : Type} [NormedAddCommGroup E]
    {f : Hy (V 4 → E)} {h A B : Hy ℝ} {b : Budget} {α : ℝ}
    (hf : YCost b α h A f) (hB : Ev (0 ≤ B)) (hA : A ≺₀[b] B) :
    Ev (Y α h B f) := by
  obtain ⟨C, hC, hY⟩ := hf
  have hl : C ≺₀[b] B := by ugrow [hC, hA]
  have hle : Ev (C ≤ B) := by
    rcases hl with hz|ht
    · exact (hz.and hB).mono fun h => h.1.trans_le h.2
    · exact (ht.strict.lt.and hB).mono fun h =>
        (le_abs_self _).trans (h.1.le.trans_eq (abs_of_nonneg h.2))
  exact (hY.and hle).mono fun ⟨hY, he⟩ =>
    ⟨fun x hx => (hY.bound x hx).trans he, fun x hx y hy =>
     (hY.holder x hx y hy).trans (mul_le_mul_of_nonneg_right he (by positivity))⟩

lemma ev_works {h cost : Hy ℝ} {W : Hy (Set (V 4))} {g : Hy FieldM} {L : Hy Op}
    (hs : ∀ f : Hy FieldV, Ev (SourceV f) → Ev (Function.support f ⊆ W) →
      Ev (SourceM (L f) ∧ Function.support (L f) ⊆ W ∧ divDen g (L f) = f))
    (hb : ∀ (f : Hy FieldV) (C : Hy ℝ), Ev (SourceV f) → Ev (Function.support f ⊆ W) →
      Ev (Y 0.01 h C f) → Ev (Y 0.01 h (cost*C) (L f))) :
    Ev (Works h cost W g L) := by
  have hw : Ev (∀ f, SourceV f → Function.support f ⊆ W →
      SourceM (L f) ∧ Function.support (L f) ⊆ W ∧ divDen g (L f) = f) :=
    ev_forall.mpr fun f => ev_imp.mpr fun hf => ev_imp.mpr (hs f hf)
  have hy : Ev (∀ f C, SourceV f → Function.support f ⊆ W →
      Y 0.01 h C f → Y 0.01 h (cost*C) (L f)) :=
    ev_forall.mpr fun f => ev_forall.mpr fun C => ev_imp.mpr fun hf =>
      ev_imp.mpr fun h => ev_imp.mpr (hb f C hf h)
  exact (hw.and hy).mono fun h => ⟨h.1 _, h.2 _ _⟩

lemma vertical_works [EE.Theory] {h : Hy ℝ} (hh : Near (𝓝[>] 0) h)
    {g : Hy FieldM} (hg : Calm h g)
    {D : Hy (Set (V 4))} (hd : Ev (Terminal D)) :
    Ev (Works h (h ^ (-0.0001 : ℝ)) D g (vertical g)) := by
  apply ev_works
  · intro f hf hs
    filter_upwards [hg.toFleet.ready, hd, hf, hs] with i hg hd hf hs
    have hb := hs.trans (terminal_box hd)
    rw [vertical_eq hg hf.cd]
    exact ⟨hg.source hf hb, hg.support hf hd hs, hg.solves hf hb⟩
  · intro f C hf _ hY
    have he : Ev (vertical g f = stress g f) :=
      (hg.toFleet.ready.and hf).mono fun h => vertical_eq h.1 h.2.cd
    have ht : Ev (Y 0.01 h (h ^ (-0.0001 : ℝ) * C) (stress g f)) :=
      absorb_y (hg.cost hf (.of_ev hY))
        ((hg.pos.and hY).mono fun ⟨hp, hy⟩ => mul_nonneg (by positivity) (y_nonneg hy))
        (by ugrow [near_tiny hh, hg.pos])
    exact (he.and ht).mono fun h => h.1.symm ▸ h.2

variable [Kerr.BLTheory] [Kerr.BLExtraTheory]

lemma anchor : Anchor (Kerr.bl 0) := by
  have r {x} (hx : x ∈ belt) : 2 < srad x :=
    lt_of_lt_of_le (by norm_num) hx.1
  refine ⟨⟨?_, fun _ _ => Kerr.toric_bl .., fun _ _ => Kerr.rev_bl ..⟩,
    fun t x => (Kerr.toric_bl _ x).time t, ?_⟩
  · intro x hx
    have hm := Kerr.metric_bl (by simp : |(0:ℝ)| < 1) (by simpa using r hx)
    refine ⟨niceM_real.mpr ?_, hm.eventually_isSymm, hm.det_ne⟩
    exact (hm.contDiffAt.eventually (by simp)).mono fun _ h => h.of_le le_top
  · intro x hx
    have hp : 0 < srad x := (by norm_num : (0:ℝ) < 2).trans (r hx)
    have h : 0 < 1 - 2 / srad x := sub_pos.mpr ((div_lt_one hp).mpr (r hx))
    have e : lower (Kerr.bl 0) x tt = ((1 - 2 / srad x) / srad x ^ 2) • dr x :=
      funext fun i => (lower_tt _ _ _).trans (Kerr.christ_zero_tt (r hx) i)
    have n : dr x = (srad x)⁻¹ • now x := by rw [dr, now, ← tx_smul, mul_zero]
    have d : now x ⬝ᵥ now x = srad x ^ 2 := by
      rw [dotProduct, Fin.sum_univ_four, now, tx_zero, zero_mul, zero_add, srad_sq]
      simp only [sq]
      rfl
    rw [e, n, dotProduct_smul, dotProduct_smul, d, smul_eq_mul, smul_eq_mul]
    positivity

variable [Respond] [RawTheory] [SchwCloseTheory]

/-- Uniform viability for all actual and nominal metrics. -/
lemma armor :
    ∃ w : ℝ → Prop, (∀ᶠ h in 𝓝[>] 0, w h) ∧
      ∀ {h : Hy ℝ} {g : Hy FieldM},
        Ev (w h) → Ev (SafeMetric h g) → Calm h g := by
  obtain ⟨η, hη, hu⟩ := anchor.robust
  refine ⟨fun h => RawOK h ∧ SchwClose h ∧ h ^ (0.008 : ℝ) ≤ η, ?_, ?_⟩
  · have t : Tendsto (fun h : ℝ => h ^ (0.008 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have hp : (0:ℝ) < 0.008 := by norm_num
      simpa [Real.zero_rpow hp.ne'] using
        (continuousAt_id.rpow_const (Or.inr hp.le)).mono_left
        (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Set.Ioi 0))
    filter_upwards [RawTheory.eventually_ok, SchwCloseTheory.close, t.eventually (ge_mem_nhds hη)]
      with h ho he hh using ⟨ho, he ho, hh⟩
  · intro h g hw hs
    apply hu (α := 0.01) (C := h ^ (0.008 : ℝ))
    · filter_upwards [hw, hs] with i hw hs
      obtain ⟨_, _, _, _, hs, e⟩ := hs
      rw [e]
      have m := hw.1.sol hs
      exact ⟨m.metric, m.toric, m.rev⟩
    · exact hw.mono fun w => ⟨w.1.pos, w.1.lt_one.le⟩
    · exact hw.mono fun w => ⟨Real.rpow_nonneg w.1.pos.le _, w.2.2⟩
    · filter_upwards [hw, hs] with i hw hs
      obtain ⟨_, _, _, _, hs, e⟩ := hs
      rw [e]
      exact hw.2.1 _ _ _ _ hs

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Transport
