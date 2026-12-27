module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe.Readout.Cell
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Target.LocalLog

/-!
Place the Laurent cell so its circle encloses exactly the poles of interest
(including the ones right on the boundary of D). For each target it works eventually.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe.Readout

open Set Metric Filter
open scoped Topology

open FP

variable {T : Target} {D : Disk} {d : ℕ}

lemma indexable (T : Target) (D : Disk) : Nonempty (Fin (inside T D).ncard ≃ inside T D) := by
  have hf : (inside T D).Finite := T.poles_compact (isCompact_closedBall ..)
  let := hf.fintype
  rw [← fintypeCard_eq_ncard]
  exact ⟨(Fintype.equivFin _).symm⟩

structure Ship (D : Disk) where
  c : ℕ → Gauss
  r : ℕ → ℚ
  fc : F c
  fr : F r
  bounds : ∀ᶠ b : ℕ in atTop, ‖embed (c b) - D.center‖ ≤ 1/(b:ℝ)^2 ∧
    D.radius + 3/(b:ℝ) ≤ r b ∧ (r b:ℝ) ≤ D.radius + 5/(b:ℝ)

lemma ship_exists (D : Disk) : Nonempty (Ship D) := by
  obtain ⟨c,fc,hc⟩ := AF.algebraicC (α := ℕ) D.alg_center
  obtain ⟨r,fr,hr⟩ := AF.algebraicR (α := ℕ) D.alg_radius
  refine ⟨⟨fun b => c (b,b^2), fun b => r (b,b) + 4/(b:ℚ),
    by with_reducible_and_instances fun_prop,
    by with_reducible_and_instances fun_prop, ?_⟩⟩
  have e (j : ℕ) (hj : 0 < j) : ulp j ≤ 1/(j:ℝ) := by
    rw [ulp, ← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.lt_two_pow_self.le
  filter_upwards [eventually_gt_atTop 0] with b hb
  refine ⟨(hc b _).trans (by rw [← Nat.cast_pow]; exact e (b^2) (by positivity)),?_⟩
  have h := abs_le.mp ((hr b b).trans (e b hb))
  simp only [Rat.coe_castHom] at h
  push_cast
  simp only [div_eq_mul_inv] at h ⊢
  constructor <;> linarith only [h]

def masses (p : Fin d ≃ inside T D) (i : Fin d) : ℂ := T.m (p i)

def pole (p : Fin d ≃ inside T D) (z : ℂ) :=
  ∑ i, masses p i / (z-p i)

private lemma pole_eq (p : Fin d ≃ inside T D) (z : ℂ) :
    pole p z = ∑ᶠ a ∈ inside T D, T.m a / (z - a) := by
  rw [← finsum_subtype_eq_finsum_cond (· ∈ inside T D), ← finsum_comp_equiv p,
    finsum_eq_sum_of_fintype]
  rfl

private lemma collar (T : Target) (D : Disk) :
    ∃ δ : ℝ, 0 < δ ∧ (closedBall D.center (D.radius + δ) ∩ T.poles) ⊆ inside T D := by
  have hf := T.poles_compact (isCompact_closedBall D.center (D.radius + 1))
  have he : ∀ᶠ δ : ℝ in 𝓝 0, ∀ z ∈ (closedBall D.center (D.radius + 1) ∩ T.poles),
      dist z D.center ≤ D.radius + δ → z ∈ D.region := by
    rw [eventually_all_finite hf]
    intro z _
    by_cases hz : dist z D.center ≤ D.radius
    · exact .of_forall fun _ _ => hz
    filter_upwards [gt_mem_nhds (sub_pos.mpr (lt_of_not_ge hz))] with δ hδ h
    exact False.elim (by linarith)
  obtain ⟨δ, hδ,hδ',he⟩ := ((eventually_mem_nhdsWithin (s := Ioi (0:ℝ)) (a := 0)).and
    ((gt_mem_nhds one_pos).and he |>.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨δ,hδ,?_⟩
  rintro z ⟨hz,hp⟩
  exact ⟨he z ⟨closedBall_subset_closedBall (by linarith) hz,hp⟩ hz,hp⟩

lemma remainder (p : Fin d ≃ inside T D) :
    ∃ δ : ℝ, 0 < δ ∧ (closedBall D.center (D.radius + δ) ∩ T.poles) ⊆ inside T D ∧
      ∃ f : ℂ → ℂ, Remainder T D f ∧
        AnalyticOnNhd ℂ f (closedBall D.center (D.radius + δ)) ∧
        ∀ z, z ∉ T.poles → T.Q z = f z + pole p z := by
  classical
  obtain ⟨δ,hδ,h⟩ := collar T D
  choose g hg he using T.reg
  let q (z) := if z ∈ T.poles then g z z else T.Q z
  let f (z) := q z - pole p z
  have eqn (z) (hz : z ∉ T.poles) : T.Q z = f z + pole p z := by simp [f,q,hz]
  suffices ha : AnalyticOnNhd ℂ f (closedBall D.center (D.radius + δ)) by
    refine ⟨δ,hδ,h,f,⟨ha.mono (closedBall_subset_closedBall (by linarith)),?_⟩, ha,eqn⟩
    intro z _
    exact .of_forall fun w hw => pole_eq p w ▸ eqn w hw
  intro z hz
  have hp (s : Finset (Fin d)) (ne : ∀ i ∈ s, z ≠ p i) :
      AnalyticAt ℂ (fun w => ∑ i ∈ s, masses p i / (w-p i)) z := by
    apply Finset.analyticAt_fun_sum
    intro i hi
    exact analyticAt_const.div (analyticAt_id.sub analyticAt_const)
      (sub_ne_zero.mpr (ne i hi))
  by_cases hz' : z ∈ T.poles
  · obtain ⟨i,hi⟩ := p.surjective ⟨z,h ⟨hz,hz'⟩⟩
    have e : (p i:ℂ) = z := congrArg Subtype.val hi
    have ne : ∀ j ∈ Finset.univ.erase i, z ≠ p j := by
      intro j hj heq
      exact (Finset.mem_erase.mp hj).1 (p.injective (Subtype.ext (e.trans heq).symm))
    apply ((hg z).sub (hp _ ne)).congr
    filter_upwards [eventually_nhdsWithin_iff.mp (he z), eventually_nhdsWithin_iff.mp
      (T.eventually_poles z)] with w he hw
    simp only [f,pole,Pi.sub_apply]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    by_cases h : w = z
    · simp [q,h,hz',e]
    · unfold q; rw [_root_.ite_eq_right (hw h), he h]
      simp [masses,e]
      ring
  have hq : AnalyticAt ℂ q z := by
    apply (T.spectrum.analytic z hz').congr
    filter_upwards [T.poles_closed.isOpen_compl.eventually_mem hz'] with w hw
    simp [q,show w ∉ T.poles from hw]
  exact hq.sub (hp _ fun i _ => by rintro rfl; exact hz' (p i).property.2)

namespace Ship

variable (S : Ship D)

def chart (b : ℕ) (w : ℂ) : ℂ := embed (S.c b) + S.r b * w

def sites (p : Fin d ≃ inside T D) (b : ℕ) (i : Fin d) : ℂ :=
  ((p i:ℂ) - embed (S.c b)) / S.r b

private lemma tendsto_c :
    Tendsto (fun b => embed (S.c b)) atTop (𝓝 D.center) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [dist_eq_norm_sub]
  exact squeeze_zero' (.of_forall fun _ => norm_nonneg _) (S.bounds.mono fun _ h => h.1)
    (tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop))

private lemma tendsto_r :
    Tendsto (fun b => (S.r b:ℝ)) atTop (𝓝 D.radius) := by
  have h (x : ℝ) : Tendsto (fun b : ℕ => D.radius+x/(b:ℝ)) atTop (𝓝 D.radius) := by
    simpa using ((tendsto_const_nhds (x := x)).div_atTop tendsto_natCast_atTop_atTop).const_add D.radius
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (h 3) (h 5)
    (S.bounds.mono fun _ h => h.2.1) (S.bounds.mono fun _ h => h.2.2)

lemma track (p : Fin d ≃ inside T D) :
    ∃ l, Function.Injective l ∧ Tendsto (S.sites p) atTop (𝓝 l) := by
  let l (i : Fin d) : ℂ := ((p i:ℂ) - D.center)/D.radius
  by_cases h : D.radius = 0
  · have he (i : Fin d) : (p i:ℂ) = D.center := by
      simpa [Disk.region,h] using (p i).property.1
    refine ⟨0,fun i j _ => p.injective (Subtype.ext ((he i).trans (he j).symm)),
      tendsto_pi_nhds.mpr fun i => ?_⟩
    refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := (1:ℝ))).div_atTop
      tendsto_natCast_atTop_atTop)
    filter_upwards [S.bounds,grows 1] with b hb hb1
    have hb0 : (0:ℝ) < b := one_pos.trans_le hb1
    have hr : 1/(b:ℝ) ≤ S.r b := by
      refine le_trans ?_ hb.2.1
      rw [h, zero_add]
      gcongr; norm_num
    have hr0 := (one_div_pos.mpr hb0).trans_le hr
    rw [sites,norm_div,he,norm_sub_rev, ← Complex.ofReal_ratCast,Complex.norm_real,
      Real.norm_of_nonneg hr0.le]
    exact (div_le_div₀ (by positivity) hb.1 (by positivity) hr).trans_eq (by field)
  have h' : (D.radius:ℂ) ≠ 0 := by exact_mod_cast h
  refine ⟨l,fun i j h => p.injective (Subtype.ext (sub_left_inj.mp ((div_left_inj' h').mp h))),
    tendsto_pi_nhds.mpr fun i => ?_⟩
  simpa [sites,l] using! ((tendsto_const_nhds (x := (p i:ℂ))).sub S.tendsto_c).div
    S.tendsto_r.ofReal h'

private lemma skin :
    ∀ᶠ b : ℕ in atTop, 1/(b:ℝ) ≤ S.r b ∧ (S.r b:ℝ) ≤ b ∧
      ∀ z ∈ D.region,
        dist z (embed (S.c b)) ≤ min ((S.r b:ℝ) - 1/(b:ℝ)) ((outer b)⁻¹ * S.r b) := by
  have hr := S.tendsto_r.eventually (ge_mem_nhds (show D.radius < D.radius + 1 by linarith))
  filter_upwards [hr,grows (D.radius + 1),S.bounds,grows 1] with b hr hb hb' hb1
  have hb0 : (0:ℝ) < b := one_pos.trans_le hb1
  have hi : (S.r b:ℝ) ≤ b := hr.trans hb
  have gap : D.radius + 1/(b:ℝ)^2 ≤ (S.r b:ℝ) - 1/(b:ℝ) := by
    have : 1/(b:ℝ)^2 + 1/(b:ℝ) ≤ 3/(b:ℝ) := by field_simp; linarith
    linarith only [this,hb'.2.1]
  have hn : 0 ≤ D.radius + 1/(b:ℝ)^2 := add_nonneg D.nonneg (by positivity)
  refine ⟨by linarith only [hn,gap],hi,fun z hz => ?_⟩
  have g' : (S.r b:ℝ) - 1/(b:ℝ) ≤ (outer b)⁻¹ * S.r b := by
    rw [outer, inv_inv, sub_mul, one_mul]
    gcongr
    field_simp
    exact hi
  rw [min_eq_left g']
  apply (dist_triangle _ D.center _).trans
  refine le_trans (add_le_add (show dist z D.center ≤ D.radius from hz) ?_) gap
  rw [dist_comm, dist_eq_norm_sub]
  exact hb'.1

private lemma swollen (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ b : ℕ in atTop, ∀ w, ‖w‖ ≤ outer b →
      dist (S.chart b w) D.center + 1/(b:ℝ) ≤ D.radius + δ := by
  have ho : Tendsto outer atTop (𝓝 (1:ℝ)) := by
    have ht : Tendsto (fun b : ℕ => 1/(b:ℝ)^2) atTop (𝓝 (0:ℝ)) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
        tendsto_natCast_atTop_atTop)
    simpa only [sub_zero, inv_one] using! ((tendsto_const_nhds (x := (1:ℝ))).sub ht).inv₀ (by norm_num)
  have h := ((S.tendsto_r.mul ho).add (S.tendsto_c.dist
    (tendsto_const_nhds (x := D.center)))).add
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  rw [mul_one, dist_self, add_zero, add_zero] at h
  filter_upwards [h.eventually (ge_mem_nhds (lt_add_of_pos_right D.radius hδ)), S.skin]
    with b h hs w hw
  have hr : 0 ≤ (S.r b:ℝ) := le_trans (by positivity) hs.1
  refine le_trans (add_le_add (le_trans (dist_triangle _ (embed (S.c b)) _)
    (add_le_add ?_ le_rfl)) le_rfl) h
  rw [chart,dist_self_add_left,norm_mul, ← Complex.ofReal_ratCast, Complex.norm_real,
    Real.norm_of_nonneg hr]
  gcongr

lemma encloses :
    ∀ᶠ b : ℕ in atTop, 0 < (S.r b:ℝ) ∧ (S.r b:ℝ) ≤ b ∧
      ∀ w, S.chart b w ∈ D.region → ‖w‖ ≤ 1 := by
  filter_upwards [S.skin,grows 1] with b hs hb
  have hb0 : (0:ℝ) < b := one_pos.trans_le hb
  have hr := (one_div_pos.mpr hb0).trans_le hs.1
  refine ⟨hr,hs.2.1,fun w hw => ?_⟩
  have h := (hs.2.2 _ hw).trans (min_le_left ..)
  rw [chart,dist_self_add_left,norm_mul, ← Complex.ofReal_ratCast, Complex.norm_real,
    Real.norm_of_nonneg hr.le] at h
  apply le_of_mul_le_mul_left _ hr
  rw [mul_one]
  exact h.trans (sub_le_self _ (by positivity))

lemma sweep (p : Fin d ≃ inside T D) :
    ∃ f : ℂ → ℂ, Remainder T D f ∧ ∃ C : ℝ, 0 < C ∧
      ∀ᶠ b : ℕ in atTop,
        Cell T C b (embed (S.c b)) (S.r b)
          (f ∘ S.chart b) (S.sites p b) (fun i => masses p i / S.r b) := by
  obtain ⟨δ,hδ,hd,f,hf,ha,he⟩ := remainder p
  obtain ⟨M,hM⟩ := (isCompact_closedBall ..).exists_bound_of_continuousOn ha.continuousOn
  let C := D.radius + δ + ‖D.center‖
  have hC := add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos D.nonneg hδ)
    (norm_nonneg D.center)
  refine ⟨f,hf,C,hC,?_⟩
  filter_upwards [S.skin,S.swollen δ hδ,grows M,grows C,grows 2,grows (∑ i, ‖masses p i‖)]
    with b hs hh hm hc hb hp
  have hb1 : (1:ℝ) ≤ b := by linarith only [hb]
  have hb0 : (0:ℝ) < b := one_pos.trans_le hb1
  have h1 := one_div_pos.mpr hb0
  have hr := h1.trans_le hs.1
  have nr : ‖(S.r b:ℂ)‖ = (S.r b:ℝ) := by
    rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hr' : (S.r b:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have maps (w) (hw : ‖w‖ ≤ outer b) :
      dist (S.chart b w) D.center ≤ D.radius + δ :=
    (le_add_of_nonneg_right h1.le).trans (hh w hw)
  have hn (w) (hw : ‖w‖ = 1) : Near T C b (S.chart b w) := by
    have hw' := hw.le.trans (outer_bounds hb).1.le
    have hz : ‖S.chart b w‖ ≤ C := by
      rw [← dist_zero_right]
      exact (dist_triangle _ D.center _).trans
        (add_le_add (maps w hw') (by simp))
    constructor
    · exact (abs_le.mp ((Complex.abs_re_le_norm _).trans hz)).1
    · exact (Complex.abs_im_le_norm _).trans hz
    · linarith only [hz,hc,le_self_pow₀ hb1 (show 3 ≠ 0 by decide)]
    intro q hq
    by_contra! h
    have qd : q ∈ D.region := by
      apply (hd ⟨_,hq⟩).1
      rw [mem_closedBall]
      rw [dist_comm] at h
      refine (dist_triangle _ (S.chart b w) _).trans ?_
      linarith only [h,hh w hw']
    have ht := (hs.2.2 _ qd).trans (min_le_left ..)
    have e : dist (S.chart b w) (embed (S.c b)) = (S.r b:ℝ) := by
      rw [chart,dist_self_add_left,norm_mul, nr, hw, mul_one]
    linarith only [e,h,ht,dist_triangle (S.chart b w) q (embed (S.c b))]
  constructor
  · rw [abs_of_pos hr]; exact hs.2.1
  · intro w hw
    rw [mem_closedBall, dist_zero_right] at hw
    apply (ha _ (maps w hw)).comp
    unfold chart; fun_prop
  · intro w hw
    rw [mem_closedBall, dist_zero_right] at hw
    exact (hM _ (maps w hw)).trans (hm.trans (le_self_pow₀ hb1 (by decide)))
  · intro i
    rw [sites,norm_div,nr,div_le_iff₀ hr, ← dist_eq_norm_sub]
    exact (hs.2.2 _ (p i).property.1).trans (min_le_right ..)
  · simp only [norm_div,nr, ← Finset.sum_div]
    refine (div_le_div₀ hb0.le hp h1 hs.1).trans ?_
    rw [one_div, div_inv_eq_mul, ← pow_two]
    gcongr; decide
  · intro w hw
    have nf : S.chart b w ∉ T.poles := fun h =>
      (h1.trans_le ((hn w hw).clear _ h)).ne' (dist_self _)
    rw [Complex.ofReal_ratCast]
    change T.Q (S.chart b w) = _
    rw [he _ nf,pole,Function.comp_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [show S.chart b w - (p i:ℂ) = S.r b * (w - S.sites p b i) by
      rw [chart,sites,mul_sub,mul_div_cancel₀ _ hr']; ring]
    rw [div_eq_mul_inv,mul_inv]
    ring
  · intro w hw
    rw [Complex.ofReal_ratCast]
    exact hn w hw

end Ship

lemma masses_ne (p : Fin d ≃ inside T D) (i : Fin d) : masses p i ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (T.mem_poles.mp (p i).property.2)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe.Readout
