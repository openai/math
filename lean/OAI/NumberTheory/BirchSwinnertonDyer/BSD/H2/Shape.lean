module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Lamp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Score


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
open CAT _root_.Filter Filter Topology Set

variable {X : Type*} [Lattice X] [Shifted X] [MetricSpace X] [Loose X]
    [Zero X] [Based X] [CAT0 X] [IsCone X] [CompleteSpace X]

open SharedCat in
theorem tendsto_threshold_of_size {ι : Type*} {l : Filter ι}
    {f : ι → X} {x : X} {u : ι → ℝ} {t : ℝ}
    (hf : Tendsto f l (𝓝 x)) (hu : Tendsto u l (𝓝 t))
    (hs : Tendsto (fun i => size (threshold (u i) (f i))) l (𝓝 (size (threshold t x)))) :
    Tendsto (fun i => threshold (u i) (f i)) l (𝓝 (threshold t x)) := by
  let v i := threshold (u i) (f i)
  let z := threshold t x
  have hj : Tendsto (fun i => size (v i ⊔ z)) l (𝓝 (size z)) := by
    refine tendsto_order.mpr ⟨fun _ h => .of_forall fun _ => h.trans_le (size_mono le_sup_right),?_⟩
    intro b hb
    have h : Tendsto (fun n => vol (ramp n t x)) atTop (𝓝 (size z)) :=
      continuous_vol.continuousAt.tendsto.comp (tendsto_ramp t x)
    obtain ⟨n,hn⟩ := (h.eventually_lt_const hb).exists
    have hc : Continuous (fun p : X × ℝ => ramp n p.2 p.1) := by unfold ramp; fun_prop
    have k : Tendsto (fun i => vol (ramp n (u i) (f i) ⊔ ramp n t x)) l
        (𝓝 (vol (ramp n t x))) := by
      apply continuous_vol.continuousAt.tendsto.comp
      simpa using (hc.continuousAt.tendsto.comp (hf.prodMk_nhds hu)).sup_nhds
        (tendsto_const_nhds (x := ramp n t x))
    filter_upwards [k.eventually_lt_const hn] with i hi
    exact (vol_mono (sup_le_sup (threshold_le_ramp ..) (threshold_le_ramp ..))).trans_lt hi
  rw [tendsto_iff_dist_tendsto_zero]
  have hk : Tendsto (fun i => size (v i ⊔ z) - size (v i) + (size (v i ⊔ z) - size z))
      l (𝓝 0) := by
    change Tendsto (fun i => size (v i)) l (𝓝 (size z)) at hs
    simpa using (hj.sub hs).add (hj.sub_const (size z))
  refine hk.congr' (.of_forall fun i => ?_)
  change _ = dist (v i) z
  rw [LengthLattice.dist_eq]
  linarith [size_inf_add_size_sup (v i) z]

namespace IsExpense

variable [Tight X] {g : X → WithTop ℝ} {slope : ℝ}

/-- Cost perturbed by generic linear bid. -/
@[expose] def bid (g : X → WithTop ℝ) (z x : X) : WithTop ℝ :=
  g x + ↑(-pair x z : ℝ)

/-- Response to bid. -/
@[expose] def reply (g : X → WithTop ℝ) (z : X) : X :=
  prox (bid g z)

theorem support_bid (H : IsExpense g slope) (z x : X) :
    ↑(pair x z - pair x (reply g z) : ℝ) ≤ g x := by
  rw [← WithTop.add_le_add_iff_right (WithTop.coe_ne_top (a := -pair x z)),
    ← WithTop.coe_add,show _ - _ + -pair x z = -pair x (reply g z) by ring]
  exact (H.sub_pair z).cone.support x

omit [Lattice X] [Shifted X] [Loose X] [Based X] [CompleteSpace X] [Tight X] [CAT0 X] [IsCone X] in
private theorem contact_bid {z x : X} (hx : Contact (bid g z) x) :
    g x = ↑(pair x z - pair x (reply g z) : ℝ) := by
  have h := congrArg (fun a : WithTop ℝ => a + ↑(pair x z)) hx
  dsimp only [bid] at h
  rw [add_assoc,←WithTop.coe_add,neg_add_cancel,WithTop.coe_zero,add_zero,←WithTop.coe_add] at h
  rw [sub_eq_neg_add]
  exact h

variable (g)

/-- Length of the reply at bid mass `n`. -/
@[expose] def radius (x : X) (n : ℝ) : ℝ := dist 0 (reply g (scale n x))

/-- Radial projection of the reply when nonzero. -/
@[expose] def radial (x : X) (n : ℝ) : X :=
  scale (radius g x n)⁻¹ (reply g (scale n x))

variable {g} {x : X} {n : ℝ}

omit [Lattice X] [Shifted X] [Loose X] [Based X] [CompleteSpace X] [Tight X] in
private theorem norm_radial (hr : 0 < radius g x n) : dist 0 (radial g x n) = 1 := by
  rw [radial,dist_zero_scale (by positivity)]
  exact inv_mul_cancel₀ hr.ne'

omit [Lattice X] [Shifted X] [Loose X] [Based X] [CompleteSpace X] [Tight X] in
private theorem eq_radial (hr : 0 < radius g x n) :
    reply g (scale n x) = scale (radius g x n) (radial g x n) := by
  rw [radial,scale_scale hr.le (by positivity),mul_inv_cancel₀ hr.ne',scale_one]

private theorem contact_radial (H : IsExpense g slope) (hr : 0 < radius g x n) :
    Contact (bid g (scale n x)) (radial g x n) :=
  let G := H.sub_pair (scale n x)
  G.contact_scale G.contact_prox (inv_nonneg.mpr hr.le)

private theorem radial_cost (H : IsExpense g slope) (hx : dist 0 x = 1)
    (hn : 0 ≤ n) (hr : 0 < radius g x n) :
    g (radial g x n) =
      ↑((n - radius g x n) - n / 2 * dist (radial g x n) x ^ 2 : ℝ) := by
  rw [contact_bid (H.contact_radial hr), pair_scale_right hn, eq_radial hr,
    pair_scale_right hr.le, pair_self,pair,hx,norm_radial hr]
  ring_nf

theorem deficit_le (H : IsExpense g slope) (hx : dist 0 x = 1) (hn : 0 ≤ n) :
    ↑(n - radius g x n : ℝ) ≤ g x := by
  refine le_trans ?_ (H.support_bid (scale n x) x)
  rw [WithTop.coe_le_coe,pair_scale_right hn,pair_self,hx,radius,one_pow,mul_one]
  exact sub_le_sub le_rfl (by
    simpa [hx] using (le_abs_self _).trans (pair_abs x (reply g (scale n x))))

variable {c : ℝ}

omit [Lattice X] [Shifted X] [Loose X] [Based X] [CompleteSpace X] [Tight X] in
private theorem radius_pos
    (hc : ∀ᶠ n in atTop, n - radius g x n ≤ c) :
    ∀ᶠ n in atTop, 0 < radius g x n := by
  filter_upwards [hc,eventually_gt_atTop c] with n hn hp
  linarith

theorem tendsto_radial (H : IsExpense g slope) (hx : dist 0 x = 1)
    (hc : ∀ᶠ n in atTop, n - radius g x n ≤ c) :
    Tendsto (radial g x) atTop (𝓝 x) := by
  obtain ⟨C, _, hC⟩ := H.cone.minorant
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [radius_pos hc,hc,eventually_ge_atTop 0,
    eventually_gt_atTop (2*(C+c)/ε^2)] with n hr hb hn hk
  have b := hC (radial g x n)
  rw [H.radial_cost hx hn hr,norm_radial hr,WithTop.coe_le_coe] at b
  rw [div_lt_iff₀ (by positivity)] at hk
  by_contra! h
  have w := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le h 2) hn
  linarith only [w,b,hb,hk]

theorem le_iff_deficit (H : IsExpense g slope) (hx : dist 0 x = 1) :
    g x ≤ ↑c ↔ ∀ᶠ n in atTop, n - radius g x n ≤ c := by
  constructor
  · intro h
    filter_upwards [eventually_ge_atTop 0] with n hn
    exact WithTop.coe_le_coe.mp ((H.deficit_le hx hn).trans h)
  · intro hc
    refine H.lsc.isClosed_preimage (↑c) |>.mem_of_tendsto (H.tendsto_radial hx hc) ?_
    filter_upwards [hc,radius_pos hc,eventually_ge_atTop 0] with n hn hr hp
    change g _ ≤ _
    rw [H.radial_cost hx hp hr,WithTop.coe_le_coe]
    exact (sub_le_self _ (by positivity)).trans hn

end IsExpense

variable [Tight X]
open MeasureTheory

theorem pair_threshold (x : X) (t : ℝ) :
    pair (threshold t x).val x = ∫ z in Ici t, z ∂disp 0 x := by
  rw [CAT.pair_comm, ← deg_score, ← level_score,P2.Score.deg,P2.Score.trace,
    P2.Score.law_restrict_own,law_score]

theorem pair_threshold_le {x y : X} (e : disp 0 x = disp 0 y) (t : ℝ) :
    pair (threshold t x).val y ≤ ∫ z in Ici t, z ∂disp 0 y := by
  have h := P2.Score.deg_shift_max (score_l1 y) t (threshold t x)
  rw [deg_score, level_score,deg_score,size_threshold,size_threshold,e] at h
  rw [← pair_threshold, CAT.pair_comm _ y,CAT.pair_comm (threshold t y).val]
  exact (sub_le_sub_iff_right _).mp h

namespace IsExpense

variable {g : X → WithTop ℝ} {slope : ℝ} {x : X} {n t a : ℝ}

private theorem radial_cut_lower (H : IsExpense g slope) (hn : 0 ≤ n)
    (law : 0 < radius g x n → disp 0 (radial g x n) = disp 0 x)
    (moment : (∫ z in Ici t, z ∂disp 0 x) = a) :
    ↑(a * (n - radius g x n) : ℝ) ≤ g (threshold t x).val := by
  refine le_trans ?_ (H.support_bid (scale n x) _)
  rw [pair_scale_right hn, pair_threshold, moment, WithTop.coe_le_coe]
  have hr : 0 ≤ radius g x n := dist_nonneg
  rcases hr.eq_or_lt with e | hr
  · rw [← e, show reply g (scale n x) = 0 from (dist_eq_zero.mp e.symm).symm]
    simp [mul_comm]
  rw [eq_radial hr,pair_scale_right hr.le]
  have h := pair_threshold_le (law hr).symm t
  rw [law hr,moment] at h
  linarith only [mul_le_mul_of_nonneg_left h hr.le]

private theorem radial_cut_upper (H : IsExpense g slope) (hn : 0 ≤ n)
    (hr : 0 < radius g x n) (law : disp 0 (radial g x n) = disp 0 x)
    (moment : (∫ z in Ici t, z ∂disp 0 x) = a) :
    g (threshold t (radial g x n)).val ≤ ↑(a * (n - radius g x n) : ℝ) := by
  have hc := (H.sub_pair (scale n x)).contact_threshold (H.contact_radial hr) t
  rw [contact_bid hc,WithTop.coe_le_coe, pair_scale_right hn,eq_radial hr,
    pair_scale_right hr.le,pair_threshold,law,moment]
  have h := pair_threshold_le law t
  rw [moment] at h
  linarith only [mul_le_mul_of_nonneg_left h hn]

/-- Threshold cost under constant standardized shape of radial replies. -/
theorem shape (H : IsExpense g slope) (hx : dist 0 x = 1)
    (law : ∀ᶠ n in atTop, 0 < radius g x n → disp 0 (radial g x n) = disp 0 x)
    (moment : (∫ z in Ici t, z ∂disp 0 x) = a) (ha : 0 < a) :
    g (threshold t x).val = a.toNNReal • g x := by
  have iff (c : ℝ) : g (threshold t x).val ≤ ↑(a * c : ℝ) ↔ g x ≤ ↑c := by
    rw [H.le_iff_deficit hx]
    constructor
    · intro h
      filter_upwards [eventually_ge_atTop 0,law] with n hn l
      exact le_of_mul_le_mul_left
        (WithTop.coe_le_coe.mp ((H.radial_cut_lower hn l moment).trans h)) ha
    · intro hc
      have hr := radius_pos hc
      have ht := H.tendsto_radial hx hc
      have hu : Tendsto (fun n => threshold t (radial g x n)) atTop (𝓝 (threshold t x)) := by
        apply tendsto_threshold_of_size ht tendsto_const_nhds
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hr,law] with n r l
        rw [size_threshold,size_threshold,l r]
      refine H.lsc.isClosed_preimage _ |>.mem_of_tendsto (Inds.tendsto_iff.mp hu) ?_
      filter_upwards [hc,hr,law,eventually_ge_atTop 0] with n h r l hn
      exact (H.radial_cut_upper hn r (l r) moment).trans
        (WithTop.coe_le_coe.mpr (mul_le_mul_of_nonneg_left h ha.le))
  have e (b : ℝ) : g (threshold t x).val ≤ ↑b ↔ a.toNNReal • g x ≤ ↑b := by
    rw [← mul_div_cancel₀ b ha.ne', iff, ← Cost.nn_smul_coe ha.le,
      Cost.smul_le_iff (Real.toNNReal_pos.mpr ha).ne']
  exact le_antisymm (Cost.upper (fun b h => (e b).mpr h.le))
    (Cost.upper (fun b h => (e b).mp h.le))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.IsExpense
