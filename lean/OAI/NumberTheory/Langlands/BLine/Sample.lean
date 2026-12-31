module

public import OAI.NumberTheory.Langlands.BLine.Trim

import OAI.NumberTheory.Langlands.BLine.PSHBasic

namespace OAI.NumberTheory.Langlands.BLine

public theorem WidthTest.budget {K : Type*} [NontriviallyNormedField K]
    [IsUltrametricDist K] [IsAlgClosed K] {U : Set (BLine K)} {T : ℝ} {f}
    (hf : WidthTest U T f) (z : K) (t : ℝ) : WidthBudget U T f z t 0 := by
  refine ⟨le_rfl, hf.upper, ?_⟩
  intro B hz hB w hw hw' he h hh hb
  have hfw : WPSHOn B.set (fun y => f y (w y)) := fun x hx =>
    hf.wpsh x (hB hx) w (hw x hx) (hw' x hx)
  rw [zero_add, ← he]
  exact hfw.boundPSH.compare B (fun _ h => h) h hh hb z hz

end OAI.NumberTheory.Langlands.BLine

/-!
## High sampling

Instead of excising disks about each sample orbit, add the capped potentials,
subtract the outer depth and scale to the desired target width. This gives a
globally continuous height, harmonic where needed. Test the positive part:
it is automatically subharmonic on the whole punctured disk with outer collar.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.BLine.Scale.Room

open Filter Topology

variable {b D c T L : ℝ} {ι : Type*} [Fintype ι] {d : ι → ℝ}
    (R : Room b D c T L d)
include R

private theorem gap : 0 < D-b := sub_pos.mpr R.inner

public theorem nonempty : Nonempty ι := by
  by_contra h
  have := not_nonempty_iff.mp h
  have hm := R.many
  rw [Fintype.card_eq_zero, Nat.cast_zero, zero_mul, mul_zero] at hm
  exact R.target.not_ge hm

private theorem card : 0 < (Fintype.card ι : ℝ) := by
  have := R.nonempty
  exact Nat.cast_pos.mpr Fintype.card_pos

private theorem dpos (i) : 0 < d i := (R.outer.trans R.inner).trans_le (R.deep i)

public theorem below (i) : d i < L :=
  (Finset.single_le_sum (f := d) (fun j _ => (R.dpos j).le)
    (Finset.mem_univ i)).trans_lt R.cap

public theorem cap_pos : 0 < L :=
  R.nonempty.elim fun i => (R.dpos i).trans (R.below i)

public theorem target_lt : T < c * L := by
  have h : Fintype.card ι * (D-b) < L := by
    refine lt_of_le_of_lt ?_ R.cap
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) fun i _ =>
        (sub_le_self D R.outer.le).trans (R.deep i)
  exact R.many.trans_lt ((mul_lt_mul_of_pos_left h (by have := R.rate; positivity)).trans
    (mul_lt_mul_of_pos_right (by linarith [R.rate]) R.cap_pos))

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  {s : Scale} (U : ∀ i, Potential K s L (d i)) {x : BLine K}

omit [IsUltrametricDist K] in
private theorem sub (hx : x ∈ s.band b) : x ∈ s.band 0 :=
  s.band_anti R.outer.le hx

private theorem gt (hx : x ∈ s.band b) (i) : b < (U i).u x :=
  (lt_min hx.2 (R.inner.trans_le (R.deep i))).trans_le ((U i).ge x (R.sub hx))

private def roof (_R : Room b D c T L d) (U : ∀ i, Potential K s L (d i)) (x : BLine K) :=
  ∑ i, ((U i).u x - b)

private theorem pos (hx : x ∈ s.band b) : 0 < R.roof U x :=
  Finset.sum_pos (fun i _ => sub_pos.mpr (R.gt U hx i))
    (R.nonempty.elim fun i => ⟨i, Finset.mem_univ i⟩)

private theorem upper (hx : x ∈ s.band b) : R.roof U x < 2 * L := by
  classical
  have : ∃ i, ∀ j, j ≠ i → s.v x ≠ d j := by
    by_cases h : ∃ i, s.v x = d i
    · obtain ⟨i, he⟩ := h
      exact ⟨i, fun _ hj he' => hj (R.distinct (he'.symm.trans he))⟩
    · exact R.nonempty.elim fun i => ⟨i, fun j _ h' => h ⟨j, h'⟩⟩
  obtain ⟨i, hi⟩ := this
  have hm j : (U j).u x - b ≤ d j + (if j = i then L else 0) := by
    refine (sub_le_self _ R.outer.le).trans ?_
    split
    · exact ((U j).le x (R.sub hx)).trans (le_add_of_nonneg_left (R.dpos j).le)
    next h =>
      rw [(U j).off x (R.sub hx) (hi _ h), add_zero]
      exact min_le_right _ _
  refine (Finset.sum_le_sum fun j _ => hm j).trans_lt ?_
  rw [Finset.sum_add_distrib, two_mul]
  simpa using add_lt_add_left R.cap L

private theorem lower (hx : x ∈ s.band b) (hD : D ≤ s.v x) :
    T ≤ c/4 * R.roof U x := by
  refine R.many.trans (mul_le_mul_of_nonneg_left ?_ (by have := R.rate; positivity))
  unfold roof
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) fun i _ =>
        sub_le_sub_right ((le_min hD (R.deep i)).trans ((U i).ge x (R.sub hx))) b

private theorem near (hx : x ∈ s.band b) (hD : s.v x < D) :
    R.roof U x = Fintype.card ι * (s.v x - b) := by
  have he i : (U i).u x = s.v x := by
    have h := hD.trans_le (R.deep i)
    rw [(U i).off x (R.sub hx) h.ne, min_eq_left h.le]
  simp [roof, he, mul_sub]

private theorem cont (hx : x ∈ s.band b) : ContinuousAt (R.roof U) x :=
  tendsto_finsetSum _ (fun i _ => (((U i).cont x (R.sub hx)).sub continuousAt_const).tendsto)

variable [IsAlgClosed K]

public theorem budget
    (f : K → ℝ → ℝ)
    (hs : ∀ i z, pt z ∈ s.band b → ∀ t ∈ Set.Ioo 0 (c*(U i).u (pt z)), f z t ≤ 0)
    {z : K} (hn : z ≠ 0) (hD : D ≤ s.v (pt z)) {t E : ℝ} (ht : t ∈ Set.Ioc 0 T)
    (hf : WidthBudget (s.band b) (c*L) f z t E) :
    f z t ≤ E := by
  have hz : pt z ∈ s.band b := ⟨by simpa, R.inner.trans_le hD⟩
  have hp := R.pos U hz
  let r := t / R.roof U (pt z)
  have hr : 0 < r := div_pos ht.1 hp
  have hr' : r ≤ c/4 := (div_le_iff₀ hp).mpr (ht.2.trans (R.lower U hz hD))
  let w t := r * R.roof U (pt t)
  have he : w z = t := div_mul_cancel₀ _ hp.ne'
  have lim {x} (hx : x ∈ s.band b) : Tendsto w x.cn (𝓝 (r * R.roof U x)) :=
    ((R.cont U hx).tendsto.comp (tendsto_pt_cn x)).const_mul _
  have good {x} (hx : x ∈ s.band b) : r * R.roof U x ∈ Set.Ioo 0 (c*L) := by
    refine ⟨mul_pos hr (R.pos U hx), (mul_lt_mul_of_pos_left (R.upper U hx) hr).trans ?_⟩
    rw [← mul_assoc]
    exact mul_lt_mul_of_pos_right (by linarith [R.rate]) R.cap_pos
  rw [← he]
  refine s.chamber (g := fun y => f y (w y)) z hz hf.nonneg
    {x | ∀ i, (U i).u x < L} ?_ ?_ ?_ ?_
  · intro x hx
    by_cases hall : ∀ i, (U i).u x < L
    · left
      exact eventually_all.mpr fun i => (U i).cont x (R.sub hx) (gt_mem_nhds (hall i))
    · right
      push Not at hall
      obtain ⟨i, hi⟩ := hall
      have hlt : ∀ᶠ t in x.cn, w t < c*(U i).u (pt t) :=
        (lim hx).eventually_lt ((((U i).cont x (R.sub hx)).tendsto.comp (tendsto_pt_cn x)).const_mul c)
          ((good hx).2.trans_le (mul_le_mul_of_nonneg_left hi R.rate.le))
      filter_upwards [hlt, tendsto_pt_cn x ((s.isOpen_band _).mem_nhds hx)] with t h₁ h₂
      exact hs i t h₂ _ ⟨(good h₂).1, h₁⟩
  · intro B hzB hB hw h hh hb
    conv_lhs => rw [he]
    refine hf.box B hzB hB w (fun x hx => ?_) (fun x hx => ?_) he h hh hb
    · exact (HarmAt.sum (fun i _ => ((U i).harm x (R.sub (hB hx)) (hw hx i)).sub
        (harmAt_const _))).const_mul _
    · rw [extend_eq_of_tendsto (lim (hB hx))]
      exact good (hB hx)
  · obtain ⟨M, hM⟩ := hf.upper
    exact ⟨M, fun t ht => hM t ht _ (good ht)⟩
  · intro ε hε
    have hp : 0 < c*b / (r*Fintype.card ι) :=
      div_pos (mul_pos R.rate R.outer) (mul_pos hr R.card)
    refine ⟨min D (_ + b), lt_min R.inner (lt_add_of_pos_left _ hp), ?_⟩
    intro t ht hmin
    obtain ⟨i⟩ := R.nonempty
    refine (hs i t ht (w t) ⟨(good ht).1, ?_⟩).trans hε.le
    obtain ⟨ha, hb⟩ := lt_min_iff.mp hmin
    refine lt_trans ?_ (mul_lt_mul_of_pos_left (R.gt U ht i) R.rate)
    unfold w
    rw [R.near U ht ha, ← mul_assoc]
    exact (lt_div_iff₀' (mul_pos hr R.card)).mp (sub_lt_iff_lt_add.mpr hb)

public theorem samples : Samples K s b D c T L d := by
  intro U f hf hs z hn hD t ht
  exact R.budget U f hs hn hD ht (hf.budget z t)

end OAI.NumberTheory.Langlands.BLine.Scale.Room
end

/-!
## Finite capped logarithmic potentials

We cap *after* averaging.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.BLine.Scale

open Filter Topology
open scoped BigOperators

variable (s : Scale) {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    {ι : Type*} [Fintype ι] [Nonempty ι] (p : ι → K)

variable {d L : ℝ} (hp : ∀ i, ‖p i‖ = s.rad d) (hL : d ≤ L)

local notation "N" => Fintype.card ι

private theorem cardpos : 0 < (Fintype.card ι : ℝ) :=
  Nat.cast_pos.mpr Fintype.card_pos

private def prod (p : ι → K) (x : BLine K) := ∏ i, x (p i)

omit [IsUltrametricDist K] [Nonempty ι] in
private theorem cont_prod : Continuous (prod p) :=
  continuous_finsetProd _ (fun _ _ => continuous_eval _)

private def cap (s : Scale) (p : ι → K) (L : ℝ) (x : BLine K) :=
  s.dep (max (prod p x) (s.rad L ^ N)) / N

private theorem dep_pow (r : ℝ) : s.dep (r ^ N) / N = s.dep r := by
  rw [dep, Real.log_pow, ← mul_neg, mul_left_comm, mul_div_cancel_left₀ _ cardpos.ne']
  rfl

include hp hL

omit [IsUltrametricDist K] in
private theorem floor_aux (x : BLine K) (hx : 0 < x 0) :
    min (s.v x) d ≤ cap s p L x ∧
      (s.v x ≠ d → cap s p L x = min (s.v x) d) := by
  have hm : s.dep (max (x 0) (s.rad d)) = min (s.v x) d := by
    rcases le_total (x 0) (s.rad d) with h|h
    · rw [max_eq_right h, dep_rad, min_eq_right]
      exact (s.dep_rad d).symm.trans_le (s.dep_le hx h)
    · rw [max_eq_left h, min_eq_left]
      · rfl
      · exact (s.dep_le (s.rad_pos _) h).trans_eq (s.dep_rad d)
  have hd i : dist 0 (p i) = s.rad d := by rw [dist_zero_left, hp]
  have hr : s.rad L ^ N ≤ max (x 0) (s.rad d) ^ N :=
    pow_le_pow_left₀ (s.rad_pos _).le
      ((s.rad_anti.antitone hL).trans (le_max_right ..)) _
  rw [← hm, cap, ← dep_pow (ι := ι) s (max (x 0) (s.rad d))]
  constructor
  · refine div_le_div_of_nonneg_right (s.dep_le
      ((pow_pos (s.rad_pos _) _).trans_le (le_max_right ..)) (max_le ?_ hr)) cardpos.le
    rw [prod, ← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => x.nonneg _) fun i _ =>
      (x.le_max _ _).trans_eq (by rw [hd])
  · intro ne
    have he i : x (p i) = max (x 0) (s.rad d) := by
      rcases lt_trichotomy (x 0) (s.rad d) with h | h | h
      · rw [max_eq_right h.le, eval_of_lt_dist (h.trans_eq (hd i).symm), hd]
      · exact (ne (by rw [v, h, dep_rad])).elim
      · rw [max_eq_left h.le, eval_of_dist_lt ((hd i).trans_lt h)]
    simp only [prod, he, Finset.prod_const, Finset.card_univ, max_eq_left hr]

public def poles (hp : ∀ i, ‖p i‖ = s.rad d) (hL : d ≤ L) :
    Potential K s L d where
  u := cap s p L
  cont x _ :=
    (continuousAt_const.mul
      ((((cont_prod p).continuousAt.max continuousAt_const).log
        (((pow_pos (s.rad_pos _) _).trans_le (le_max_right ..)).ne')).neg)).div_const _
  ge x hx := (floor_aux s p hp hL x hx.1).1
  off x hx := (floor_aux s p hp hL x hx.1).2
  le x _ := by
    refine (div_le_div_of_nonneg_right (s.dep_le (pow_pos (s.rad_pos _) _)
      (le_max_right ..)) cardpos.le).trans_eq ?_
    rw [dep_pow, dep_rad]
  harm x _ h := by
    have hlt : s.rad L ^ N < prod p x := by
      by_contra! he
      rw [cap, max_eq_right he, dep_pow, dep_rad] at h
      exact lt_irrefl _ h
    have hn (y : BLine K) (hy : s.rad L ^ N < prod p y) (i : ι) :
        0 < y (p i) := by
      refine lt_of_le_of_ne (y.nonneg _) ?_
      intro h0
      exact ((pow_pos (s.rad_pos _) _).trans hy).ne'
        (Finset.prod_eq_zero (Finset.mem_univ i) h0.symm)
    have hg : HarmAt x (fun z => ∑ i, Real.log (pt z (p i))) :=
      HarmAt.sum (fun i _ => harmAt_log_dist (hn x hlt i))
    apply (((hg.neg.const_mul s.c).const_mul (N : ℝ)⁻¹)).congr
    filter_upwards [((cont_prod p).continuousAt.tendsto.comp
      (tendsto_pt_cn x)) (lt_mem_nhds hlt)] with z hz
    change s.rad L ^ N < prod p (pt z) at hz
    rw [cap, max_eq_left hz.le, dep, prod, Real.log_prod (fun i _ => (hn _ hz i).ne'),
        inv_mul_eq_div]

public theorem poles_apply (x : BLine K) :
    (s.poles p hp hL).u x = s.dep (max (∏ i, x (p i)) (s.rad L ^ N)) / N := by rfl

public theorem le_poles_iff (x : BLine K) {q : ℝ} (hq : q ≤ L) :
    q ≤ (s.poles p hp hL).u x ↔ ∏ i, x (p i) ≤ s.rad q ^ N := by
  rw [poles_apply]
  have hpow := pow_pos (s.rad_pos L) N
  have hq' := pow_pos (s.rad_pos q) N
  have he : s.dep (s.rad q ^ N) / N = q :=
    (dep_pow ..).trans (s.dep_rad q)
  constructor
  · intro h
    by_contra! hh
    exact h.not_gt ((div_lt_div_of_pos_right
      (s.dep_lt hq' (hh.trans_le (le_max_left ..))) cardpos).trans_eq he)
  · intro h
    exact he.symm.trans_le (div_le_div_of_nonneg_right
      (s.dep_le (hpow.trans_le (le_max_right ..)) (max_le h
        (pow_le_pow_left₀ (s.rad_pos _).le (s.rad_anti.antitone hq) _))) cardpos.le)

end OAI.NumberTheory.Langlands.BLine.Scale
