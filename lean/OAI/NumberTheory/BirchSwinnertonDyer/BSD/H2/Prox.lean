module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.IsExpense.Subadd

/-!
# Proximal minimization of homogeneous cone costs
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
open BSD.CAT Set _root_.Filter Filter Topology

/-- A lower semicontinuous homogeneous convex cost. -/
structure IsConeCost {X : Type*} [MetricSpace X] [CAT0 X] [Zero X] [IsCone X]
    (g : X → WithTop ℝ) : Prop where
  zero : g 0 = 0
  lsc : LowerSemicontinuous g
  map_scale {t : ℝ} : 0 ≤ t → ∀ x, g (scale t x) = t.toNNReal • g x
  subadd (x y) : g (plus x y) ≤ g x + g y

namespace IsConeCost
variable {X : Type*} [MetricSpace X] [CAT0 X] [Zero X] [IsCone X]
    {g : X → WithTop ℝ}

theorem minorant (H : IsConeCost g) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, ↑(-C * dist 0 x : ℝ) ≤ g x := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp
    (H.lsc 0 _ (show ↑(-1 : ℝ) < g 0 from by rw [H.zero]; norm_cast))
  refine ⟨2/r, by positivity, fun x => Cost.upper fun a ha => WithTop.coe_le_coe.mpr ?_⟩
  rcases eq_or_ne 0 x with rfl | hx
  · rw [H.zero] at ha
    simp
    exact WithTop.coe_le_coe.mp ha.le
  let t := r/2 / dist 0 x
  have hp : 0 < dist 0 x := dist_pos.mpr hx
  have ht : 0 < t := by unfold t; positivity
  have e : t * dist 0 x = r/2 := div_mul_cancel₀ _ hp.ne'
  have hh : ↑(-1 : ℝ) < g (scale t x) := h (by
    rw [Metric.mem_ball,dist_comm,dist_zero_scale ht.le,e]; linarith)
  rw [H.map_scale ht.le,ha,Cost.smul_coe,Real.coe_toNNReal _ ht.le,WithTop.coe_lt_coe] at hh
  apply le_of_mul_le_mul_left _ ht
  convert hh.le using 1
  calc
    _ = -(2/r)*(t * dist 0 x) := by ring
    _ = -1 := by rw [e]; field_simp

theorem objective_zero (H : IsConeCost g) : objective g 0 = 0 := by simp [objective,H.zero]

theorem objective_lsc (H : IsConeCost g) : LowerSemicontinuous (objective g) :=
  H.lsc.add (WithTop.continuous_coe.comp (by fun_prop)).lowerSemicontinuous

theorem objective_minorant (H : IsConeCost g) :
    ∃ m : ℝ, ∀ x, ↑m ≤ objective g x := by
  obtain ⟨C,_,hc⟩ := H.minorant
  refine ⟨-(C^2/2), fun x => le_trans ?_ (add_le_add (hc x) le_rfl)⟩
  rw [←WithTop.coe_add,WithTop.coe_le_coe]
  nlinarith [sq_nonneg (C - dist 0 x)]

theorem mix_le (H : IsConeCost g) {t : ℝ} (ht : t ∈ Icc 0 1) (x y : X) :
    g (mix t x y) ≤ (1-t).toNNReal • g x + t.toNNReal • g y := by
  rw [mix_eq_plus ht, ←H.map_scale ht.1, ←H.map_scale (sub_nonneg.mpr ht.2)]
  exact H.subadd ..

theorem objective_mix_le (H : IsConeCost g) {t : ℝ} (ht : t ∈ Icc 0 1) (x y : X) :
    objective g (mix t x y) + ↑(t*(1-t)*dist x y^2/2 : ℝ) ≤
      (1-t).toNNReal • objective g x + t.toNNReal • objective g y := by
  unfold objective
  rw [add_assoc,smul_add,smul_add,add_add_add_comm
      ((1-t).toNNReal • g x)]
  apply add_le_add (H.mix_le ht x y)
  rw [Cost.nn_smul_coe ht.1,Cost.nn_smul_coe (sub_nonneg.mpr ht.2),
    ←WithTop.coe_add, ←WithTop.coe_add, WithTop.coe_le_coe, dist_zero_mix_sq ht]
  exact le_of_eq (by ring)

variable [CompleteSpace X]

/-- Existence of a minimizer by strong convexity. -/
theorem exists_minimum (H : IsConeCost g) :
    ∃ p, ∀ x, objective g p ≤ objective g x := by
  let S := {a : ℝ | ∃ x, objective g x = ↑a}
  have ne : S.Nonempty := ⟨0, 0, H.objective_zero⟩
  have hb : BddBelow S := by
    obtain ⟨m,hm⟩ := H.objective_minorant
    refine ⟨m, ?_⟩
    rintro a ⟨x,hx⟩
    exact WithTop.coe_le_coe.mp ((hm x).trans_eq hx)
  obtain ⟨a,_,_,hl,ha⟩ := (isGLB_csInf ne hb).exists_seq_antitone_tendsto ne
  choose p hp using (show ∀ n, ∃ x, objective g x = ↑(a n) from ha)
  have hlo (x : X) : ↑(sInf S) ≤ objective g x :=
    Cost.upper fun _ hc => WithTop.coe_le_coe.mpr (csInf_le hb ⟨x,hc⟩)
  have hc : CauchySeq p := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.mp
      ((tendsto_order.mp hl).2 (sInf S + ε^2/8) (lt_add_of_pos_right _ (by positivity)))
    refine ⟨N, fun m hm n hn => ?_⟩
    have hhalf : (1/2:ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
    have h := (add_le_add (hlo _) le_rfl).trans (H.objective_mix_le hhalf (p m) (p n))
    rw [hp,hp,Cost.nn_smul_coe hhalf.1,Cost.nn_smul_coe (sub_nonneg.mpr hhalf.2),
      ←WithTop.coe_add,←WithTop.coe_add,WithTop.coe_le_coe] at h
    nlinarith only [h,hε,hN m hm,hN n hn]
  obtain ⟨P,hP⟩ := cauchySeq_tendsto_of_complete hc
  have hi : objective g P ≤ ↑(sInf S) :=
    H.objective_lsc.isClosed_epigraph.mem_of_tendsto
      (hP.prodMk_nhds ((WithTop.continuous_coe.tendsto _).comp hl))
      (Eventually.of_forall fun n => (hp n).le)
  exact ⟨P, fun x => hi.trans (hlo x)⟩

theorem prox_le (H : IsConeCost g) (x : X) :
    objective g (prox g) ≤ objective g x := prox_le_of_exists H.exists_minimum _

theorem strong (H : IsConeCost g) (x : X) :
    objective g (prox g) + ↑(dist (prox g) x ^ 2 / 2 : ℝ) ≤ objective g x := by
  apply Cost.upper
  intro b hb
  let p := prox g
  have : objective g p ≤ ↑b := (H.prox_le x).trans_eq hb
  obtain ⟨a,ha⟩ := Cost.get (ne_top_of_le_ne_top WithTop.coe_ne_top this)
  change objective g p + ↑(dist p x ^ 2/2 : ℝ) ≤ ↑b
  rw [ha, ←WithTop.coe_add, WithTop.coe_le_coe]
  have h (t : ℝ) (ht : t ∈ Ioc 0 1) : a + (1-t)*dist p x ^ 2/2 ≤ b := by
    have h := (add_le_add (show objective g p ≤ _ from H.prox_le _) le_rfl).trans
      (H.objective_mix_le (Ioc_subset_Icc_self ht) p x)
    rw [ha,hb,Cost.nn_smul_coe ht.1.le,Cost.nn_smul_coe (sub_nonneg.mpr ht.2),
      ←WithTop.coe_add,←WithTop.coe_add,WithTop.coe_le_coe] at h
    exact le_of_mul_le_mul_left (by linarith only [h]) ht.1
  let F (t : ℝ) := a + (1-t)*dist p x ^ 2/2
  have : F 0 ≤ b :=
    le_of_tendsto (show Tendsto F (𝓝[>] 0) (𝓝 (F 0)) from
      (show Continuous F by fun_prop).continuousWithinAt)
      (mem_of_superset (Ioc_mem_nhdsGT zero_lt_one) (fun t => h t))
  simpa [F] using this

theorem prox_cost (H : IsConeCost g) :
    g (prox g) = ↑(-(dist 0 (prox g)^2) : ℝ) := by
  let p := prox g
  have h₀ := H.strong 0
  rw [objective_zero H, dist_comm _ 0, objective] at h₀
  change g p = ↑(-(dist 0 p^2) : ℝ)
  cases ha : g p with
  | top =>
    change g p + _ + _ ≤ _ at h₀
    simp [ha] at h₀
  | coe a =>
    have h₂ := H.strong (scale 2 p)
    have ht : (0:ℝ) ≤ 2 := by norm_num
    have hd : dist p (scale 2 p) = dist 0 p := by rw [← plus_self, dist_plus]
    rw [hd, objective, objective,H.map_scale ht,dist_zero_scale ht] at h₂
    rw [show prox g = p from rfl,ha] at h₀ h₂
    rw [Cost.nn_smul_coe ht] at h₂
    rw [←WithTop.coe_add,←WithTop.coe_add] at h₀ h₂
    rw [←WithTop.coe_add,WithTop.coe_le_coe] at h₂
    have h₀ := WithTop.coe_le_coe.mp h₀
    congr 1
    linarith only [h₀,h₂]

theorem prox_value (H : IsConeCost g) :
    objective g (prox g) = ↑(valMin g) := by
  rw [objective, H.prox_cost, ←WithTop.coe_add,valMin]
  congr 1
  ring

theorem min_le (H : IsConeCost g) (x : X) :
    ↑(valMin g) ≤ objective g x := by rw [← H.prox_value]; exact H.prox_le _

theorem strong_min (H : IsConeCost g) (x : X) :
    ↑(valMin g + dist (prox g) x ^ 2 / 2 : ℝ) ≤ objective g x := by
  rw [WithTop.coe_add, ←H.prox_value]; exact H.strong _

theorem support (H : IsConeCost g) (x : X) :
    ↑(-pair x (prox g) : ℝ) ≤ g x := by
  have h := H.strong_min x
  apply Cost.upper
  intro b hb
  rw [WithTop.coe_le_coe,pair,dist_comm x (prox g)]
  rw [objective,hb,←WithTop.coe_add,WithTop.coe_le_coe,valMin] at h
  linarith only [h]

theorem objective_le_min_iff (H : IsConeCost g) (x : X) :
    objective g x ≤ ↑(valMin g) ↔ x = prox g := by
  refine ⟨fun h => ?_, fun e => e ▸ H.prox_value.le⟩
  have h' := WithTop.coe_le_coe.mp ((H.strong_min x).trans h)
  apply Eq.symm
  apply dist_eq_zero.mp
  nlinarith only [h']

theorem eq_prox_of_le (H : IsConeCost g) {x : X}
    (h : ∀ y, objective g x ≤ objective g y) : x = prox g :=
  (H.objective_le_min_iff x).mp ((h _).trans_eq H.prox_value)

/-- Stability under Lipschitz perturbation. -/
theorem prox_dist_le {g' : X → WithTop ℝ} (H : IsConeCost g) (H' : IsConeCost g')
    {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x y, g y + g' x ≤ g x + g' y + ↑(r * dist x y : ℝ)) :
    dist (prox g) (prox g') ≤ r := by
  let p := prox g
  let q := prox g'
  have hm : objective g q + objective g' p ≤
      objective g p + objective g' q + ↑(r * dist p q : ℝ) := by
    unfold objective
    calc
      _ = (g q + g' p) + (↑(dist 0 p ^ 2 / 2 : ℝ) + ↑(dist 0 q ^ 2 / 2 : ℝ)) := by ac_rfl
      _ ≤ _ := (add_le_add (h p q) le_rfl).trans_eq (by ac_rfl)
  have hl := (add_le_add (H.strong_min q) (H'.strong_min p)).trans hm
  rw [H.prox_value,H'.prox_value,←WithTop.coe_add,←WithTop.coe_add,
      ←WithTop.coe_add,WithTop.coe_le_coe,dist_comm q p] at hl
  change dist p q ≤ r
  by_contra! hh
  nlinarith only [hl, mul_pos (hr.trans_lt hh) (sub_pos.mpr hh)]

theorem prox_norm_le (H : IsConeCost g) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x, ↑(-r * dist 0 x : ℝ) ≤ g x) :
    dist 0 (prox g) ≤ r := by
  specialize h (prox g)
  rw [H.prox_cost,WithTop.coe_le_coe] at h
  by_contra! hh
  nlinarith only [h, mul_pos (hr.trans_lt hh) (sub_pos.mpr hh)]

end IsConeCost

section Expense

variable {X : Type*} [Lattice X] [Shifted X] [MetricSpace X] [Loose X] [Zero X] [Based X]
    [CAT0 X] [IsCone X] [Tight X] [CompleteSpace X]
variable {g : X → WithTop ℝ} {slope : ℝ}

theorem IsExpense.cone (H : IsExpense g slope) : IsConeCost g :=
  ⟨H.zero,H.lsc,H.map_scale,H.subadd⟩

theorem IsExpense.vol_prox (H : IsExpense g slope) :
    vol (prox g) = -slope := by
  have h (t : ℝ) := H.cone.support (shift t 0)
  have e (t : ℝ) := (Solar.id X).J_shift_left t 0 (prox g)
  simp only [Solar.id_J,pair_zero_left,zero_add] at e
  simp only [e,H.map_shift,H.zero,zero_add,WithTop.coe_le_coe] at h
  linarith only [h 1,h (-1)]

omit [Tight X] [Based X] [CompleteSpace X] in
theorem pair_supermod (x y z : X) :
    pair x z + pair y z ≤ pair (x ⊓ y) z + pair (x ⊔ y) z := by
  by_contra! hh
  let a := pair x z + pair y z - (pair (x ⊓ y) z + pair (x ⊔ y) z)
  have ha : 0 < a := sub_pos.mpr hh
  let t := (dist 0 x ^ 2 + dist 0 y ^ 2 + 1) / a
  have ht : 0 ≤ t := by unfold t; positivity
  have e : t * a = dist 0 x ^ 2 + dist 0 y ^ 2 + 1 := div_mul_cancel₀ _ ha.ne'
  have h := dist_sq_sort x y (scale t z) (scale t z)
  simp only [inf_idem,sup_idem] at h
  rw [dist_sq_pair,dist_sq_pair (x ⊔ y),dist_sq_pair x,dist_sq_pair y] at h
  simp only [pair_scale_right ht] at h
  unfold a at e
  nlinarith only [h,e]

omit [Tight X] in
theorem IsExpense.sub_pair (H : IsExpense g slope) (z : X) :
    IsExpense (fun x => g x + ↑(-pair x z : ℝ)) (slope - vol z) where
  zero := by simp [H.zero]
  lsc := H.lsc.add (WithTop.continuous_coe.comp (by fun_prop)).lowerSemicontinuous
  map_scale {t} ht x := by
    rw [H.map_scale ht,pair_scale_left ht,smul_add, Cost.nn_smul_coe ht, mul_neg]
  map_shift t x := by
    have h := (Solar.id X).J_shift_left t x z
    rw [Solar.id_J,Solar.id_J] at h
    rw [H.map_shift,h,add_assoc,add_assoc,←WithTop.coe_add,←WithTop.coe_add]
    congr 2
    ring
  submod x y := by
    rw [add_add_add_comm,add_add_add_comm (g x)]
    apply add_le_add (H.submod x y)
    rw [←WithTop.coe_add,←WithTop.coe_add,WithTop.coe_le_coe]
    linarith only [pair_supermod x y z]

omit [Tight X] in
theorem IsExpense.sub_sum_pair (H : IsExpense g slope) {ι : Type*} (s : Finset ι) (z : ι → X) :
    IsExpense (fun x => g x + ↑((-∑ i ∈ s, pair x (z i)) : ℝ)) (slope - ∑ i ∈ s, vol (z i)) := by
  classical
  induction s using Finset.induction with
  | empty => simpa
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi,neg_add_rev,WithTop.coe_add,←add_assoc]
    rw [add_comm (vol (z i)), sub_add_eq_sub_sub]
    exact ih.sub_pair _

end Expense

namespace IsAR

variable {X : Type*} [Lattice X] [Shifted X] [MetricSpace X] [Zero X]
    [CAT0 X] [IsCone X]
variable {V : Type*} {Y : V → Type*}
    [∀ v, Lattice (Y v)] [∀ v, Shifted (Y v)] [∀ v, MetricSpace (Y v)]
    [∀ v, Zero (Y v)] [∀ v, CAT0 (Y v)] [∀ v, CompleteSpace (Y v)]
variable (wt : V → ℝ) (R : ∀ v, Solar X (Y v)) (h : X → WithTop ℝ)
    (S : Finset V) (z : ∀ v, Y v)
variable [Loose X] [Based X] [CompleteSpace X] [∀ v, Loose (Y v)] [∀ v, Based (Y v)]
variable {wt R h}

theorem isExpense_expense (H : IsAR wt R h) (f : X) :
    IsExpense (expense wt R h S z f) (-(∑ v ∈ S, wt v * vol (z v)) - vol f) :=
  (H.isExpense_aug S z).sub_pair _

theorem isExpense_expenses (H : IsAR wt R h) {ι : Type*} [Fintype ι] (f : ι → X) :
    IsExpense (expenses wt R h S z f) (-(∑ v ∈ S, wt v * vol (z v)) - ∑ i, vol (f i)) :=
  (H.isExpense_aug S z).sub_sum_pair Finset.univ f

omit [Loose X] [Based X] [CompleteSpace X] [∀ v, Loose (Y v)] [∀ v, Based (Y v)] in
theorem lower_aug (H : IsAR wt R h) (x : X) :
    ↑(-(∑ v ∈ S, wt v * dist 0 (z v)) * dist 0 x : ℝ) ≤ aug wt R h S z x := by
  rw [aug]
  refine le_trans ?_ (add_le_add (H.nonneg x) le_rfl)
  rw [zero_add,WithTop.coe_le_coe,neg_mul,neg_le_neg_iff,Jsum]
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro v _
  rw [mul_assoc,mul_comm (dist _ (z v))]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((R v).abs_J x (z v))) (H.wt_pos v).le

variable [Tight X]

theorem prox_geom (H : IsAR wt R h) {y : X} (hy : h y = 0) :
    prox (aug wt R h S (fun v => R v y)) = scale (∑ v ∈ S, wt v) y := by
  let s := ∑ v ∈ S, wt v
  have hs : 0 ≤ s := Finset.sum_nonneg fun v _ => (H.wt_pos v).le
  apply Eq.symm
  apply (H.isExpense_aug S _).cone.eq_prox_of_le
  intro x
  refine le_trans ?_ (add_le_add (H.lower_aug ..) le_rfl)
  rw [objective, (H.isExpense_aug S _).map_scale hs, aug, hy, zero_add]
  simp only [Jsum,Solar.J_self,Solar.norm, ←Finset.sum_mul]
  rw [dist_zero_scale hs,Cost.nn_smul_coe hs, ←WithTop.coe_add, ←WithTop.coe_add, WithTop.coe_le_coe]
  nlinarith only [sq_nonneg (s * dist 0 y - dist 0 x)]

/-- Support inequality used for admissibility (zero-height references). -/
theorem defect_le_height (H : IsAR wt R h) {y : X} (hy : h y = 0) (x : X) :
    ↑(∑ v ∈ S, wt v * (R v).defect x y : ℝ) ≤ h x := by
  have hs : 0 ≤ ∑ v ∈ S, wt v := Finset.sum_nonneg fun v _ => (H.wt_pos v).le
  have hsupp := (H.isExpense_aug S (fun v => R v y)).cone.support x
  rw [H.prox_geom S hy, pair_scale_right hs, aug] at hsupp
  apply Cost.upper
  intro b hb
  rw [hb, ←WithTop.coe_add,WithTop.coe_le_coe,Jsum] at hsupp
  rw [WithTop.coe_le_coe]
  simp only [Solar.defect,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul]
  linarith only [hsupp]

variable {ι : Type*} [Fintype ι]

theorem prox_expenses_dist_le (H : IsAR wt R h) (z' : ∀ v, Y v) (f f' : ι → X) :
    dist (prox (expenses wt R h S z f)) (prox (expenses wt R h S z' f')) ≤
      (∑ v ∈ S, wt v * dist (z v) (z' v)) + ∑ i, dist (f i) (f' i) := by
  apply (H.isExpense_expenses S _ _).cone.prox_dist_le (H.isExpense_expenses S _ _).cone
  · exact add_nonneg
      (Finset.sum_nonneg fun v _ => mul_nonneg (H.wt_pos v).le dist_nonneg)
      (Finset.sum_nonneg fun _ _ => dist_nonneg)
  intro x y
  let p (zz : ∀ v,Y v) (ff : ι→X) (xx : X) :=
    -Jsum wt R S zz xx + (-(∑ i, pair xx (ff i)))
  have he (zz ff xx) : expenses wt R h S zz ff xx = h xx + ↑(p zz ff xx) := by
    rw [expenses,aug,add_assoc,←WithTop.coe_add]
  rw [he,he,he,he,add_add_add_comm,add_add_add_comm (h x) _ (h y),
    add_comm (h y),add_assoc (h x + h y)]
  refine add_le_add le_rfl ?_
  rw [←WithTop.coe_add,←WithTop.coe_add,←WithTop.coe_add,WithTop.coe_le_coe]
  have hj :
      Jsum wt R S z x - Jsum wt R S z' x - (Jsum wt R S z y - Jsum wt R S z' y)
        ≤ (∑ v ∈ S, wt v * dist (z v) (z' v)) * dist x y := by
    simp only [Jsum, ←Finset.sum_sub_distrib, Finset.sum_mul, ←mul_sub]
    apply Finset.sum_le_sum
    intro v _
    rw [mul_assoc,mul_comm (dist (z v) _)]
    exact mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) ((R v).J_mixed ..)) (H.wt_pos v).le
  have hf : (∑ i, pair x (f i)) - (∑ i, pair x (f' i))
        - (∑ i, pair y (f i)) + (∑ i, pair y (f' i))
        ≤ (∑ i, dist (f i) (f' i)) * dist x y := by
    simp only [←Finset.sum_sub_distrib, ←Finset.sum_add_distrib, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [mul_comm]
    exact le_trans (le_abs_self _) (pair_quad ..)
  dsimp [p]
  linarith only [hj,hf]

theorem prox_expenses_norm_le (H : IsAR wt R h) (f : ι → X) :
    dist 0 (prox (expenses wt R h S z f)) ≤
      (∑ v ∈ S, wt v * dist 0 (z v)) + ∑ i, dist 0 (f i) := by
  have h₀ := H.prox_geom S H.zero
  have hz : prox (expenses wt R h S 0 (0 : ι → X)) = 0 := by
    have : expenses wt R h S 0 (0 : ι → X) = aug wt R h S (fun v => R v 0) := by
      funext x
      simp [expenses,aug,Jsum]
    rw [this,h₀]; simp
  simpa [hz] using H.prox_expenses_dist_le S 0 z 0 f

theorem continuous_prox_expenses (H : IsAR wt R h) {α : Type*} [TopologicalSpace α]
    {z : α → ∀ v, Y v} {f : α → ι → X} (hz : Continuous z) (hf : Continuous f) :
    Continuous (fun a => prox (expenses wt R h S (z a) (f a))) := by
  refine continuous_iff_continuousAt.mpr fun a => ?_
  let d (b : α) := (∑ v ∈ S, wt v * dist (z b v) (z a v)) + ∑ i, dist (f b i) (f a i)
  have hd : Continuous d := by unfold d; fun_prop
  have hd0 : Tendsto d (𝓝 a) (𝓝 0) := by
    have e : d a = 0 := by simp [d]
    rw [←e]
    exact hd.continuousAt
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg) (fun b =>
    H.prox_expenses_dist_le S (z b) (z a) (f b) (f a)) hd0

theorem continuous_min_expenses (H : IsAR wt R h) {α : Type*} [TopologicalSpace α]
    {z : α → ∀ v, Y v} {f : α → ι → X} (hz : Continuous z) (hf : Continuous f) :
    Continuous (fun a => valMin (expenses wt R h S (z a) (f a))) := by
  have := H.continuous_prox_expenses S hz hf
  unfold valMin
  fun_prop

end IsAR
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
