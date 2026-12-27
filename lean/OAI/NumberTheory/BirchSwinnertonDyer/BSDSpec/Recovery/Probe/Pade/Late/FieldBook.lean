module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe.Pade.Late.Field
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe.Readout.Accuracy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe.Readout.Sweep

/-!
One fixed chart, Taylor tail identity.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe.Pade.Late

open Set Metric Filter
open scoped Topology

open Readout Hankel

def world (a : ℕ) (w : ℂ) := (a:ℂ) + (16*a)*w
def here (a : ℕ) (z : ℂ) := (z-a)/(16*a)

structure Album (T : Target) (a : ℕ) where
  d : ℕ
  l : Fin d → ℂ
  m : Fin d → ℂ
  inj : Function.Injective l
  low : ∀ i, 1 ≤ ‖l i‖
  high : ∀ i, ‖l i‖ ≤ 32
  poles : ∀ i, world a (l i)⁻¹ ∈ T.poles
  nz : ∀ i, m i ≠ 0
  g : ℂ → ℂ
  split : ∀ w, world a w ∉ T.poles →
    T.Q (world a w) = g w + ∑ i, m i / (1-l i*w)
  A : ℕ → ℂ
  θ : ℝ
  M : ℝ
  theta : θ ∈ Ico (1/2) 1
  nonneg : 0 ≤ M
  coeff : ∀ j, ‖A j‖ ≤ M * θ^j
  tail : ∀ w, ‖w‖ ≤ 1 → ∀ k, ‖cut k A w - g w‖ ≤ M * ‖w‖^k

variable {T : Target} {a : ℕ}

private lemma gather {R : ℝ} (hR : 1 < R) (hR2 : R ≤ 2) {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g (closedBall 0 R)) :
    ∃ (A : ℕ → ℂ) (θ M : ℝ), θ ∈ Ico (1/2) 1 ∧ 0 ≤ M ∧
      (∀ j, ‖A j‖ ≤ M * θ^j) ∧
      ∀ w, ‖w‖ ≤ 1 → ∀ k, ‖cut k A w - g w‖ ≤ M * ‖w‖^k := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall ..).bddAbove_image hg.continuousOn.norm
  have hr := zero_lt_one.trans hR
  have hs := inv_lt_one_of_one_lt₀ hR
  have hp : 0 ≤ C := (norm_nonneg _).trans (hC ⟨0,by simpa using hr.le,rfl⟩)
  have ht := sub_pos.mpr hs
  obtain ⟨A,hA,h⟩ := disc_series hR hg (fun z hz => hC ⟨z,hz,rfl⟩)
  refine ⟨A,R⁻¹,C/(1-R⁻¹),⟨by simpa using one_div_le_one_div_of_le hr hR2,hs⟩,
    by positivity,fun j => (hA j).trans ?_,?_⟩
  · gcongr
    rw [le_div_iff₀ ht]
    exact mul_le_of_le_one_right hp (by linarith [inv_pos.mpr hr])
  intro w hw k
  apply (h k w _ le_rfl hw).trans
  rw [div_mul_eq_mul_div]
  gcongr
  exact mul_le_of_le_one_left (norm_nonneg _) hs.le

lemma album (T : Target) (ha : (100:ℝ) ≤ a) : Nonempty (Album T a) := by
  have ha0 : (0:ℝ) < a := by linarith
  have ha' : a ≠ 0 := by exact_mod_cast ha0.ne'
  let K : Disk :=
    { center := a
      radius := 16*a
      nonneg := by positivity
      alg_center := by simpa using isAlgebraic_algebraMap (A := ℂ) (a:ℚ)
      alg_radius := by simpa using isAlgebraic_algebraMap (A := ℝ) (16*a:ℚ) }
  obtain ⟨p⟩ := indexable T K
  obtain ⟨δ,hδ,_,f,_,hf,he⟩ := remainder p
  have hn : ‖(16:ℂ)*a‖ = 16*a := by simp
  let R := min (1+δ/(16*a)) 2
  have hg : AnalyticOnNhd ℂ (f ∘ world a) (closedBall 0 R) := by
    intro w hw
    apply (hf _ ?_).comp
    · exact analyticAt_const.add (analyticAt_const.mul analyticAt_id)
    have hw' : ‖w‖ ≤ R := by simpa using hw
    have h := (sub_le_iff_le_add'.mpr (hw'.trans (min_le_left ..)))
    rw [le_div_iff₀ (by positivity)] at h
    rw [mem_closedBall,dist_eq_norm,world]
    dsimp only [K]
    rw [add_sub_cancel_left,norm_mul,hn]
    linarith
  have hR : 1 < R := lt_min (lt_add_of_pos_right _ (by positivity)) (by norm_num)
  obtain ⟨A,θ,M,hθ,hM,hA,ht⟩ := gather hR (min_le_right ..) hg
  have hh (i) : (a:ℝ)/2 ≤ ‖(a:ℂ)-p i‖ := by
    have : (p i : ℂ).re ≤ 1/2 := le_of_not_gt fun h =>
      Set.disjoint_left.mp T.spectrum.avoids (p i).property.2 h
    apply le_trans _ (Complex.re_le_norm _)
    rw [Complex.sub_re,Complex.natCast_re]
    linarith
  have hp (i) := lt_of_lt_of_le (by positivity) (hh i)
  let l (i) := -(16*(a:ℂ))/(a-p i)
  have hl (i) : world a (l i)⁻¹ = p i := by
    rw [world]
    dsimp only [l]
    rw [inv_div]
    field
  refine ⟨⟨_, l, (fun i => masses p i / (a-p i)), ?_, ?_, ?_, ?_, ?_, _,
    ?_, A, θ, M, hθ, hM, hA, ht⟩⟩
  · exact fun i j he => p.injective (Subtype.ext (by rw [← hl i, ← hl j,he]))
  · intro i
    dsimp only [l]
    rw [norm_div,norm_neg,hn,one_le_div (hp i),norm_sub_rev,← dist_eq_norm]
    exact (p i).property.1
  · intro i
    dsimp only [l]
    rw [norm_div,norm_neg,hn,div_le_iff₀ (hp i)]
    linarith [hh i]
  · intro i
    rw [hl]
    exact (p i).property.2
  · exact fun i => div_ne_zero (masses_ne p i) (norm_pos_iff.mp (hp i))
  intro w hw
  rw [he _ hw, pole, Function.comp_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [div_div]
  congr 1
  have := norm_pos_iff.mp (hp i)
  unfold world l
  field

namespace Album

variable (F : Album T a)

def mass (k : ℕ) (i : Fin F.d) := F.m i * F.l i ^ k

def source (j : ℕ) := F.A j + seq F.m F.l j

def rest (k : ℕ) (w : ℂ) := w^k * ∑ i, F.mass k i / (1 - F.l i*w)

private lemma step (k : ℕ) {w : ℂ} (hw : world a w ∉ T.poles) :
    F.rest k w = seq F.m F.l k * w^k + F.rest (k+1) w := by
  simp only [rest,Hankel.seq,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hn : 1-F.l i*w ≠ 0 := by
    intro h
    have : w = (F.l i)⁻¹ := (inv_eq_of_mul_eq_one_right (sub_eq_zero.mp h).symm).symm
    exact hw (this.symm ▸ F.poles i)
  unfold mass
  field

lemma departure (k : ℕ) {w : ℂ} (hw : world a w ∉ T.poles) (hw' : ‖w‖ ≤ 1) :
    ‖(cut k F.source w + F.rest k w) - T.Q (world a w)‖ ≤ F.M * ‖w‖^k := by
  refine le_trans (le_of_eq (congrArg norm ?_)) (F.tail w hw' k)
  induction k with
  | zero => rw [F.split w hw]; simp [cut,rest,mass]
  | succ k ih =>
    rw [F.step k hw] at ih
    rw [cut,Finset.sum_range_succ,← cut]
    conv => rhs; rw [cut,Finset.sum_range_succ,← cut]
    rw [source]
    linear_combination ih

lemma rest_eq (k : ℕ) {w : ℂ} (hw : w ≠ 0) :
    F.rest k w = w^k * (w⁻¹ * principal (F.mass k) F.l w⁻¹) := by
  rw [rest,Readout.principal]
  conv => rhs; rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← div_eq_inv_mul, div_div]
  congr 1
  field

lemma shifted (n j : ℕ) :
    F.source (n+j) = F.A (n+j) + seq (F.mass n) F.l j := by
  simp [source,Hankel.seq,mass,pow_add,mul_assoc]

private lemma rest_base (k : ℕ) {w : ℂ} (hw : ‖w‖ = 1/64) :
    ‖F.rest k w‖ ≤ (∑ i, ‖F.m i‖*2) * (1/2)^k := by
  rw [rest,Finset.mul_sum,Finset.sum_mul]
  apply norm_sum_le_of_le
  intro i _
  have hb : ‖F.l i * w‖ ≤ 1/2 := by
    rw [norm_mul,hw]
    linarith [F.high i]
  have hd : 1/2 ≤ ‖1-F.l i * w‖ := by
    have := norm_le_norm_sub_add (1:ℂ) (F.l i*w)
    rw [norm_one] at this
    linarith
  rw [norm_mul,norm_div,mass,norm_mul,norm_pow,norm_pow]
  calc
    _ ≤ ‖w‖^k * (‖F.m i‖ * ‖F.l i‖^k / (1/2)) := by gcongr
    _ = ‖F.m i‖ * 2 * ‖F.l i*w‖^k := by rw [norm_mul,mul_pow]; ring
    _ ≤ _ := by gcongr

lemma base :
    ∃ C : ℝ, ∀ (k : ℕ) (w : ℂ), ‖w‖ = 1/64 → world a w ∉ T.poles →
      ‖cut k F.source w - T.Q (world a w)‖ ≤ C * (1/2)^k := by
  refine ⟨F.M + (∑ i, ‖F.m i‖*2),fun k w hw hn => ?_⟩
  apply (norm_le_norm_sub_add _ (-F.rest k w)).trans
  rw [norm_neg, sub_neg_eq_add,sub_add_eq_add_sub, add_mul]
  refine add_le_add ((F.departure k hn (by rw [hw]; norm_num)).trans ?_) (rest_base F k hw)
  have := F.nonneg
  gcongr
  rw [hw]; norm_num

lemma regular :
    ∃ B : ℝ, 32^F.d ≤ B ∧ ∀ k, Regular (F.mass k) F.l B := by
  obtain ⟨M,hM⟩ := (Set.finite_range (fun i => ‖F.m i‖⁻¹)).bddAbove
  obtain ⟨B,hB,h⟩ := regular_basis F.l F.inj (max (32^F.d) M)
  refine ⟨B,(le_max_left ..).trans hB,fun k => h.self_of_nhds _ ?_ ?_⟩
  · exact fun i => mul_ne_zero (F.nz i)
      (pow_ne_zero _ (norm_pos_iff.mp (one_pos.trans_le (F.low i))))
  · intro i
    refine le_trans ?_ ((hM ⟨i,rfl⟩).trans (le_max_right ..))
    rw [mass,norm_mul,norm_pow]
    exact inv_anti₀ (norm_pos_iff.mpr (F.nz i))
      (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (F.low i)))

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe.Pade.Late.Album
