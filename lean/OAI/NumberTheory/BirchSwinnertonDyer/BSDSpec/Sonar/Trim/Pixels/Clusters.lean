module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Pixels.Resolution
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Moving.API
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Coordinates
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Choir.Mass
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Choir.Chant


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Pixels

open Set Filter Choir MeasureTheory Center
open scoped Topology

variable {I : Type} [Fintype I] (X : I → Voice)

lemma box_ball (d w y : ℝ) :
    box d w y ⊆ Metric.closedBall (Complex.I*y) (d+w) := by
  rintro z ⟨⟨l,r⟩,hy⟩
  apply Grid.dist_le
  · simpa [abs_of_nonpos r] using neg_le.mpr l
  · simpa using hy

/-- What we use from the moving-window event. -/
structure Loud (L B D y c : ℝ) : Prop where
  distinct (a) : 0 < h X a → c*D ≤ spots (box (B/L) (D/L) y) (mix X a)
  impossible (a) : 0 < h X a → ∀ v b, v + L*b ≤ c*D*h X a →
    ¬ Fits (box (B/L) (D/L) y) (mix X a) (c*D) v b 0

abbrev law (T θ : ℝ) := ordinates T (T^θ)
abbrev spanY (T θ : ℝ) := Icc T (T+T^θ)

open Moving in
lemma loud_event {θ : ℝ} (hθ : θ ∈ Ioc (0:ℝ) 1) (m : ℕ) (hm : 0 < m) (he : Even m) :
    ∃ c d K : ℝ, 0 < c ∧ 1 ≤ d ∧ 0 < K ∧ ∀ᶠ T in atTop,
      ∀ L, L = θ * Real.log T / (20*m) → ∀ B D : ℝ, d ≤ B → B ≤ D → D ≤ L →
        ∃ E : Set ℝ, MeasurableSet E ∧
          (law T θ).real E ≤ K * B^(-(m/4 : ℝ)) ∧
          ∀ y ∈ spanY T θ \ E, Loud X L B D y c := by
  obtain ⟨P⟩ := Choir.gaussian.kernels.exists_profile
  obtain ⟨J,hJ⟩ : ∃ J, Spacing P J := by
    unfold Spacing
    generalize 100 * Real.sqrt _ = t
    exact ⟨max 1 t, le_max_left ..,
      (le_max_right ..).trans (le_self_pow₀ (le_max_left ..) (by decide))⟩
  obtain ⟨R,hR⟩ := recovery.window P J hJ
  obtain ⟨C,hC⟩ := hR θ hθ m hm he I X
  let p : ℝ := m/4
  obtain ⟨d,hd⟩ := eventually_atTop.mp (show ∀ᶠ B in atTop,
      R.D₀ ≤ B ∧ 60000 ≤ B ∧ Real.exp (-R.γ * B) ≤ B ^ (-p) from by
    filter_upwards [eventually_ge_atTop R.D₀, eventually_ge_atTop 60000,
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p R.γ R.rate_pos).eventually
        (ge_mem_nhds zero_lt_one)] with B hB h600 h
    refine ⟨hB,h600,?_⟩
    have bp : 0 < B := R.depth_pos.trans_le hB
    rw [Real.rpow_neg bp.le, ← one_div]
    exact (le_div_iff₀' (by positivity)).mpr h)
  refine ⟨R.c₀,d,max 1 C * 2,R.c_pos,
    (by norm_num : (1:ℝ) ≤ 60000).trans (hd d le_rfl).2.1, by positivity,?_⟩
  filter_upwards [hC] with T h
  intro L hL B D hb hbd hdl
  obtain ⟨hb',hb'',exp⟩ := hd B hb
  have bp := R.depth_pos.trans_le hb'
  have dp := bp.trans_le hbd
  have lp := dp.trans_le hdl
  let q : Pitch := ⟨L,D/L⟩
  have qd : q.D = D := div_mul_cancel₀ _ lp.ne'
  have hq : q.Valid :=
    ⟨(by norm_num : (2:ℝ) ≤ 60000).trans ((hb''.trans hbd).trans hdl),
      div_pos dp lp, (div_le_one lp).mpr hdl, qd.symm ▸ (hb''.trans hbd)⟩
  obtain ⟨E,hE,small,win⟩ := h q hq hL (by rw [qd]; exact hb'.trans hbd) B
    ((by norm_num : (1:ℝ) ≤ 60000).trans hb'')
  refine ⟨E,hE,small.trans ?_,fun y hy => ⟨?_,?_⟩⟩
  · rw [Moving.loss, qd, ← Real.rpow_mul_natCast dp.le, show -1 / 4 * (m:ℝ) = -p by unfold p; ring,
      mul_assoc, two_mul]
    exact mul_le_mul (le_max_right ..)
      (add_le_add (Real.rpow_le_rpow_of_nonpos bp hbd (neg_nonpos.mpr (by unfold p; positivity)))
        exp) (by positivity) (by positivity)
  · intro a ha
    simpa only [qd] using! (win _ hy).distinct a ha hb'
  · intro a ha v b hv
    exact (win _ hy).impossible a ha hb' _ _ _ (by rw [qd]) (by rw [qd]; exact hv)

namespace Clusters

lemma mass_event (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T in atTop, ∀ H ∈ Icc (Real.log T) T, ∀ r : ℝ, 0 < r →
      ∃ E : Set ℝ, MeasurableSet E ∧ (ordinates T H).real E ≤ ε ∧
      ∀ y ∈ Icc T (T+H) \ E, ∀ S : Finset ℂ,
        (↑S : Set ℂ) ⊆ Metric.closedBall (Complex.I*y) r →
        ∀ a, ∑ z ∈ S, ‖mix X a z‖ ≤ h X a * (K * (r * (Real.log T + r))) := by
  let ρ (k) := mix X (pitchKey X k)
  have cloud (k) : Cloud (ρ k) := mix_cloud ..
  choose C Cp bound using fun k => (cloud k).bounds
  let K := (1 + ∑ k, C k)/ε
  have Kp : 0 < K := div_pos
    (add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg (fun k _ => Cp k))) hε
  refine ⟨K,Kp,?_⟩
  filter_upwards [eventually_all.mpr bound, eventually_gt_atTop 1] with T h hT
  intro H hH r hr
  let J := r * (Real.log T + r)
  have jp : 0 < J := mul_pos hr (add_pos (Real.log_pos hT) hr)
  choose S hS using fun k => (cloud k).all_mass r T (T+H)
  let F y := ∑ k, mass (ρ k) r (S k) y
  refine ⟨{y | K * J ≤ F y}, measurableSet_le measurable_const
    (Finset.measurable_fun_sum _ (fun _ _ => mass_meas)), ?_, ?_⟩
  · apply (mul_le_mul_iff_right₀ (mul_pos Kp jp)).mp
    refine (mul_meas_ge_le_integral_of_nonneg (f := F) (Eventually.of_forall
      (fun y => Finset.sum_nonneg (fun _ _ => mass_nonneg y)))
      (integrable_finsetSum _ (fun _ _ => mass_int)) _).trans ?_
    unfold F
    rw [integral_finsetSum _ (fun _ _ => mass_int)]
    refine (Finset.sum_le_sum (fun k _ => (h k _ hH r hr (S k)).2)).trans ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul, mul_right_comm K]
    unfold K
    rw [div_mul_cancel₀ _ hε.ne', mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) jp.le
  · intro y hy s hs a
    have good : F y ≤ K * J := le_of_not_ge hy.2
    simp_rw [mix_pitchKey X a]
    refine (Finset.sum_le_sum (fun _ _ => norm_sum_le ..)).trans
      (le_trans ?_ (mul_le_mul_of_nonneg_left good (h_nonneg ..)))
    rw [Finset.sum_comm]
    unfold F
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun k _ => ?_)
    simp_rw [norm_mul, ← Finset.mul_sum]
    refine mul_le_mul (note_bound ..) (le_trans ?_ (hS k y hy.1 s)) (by positivity) (h_nonneg ..)
    rw [mass_eq, Finset.filter_true_of_mem]
    · exact fun z hz => hs hz

structure Clear (L B D y c M : ℝ) : Prop where
  loud : Loud X L (B/2) (D/2) y c
  mass (a) : (boxImage X a (B/L) (D/L) y).tv ≤ M * D * h X a

lemma clear_event {θ : ℝ} (hθ : θ ∈ Ioc (0:ℝ) 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ B c M : ℝ, 1 ≤ B ∧ 0 < c ∧ 0 < M ∧ ∀ᶠ T in atTop,
      let L := θ * Real.log T / 120
      ∀ D ∈ Icc B L,
        ∃ E : Set ℝ, MeasurableSet E ∧ (law T θ).real E ≤ ε ∧
          ∀ y ∈ spanY T θ \ E, Clear X L B D y c M := by
  obtain ⟨c,d,K,cp,hd,Kp,loud⟩ := loud_event X hθ 6 (by decide) (by decide)
  have ep := half_pos hε
  have tail : Tendsto (fun b : ℝ => K * b^(-((6:ℕ) / 4 : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop
      (by positivity : 0 < ((6:ℕ) / 4 : ℝ))).const_mul K
  obtain ⟨b,db,hb⟩ := ((eventually_ge_atTop d).and
    (tail.eventually (ge_mem_nhds ep))).exists
  let B := b*2
  have hB : 1 ≤ B := by unfold B; linarith
  obtain ⟨K',kp,tv⟩ := mass_event X _ ep
  have tp := hθ.1
  refine ⟨B,c,K' * (480/θ),hB,cp,by positivity,?_⟩
  filter_upwards [loud, tv, eventually_gt_atTop 1,
    (isLittleO_log_rpow_atTop tp).eventuallyLE,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 2)] with T hl ht hT log_le log_ge
  rintro L D ⟨bd,dl⟩
  have dp := zero_lt_one.trans_le (hB.trans bd)
  have lp := dp.trans_le dl
  have beq : B/2 = b := mul_div_cancel_right₀ _ (by norm_num)
  obtain ⟨E,hE,prob,event⟩ := hl L (by unfold L; norm_num) (B/2) (D/2)
    (by rwa [beq]) (by gcongr) ((half_le_self dp.le).trans dl)
  rw [beq] at prob
  have time_pos := zero_lt_one.trans hT
  have hH : T^θ ∈ Icc (Real.log T) T := by
    constructor
    · simpa [abs_of_pos, Real.log_pos hT, Real.rpow_pos_of_pos time_pos] using log_le
    · exact Real.rpow_le_self_of_one_le hT.le hθ.2
  obtain ⟨F,hF,pf,major⟩ := ht _ hH (2*D/L) (by positivity)
  refine ⟨E ∪ F,hE.union hF, (measureReal_union_le ..).trans
    ((add_le_add (prob.trans hb) pf).trans (add_halves ε).le), ?_⟩
  intro y hy
  refine ⟨event y ⟨hy.1, fun he => hy.2 (.inl he)⟩, fun a => ?_⟩
  have sub := (boxImage X a (B/L) (D/L) y).subset.trans (box_ball ..)
  have smaller : B/L + D/L ≤ 2*D/L := by
    rw [two_mul, add_div]
    gcongr
  refine (major y ⟨hy.1, fun hf => hy.2 (.inr hf)⟩ _
    (sub.trans (Metric.closedBall_subset_closedBall smaller)) a).trans ?_
  have small : 2*D/L ≤ Real.log T := by
    refine le_trans ((div_le_iff₀ lp).mpr (by gcongr)) log_ge
  rw [mul_assoc K', mul_comm _ (h X a)]
  apply mul_le_mul_of_nonneg_left _ (h_nonneg ..)
  apply mul_le_mul_of_nonneg_left _ kp.le
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl small) (by positivity)).trans ?_
  apply le_of_eq
  have := Real.log_pos hT
  unfold L
  field_simp
  ring

/-- Constants for detection in the outer window. -/
structure Zoom (δ B c M : ℝ) where
  t : ℝ
  n : ℕ
  τ : ℝ
  pos : 0 < t
  rows : 0 < n
  weight : 0 < τ
  small : t ≤ 1/2
  diam : 4*t ≤ δ
  sep : 1+2*t ≤ n*t
  motion : 2*M*t ≤ c/4
  detect : (B/t+2)*(2*(1/t)+2)*τ ≤ c/4
  select : (B/t+2)*n*τ ≤ c/2

variable {δ B c M : ℝ}

lemma zoom (hd : 0 < δ) (hb : 0 < B) (hc : 0 < c) (hm : 0 < M) :
    Nonempty (Zoom δ B c M) := by
  let t := min (1/2) (min (δ/4) (c/4/(2*M)))
  have tp : 0 < t := by unfold t; positivity
  obtain ⟨n,hn⟩ := exists_nat_gt ((1+2*t)/t)
  have np : (0:ℝ) < n := lt_trans (by positivity) hn
  let a := c/4/((B/t+2)*(2*(1/t)+2))
  let b := c/2/((B/t+2)*n)
  refine ⟨⟨t,n,min a b,tp,by exact_mod_cast np, by unfold a b; positivity, min_le_left ..,
    (le_div_iff₀' (by norm_num)).mp (min_le_of_right_le (min_le_left ..)),
    (div_le_iff₀ tp).mp hn.le, (le_div_iff₀' (by positivity)).mp
      (min_le_of_right_le (min_le_right ..)),
    (le_div_iff₀' (by positivity)).mp (min_le_left a b),
    (le_div_iff₀' (by positivity)).mp (min_le_right a b)⟩⟩

lemma clear_detect {L D y} (e : Clear X L B D y c M) (z : Zoom δ B c M)
    (hb : 1 ≤ B) (hd : 1 ≤ D) (lp : 0 < L) (a) (ha : 0 < h X a) :
    ∃ S : Finset (Set ℂ), z.τ * D ≤ S.card ∧
      (S : Set (Set ℂ)).Pairwise
        (fun U V => ∀ z ∈ U, ∀ w ∈ V, 1/L ≤ |z.im - w.im|) ∧
      ∀ U ∈ S, Cluster (box (B/L) (D/L) y) (mix X a)
        (δ/L) (2/z.t * L) (z.τ*h X a) U := by
  have bp := zero_lt_one.trans_le hb
  have dp := zero_lt_one.trans_le hd
  have tp := z.pos
  have np := z.rows
  have sp := z.weight
  let g : Grid := ⟨B/L,D/L,y,z.t/L, by positivity, by positivity, by positivity⟩
  let P := boxImage X a (B/L) (D/L) y
  have half {x : ℝ} (hx : 1 ≤ x) : z.t/L ≤ x/L/2 := by
    rw [div_right_comm x]
    exact div_le_div_of_nonneg_right (z.small.trans (by gcongr)) lp.le
  obtain ⟨col,card⟩ := g.size
    (K := B/z.t) (by change B/L/(z.t/L) ≤ _; field_simp; exact le_rfl)
    (J := 1/z.t) (by change D/L/(z.t/L) ≤ _; exact le_of_eq (by field_simp)) hd
  have budget : g.nodes.card * (z.τ*h X a) + L*(P.tv*(2*g.t)) ≤ c*(D/2)*h X a := by
    calc
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right card (by positivity))
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (show P.tv ≤ _ from e.mass a)
            (mul_nonneg zero_le_two g.ht.le)) lp.le)
      _ = ((B/z.t+2)*(2*(1/z.t)+2)*z.τ + 2*M*z.t) * (D*h X a) := by
        rw [mul_left_comm L, show L*(2*g.t) = 2*z.t by
          change L*(2*(z.t/L)) = _; field_simp]
        ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right (add_le_add z.detect z.motion)
        (by positivity)).trans (le_of_eq (by ring))
  have key := e.loud.impossible _ ha _ _ budget
  rw [div_right_comm B, div_right_comm D] at key
  have diam : 4*g.t ≤ δ/L := by
    rw [show g.t = z.t/L from rfl, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right z.diam lp.le
  have sep : 1/L + 2*g.t ≤ z.n*g.t := by
    rw [show g.t = z.t/L from rfl, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right z.sep lp.le
  obtain ⟨S,many,apart,cluster⟩ := g.detect P (half hb) (half hd) diam (by positivity)
    (by positivity) z.n z.rows sep key
  rw [show 2/g.t = 2/z.t * L by change 2/(z.t/L) = _; field_simp] at cluster
  refine ⟨S, (mul_le_mul_iff_right₀ (by positivity : 0 < (B/z.t+2)*z.n)).mp ?_, apart,cluster⟩
  rw [← mul_assoc _ z.τ]
  refine (mul_le_mul_of_nonneg_right z.select dp.le).trans ?_
  rw [div_mul_eq_mul_div, mul_div_assoc]
  refine many.trans ?_
  gcongr

end Clusters

open Clusters in
theorem clusters : Clusters := by
  intro I _ X θ hθ ε δ hε hδ
  obtain ⟨B,c,M,hB,hc,hM,h⟩ := clear_event X hθ ε hε
  have bp := zero_lt_one.trans_le hB
  obtain ⟨z⟩ := zoom hδ bp hc hM
  refine ⟨B,B,2/z.t,z.τ,bp,bp,div_pos two_pos z.pos,z.weight,?_⟩
  filter_upwards [h] with T h
  intro L D hd
  obtain ⟨E,he,small,win⟩ := h D hd
  exact ⟨E,he,small, fun y hy => clear_detect X (win y hy) z hB (hB.trans hd.1)
    (bp.trans_le (hd.1.trans hd.2))⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Pixels
