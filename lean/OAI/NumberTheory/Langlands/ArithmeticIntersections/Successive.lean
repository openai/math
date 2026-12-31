module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SuccessiveAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalLoss
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Good.Step
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Stairs
import OAI.NumberTheory.Langlands.Profile.Margin

/-!
# `transfer:successive`

Layer gain. As in the manuscript, subdivide into fine cells. Test
with a continuous minorant of the lsc profile. The multiple small
mesh losses are absorbed into a factor `η^4`.
-/
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal

namespace KernelSource.Good

private lemma steps {t h : ℝ} (ht : 0 ≤ t) (hh : 0 < h) :
    ∃ (N : ℕ) (p : ℕ → ℝ), p 0 = 0 ∧ p N = t ∧
      ∀ j < N, 0 ≤ p j ∧ p j ≤ t ∧ p j ≤ p (j+1) ∧ p (j+1) ≤ p j + h := by
  obtain ⟨N, hn⟩ := exists_nat_gt (t/h)
  rw [div_lt_iff₀ hh] at hn
  refine ⟨N, fun j => min (j*h) t, by simpa, min_eq_right hn.le, fun j _ =>
    ⟨by positivity, min_le_right .., by beta_reduce; gcongr; simp, ?_⟩⟩
  beta_reduce
  rw [← min_add_add_right, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  gcongr
  exact le_add_of_nonneg_right hh.le

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G]
  {R : Arith} {P : PrimePlaces R} {s : Sample P G} {m : ℝ}

variable [SecondCountableTopology G]
  {F c : Profile G} {M v η δ : ℝ}

private lemma cell_visit (hs : s.Valid m) (hc : Continuous c)
    (hη : 1 < η) (hδ : 0 < δ) (hv : v * η^3 < c.moment)
    (u : TimeGroup G) :
    ∃ r : ℝ → s.Route, Sample.Visit r ∧ (∀ᶠ n in atTop, v ≤ (r n).duration) ∧
      ∀ γ : ReturnGerm P, ∃ d,
        (∀ᶠ i in γ.filter, (r i.1).depth i.2 = d) ∧
        (0 < d → let x := u * γ.theta s; let a := c x + δ
          x ∈ tsupport c ∧ m * (scale x / η^3 * a) ≤ d ∧ d ≤ m * (scale x / η^2 * a)) := by
  have hp := zero_lt_one.trans hη
  have hm := hs.pos
  let f z := m * ((scale (u*z) * c (u*z)) / η^3)
  let g (p : ℕ) z := m * (scale (u*z) / η^p * (c (u*z) + δ))
  have fc : Continuous f := by unfold f; fun_prop
  have gc p : Continuous (g p) := by unfold g; fun_prop
  have hu : tsupport f ⊆ (fun z => u*z) ⁻¹' tsupport c := by
    apply closure_minimal _ ((isClosed_tsupport _).preimage (by fun_prop))
    exact fun z hz => subset_closure (show c (u*z) ≠ 0 from fun h => hz (by simp [f, h]))
  have fk : HasCompactSupport f := by
    exact ((Homeomorph.mulLeft u).isCompact_preimage.mpr c.hasCompactSupport).of_isClosed_subset
      (isClosed_tsupport _) hu
  have hle z : f z ≤ g 3 z ∧ g 3 z < g 2 z := by
    have hy := scale_pos (u*z)
    have ha := add_pos_of_nonneg_of_pos (c.nonneg (u*z)) hδ
    unfold f g
    rw [mul_div_right_comm _ (c _)]
    constructor
    · gcongr; exact le_add_of_nonneg_right hδ.le
    · gcongr; decide
  have hi : m * v < ∫ z, f z ∂kappa G := by
    unfold f
    rw [integral_const_mul, integral_div,
      integral_mul_left_eq_self (fun z => scale z * c z) u]
    exact mul_lt_mul_of_pos_left ((lt_div_iff₀ (by positivity)).mpr hv) hm
  obtain ⟨r, hr, hr', h⟩ := hs.exists_visit fc fk (gc 3) (gc 2) (fun z _ => hle z) hi
  refine ⟨r, hr, hr', fun γ => ?_⟩
  obtain ⟨d, hd, h⟩ := h γ
  exact ⟨d, hd, fun h' => ⟨hu (h h').1, (h h').2⟩⟩

variable [Arith.Ambient R] [Arith.Excess R] [Arith.EvalRank] [GermMaskAPI]
  {k : KernelSource R G} (hk : k.Good s m)
  {w : ℝ} (hw : 0 ≤ w) (hM : ∀ z, F z ≤ M)
  {t : ℝ} (ht : 0 ≤ t)
  {A : R.Bundle} (ha : A.Neutral) {X Y : ℝ → A.Cut} (hy : A.Cheap Y)
  {D : ℝ → ℝ} {U : Profile.Cell G} (hd : Allows s m F U t A X Y D)

include hk hw hM ht ha hy hd

private lemma fine {V : Profile.Cell G}
    (hη : 1 < η) (hδ : 0 < δ) (hc : Continuous c)
    (hv : 0 ≤ v) (hv' : v * η^3 < c.moment)
    (u : TimeGroup G) (hu : u ∈ V)
    (hf : ∀ u' ∈ V, ∀ x ∈ tsupport c,
      c x + δ ≤ F (u'*u⁻¹*x) ∧ scale (u'*u⁻¹) ∈ Set.Icc (1/η) η)
    (hs : ∀ γ : ReturnGerm P, γ.Selected s → ∀ a, 0 < a → a ≤ F (u*γ.theta s) →
      let b := m * (η * scale (u*γ.theta s) * (a+t))
      γ.directed A b X Y ≤ b * γ.lim fun i => D i.1) :
    (A.tensor (k.T w)).Gain v (fun n => (X n).boxPlus (k.ker w F))
      (k.lowTest w A Y (V.layer t))
      (fun n => v * (η^4 * k.mult * (V.size * (t+M)) * D n)) := by
  obtain ⟨r, hr, hdur, hr'⟩ := cell_visit hk.sample hc hη hδ hv' u
  obtain ⟨N,p,h0,hN,hp⟩ := steps ht (sub_pos.mpr (div_lt_self hδ hη))
  let S j := k.lowTest w A Y (V.layer (p j))
  have hS0 : S 0 = fun _ => ⊤ := by
    unfold S; rw [h0, Profile.Cell.layer_zero, hk.lowTest_zero hw]
  have hSN : S N = k.lowTest w A Y (V.layer t) := by unfold S; rw [hN]
  have hk' := hk.mult_pos
  have hM' : 0 ≤ M := (F.nonneg 1).trans (hM 1)
  have hV := V.size_nonneg
  rw [← hSN]
  refine Arith.Bundle.gain_stairs (ha.tensor (hk.source.neutral hw)) hk.sample hv N S hS0
    (fun j hj => hk.lowTest_anti hw A Y (Profile.Cell.layer_mono le_rfl (hp j hj).2.2.1))
    (fun _ _ => hk.cheap_lowTest hw hy ha _)
    (fun n => mul_nonneg (show 0 ≤ η^4 * k.mult * (V.size * (t+M)) by positivity) (hd.nonneg n))
    hr hdur ?_
  intro γ hγ
  let C := γ.lim fun i => D i.1
  obtain ⟨B,hB⟩ := hd.bounded
  have hD : Tendsto (fun i : PIndex P => D i.1) γ.filter (𝓝 C) :=
    γ.tendsto_lim_of_compact (isCompact_Icc (a := 0) (b := B))
      (.of_forall fun i => ⟨hd.nonneg _, hB _⟩)
  have hC : 0 ≤ C := ge_of_tendsto' hD (fun _ => hd.nonneg _)
  obtain ⟨d, he, hh⟩ := hr' γ
  refine ⟨d, _, he, hD.const_mul _, fun hd' => ?_⟩
  let x := u*γ.theta s
  let a := c x + δ
  obtain ⟨hx,hlo,hhi⟩ := hh hd'
  have ha' : 0 < a := add_pos_of_nonneg_of_pos (c.nonneg x) hδ
  have haf : a ≤ F x := by simpa using! (hf u hu x hx).1
  have hy' := scale_pos x
  have hcell z (hz : z ∈ V.right (γ.theta s)) :
      a ≤ F z ∧ scale z ∈ Set.Icc (scale x / η) (η * scale x) := by
    let y := z * (γ.theta s)⁻¹
    obtain ⟨haf',hl,hr⟩ := hf y hz x hx
    rw [show z = y*u⁻¹*x by simp [x,y,mul_assoc], scale_mul _ x]
    exact ⟨haf',
      (show scale x / η = 1/η * scale x by ring).trans_le
        (mul_le_mul_of_nonneg_right hl hy'.le),
      mul_le_mul_of_nonneg_right hr hy'.le⟩
  obtain ⟨b,hb,W,hW,hstep⟩ := hk.step_witness hw hγ hη hy' ha' ht (haf.trans (hM x))
    (Profile.Cell.layer_le.mpr fun z hz => (hcell z hz).1)
    (fun z hz => (hcell z hz).2) hd' hlo hhi hC (hs γ hγ a ha' haf)
  refine ⟨b,hb,W,hW, fun j hj => ?_⟩
  obtain ⟨h0,h1,_,h2⟩ := hp j hj
  apply hstep _ _ h0 h1
  apply h2.trans
  unfold a
  rw [add_div]
  linarith [div_le_self (c.nonneg x) hη.le]

variable [T2Space G]

private lemma almost (hf : LowerSemicontinuous F.toFun)
    (hv : 0 ≤ v) (hv' : v < F.moment) :
    (A.tensor (k.T w)).Gain v (fun n => (X n).boxPlus (k.ker w F))
      (k.lowTest w A Y (U.layer t))
      (fun n => k.mult * F.moment * (U.size * (t+M)) * D n) := by
  obtain ⟨η₀,hη₀,hshort⟩ := hd.short
  obtain ⟨η,hη,hη',hη''⟩ : ∃ η > (1 : ℝ), η ≤ η₀ ∧ v * η^4 < F.moment := by
    have hh : Tendsto (fun x : ℝ => v*x^4) (𝓝[>] 1) (𝓝 v) := by
      simpa using! (tendsto_nhdsWithin_of_tendsto_nhds
        ((continuous_const (y := v)).mul (continuous_id.pow 4)).continuousAt :
        Tendsto _ (𝓝[>] (1 : ℝ)) _)
    have hn : ∀ᶠ x in 𝓝[>] (1:ℝ), 1 < x := self_mem_nhdsWithin
    have hn' : ∀ᶠ x in 𝓝[>] (1:ℝ), x ≤ η₀ :=
      mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hη₀)
    exact (hn.and (hn'.and (hh.eventually (gt_mem_nhds hv')))).exists
  obtain ⟨c,hc,hc'⟩ := Profile.exists_margin_moment hf hη''
  have hvc : v*η^3 < c.moment :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hη.le (by decide)) hv).trans_lt hc'
  obtain ⟨δ,hδ,hδ'⟩ := hc.uniform_left
  let L (V : Profile.Cell G) :=
    (A.tensor (k.T w)).Gain v (fun n => (X n).boxPlus (k.ker w F))
      (k.lowTest w A Y (V.layer t))
      (fun n => v * (η^4 * k.mult * (V.size * (t+M)) * D n))
  suffices hg : L U by
    apply Arith.Bundle.Gain.mono hg
    intro n
    have hu : 0 ≤ U.size * (t+M) :=
      mul_nonneg U.size_nonneg (add_nonneg ht ((F.nonneg 1).trans (hM 1)))
    calc
      _ = k.mult * (v * η^4) * (U.size * (t+M)) * D n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hη''.le hk.mult_pos.le) hu) (hd.nonneg n)
  have h0 : L ⊥ := by
    have e : (⊥ : Profile.Cell G).layer t = 0 := by ext; simp [Profile.Cell.coe_layer]
    unfold L
    simp only [e, hk.lowTest_zero hw, Profile.Cell.size_bot, zero_mul, mul_zero]
    exact .top
  apply Profile.Cell.subdivide (U := U) measurable_id U.compact (fun _ hx => subset_closure hx)
    L h0
  · intro V W _ _ hvw hg hg'
    unfold L at *
    rw [Profile.Cell.layer_sup, hk.lowTest_sup hw, Profile.Cell.size_sup hvw]
    convert hg.inf hg' using 1
    ext; ring
  intro z _
  have hn : Tendsto (fun p : TimeGroup G × TimeGroup G => p.1*p.2⁻¹) (𝓝 (z,z)) (𝓝 1) := by
    simpa using! ((continuous_fst.mul continuous_snd.inv).tendsto (z,z))
  have hscale := (continuous_scale.tendsto (1 : TimeGroup G)).eventually
    (Icc_mem_nhds (a := 1/η) (b := η)
      (by simpa using div_lt_self zero_lt_one hη) (by simpa))
  obtain ⟨s,hs,r,hr,hsr⟩ := mem_nhds_prod_iff.mp (hn.eventually (hδ'.and hscale))
  refine ⟨_, inter_mem hs hr, fun V hV hsub => ?_⟩
  by_cases e : ∃ u, u ∈ V
  · obtain ⟨u,hu⟩ := e
    refine fine hk hw hM ht ha hy hd hη hδ hc.continuous hv hvc u hu ?_ ?_
    · intro u' hu' x hx
      obtain ⟨h1,h2⟩ := hsr (a := (u',u)) ⟨(hsub hu').1,(hsub hu).2⟩
      exact ⟨(h1 x hx).le,h2⟩
    · intro γ hγ a ha haf
      apply hshort γ hγ u (hV hu) ha haf
      · rw [mul_assoc]
        exact le_mul_of_one_le_left (mul_nonneg (scale_pos _).le (by positivity)) hη.le
      · rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right hη' (mul_nonneg (scale_pos _).le (by positivity))
  · have h : V = ⊥ := le_bot_iff.mp (fun u hu => (e ⟨_,hu⟩).elim)
    exact h.symm ▸ h0

private lemma gain_layer_proof (hf : LowerSemicontinuous F.toFun) :
    (A.tensor (k.T w)).Gain F.moment (fun n => (X n).boxPlus (k.ker w F))
      (k.lowTest w A Y (U.layer t))
      (fun n => k.mult * F.moment * (U.size * (t+M)) * D n) := by
  rcases F.moment_nonneg.eq_or_lt with h|h
  · simp only [← h, mul_zero, zero_mul]
    exact (hk.cheap_lowTest hw hy ha _).gain (ha.tensor (hk.source.neutral hw))
  · refine Arith.Bundle.Gain.closed h.le (fun ε hε =>
      ⟨_, _, _, almost hk hw hM ht ha hy hd hf
        (le_max_right (F.moment - ε) 0) (max_lt (sub_lt_self _ hε) h),
        le_max_left .., fun n => ⟨by simpa using hε.le, le_add_of_nonneg_right hε.le⟩⟩)

end KernelSource.Good

lemma SuccessiveAPI.of_input [GermMaskAPI] [Arith.EvalRank]
    (h : ∀ R : Arith, R.Excess) : SuccessiveAPI where
  gain_layer {G} _ _ _ _ _ _ _ _ {R} _ _ _ _ _ hk _ hw _ _ hf hM _ _ ht _ ha _ _ hy _ hd := by
    have := h R
    exact KernelSource.Good.gain_layer_proof hk hw hM ht ha hy hd hf

end OAI.NumberTheory.Langlands.ArithmeticIntersections
