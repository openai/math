module

public import OAI.MathematicalPhysics.NewtonianGravity.NC.NCAlgIterate
public import OAI.MathematicalPhysics.NewtonianGravity.FlowDefs
import OAI.MathematicalPhysics.NewtonianGravity.NC.NCAnalysisCore
import OAI.MathematicalPhysics.NewtonianGravity.NC.Bits
import OAI.MathematicalPhysics.NewtonianGravity.AnalyticBound
import OAI.MathematicalPhysics.NewtonianGravity.Extra
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Add

open Set Metric Filter
open scoped Topology ContDiff OAI.MathematicalPhysics.NewtonianGravity.FastNormed

public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.VF

open NC

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Euler error for a small analytic vector field -/

private theorem mv {f v : ℝ → E} {a C : ℝ}
    (h : ∀ s ∈ Icc a (a+1), HasDerivAt f (v s) s ∧ ‖v s‖ ≤ C)
    (s : ℝ) (hs : s ∈ Icc a (a+1)) :
    dist (f s) (f a) ≤ C := by
  have h0 := (norm_nonneg _).trans (h s hs).2
  rw [dist_eq_norm]
  exact (norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s hs => (h s hs).1.hasDerivWithinAt)
    (fun s hs => (h s (Ico_subset_Icc_self hs)).2)
    s hs).trans (by est [h0, hs.2])

/-- Error after one step from z (a possibly inexact start). -/
private theorem step {x z : E} {v : E → E} {a R d N : ℝ} {f : ℝ → E}
    (hR : 0 < R) (hv : ABound R v x d) (hN : 1 ≤ N) (hd : N*d ≤ R/128)
    (hf : ∀ s ∈ Icc a (a+1), HasDerivAt f (v (f s)) s ∧ dist (f s) x ≤ R/4)
    (hz : dist (f a) z ≤ d) :
    dist (f (a+1)) (z + v z) ≤ dist (f a) z + d/N := by
  have dn := hv.nonneg hR
  have hz' : dist z x ≤ R/2 := by
    refine (dist_triangle _ (f a) _).trans ?_
    rw [dist_comm z]
    est [hz, hR, (hf a ⟨le_rfl, by est⟩).2, dn, hd, hN]
  let g s := f s - (s-a) • v z
  have hg (s) (hs : s ∈ Icc a (a+1)) :
      HasDerivAt g (v (f s) - v z) s ∧ ‖v (f s) - v z‖ ≤ d/N := by
    refine ⟨(hf s hs).1.sub ?_, ?_⟩
    · simpa only [one_smul] using ((hasDerivAt_id' s).sub_const a).smul_const (v z)
    rw [← dist_eq_norm]
    have hs' : dist (f s) x ≤ R/2 := (hf s hs).2.trans (by est [hR])
    apply (hv.lip (by est [hR]) hs' hz').trans
    have near : dist (f s) (f a) ≤ d :=
      mv (fun t ht => ⟨(hf t ht).1, hv.bound _ ((hf t ht).2.trans_lt (by est [hR]))⟩) s hs
    have h := (dist_triangle _ _ _).trans (add_le_add near hz)
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by est [hR]) (by est [hN])]
    est -enrich [h, dn, hd, hR, hN]
  have last := (dist_triangle (g (a+1)) (g a) z).trans
    (add_le_add_left (mv hg _ ⟨by est, le_rfl⟩) _)
  simp only [g, add_sub_cancel_left, one_smul, sub_self, zero_smul, sub_zero] at last
  rw [dist_eq_norm, add_comm z, ← sub_sub, ← dist_eq_norm, add_comm _ (d/N)]
  exact last

private theorem euler_dist {x : E} {v : E → E} {R d : ℝ} {n : ℕ} {f : ℝ → E}
    (hR : 0 < R) (hv : ABound R v x d) (hn : 0 < n) (hd : n*d ≤ R/128)
    (hf : ∀ s ∈ Icc (0 : ℝ) n, HasDerivAt f (v (f s)) s ∧ dist (f s) x ≤ R/4) :
    dist (f n) ((fun z => z + v z)^[n] (f 0)) ≤ d := by
  have dn := hv.nonneg hR
  have h1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have claim (i : ℕ) (hi : i ≤ n) : i * (d / (n : ℝ)) ≤ d := by
    est [h1, (Nat.cast_le (α := ℝ)).mpr hi, dn]
  suffices h : ∀ i : ℕ, i ≤ n →
      dist (f i) ((fun z => z + v z)^[i] (f 0)) ≤ i * (d / (n : ℝ)) from
    (h n le_rfl).trans (claim _ le_rfl)
  intro i hi
  induction i with
  | zero => rw [Nat.cast_zero, zero_mul, Function.iterate_zero_apply, dist_self]
  | succ i ih =>
    have h := ih (Nat.le_of_succ_le hi)
    rw [Nat.cast_succ, Function.iterate_succ_apply', add_mul, one_mul]
    exact (step hR hv h1 hd (fun s hs =>
      hf s ⟨(Nat.cast_nonneg i).trans hs.1,
        hs.2.trans (by rw [← Nat.cast_succ]; exact Nat.cast_le.mpr hi)⟩)
      (h.trans (claim _ (Nat.le_of_succ_le hi)))).trans (add_le_add_left h _)

private def euStep (X : VF E) (t : ℝ) (n : ℕ) (z : E) : E :=
  z + (t / n) • X.vec z

private theorem eventually_euler [CompleteSpace E] (X : VF E)
    {x : E} (hx : x ∈ X.dom) {R M : ℝ} (hR : 0 < R) (hv : ABound R X.vec x M) :
    ∀ᶠ p in 𝓝 ((0 : ℝ), x),
      ball p.2 (R/2) ⊆ ball x R ∧ ∀ n : ℕ, 0 < n →
        ABound (R/2) (fun z => euStep X p.1 n z - z) p.2 (R/128/n) ∧
        dist (X.flow p.1 p.2) ((euStep X p.1 n)^[n] p.2) ≤ R/128/n := by
  have ht := X.zero_mem_times.mpr hx
  have hb : closedBall x (R/4) ∈ 𝓝 (Function.uncurry X.flow (0, x)) := by
    rw [Function.uncurry, X.flow_zero]
    exact closedBall_mem_nhds _ (by est [hR])
  obtain ⟨δ, hδ, hs⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (X.domain_mem_nhds ht) (X.continuousAt_flow ht hb))
  have hm : ContinuousAt (fun p : ℝ × E => |p.1| * M) (0, x) :=
    continuousAt_fst.abs.mul continuousAt_const
  filter_upwards [ball_mem_nhds _ hδ, hm.eventually (gt_mem_nhds (show |(0:ℝ)| * M < R/128 by
    rw [abs_zero, zero_mul]; est [hR]))]
  rintro ⟨t, y⟩ hp (hM : |t| * M < R/128)
  have H (u : ℝ) (hu : |u| ≤ |t|) :
      u ∈ X.times y ∧ dist (X.flow u y) x ≤ R/4 := by
    apply hs (a := (u, y))
    rw [mem_ball, Prod.dist_eq, dist_zero_right] at hp ⊢
    exact lt_of_le_of_lt (max_le_max hu le_rfl) hp
  have hy := (H 0 (by rw [abs_zero]; exact abs_nonneg _)).2
  rw [X.flow_zero] at hy
  have width : dist y x + R/2 ≤ R := by est [hR, hy]
  refine ⟨ball_subset_ball' ((add_comm ..).trans_le width), ?_⟩
  intro n hn
  have hn' := (Nat.cast_pos (α := ℝ)).mpr hn
  let h := t / (n : ℝ)
  have he : n * h = t := mul_div_cancel₀ _ hn'.ne'
  have ha : ABound R (fun z => h • X.vec z) x (R/128/n) := by
    refine ((ABound.const h).smul hv).mono ?_
    unfold h
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hn', div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hM.le hn'.le
  refine ⟨(ha.move width).congr (fun _ _ => add_sub_cancel_left ..), ?_⟩
  let f (s : ℝ) := X.flow (s*h) y
  have hf (s : ℝ) (hs' : s ∈ Icc (0 : ℝ) n) :
      HasDerivAt f (h • X.vec (f s)) s ∧ dist (f s) x ≤ R/4 := by
    have hs'' : |s*h| ≤ |t| := by
      rw [← he, abs_mul, abs_mul, abs_of_nonneg hs'.1, abs_of_pos hn']
      exact mul_le_mul_of_nonneg_right hs'.2 (abs_nonneg _)
    obtain ⟨hdom, hdist⟩ := H _ hs''
    have hder : HasDerivAt (fun s => s*h) h s := by
      simpa only [one_mul] using (hasDerivAt_id' s).mul_const h
    exact ⟨(X.hasDerivAt_flow hdom).scomp (g₁ := fun t => X.flow t y) s hder, hdist⟩
  simpa only [f, he, zero_mul, X.flow_zero] using!
    euler_dist hR ha hn (mul_div_cancel₀ _ hn'.ne').le hf

/-! ### NC on a short arc -/

variable [Coord E] {t : ℝ} {x : E}
open Function (uncurry)

private theorem nc_flow_zero (X : VF E) (hx : x ∈ X.dom)
    (hv : NCAt X.vec x) :
    ∃ s ∈ 𝓝 ((0 : ℝ), x), NCOn (uncurry X.flow) s := by
  have := Coord.finiteDimensional E
  obtain ⟨r, hr, M, _, ha⟩ := exists_aBound hv.analyticAt
  obtain ⟨u, hu, hnu⟩ := hv.nc
  obtain ⟨r', hr', hu'⟩ := Metric.mem_nhds_iff.mp hu
  let R := min r r'
  have hR := lt_min hr hr'
  refine ⟨_, eventually_euler X hx hR (ha.shrink (min_le_left ..)), ?_⟩
  intro α C p hp he
  apply RunsR.of_approx
  intro k
  obtain ⟨b, hb⟩ := (Moderate.const (C := C) (R/128)).guard k
  let n (a : α) := 2^((C.n a + 2)^b)
  have pos (a) : 0 < n a := Nat.two_pow_pos _
  have mag (a) : (n a : ℝ) = C.mag b a := by
    rw [Ctx.mag, ← Nat.cast_ofNat, ← Nat.cast_pow]
  have hn : Runs .nc C n := .two_pow (.base b) (.base b)
  refine ⟨fun a => (euStep X (p a).1 (n a))^[n a] (p a).2, ?_, ?_⟩
  · refine RunsR.iterate_analytic (show 0 < R/2 from half_pos hR) hn hp.snd
      ?_ (fun a => R/128/(n a : ℝ)) ?_
    · have hh : RunsR .nc C (fun a => (p a).1 / n a) :=
        (hp.fst.real_mul (.eps b)).congr
          (.of_forall fun a => by beta_reduce; rw [mag, div_eq_mul_inv]; rfl)
      intro β D q e y hy hy'
      refine hy.add ((hh.lift e).smul (hnu hy ?_))
      exact ((e.tendsto.eventually he).and hy').mono fun _ hz =>
        hu' (ball_subset_ball (min_le_right ..) (hz.1.1 hz.2))
    · refine he.mono fun a h => ⟨(h.2 _ (pos a)).1, ?_⟩
      rw [mul_div_cancel₀ _ (Nat.cast_pos.mpr (pos a)).ne']
      est
  · exact (he.and hb).mono fun a he' =>
      (he'.1.2 _ (pos a)).2.trans (by rw [mag, div_eq_mul_inv]; exact he'.2)

/-! ### Patching -/

theorem ncAt_flow_of_arc (X : VF E) (ht : t ∈ X.times x)
    (hv : ∀ r ∈ uIcc 0 t, NCAt X.vec (X.flow r x)) :
    NCAt (Function.uncurry X.flow) (t, x) := by
  have := Coord.finiteDimensional E
  refine ⟨(X.contDiffAt_flow_of_arc ht fun r hr =>
    (hv r hr).analyticAt.contDiffAt).analyticAt, ?_⟩
  refine X.flow_induction
    (fun t x => ∃ s ∈ 𝓝 (t, x), NCOn (uncurry X.flow) s) ht ?_ ?_
  · intro r hr
    obtain ⟨s, hs, ns⟩ := nc_flow_zero X
      (X.flow_mem (X.uIcc_subset_times ht hr)) (hv r hr)
    exact (eventually_eventually_nhds.mpr hs).mono fun _ hz => ⟨s, hz, ns⟩
  · -- If the first time itself is not NC, split at a nearby NC constant.
    rintro a b y ha hb ⟨s, hs, ns⟩ ⟨u, hu, nu⟩
    have H : ∀ᶠ q in 𝓝 (a, (b + a, y)),
        (q.1, q.2.2) ∈ s ∧
        (q.2.1 - q.1, X.flow q.1 q.2.2) ∈ u ∧
        X.flow (q.2.1 - q.1) (X.flow q.1 q.2.2) = X.flow q.2.1 q.2.2 := by
      have hA : Tendsto (fun q => (q.1, q.2.2)) (𝓝 (a, (b+a, y))) (𝓝 (a, y)) :=
        continuousAt_fst.prodMk_nhds continuousAt_snd.snd
      have hB : Tendsto (fun q => q.2.1 - q.1) (𝓝 (a, (b+a, y))) (𝓝 b) := by
        conv_rhs => rw [← add_sub_cancel_right b a]
        exact continuousAt_snd.fst.sub continuousAt_fst
      have hC := hB.prodMk_nhds ((X.continuousAt_flow ha).tendsto.comp hA)
      filter_upwards [hA hs, hC hu, hA (X.domain_mem_nhds ha),
        hC (X.domain_mem_nhds hb)] with q h₁ h₂ h₃ h₄
      exact ⟨h₁, h₂, by simpa only [sub_add_cancel] using
        (X.flow_add_pair (t := q.1) (s := q.2.1 - q.1) (x := q.2.2) h₃ h₄).2.symm⟩
    rw [nhds_prod_eq] at H
    obtain ⟨v, hv', w, hw, h⟩ := mem_prod_iff.mp H
    obtain ⟨c, hc, hc'⟩ := (dense_ncConst ℝ).inter_nhds_nonempty hv'
    refine ⟨w, hw, ?_⟩
    intro α C p hp hw'
    have he (i : α) (hi : p i ∈ w) := @h (c, p i) ⟨hc', hi⟩
    have hfirst := ns ((hc C).pair hp.snd) (hw'.mono fun i hi => (he i hi).1)
    exact (nu ((hp.fst.sub (hc C)).pair hfirst)
      (hw'.mono fun i hi => (he i hi).2.1)).congr
      (hw'.mono fun i hi => (he i hi).2.2)

theorem ncAt_flow (X : VF E) (hv : ∀ y ∈ X.dom, NCAt X.vec y) (ht : t ∈ X.times x) :
    NCAt (Function.uncurry X.flow) (t, x) :=
  ncAt_flow_of_arc X ht fun _ hr => hv _ (X.flow_mem (X.uIcc_subset_times ht hr))

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [Coord P]

theorem ncAt_flow_param (X : P → VF E) {p : P} (ht : t ∈ (X p).times x)
    (hm : ∀ r ∈ uIcc 0 t, ∀ᶠ z in 𝓝 (p, (X p).flow r x), z.2 ∈ (X z.1).dom)
    (hf : ∀ r ∈ uIcc 0 t, NCAt (fun z : P × E => (X z.1).vec z.2)
      (p, (X p).flow r x)) :
    (∀ᶠ z in 𝓝 (p, t, x), z.2.1 ∈ (X z.1).times z.2.2) ∧
    NCAt (fun z : P × ℝ × E => (X z.1).flow z.2.1 z.2.2) (p, t, x) := by
  have := Coord.finiteDimensional E
  have := Coord.finiteDimensional P
  obtain ⟨he, hc⟩ := contDiffAt_flow_param X (n := ω) (by decide) ht hm
    fun r hr => (hf r hr).analyticAt.contDiffAt
  refine ⟨he, NCAt.of_runsR hc.analyticAt ?_⟩
  have hv (r) (hr : r ∈ uIcc 0 t) :
      NCAt (withParam X).vec (p, (X p).flow r x) := by
    obtain ⟨ha, s, hs, ns⟩ := hf r hr
    exact ⟨analyticAt_const.prod ha, s, hs,
      fun _ _ _ hy hy' => RunsR.zero.pair (ns hy hy')⟩
  have h := withParam_mem_times X ht fun r hr =>
    ofVec_mem (hm r hr) (hv r hr).analyticAt.contDiffAt
  have hflow := (withParam X).ncAt_flow_of_arc h fun r hr => by
    rw [(withParam_flow X ((withParam X).uIcc_subset_times h hr)).2]
    exact hv r hr
  intro α C z hz ht'
  have hz' : Tendsto (fun a => ((z a).2.1, (z a).1, (z a).2.2)) C.l
      (𝓝 (t, p, x)) :=
    ht'.snd_nhds.fst_nhds.prodMk_nhds (ht'.fst_nhds.prodMk_nhds ht'.snd_nhds.snd_nhds)
  exact (hflow.runsR_nc (hz.snd.fst.pair (hz.fst.pair hz.snd.snd)) hz').snd.congr
    ((hz'.eventually ((withParam X).domain_mem_nhds h)).mono
      fun _ ha => congrArg Prod.snd (withParam_flow X ha).2)

end OAI.MathematicalPhysics.NewtonianGravity.VF
