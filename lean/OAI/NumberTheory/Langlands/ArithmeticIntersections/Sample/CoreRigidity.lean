module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.KernelCore
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermExactAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SampleHorizon
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.PayBasic

/-!
# Rigidity of core families

Compare a pair to the same low shifts, using matching at a germ.
Return at any target with any given base ultrafilter is key.
Also proves asymptotic infimum incidence with an ordinary cut.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample

open Filter TimeGroup
open scoped Topology

private lemma abs4 {M : Type*} [PseudoMetricSpace M] (a b c d : M) :
    |dist a b - dist c d| ≤ dist a c + dist b d := by
  apply (abs_sub_le _ (dist c b) _).trans (add_le_add (abs_dist_sub_le ..) ?_)
  rw [dist_comm c b, dist_comm c d]
  exact abs_dist_sub_le ..

variable [GermExactAPI] {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  {R : Arith} {P : PrimePlaces R}
  {s : Sample P G} {m : ℝ} (hs : s.Valid m)
  {A : R.Bundle} {F H : TimeGroup G → A.Cut}

include hs

private lemma dist_base (hF : s.IsCoreFamily A F) (hH : s.IsCoreFamily A H)
    (u : Ultrafilter ℝ) (hu : u.toFilter ≤ atTop) (z : TimeGroup G) :
    Tendsto (fun n => dist (F (tauBack n)) (H (tauBack n))) u.toFilter (𝓝 (dist (F z) (H z))) := by
  obtain ⟨γ,rfl,hsel,he⟩ := hs.toIsHorizon.exists_return u hu z
  have hg := hsel.good hs.places
  let X (n : ℝ) := F (tauBack n)
  let Y (n : ℝ) := H (tauBack n)
  let l := γ.lim fun i => dist (X i.1) (Y i.1)
  have hx : A.Cheap X := by simpa only [one_mul] using hF.cheap 1
  have hy : A.Cheap Y := by simpa only [one_mul] using hH.cheap 1
  have hl : l = dist (F z) (H z) := by
    apply eq_of_abs_sub_le_all
    intro ε hε
    obtain ⟨c,hc,hf⟩ := hF.matching (ε/2) (half_pos hε)
    obtain ⟨d,hd,hh⟩ := hH.matching (ε/2) (half_pos hε)
    let b := min (c * scale z) (d * scale z)
    have hb : 0 < b := lt_min (mul_pos hc (scale_pos _)) (mul_pos hd (scale_pos _))
    specialize hf z γ hsel hb (min_le_left ..)
    specialize hh z γ hsel hb (min_le_right ..)
    rw [γ.distance_eq, he, mul_inv_cancel] at hf hh
    simp only [one_mul] at hf hh
    have h := abs4 (γ.bar A b (fun _ => F z)) (γ.bar A b (fun _ => H z))
      (γ.bar A b X) (γ.bar A b Y) |>.trans (add_le_add hf hh)
    rw [hg.dist_bar b (hF.visible z) (hH.visible z), hg.dist_cheap b hF.neutral hx hy,
      max_eq_left hb.le, ← mul_sub, abs_mul, abs_of_pos hb, ← mul_add, add_halves] at h
    rw [abs_sub_comm]
    exact le_of_mul_le_mul_left h hb
  rw [← hl]
  exact tendsto_map'_iff.mpr (γ.tendsto_rdist ..)

lemma rigid_dist (hF : s.IsCoreFamily A F) (hH : s.IsCoreFamily A H)
    (z : TimeGroup G) : dist (F z) (H z) = dist (F 1) (H 1) :=
  tendsto_nhds_unique (dist_base hs hF hH _ (Ultrafilter.of_le _) z)
    (dist_base hs hF hH _ (Ultrafilter.of_le _) _)

lemma rigid_shift (hF : s.IsCoreFamily A F) (x y z : TimeGroup G) :
    dist (F (x*z)) (F (y*z)) = dist (F x) (F y) := by
  simpa only [mul_one] using rigid_dist hs (hF.translate x) (hF.translate y) z

lemma rigid_eq (hF : s.IsCoreFamily A F) (hH : s.IsCoreFamily A H)
    (he : F 1 = H 1) (z : TimeGroup G) : F z = H z := by
  rw [← dist_eq_zero, rigid_dist hs hF hH, he, dist_self]

lemma rigid_act (hF : s.IsCoreFamily A F) {X : A.Cut} (he : F 1 = X)
    (z : TimeGroup G) : F z = s.act A z X := by
  have hx : s.Core A X := ⟨_, hF, he⟩
  exact rigid_eq hs hF hx.family (he.trans hx.act_one.symm) z

private lemma eventually_gap_ray (hF : s.IsCoreFamily A F) {Y : A.Cut} (hy : A.Visible Y)
    (z y : TimeGroup G) {a : ℝ} (ha : a < gap (F z) Y) :
    ∀ᶠ n in atTop, a < gap (F (y * tauBack n)) Y := by
  apply mem_iff_ultrafilter.mpr
  intro u hu
  obtain ⟨γ,rfl,hsel,he⟩ := hs.toIsHorizon.exists_return u hu (y⁻¹ * z)
  have hg := hsel.good hs.places
  obtain ⟨c,hc,hf⟩ := hF.matching ((gap (F z) Y - a)/2) (by linarith)
  let b := c * scale z
  have hb : 0 < b := mul_pos hc (scale_pos _)
  specialize hf z γ hsel hb le_rfl
  rw [γ.distance_eq, he, mul_inv_rev, inv_inv, mul_inv_cancel_left] at hf
  let X (n : ℝ) := F (y * tauBack n)
  have ht : gap (F z) Y ≤ (gap (F z) Y - a)/2 + γ.lim fun i => gap (X i.1) Y := by
    have h := gap_triangle (γ.bar A b (fun _ => F z)) (γ.bar A b X) (γ.bar A b (fun _ => Y))
    rw [hg.gap_bar b (hF.visible z) hy] at h
    have h' := h.trans (add_le_add
      ((gap_le_rdist ..).trans hf) (hg.gap_bar_le ..))
    rw [max_eq_left hb.le, ← mul_add] at h'
    exact le_of_mul_le_mul_left h' hb
  have hlt : a < γ.lim (fun i => gap (X i.1) Y) := by linarith
  exact (γ.tendsto_gap ..).eventually (lt_mem_nhds hlt)

lemma eventually_gap (hF : s.IsCoreFamily A F) {Y : A.Cut} (hy : A.Visible Y)
    (z : TimeGroup G) {a : ℝ} (ha : a < gap (F z) Y) :
    ∀ᶠ w in comap scale (𝓝 0), a < gap (F w) Y := by
  obtain ⟨a',haa',ha'⟩ := exists_between ha
  apply mem_iff_ultrafilter.mpr
  intro u hu
  change ∀ᶠ w in u.toFilter, a < gap (F w) Y
  let x (w : TimeGroup G) : TimeGroup G := (1, w.2)
  let n (w : TimeGroup G) := -w.1.toAdd
  have hn : Tendsto n u.toFilter atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [(tendsto_iff_comap.mpr hu).eventually (gt_mem_nhds (Real.exp_pos (-b)))]
      with w hw
    exact le_neg.mpr (Real.exp_lt_exp.mp hw).le
  let y : TimeGroup G := (1, (u.map Prod.snd).lim)
  have hx : Tendsto x u.toFilter (𝓝 y) := tendsto_const_nhds.prodMk_nhds (u.map Prod.snd).le_nhds_lim
  filter_upwards [hn.eventually (eventually_gap_ray hs hF hy z y ha'),
    ((hF.continuous.tendsto _).comp hx).eventually (Metric.ball_mem_nhds _ (sub_pos.mpr haa'))]
    with w hw hw'
  have hd : dist (F (y * tauBack (n w))) (F w) < a'-a := by
    have e : x w * tauBack (n w) = w := by ext <;> simp [x, n]
    change dist (F (x w)) (F y) < a'-a at hw'
    rw [dist_comm, ← rigid_shift hs hF y (x w) (tauBack (n w)), e] at hw'
    exact hw'
  have hg : gap (F (y * tauBack (n w))) (F w) < a'-a := (gap_le_rdist ..).trans_lt hd
  linarith only [hg, hw, gap_triangle (F (y * tauBack (n w))) (F w) Y]

lemma tendsto_rk_inf_core (hF : s.IsCoreFamily A F) (hr : ∀ z, rk (F z) = rk (F 1))
    {Y : A.Cut} (hy : A.Visible Y) :
    Tendsto (fun z => rk (F z ⊓ Y)) (comap scale (𝓝 0)) (𝓝 (⨅ z, rk (F z ⊓ Y))) := by
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun z =>
    ha.trans_le (ciInf_le ⟨rk (⊥ : A.Cut), by rintro _ ⟨_,rfl⟩; exact rk_mono bot_le⟩ z), ?_⟩
  intro a ha
  obtain ⟨z, hz⟩ := exists_lt_of_ciInf_lt ha
  have hg : rk (F 1) - a < gap (F z) Y := by
    rw [gap, hr z, sub_lt_sub_iff_left]
    exact hz
  filter_upwards [eventually_gap hs hF hy z hg] with w hw
  rw [gap, hr w, sub_lt_sub_iff_left] at hw
  exact hw

omit [T2Space G] in
lemma matching_uniform
    (h : ∀ ε > (0 : ℝ), ∃ F', s.Matching A F' ∧ ∀ z, dist (F z) (F' z) ≤ ε) :
    s.Matching A F := by
  intro ε hε
  obtain ⟨F', hm, hd⟩ := h (ε/3) (by positivity)
  obtain ⟨c,hc,hc'⟩ := hm (ε/3) (by positivity)
  refine ⟨c,hc, fun z γ hsel b hb hle => ?_⟩
  specialize hc' z γ hsel hb hle
  rw [γ.distance_eq] at hc' ⊢
  have hd' (w : ℝ → TimeGroup G) :
      dist (γ.bar A b (fun n => F (w n))) (γ.bar A b (fun n => F' (w n))) ≤ b * (ε/3) := by
    apply ((hsel.good hs.places).dist_bar_le ..).trans
    rw [max_eq_left hb.le]
    exact mul_le_mul_of_nonneg_left
      (le_of_tendsto (γ.tendsto_rdist ..) (.of_forall fun _ => hd _)) hb.le
  let w (n : ℝ) := z * (γ.theta s)⁻¹ * tauBack n
  have he := abs4 (γ.bar A b (fun _ => F z)) (γ.bar A b (fun n => F (w n))) _ _
    |>.trans (add_le_add (hd' (fun _ => z)) (hd' w))
  linarith only [le_trans (le_abs_self _) he, hc']

lemma isClosed_core [Arith.Coherent R] (A : R.Bundle) : IsClosed {X | s.Core A X} := by
  apply IsSeqClosed.isClosed
  intro U X hu hx
  change ∀ n, s.Core A (U n) at hu
  let F n z := s.act A z (U n)
  have hF (n) : s.IsCoreFamily A (F n) := (hu n).family
  have h1 (n) : F n 1 = U n := (hu n).act_one
  have hd (n k z) : dist (F n z) (F k z) = dist (U n) (U k) := by
    rw [rigid_dist hs (hF n) (hF k), h1, h1]
  have hc (z) : CauchySeq (fun n => F n z) := by
    rw [Metric.cauchySeq_iff]
    simp_rw [hd]
    exact Metric.cauchySeq_iff.mp hx.cauchySeq
  choose H hH using fun z => cauchySeq_tendsto_of_complete (hc z)
  have him (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∀ z, dist (H z) (F n z) < ε := by
    filter_upwards [(tendsto_const_nhds (x := X) |>.dist hx).eventually
      (gt_mem_nhds ((dist_self X).symm ▸ hε))] with n hn
    intro z
    have : dist (H z) (F n z) = dist X (U n) :=
      tendsto_nhds_unique ((hH z).dist tendsto_const_nhds)
        ((hx.dist tendsto_const_nhds).congr fun k => (hd k n z).symm)
    exact this.trans_lt hn
  refine ⟨H, ?_, tendsto_nhds_unique (hH 1) (hx.congr fun n => (h1 n).symm)⟩
  exact {
    neutral := (hF 0).neutral
    visible := fun z => isClosed_closure.mem_of_tendsto (hH z)
      (.of_forall fun n => (hF n).visible z)
    continuous := (Metric.tendstoUniformly_iff.mpr him).continuous
      (Frequently.of_forall fun n => (hF n).continuous)
    cheap := fun z => Arith.Bundle.Pays.closed (by
      intro ε hε
      obtain ⟨n,hn⟩ := (him ε hε).exists
      exact ⟨_, _, (hF n).cheap z, .of_forall fun _ => ⟨(hn _).le, sub_nonpos.mpr hε.le⟩⟩)
    matching := matching_uniform hs (by
      intro ε hε
      obtain ⟨n,hn⟩ := (him ε hε).exists
      exact ⟨_, (hF n).matching, fun _ => (hn _).le⟩)
  }

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample
