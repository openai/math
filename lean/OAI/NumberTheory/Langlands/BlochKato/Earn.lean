module

import OAI.NumberTheory.Langlands.CAT0Basic
public import OAI.NumberTheory.Langlands.BlochKato.ReplicaUR
public import OAI.NumberTheory.Langlands.UltraRealization.Ultra
import OAI.NumberTheory.Langlands.Concave.MoreauEnvelope
import OAI.NumberTheory.Langlands.UltraRealization.RecoveryTheory
import OAI.NumberTheory.Langlands.BlochKato.Doubling
import OAI.NumberTheory.Langlands.BlochKato.FamilyBasic
import OAI.NumberTheory.Langlands.EntropyGeoMetric
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import Mathlib.Tactic.LinearCombination

/-!
# Replica recovery criterion

It suffices for a replica objective to dominate stages (up to
vanishing Lipschitz error), and have no larger earnings than
the relaxation along the realization. Apply to the free family.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato

open EN Lab _root_.Filter UltraRealization Topology

variable {K : LabelKit} {G : Geo K} {d : PosReal} {A B : Lab K}

section

variable [ReplicaAPI]
  {f : ∀ n, Concave (State G (rep n A))}
  {g : Concave (State (replica d G) A)}

theorem rep_recovery {e : ℕ → ℝ}
    (he : Tendsto e UFrame.omega.f (𝓝 0)) (he0 : ∀ n, 0 ≤ e n)
    (dom : ∀ n, ∀ y ∈ (f n).dom, repEmbed d y ∈ g.dom ∧
      repScale d n ^ 2 * f n y ≤ g (repEmbed d y) + e n * dist (repEmbed d y) 0)
    (earn : ∀ y ∈ g.dom, (y, g y) ∈ Concave.relax ((repUR d G A).earns f 0)) :
    RepRecovers f g := by

  suffices h : ∀ {u x}, RepTo (d := d) (G := G) (A := A) u x → ∀ {t}, 0 < t →
      Tendsto (fun n => repScale d n ^ 2 * (f n).M t (u n)) UFrame.omega.f (𝓝 (g.M t x)) ∧
      RepTo (fun n => (f n).prox t (u n)) (g.prox t x) from
    ⟨fun hx _ ht => (h hx ht).1, fun hx _ ht => (h hx ht).2⟩
  intro u x hx t ht
  let a n := repScale d n ^ 2 * (f n).M t (u n)
  have lo : ∀ c < g.M t x, ∀ᶠ n in UFrame.omega.f, c < a n := by
    intro c hc
    by_contra bad
    refine hc.not_ge ?_
    rw [g.M_eq ht, sub_le_iff_le_add]
    refine Concave.le_of_relax (f := fun y => c + dist x y ^ 2 / (2*t))
      (by fun_prop) ?_ (earn _ (g.prox_mem ht x))
    rintro y r ⟨v, hv, hr⟩
    by_contra! h
    have pen := (((hx.dist (repUR_realizes.mp hv)).pow 2).div_const (2*t)).const_add c
    apply bad
    filter_upwards [hr, pen.eventually (gt_mem_nhds h)] with n hn hp
    have k := (f n).le_M ht (u n) hn.1
    have h' := hp.trans_le hn.2
    simp only [value, repUR_scale, Pi.zero_apply, sub_zero] at h'
    unfold a
    linear_combination h' + (repScale d n ^ 2) * k

  let b n := repEmbed d (u n)
  let gap n := dist (g.prox t (b n)) (repEmbed d ((f n).prox t (u n)))
  let c n := g.M t (b n) + e n * dist (g.prox t (b n)) 0 + t * e n ^ 2
  have hp := ((g.lipschitz_prox ht).continuous.tendsto _).comp hx.tendsto
  have hc : Tendsto c UFrame.omega.f (𝓝 (g.M t x)) := by
    simpa using ((((g.continuous_M ht).tendsto _).comp hx.tendsto).add
      (he.mul (hp.dist (tendsto_const_nhds (x := 0))))).add ((he.pow 2).const_mul t)
  have hi n : a n + gap n ^ 2 / (4*t) ≤ c n := by
    obtain ⟨hy, hy'⟩ := dom _ _ ((f n).prox_mem ht (u n))
    have h := g.gap ht (repEmbed d (u n)) hy
    rw [dist_repEmbed] at h
    have herr := mul_le_mul_of_nonneg_left
      (dist_triangle_left (repEmbed d ((f n).prox t (u n))) 0 (g.prox t (b n))) (he0 n)
    unfold a c
    rw [(f n).M_eq ht]
    have hsq : 0 ≤ (gap n - 2*t*e n)^2 / (4*t) := by positivity
    unfold gap b at *
    linear_combination (norm := (field_simp; first | exact le_rfl | exact le_of_eq (by ring)))
      h + hy' + herr + hsq

  have ha : Tendsto a UFrame.omega.f (𝓝 (g.M t x)) := by
    refine tendsto_order.2 ⟨lo, fun r hr => ?_⟩
    filter_upwards [hc.eventually (gt_mem_nhds hr)] with n hn
    exact lt_of_le_of_lt ((le_add_of_nonneg_right (by positivity)).trans (hi n)) hn
  refine ⟨ha, hp.congr_dist ?_⟩
  change Tendsto gap _ _
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have heps : g.M t x - g.M t x < ε ^ 2 / (4*t) := by rw [sub_self]; positivity
  filter_upwards [(hc.sub ha).eventually (gt_mem_nhds heps)] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (show 0 ≤ gap n from dist_nonneg)]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le
    ((div_lt_div_iff_of_pos_right (by positivity : 0 < 4*t)).mp
      ((le_sub_iff_add_le'.mpr (hi n)).trans_lt hn))

theorem RepRecovers.upper (h : RepRecovers f g)
    {u x} (hx : RepTo u x) {a : ℕ → ℝ} {c}
    (ha : Tendsto a UFrame.omega.f (𝓝 c))
    (hk : ∀ᶠ n in UFrame.omega.f, u n ∈ (f n).dom ∧ a n ≤ repScale d n ^ 2 * f n (u n)) :
    x ∈ g.dom ∧ c ≤ g x := by
  apply h.ur.upper (repUR_realizes.mpr hx) ha
  simpa only [value, repUR_scale, Pi.zero_apply, sub_zero]

theorem RepRecovers.lift (h : RepRecovers f g)
    {x} (hx : x ∈ g.dom) :
    ∃ u, RepTo u x ∧ (∀ᶠ n in UFrame.omega.f, u n ∈ (f n).dom) ∧
      Tendsto (fun n => repScale d n ^ 2 * f n (u n)) UFrame.omega.f (𝓝 (g x)) := by
  obtain ⟨u, hu⟩ := h.ur.exists_lift hx
  refine ⟨u, repUR_realizes.mp hu.1, hu.mem, ?_⟩
  simpa only [value, repUR_scale, Pi.zero_apply, sub_zero] using hu.tendsto

end

namespace Family.Law

variable [IsCone G] {f : Family G} (h : f.Law)
include h

theorem superadd {x : State G A} {y : State G B} (hx : x ∈ (f A).dom) (hy : y ∈ (f B).dom) :
    x ⊗ₑ y ∈ (f (A.prod B)).dom ∧ f A x + f B y ≤ f (A.prod B) (x ⊗ₑ y) := by
  obtain ⟨hu, hu'⟩ := h.pad B hx
  obtain ⟨hv, hv'⟩ := h.map_push (.swap B A) (h.pad A hy).1
  rw [push_swap] at hv hv'
  have lo : (0 : ℝ) ≤ 1/2 := by norm_num
  have hi : (1 : ℝ)/2 ≤ 1 := by norm_num
  have hp := (f _).concave.1 hu hv lo hi
  have hp' := (f _).concave.2 hu hv lo hi
  have e : interp x 0 (1/2) = dilate (1/2) x := by
    conv_lhs => rw [show (1 : ℝ)/2 = 1 - 1/2 by norm_num, interp_one_sub]
    exact interp_zero_left x lo hi
  rw [interp_tens, e, interp_zero_left y lo hi, ← dilate_tens] at hp hp'
  have hc := h.map_dilate hp (show (0 : ℝ) ≤ 2 by norm_num)
  rw [dilate_dilate _ (by norm_num) lo, show 2*(1/2 : ℝ) = 1 by norm_num, one_dilate] at hc
  exact ⟨hc.1, by linarith [hc.2, (h.pad A hy).2]⟩

theorem further (d : PosReal) {n} {x : State G (rep n A)} (hx : x ∈ (f _).dom) :
    ∀ᶠ m in UFrame.omega.f, repFurther x m ∈ (f _).dom ∧
      repScale d n ^ 2 * f _ x ≤ repScale d m ^ 2 * f _ (repFurther x m) := by
  filter_upwards [UFrame.omega_le_atTop (eventually_ge_atTop n)] with m hm
  induction m, hm using Nat.le_induction with
  | base => rw [repFurther_self]; exact ⟨hx, le_rfl⟩
  | succ m hm ih =>
    rw [repFurther_succ _ hm, repScale_succ_sq]
    have hk := h.superadd ih.1 ih.1
    refine ⟨hk.1, ih.2.trans ?_⟩
    exact (le_of_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left hk.2 (by positivity : 0 ≤ repScale d m ^ 2 / 2))

variable [ReplicaAPI]

theorem dominates {g} (hr : RepRecovers (d := d) (fun n => f (rep n A)) g)
    {n} {x : State G (rep n A)} (hx : x ∈ (f _).dom) :
    repEmbed d x ∈ g.dom ∧ repScale d n ^ 2 * f _ x ≤ g (repEmbed d x) :=
  hr.upper (repTo_further d x) tendsto_const_nhds (h.further d hx)

theorem recovers (d : PosReal) (A : Lab K) :
    RepRecovers (fun n => f (rep n A)) (f.repl d A) := by
  let j n := f (rep n A)
  let R := repUR d G A
  have ht : R.Tame 0 j 0 := by
    refine ⟨_, repUR_realizes.mpr (repTo_zero ..), controls_of_ceiling (B := 0) ?_⟩
    unfold j
    simp only [value, h.zero, Pi.zero_apply, mul_zero, sub_zero, neg_zero]
    exact Eventually.of_forall fun n => ⟨h.zero_mem _, le_rfl,
      fun _ hy => mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (h.nonpos hy)⟩
  apply Concave.pickAt_spec
  refine ⟨R.ultra 0 j 0, ultra_mem, rep_recovery (e := fun _ => 0)
    tendsto_const_nhds (fun _ => le_rfl) ?_ (fun y hy => ht.canClose.spec.mpr ⟨hy, le_rfl⟩)⟩
  intro n y hy
  rw [zero_mul, add_zero]
  refine ht.canClose.earn ⟨_, repUR_realizes.mpr (repTo_further d y), ?_⟩
  simpa only [R, j, value, repUR_scale, Pi.zero_apply, sub_zero] using h.further d hy

variable {g : Family (replica d G)}
variable (hr : ∀ A, RepRecovers (fun n => f (rep n A)) (g A))

include hr

omit [IsCone G] in
private theorem np {x} (hx : x ∈ (g A).dom) : g A x ≤ 0 := by
  obtain ⟨u, _, hm, hl⟩ := (hr A).lift hx
  exact le_of_tendsto hl (hm.mono fun _ hu =>
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (h.nonpos hu))

omit [IsCone G] in
private theorem push_le (e : Gate A B) {x} (hx : x ∈ (g A).dom) :
    push e x ∈ (g B).dom ∧ g A x ≤ g B (push e x) := by
  obtain ⟨u, hu, hm, hl⟩ := (hr A).lift hx
  apply (hr B).upper (hu.push e) hl
  filter_upwards [hm] with n hn
  have k := h.map_push ((rep n).gate e) hn
  exact ⟨k.1, by rw [k.2]⟩

private theorem dilate_le {x} (hx : x ∈ (g A).dom) {r} (h0 : 0 ≤ r) :
    dilate r x ∈ (g A).dom ∧ r * g A x ≤ g A (dilate r x) := by
  obtain ⟨u, hu, hm, hl⟩ := (hr A).lift hx
  apply (hr A).upper (hu.dilate tendsto_const_nhds) (hl.const_mul r)
  filter_upwards [hm] with n hn
  have k := h.map_dilate hn h0
  exact ⟨k.1, by rw [k.2, mul_left_comm]⟩

theorem replicates : f.Replicates g where
  stageLaw := h
  recovers := hr
  law := {
    nonpos := h.np hr
    anchor A t := by
      obtain ⟨hx, hk⟩ := h.anchor (rep 0 A) t
      have k := h.dominates (hr A) hx
      rw [repEmbed_anchor, hk, mul_zero] at k
      exact ⟨k.1, le_antisymm (h.np hr k.1) k.2⟩
    map_push e _ hx := by
      have k := h.push_le hr e hx
      have k' := h.push_le hr e.symm k.1
      rw [push_symm_push] at k'
      exact ⟨k.1, le_antisymm k'.2 k.2⟩
    map_dilate := by
      intro A x r hx h0
      have k := h.dilate_le hr hx h0
      refine ⟨k.1, le_antisymm ?_ k.2⟩
      rcases h0.eq_or_lt with rfl|hpos
      · rw [zero_mul]
        exact h.np hr k.1
      have k' := h.dilate_le hr k.1 (inv_nonneg.mpr h0)
      rw [dilate_dilate _ (inv_nonneg.mpr h0) h0, inv_mul_cancel₀ hpos.ne', one_dilate] at k'
      exact (inv_mul_le_iff₀ hpos).mp k'.2

    pad := by
      intro A B x hx
      obtain ⟨u, hu, hm, hl⟩ := (hr A).lift hx
      apply (hr _).upper (hu.tens (repTo_zero ..)) hl
      filter_upwards [hm] with n hn
      have k := h.pad (rep n B) hn
      have k' := h.map_push ((rep n).mul A B) k.1
      exact ⟨k'.1, mul_le_mul_of_nonneg_left (k.2.trans_eq k'.2.symm) (sq_nonneg _)⟩
  }

omit hr in
theorem replicated (d : PosReal) : f.Replicates (f.repl d) :=
  h.replicates (h.recovers d)

end Family.Law
end OAI.NumberTheory.Langlands.BlochKato
