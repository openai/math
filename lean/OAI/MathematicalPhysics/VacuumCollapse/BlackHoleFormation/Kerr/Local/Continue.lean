module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Local.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.EvolutionAPI

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanBridgeAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.Evo
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Propagation.PropagateGeometry

/-!
# Uniqueness and reduction to a fixed-driver endpoint problem
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Local

set_option autoImplicit false
noncomputable section

open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Filter _root_.Set SmoothBranching.PDE
open scoped Topology _root_.ContDiff
open scoped _root_.Matrix Matrix.Norms.Elementwise
open SmoothBranching.CEFE
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

/-!
## Wall: Safety is open and implies past stepping.
-/

section Wall

variable {a r : ℝ} {z : V 4} {m : Mat 4 4}

public lemma cd_vel (hz : x z < 2) : ContDiffAt ℝ ∞ vel z :=
  (Thread.contDiffAt_X hz).sp

public lemma lift_vel (z) : tx 1 (vel z) = Thread.X z :=
  tx_sp (Thread.X z)

public lemma join_vel (z) : join 1 (vel z) = Thread.X z := by
  rw [join_eq_tx, lift_vel]

private lemma eventually_if {P Q : V 4 × Mat 4 4 → Prop}
    (hp : IsClosed {w | P w})
    (h : P (z, m) → ∀ᶠ w in 𝓝 (z, m), Q w) :
    ∀ᶠ w in 𝓝 (z, m), P w → Q w := by
  by_cases b : P (z, m)
  · exact (h b).mono fun _ g _ => g
  · filter_upwards [hp.isOpen_compl.mem_nhds b] with _ g h using (g h).elim

public lemma Safe.eventually (h : Safe a r z m) (hz : x z < 2) :
    ∀ᶠ w in 𝓝 (z, m), Safe a r w.1 w.2 := by
  let l := 𝓝 (z, m)
  have M : Tendsto Prod.snd l (𝓝 m) := continuous_snd.continuousAt
  have Z : Tendsto Prod.fst l (𝓝 z) := continuous_fst.continuousAt
  have X := M.matrix_mulVec ((Thread.contDiffAt_X (n := ∞) hz).continuousAt.tendsto.comp Z)
  have th : ∀ᶠ w in l, CEFE.Thread w.2 (vel w.1) := by
    have t := h.thread.time
    rw [join_vel] at t
    filter_upwards [M.eventually h.thread.toTimeFrame.eventually,
      X (isOpen_timelike.mem_nhds t)] with w hm hx
    exact ⟨hm, by rw [join_vel]; exact hx⟩
  have c := continuous_x.comp (continuous_fst (Y := Mat 4 4))
  have cd : ContinuousAt dx z := continuousAt_pi.mpr fun i =>
    ((contDiffAt_x hz).pd (m := 0) i le_rfl).continuousAt
  have D := cd.tendsto.comp Z
  have Mi := M.matrix_inv h.thread.det
  have i : ∀ᶠ w in l, x w.1 = a → timelike (dx w.1 ᵥ* w.2⁻¹) := by
    refine eventually_if (isClosed_eq c continuous_const) fun hza => ?_
    exact (D.matrix_vecMul Mi) (isOpen_timelike.mem_nhds (h.inner hza))
  have o : ∀ᶠ w in l, x w.1 ≤ r → timelike ((x w.1 • dt - dx w.1) ᵥ* w.2⁻¹) := by
    refine eventually_if (isClosed_le c continuous_const) fun hzr => ?_
    exact ((((c.tendsto _).smul tendsto_const_nhds).sub D).matrix_vecMul Mi)
      (isOpen_timelike.mem_nhds (h.outer hzr))
  filter_upwards [th, i, o] with w t i o using ⟨t, i, o⟩

private lemma out {v p : V 4} (ht : TimeFrame m)
    (hv : (Cone.ofSlice (pull (eta 4) m)).time v)
    (hp : timelike (p ᵥ* m⁻¹)) : 0 < p ⬝ᵥ v := by
  have h := (ht.temporal_iff _).mpr hp
  rw [Matrix.mulVec_transpose, Matrix.vecMul_vecMul,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ht.det), Matrix.vecMul_one] at h
  have g := ht.sliced.good
  exact h v (g.causal_of_time hv) (g.ne_zero hv)

private lemma cross {f g : ℝ → ℝ} {b c}
    (hf : HasDerivAt f b 0) (hg : HasDerivAt g c 0)
    (h : f 0 ≤ g 0) (lt : f 0 = g 0 → b < c) :
    ∀ᶠ t in 𝓝[>] 0, f t ≤ g t := by
  rcases h.eq_or_lt with e|l
  · filter_upwards [eventually_mem_nhdsWithin,
      (hf.tendsto_slope.eventually_lt hg.tendsto_slope (lt e)).filter_mono
        (nhdsGT_le_nhdsNE _)] with t ht hl
    rw [slope_def_field, slope_def_field, sub_zero, e,
      div_lt_div_iff_of_pos_right ht, sub_lt_sub_iff_right] at hl
    exact hl.le
  · filter_upwards [(hf.continuousAt.tendsto.eventually_lt hg.continuousAt l).filter_mono
      nhdsWithin_le_nhds] with t ht using ht.le

public lemma Fits.step {u T} (h : Fits a r u T) {M : V 4 → Mat 4 4}
    (hz : z ∈ u.dom T) (safe : Safe a r z (M z)) (pos : 0 < z 0) :
    PDE.PastStep (fun y => pull (eta 4) (M y)) (u.dom T) z := by
  intro v vt vg
  have hv : (Cone.ofSlice (pull (eta 4) (M z))).time v := ⟨vg, vt⟩
  let line (s : ℝ) := z - s • v
  have e : line 0 = z := by simp [line]
  have d : HasDerivAt line (-v) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_sub z
  have d0 : HasDerivAt (fun s => line s 0) (-v 0) 0 :=
    (hasDerivAt_pi.mp d) 0
  have dX : HasDerivAt (fun s => x (line s)) (-(dx z ⬝ᵥ v)) 0 := by
    have df : DifferentiableAt ℝ x (line 0) := by
      rw [e]; exact differentiableAt_x (h.good.x_lt hz)
    have g := df.hasFDerivAt.comp_hasDerivAt _ d
    rw [e, map_neg, fderiv_apply_eq_sum_pd] at g
    rw [dotProduct_comm]
    exact g
  have db := (u.hasDerivAt_b _).comp _ d0
  have hi : ∀ᶠ s in 𝓝[>] (0 : ℝ), x (line s) ≤ u.a := by
    refine cross dX (hasDerivAt_const _ _) (by simpa [e] using hz.2.2) fun eq => ?_
    rw [e, h.inner] at eq
    exact neg_neg_of_pos (out safe.thread.toTimeFrame hv (safe.inner eq))
  have ho : ∀ᶠ s in 𝓝[>] (0 : ℝ), u.b (line s 0) ≤ x (line s) := by
    refine cross db dX (by simpa [e] using hz.2.1) fun eq => ?_
    rw [e] at eq
    have xr : x z ≤ r := eq ▸ (h.good.b_mono hz.1.2).trans h.outer
    have o := out safe.thread.toTimeFrame hv (safe.outer xr)
    rw [sub_dotProduct, smul_dotProduct, dt, single_dotProduct, one_mul,
      smul_eq_mul, sub_pos] at o
    rw [e, eq, mul_neg]
    exact neg_lt_neg o
  have hp : 0 < line 0 0 := by rwa [e]
  filter_upwards [hi, ho, (d0.continuousAt.eventually_const_lt hp).filter_mono nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin] with s i o t hs
  exact ⟨⟨t.le, (sub_le_self _ (mul_pos hs vt).le).trans hz.1.2⟩, o, i⟩

end Wall

/-!
## Step: Three facts about past stepping

* Robust thickening of dependence through a slab, reformulated
  from `Propagation.stable`.
* Local dependence relative to the future part of a slab.
* A Baire trick: past stepability in a closed set implies one
  is approached from its interior.
-/

section Step

variable {g : V 4 → Mat 4 4} {K : Set (V 4)} {s : ℝ}

lemma past_dense {x : V 4} (hK : IsClosed K) (hs : Sliced (g x))
    (h : PastStep g K x) :
    x ∈ closure (interior K ∩ {z | z 0 < x 0}) := by
  obtain ⟨r, -, hr, t⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let e (n : ℕ) : V 4 ≃ₜ V 4 :=
    (Homeomorph.smulOfNeZero (r n) (hr n).ne').trans (Homeomorph.subLeft x)
  have dense : Dense (frontier K)ᶜ := by
    rw [dense_iff_closure_eq, closure_compl, interior_frontier hK, compl_empty]
  have d : Dense (⋂ n, e n ⁻¹' (frontier K)ᶜ) :=
    dense_iInter_of_isOpen_nat
      (fun n => isClosed_frontier.isOpen_compl.preimage (e n).continuous)
      (fun n => dense.preimage (e n).isOpenMap)
  obtain ⟨v, hv, he⟩ := d.inter_open_nonempty _ hs.good.isOpen_time ⟨_, hs.sliceNormal_time⟩
  have t' : Tendsto (fun n => e n v) atTop (𝓝 x) := by
    change Tendsto (fun n => x - r n • v) _ _
    simpa using (tendsto_const_nhds (x := x)).sub (t.smul (tendsto_const_nhds (x := v)))
  apply mem_closure_of_tendsto t'
  have b := h v hv.2 hv.1
  filter_upwards [(tendsto_nhdsWithin_iff.mpr ⟨t, .of_forall hr⟩).eventually b] with n hn
  exact ⟨by_contradiction fun hm => mem_iInter.mp he n ⟨subset_closure hn, hm⟩,
    sub_lt_self _ (mul_pos (hr n) hv.2)⟩

lemma germ_dep {x : V 4} (hx : x 0 = 0)
    (hK : IsClosed K) (forward : ∀ y ∈ K, 0 ≤ y 0)
    (step : ∀ y ∈ K, 0 < y 0 → PastStep g K y)
    (cont : ContinuousAt g x)
    (hs : ∀ᶠ y in 𝓝 x, Sliced (g y))
    (U) (hU : U ∈ 𝓝 x) :
    ∃ L ∈ 𝓝[K] x, L ⊆ K ∩ U ∧ Depends g L {y | y 0 = 0} := by
  obtain ⟨D, hD, sub, hd⟩ := Propagation.germ cont hs.self_of_nhds (inter_mem hU hs)
  rw [hx] at hd
  refine ⟨K ∩ D, inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds hD),
    fun y hy => ⟨hy.1, (sub hy.2).1⟩, fun y hy => ?_⟩
  obtain ⟨L, hL, hm, s, a, ha, h⟩ := Propagation.oriented_piece hd hy.2
  refine ⟨K ∩ L, hL.inter_left hK, ⟨hy.1, hm⟩, inter_subset_inter_right K s,
    0, fun z hz => ?_⟩
  rcases (forward z hz.1).eq_or_lt with e|pos
  · exact .inr e.symm
  rcases (abs_eq zero_le_one).mp ha with rfl|rfl
  · obtain ⟨p, hp, max⟩ := hL.exists_isMaxOn ⟨_, hm⟩ (continuous_apply 0).continuousOn
    have hp0 : 0 < p 0 := pos.trans_le (max hz.2)
    have hs : Sliced (g p) := (sub (s hp)).2
    have hl := Propagation.step_pos.mp ((h p hp).resolve_right hp0.ne')
    have ht := hs.sliceNormal_time
    obtain ⟨t, ht0, hin⟩ := (eventually_mem_nhdsWithin.and (hl _ ht.2 ht.1)).exists
    exact False.elim ((max hin).not_gt (lt_add_of_pos_right _ (mul_pos ht0 ht.2)))
  · have hl := (h z hz.2).resolve_right pos.ne'
    exact .inl (.inl ⟨pos, (step z hz.1 pos).inter (Propagation.step_neg.mp hl)⟩)

lemma widen_step (hK : IsCompact K)
    (hs : ∀ x ∈ K, Sliced (g x))
    (cd : ∀ x ∈ K, ContDiffAt ℝ 1 g x)
    (step : ∀ x ∈ K, s < x 0 → PastStep g K x)
    {U} (hU : U ∈ 𝓝ˢ K) :
    ∃ L, IsCompact L ∧ L ∈ 𝓝ˢ K ∧ L ⊆ U ∧
      ∀ x ∈ L, s < x 0 → PastStep g L x := by
  obtain ⟨ε, epos, sub⟩ := hK.exists_cthickening_subset_open isOpen_interior
    (subset_interior_iff_mem_nhdsSet.mpr hU)
  obtain ⟨L, hL, nh, close, η, pos, h⟩ := Propagation.stable hK (s := -1) (by simp) cd hs epos
  refine ⟨L, hL, mem_nhdsSet_iff_forall.mpr nh, ?_, fun y hy hp => ?_⟩
  · intro y hy
    obtain ⟨x, hx, d⟩ := close y hy
    exact interior_subset (sub (Metric.mem_cthickening_of_dist_le _ _ _ _ hx d))
  · rcases h g y hy (by simpa using pos.le) with hy' | ⟨x, hx, -, le, no⟩
    · exact Propagation.step_neg.mp hy'
    · have he : y 0 ≤ x 0 := by simpa using le
      exact (no (Propagation.step_neg.mpr (step x hx (hp.trans_le he)))).elim

end Step

/-!
## Unique: Propagation of germ equality for two raw solutions

If a compact set admits past stepping above an initial slice, two raw
solutions in a common threading gauge, agreeing through the base, agree
as germs through the compactum.

After a robust thickening it suffices to show pointwise agreement.
At a first possible failure time, apply one-sided local uniqueness
(`CEFE.Evo.local_unique`) to propagate agreement from that slice,
relative to the closure of the later part of the compactum.
-/

namespace Unique

structure Pair (u v : V 4 → Raw) (c : V 4 → V 3) (z : V 4) : Prop where
  left : ContDiffAt ℝ ∞ u z
  right : ContDiffAt ℝ ∞ v z
  speed : ContDiffAt ℝ ∞ c z
  thread : Thread (u z).cof (c z)
  eqn : unsplitAt u z 0 = 0
  eqn' : unsplitAt v z 0 = 0
  gauge : applyT (c z) (u z).A = applyT (c z) (v z).A

variable {u v : V 4 → Raw} {c : V 4 → V 3}

def g (u : V 4 → Raw) (z : V 4) := (u z).metric

lemma sliced {z} (h : Pair u v c z) : Sliced (g u z) := h.thread.toTimeFrame.sliced

def shift {E : Type} (f : V 4 → E) (p z : V 4) := f (z+p)

lemma equation (f : V 4 → Raw) (p z : V 4) :
    unsplitAt (shift f p) z 0 = unsplitAt f (z+p) 0 := by
  have e {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : Raw → E) :
      parts (fun y => F (shift f p y)) z = parts (fun y => F (f y)) (z+p) := by
    funext i
    exact DFunLike.congr_fun (fderiv_comp_add_right (f := fun y => F (f y)) p) _
  rw [unsplitAt, unsplitAt, e, e, e]
  rfl

lemma translated {p z} (h : Pair u v c (z+p)) :
    Pair (shift u p) (shift v p) (shift c p) z := by
  have d : ContDiffAt ℝ ∞ (fun y => y+p) z := contDiffAt_id.add contDiffAt_const
  exact ⟨h.left.comp z d, h.right.comp z d, h.speed.comp z d, h.thread,
    (equation ..).trans h.eqn, (equation ..).trans h.eqn', h.gauge⟩

variable [EvolutionAPI] [DivAPI] {K : Set (V 4)}

lemma origin
    (hK : IsClosed K) (hp : ∀ z ∈ K, ∀ᶠ y in 𝓝 z, Pair u v c y)
    (hs : ∀ z ∈ K, 0 < z 0 → PastStep (g u) K z)
    (hb : ∀ z ∈ K, z 0 ≤ 0 → u z = v z) :
    ∀ᶠ z in 𝓝 0, z ∈ K → u z = v z := by
  let H := K ∩ {z | 0 < z 0}
  let L := closure H
  suffices h : ∀ᶠ z in 𝓝 0, z ∈ L → u z = v z by
    filter_upwards [h] with z he hz
    rcases le_or_gt (z 0) 0 with hy|hy
    · exact hb z hz hy
    · exact he (subset_closure ⟨hz, hy⟩)
  by_cases h0 : 0 ∈ L
  swap
  · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h0] with z hz h using (hz h).elim
  have sub : L ⊆ K := closure_minimal inter_subset_left hK
  have pos : L ⊆ {z | 0 ≤ z 0} := closure_minimal (fun z h => le_of_lt (show 0 < z 0 from h.2))
    (isClosed_le continuous_const (continuous_apply 0))
  have step z (hz : z ∈ L) (ht : 0 < z 0) : PastStep (g u) L z :=
    ((hs z (sub hz) ht).inter (.of_mem_nhds
      ((isOpen_lt continuous_const (continuous_apply 0)).mem_nhds ht))).mono subset_closure
  have dense : L ⊆ closure (interior L) := by
    refine closure_minimal (fun z hz => ?_) isClosed_closure
    exact closure_mono inter_subset_left (past_dense isClosed_closure
      (sliced (hp z hz.1).self_of_nhds) (step z (subset_closure hz) hz.2))
  have near := hp _ (sub h0)
  have cont : ContinuousAt (g u) 0 := (cd_rawmetric near.self_of_nhds.left).continuousAt
  refine eventuallyEq_nhdsWithin_iff.mp (Evo.local_unique (v := c) h0 rfl dense
    (germ_dep rfl isClosed_closure pos step cont (near.mono fun _ h => sliced h)) ?_)
  filter_upwards [near] with z h
  exact ⟨h.left, h.right, h.speed, h.gauge, fun hz =>
    ⟨h.thread, h.eqn, h.eqn', fun e => congrArg Raw.spatial (hb z (sub hz) e.le)⟩⟩

lemma local_continue (p : V 4)
    (hK : IsClosed K) (hp : ∀ z ∈ K, ∀ᶠ y in 𝓝 z, Pair u v c y)
    (hs : ∀ z ∈ K, p 0 < z 0 → PastStep (g u) K z)
    (hb : ∀ z ∈ K, z 0 ≤ p 0 → u z = v z) :
    ∀ᶠ z in 𝓝 p, z ∈ K → u z = v z := by
  let L := (fun z => z + p) ⁻¹' K
  have h : ∀ᶠ z in 𝓝 0, z ∈ L → shift u p z = shift v p z := by
    have plus : Continuous (fun z => z+p) := continuous_id.add continuous_const
    refine origin (c := shift c p) (hK.preimage plus)
      (fun z hz => ((plus.tendsto z).eventually (hp _ hz)).mono fun _ h => translated h)
      ?_ (fun z hz ht => hb _ hz (by simpa using ht))
    intro z hz ht w wt wg
    filter_upwards [hs (z+p) hz (by simpa using ht) w wt wg] with t hw
    exact (show z - t • w + p ∈ K by rw [sub_add_eq_add_sub]; exact hw)
  have t : Tendsto (fun z => z-p) (𝓝 p) (𝓝 0) := by
    simpa using! (continuous_id.sub (continuous_const (y := p))).tendsto p
  simpa [L, shift] using t.eventually h

variable {s : ℝ}

lemma pointwise
    (hK : IsCompact K) (hp : ∀ z ∈ K, ∀ᶠ y in 𝓝 z, Pair u v c y)
    (hs : ∀ z ∈ K, s < z 0 → PastStep (g u) K z)
    (hb : ∀ z ∈ K, z 0 ≤ s → u z = v z) :
    EqOn u v K := by
  intro a ha
  by_contra ne
  let B := K ∩ {z | u z ≠ v z}
  have hc : IsCompact (closure B) := hK.closure_of_subset inter_subset_left
  obtain ⟨p, hp', hmin⟩ := hc.exists_isMinOn ⟨a, subset_closure ⟨ha, ne⟩⟩
    (continuous_apply 0).continuousOn
  have low : s ≤ p 0 := by
    refine (closure_minimal ?_ (isClosed_le continuous_const (continuous_apply 0))) hp'
    exact fun z hz => le_of_not_gt fun h => hz.2 (hb z hz.1 h.le)
  have he : ∀ z ∈ K, z 0 ≤ p 0 → u z = v z := by
    intro z hz ht
    rcases le_or_gt (z 0) s with b|b
    · exact hb z hz b
    have pair := (hp z hz).self_of_nhds
    have dense := past_dense hK.isClosed (sliced pair) (hs z hz b)
    refine tendsto_nhds_unique_of_frequently_eq pair.left.continuousAt pair.right.continuousAt
      ((mem_closure_iff_frequently.mp dense).mono fun y hy => ?_)
    by_contra n
    exact (hy.2.trans_le ht).not_ge
      (hmin (subset_closure ⟨interior_subset hy.1, n⟩))
  have next := local_continue p hK.isClosed hp
    (fun z hz ht => hs z hz (low.trans_lt ht)) he
  obtain ⟨z, hz, eq⟩ := ((mem_closure_iff_frequently.mp hp').and_eventually next).exists
  exact hz.2 (eq hz.1)

/-- Two raw solutions agreeing as germs through the base and
in a common threading gauge agree as germs through the slab. -/
theorem propagate
    (hK : IsCompact K)
    (hp : ∀ z ∈ K, ∀ᶠ y in 𝓝 z, Pair u v c y)
    (step : ∀ z ∈ K, s < z 0 → PastStep (fun y => (u y).metric) K z)
    (hb : ∀ z ∈ K, z 0 ≤ s → u =ᶠ[𝓝 z] v) :
    u =ᶠ[𝓝ˢ K] v := by
  let U := {z | (∀ᶠ y in 𝓝 z, Pair u v c y) ∧ (z 0 ≤ s → u z = v z)}
  have hu : U ∈ 𝓝ˢ K := by
    refine mem_nhdsSet_iff_forall.mpr (fun z hz =>
      ((hp z hz).eventually_nhds).and ?_)
    rcases le_or_gt (z 0) s with b|b
    · exact (hb z hz b).mono fun _ h _ => h
    · filter_upwards [(continuous_apply 0).continuousAt.eventually_const_lt b]
        with y hy h using (hy.not_ge h).elim
  obtain ⟨L, compact, near, sub, step⟩ := widen_step hK
    (fun z hz => sliced (hp z hz).self_of_nhds)
    (fun z hz => (cd_rawmetric (hp z hz).self_of_nhds.left).of_le (by decide)) step hu
  have eq := pointwise compact (fun _ hz => (sub hz).1) step (fun _ hz => (sub hz).2)
  filter_upwards [near] with z hz using eq hz

end Unique

/-!
## Continue: Global continuation from a fixed-gauge endpoint lemma

First continue on any fixed truncated cylinder. The set of solvable
times is open to the right, since we work with germs. For closedness,
uniqueness and the feedback delay give a fixed smooth driver through
the endpoint, valid for all candidates approaching that time. We leave
as hypothesis an endpoint lemma in that situation.

Finally, by germ uniqueness again, glue these solutions to get one
through the full cylinder.
-/

namespace Problem

variable {P : Problem} {u : Tube} {s T : ℝ}
    {d d' : V 4 → TAlg} {f g : V 4 → Raw} {z : V 4}

public structure Good (P : Problem) (d : V 4 → TAlg) (f : V 4 → Raw) (z : V 4) : Prop
    extends Solves P.I d f z where
  small : x z < 2
  safe : Safe P.a P.r z (f z).cof
public lemma Good.congr (h : P.Good d f z) (hd : d z = d' z) (he : f =ᶠ[𝓝 z] g) :
    P.Good d' g z where
  smooth := h.smooth.congr_of_eventuallyEq he.symm
  equation := (unsplitAt_congr he.symm 0).trans h.equation
  gauge := by rw [← he.self_of_nhds]; exact h.gauge.trans hd
  fixed := by rw [← he.self_of_nhds]; exact h.fixed
  small := h.small
  safe := by rw [← he.self_of_nhds]; exact h.safe

lemma Good.pair (hf : P.Good d f z) (hg : P.Good d' g z) (hd : d z = d' z) :
    Unique.Pair f g vel z :=
  ⟨hf.smooth, hg.smooth, cd_vel hf.small, hf.safe.thread, hf.equation, hg.equation,
    hf.gauge.trans (hd.trans hg.gauge.symm)⟩

namespace Candidate

variable (hf : P.Candidate u T f)
include hf

lemma smooth (hs : s ≤ T) : Smooth (u.dom s) f :=
  (hf.near.filter_mono (nhdsSet_mono (u.dom_mono hs))).mono fun _ => Solves.smooth

lemma mono (hs : s ≤ T) : P.Candidate u s f :=
  ⟨hf.near.filter_mono (nhdsSet_mono (u.dom_mono hs)),
    fun _ hz => hf.safe _ (u.dom_mono hs hz), hf.base⟩

lemma good (hu : Fits P.a P.r u T) :
    ∀ᶠ z in 𝓝ˢ (u.dom T), P.Good (P.drive f) f z := by
  rw [eventually_nhdsSet_iff_forall]
  intro z hz
  have near := eventually_nhdsSet_iff_forall.mp hf.near z hz
  have hc := (cd_rawcof near.self_of_nhds.smooth).continuousAt
  have hx := hu.good.x_lt hz
  filter_upwards [near, continuous_x.continuousAt.eventually_lt_const hx,
    (continuousAt_id.prodMk hc).eventually ((hf.safe z hz).eventually hx)]
    with w g k s using ⟨g, k, s⟩

end Candidate

lemma candidate (h : ∀ᶠ z in 𝓝ˢ (u.dom T), P.Good (P.drive f) f z)
    (base : f =ᶠ[𝓝ˢ (u.dom 0)] P.start) :
    P.Candidate u T f :=
  ⟨h.mono fun _ => Good.toSolves, fun _ hz => (h.self_of_nhdsSet _ hz).safe, base⟩

/-- Input to the endpoint lemma. -/
public structure Setup (P : Problem) (u : Tube) (T : ℝ) (d : V 4 → TAlg)
    (s : ℕ → ℝ) (f : ℕ → V 4 → Raw) : Prop where
  fits : Fits P.a P.r u T
  bound : P.Bound u T
  scale : ∀ᶠ z in 𝓝ˢ (u.dom T), ContDiffAt ℝ ∞ P.I z ∧ (P.I z).Ω ≠ 0
  driver : ∀ᶠ z in 𝓝ˢ (u.dom T), ContDiffAt ℝ ∞ d z ∧
    fderiv ℝ P.I z (Thread.X z) + (d z).act (P.I z) = 0
  tends : Tendsto s atTop (𝓝 T)
  below (i) : s i ∈ Ioo 0 T
  cand (i) : P.Candidate u (s i) (f i)
  fixed (i) : ∀ᶠ z in 𝓝ˢ (u.dom (s i)), P.Good d (f i) z

/-- For some index, extend the corresponding candidate with fixed
gauge. -/
@[expose] public def Endpoint : Prop :=
  ∀ {P u T d s f}, Setup P u T d s f →
    ∃ i g, (∀ᶠ z in 𝓝ˢ (u.dom T), P.Good d g z) ∧ f i =ᶠ[𝓝ˢ (u.dom (s i))] g

/-! ### Fixed tube -/

namespace Ready

variable {h : ℝ} (ready : P.Ready h)
include ready

lemma replace (hu : Fits P.a P.r u T) (hf : P.Candidate u T f)
    (eq : f =ᶠ[𝓝ˢ (u.dom T)] g) :
    P.Candidate u T g := by
  have loc : ∀ᶠ z in 𝓝ˢ (u.dom T), f =ᶠ[𝓝 z] g :=
    eventually_nhdsSet_iff_forall.mpr fun _ hz =>
      (eq.filter_mono (nhds_le_nhdsSet hz)).eventuallyEq_nhds
  have gs : Smooth (u.dom T) g :=
    (hf.near.and loc).mono fun _ bg => bg.1.smooth.congr_of_eventuallyEq bg.2.symm
  have le := sub_le_self T ready.delay.le
  have l := nhdsSet_mono (u.dom_mono le)
  have e := (ready.feedback u T hu).causal f g (hf.smooth le)
    (Eventually.filter_mono l gs) (eq.filter_mono l)
  refine candidate ?_
    ((eq.symm.filter_mono (nhdsSet_mono (u.dom_mono hu.good.tnonneg))).trans hf.base)
  filter_upwards [hf.good hu, e, loc] with z h he hl using h.congr he hl

variable [EvolutionAPI] [DivAPI]

lemma unique_step (hu : Fits P.a P.r u T) (hf : P.Candidate u T f) (hg : P.Candidate u T g)
    (eq : f =ᶠ[𝓝ˢ (u.dom (T-h))] g) :
    f =ᶠ[𝓝ˢ (u.dom T)] g := by
  have le := sub_le_self T ready.delay.le
  have e := (ready.feedback u T hu).causal f g (hf.smooth le) (hg.smooth le) eq
  refine Unique.propagate (s := 0) (c := vel) u.isCompact_dom
    (eventually_nhdsSet_iff_forall.mp ?_)
    (fun z hz => hu.step (M := fun z => (f z).cof) hz (hf.safe z hz)) ?_
  · filter_upwards [hf.good hu, hg.good hu, e] with z hf hg e using hf.pair hg e
  · exact fun z hz ht => (hf.base.trans hg.base.symm).filter_mono
      (nhds_le_nhdsSet ⟨⟨hz.1.1, ht⟩, hz.2⟩)

lemma unique (hu : Fits P.a P.r u T) (hf : P.Candidate u T f) (hg : P.Candidate u T g) :
    f =ᶠ[𝓝ˢ (u.dom T)] g := by
  obtain ⟨n, hn⟩ := exists_nat_gt (T / h)
  rw [div_lt_iff₀ ready.delay] at hn
  induction n generalizing T with
  | zero =>
    simp at hn
    exact (hn.not_ge hu.good.tnonneg).elim
  | succ n ih =>
    apply ready.unique_step hu hf hg
    rcases le_total (T-h) 0 with he|he
    · exact (hf.base.trans hg.base.symm).filter_mono (nhdsSet_mono (u.dom_mono he))
    · have le := sub_le_self T ready.delay.le
      rw [Nat.cast_succ, add_mul, one_mul] at hn
      exact ih (hu.mono ⟨he, le⟩) (hf.mono le) (hg.mono le) (sub_lt_iff_lt_add.mpr hn)

lemma reach (endpoint : Endpoint)
    (hu : Fits P.a P.r u T) (lower : ∀ t ∈ Ioo 0 T, ∃ f, P.Candidate u t f) :
    ∃ f, P.Candidate u T f := by
  rcases hu.good.tnonneg.eq_or_lt with eq | pos
  · subst T; exact ⟨_, ready.initial u hu⟩
  obtain ⟨s, mono, b, t⟩ := exists_seq_strictMono_tendsto'
    (max_lt pos (sub_lt_self T ready.delay))
  have below i : s i ∈ Ioo 0 T := ⟨(max_lt_iff.mp (b i).1).1, (b i).2⟩
  have fits i := hu.mono (Ioo_subset_Icc_self (below i))
  choose f hf using fun i => lower _ (below i)
  -- All drivers agree since we are within the delay.
  have le i : T-h ≤ s i := (max_lt_iff.mp (b i).1).2.le
  have agree i : f i =ᶠ[𝓝ˢ (u.dom (T-h))] f 0 :=
    (ready.unique (fits 0) ((hf i).mono (mono.monotone (Nat.zero_le i))) (hf 0)).filter_mono
      (nhdsSet_mono (u.dom_mono (le 0)))
  have fb := ready.feedback u T hu
  have setup : Setup P u T (P.drive (f 0)) s f := by
    refine ⟨hu, ready.bound u T hu, ready.scale u T hu,
      fb.compatible _ ((hf 0).smooth (le 0)), t, below, hf, fun i => ?_⟩
    have e := fb.causal _ _ ((hf i).smooth (le i)) ((hf 0).smooth (le 0)) (agree i)
    filter_upwards [(hf i).good (fits i),
      e.filter_mono (nhdsSet_mono (u.dom_mono (below i).2.le))] with z h e
    exact h.congr e .rfl
  obtain ⟨i, g, hg, eq⟩ := endpoint setup
  have gs : Smooth (u.dom (T-h)) g :=
    (hg.mono fun _ h => h.smooth).filter_mono
      (nhdsSet_mono (u.dom_mono (sub_le_self T ready.delay.le)))
  have d := fb.causal _ _ ((hf 0).smooth (le 0)) gs
    ((agree i).symm.trans (eq.filter_mono (nhdsSet_mono (u.dom_mono (le i)))))
  refine ⟨g, candidate ?_
    ((eq.symm.filter_mono (nhdsSet_mono (u.dom_mono (below i).1.le))).trans (hf i).base)⟩
  filter_upwards [hg, d] with z h e using h.congr e .rfl
end Ready

lemma grow {t : ℝ} (ht : T < t) (hu : Fits P.a P.r u T)
    (hf : P.Candidate u T f) :
    ∃ s ∈ Ioc T t, P.Candidate u s f := by
  let K := u.dom t
  let prop z := ∀ᶠ y in 𝓝 z, P.Good (P.drive f) f y
  have h : ∀ᶠ s in 𝓝 T, ∀ z ∈ K, z 0 ≤ s → prop z := by
    refine u.isCompact_dom.eventually_all fun z hz => ?_
    rcases le_or_gt (z 0) T with b|b
    · have he : prop z := eventually_nhdsSet_iff_forall.mp (hf.good hu) z ⟨⟨hz.1.1, b⟩, hz.2⟩
      exact (tendsto_snd.eventually (eventually_eventually_nhds.mpr he)).mono fun _ g _ => g
    · exact (tendsto_fst.eventually_lt (((continuous_apply 0).tendsto z).comp tendsto_snd) b).mono
        fun _ g h => (g.not_ge h).elim
  obtain ⟨s, hs, h⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT ht)).and
    (h.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨s, hs, candidate (eventually_nhdsSet_iff_forall.mpr
    fun z hz => h z (u.dom_mono hs.2 hz) hz.1.2) hf.base⟩

namespace Ready

variable [EvolutionAPI] [DivAPI]
  {h : ℝ} (ready : P.Ready h)
include ready

lemma solve (endpoint : Endpoint) (hu : Fits P.a P.r u T) :
    ∃ f, P.Candidate u T f := by
  let S := Icc 0 T ∩ {s | ∃ f, P.Candidate u s f}
  have zero : (0 : ℝ) ∈ S := ⟨hu.good.zero_mem, _, ready.initial u hu.zero⟩
  have high : T ∈ upperBounds S := fun _ h => h.1.2
  have bdd : BddAbove S := ⟨_, high⟩
  have ne : S.Nonempty := ⟨_, zero⟩
  have both : sSup S ∈ Icc 0 T := ⟨le_csSup bdd zero, csSup_le ne (fun _ h => high h)⟩
  have fits := hu.mono both
  obtain ⟨f, hf⟩ := ready.reach endpoint fits (fun t ht => by
    obtain ⟨s, ⟨-, g, hg⟩, lt⟩ := exists_lt_of_lt_csSup ne ht.2
    exact ⟨g, hg.mono lt.le⟩)
  rcases both.2.eq_or_lt with e|e
  · exact ⟨f, e ▸ hf⟩
  obtain ⟨s, hs, h⟩ := grow e fits hf
  have mem : s ∈ S := ⟨⟨both.1.trans hs.1.le, hs.2⟩, _, h⟩
  exact (hs.1.not_ge (le_csSup bdd mem)).elim

/-! ### Different truncations -/

variable {v : Tube}

lemma agree_le (hu : Fits P.a P.r u T) (hv : Fits P.a P.r v s)
    (hf : P.Candidate u T f) (hg : P.Candidate v s g)
    (hz : z ∈ u.dom T) (hz' : z ∈ v.dom s)
    (le : u.δ ≤ v.δ) : f =ᶠ[𝓝 z] g := by
  have sub {t} : v.dom t ⊆ u.dom t :=
    fun _ h => ⟨h.1,
      le_trans (mul_le_mul_of_nonneg_right le (Real.exp_pos _).le) h.2.1,
      h.2.2.trans (hv.inner.trans hu.inner.symm).le⟩
  have ht := hf.mono hz.1.2
  have h : P.Candidate v (z 0) f :=
    ⟨ht.near.filter_mono (nhdsSet_mono sub), fun _ h => ht.safe _ (sub h),
      ht.base.filter_mono (nhdsSet_mono sub)⟩
  exact (ready.unique (hv.mono hz'.1) h (hg.mono hz'.1.2)).filter_mono
    (nhds_le_nhdsSet ⟨⟨hz'.1.1, le_rfl⟩, hz'.2⟩)

lemma agree (hu : Fits P.a P.r u T) (hv : Fits P.a P.r v s)
    (hf : P.Candidate u T f) (hg : P.Candidate v s g)
    (hz : z ∈ u.dom T) (hz' : z ∈ v.dom s) :
    f =ᶠ[𝓝 z] g := by
  rcases le_total u.δ v.δ with l|l
  · exact ready.agree_le hu hv hf hg hz hz' l
  · exact (ready.agree_le hv hu hg hf hz' hz l).symm

lemma global (endpoint : Endpoint) :
    ∃ f, ∀ u T, Fits P.a P.r u T → P.Candidate u T f := by
  by_cases ok : ∃ u T, Fits P.a P.r u T
  swap
  · exact ⟨P.start, fun _ _ h => (ok ⟨_, _, h⟩).elim⟩
  obtain ⟨_, _, hk⟩ := ok
  have ha := hk.inner ▸ hk.good.inner
  have hr := (hk.good.b_pos _).trans_le hk.outer
  choose v hv b using fun n : ℕ => fits_small ha hr
    (show (0:ℝ) ≤ n+1 by positivity)
    (show (0:ℝ) < (n+1:ℝ)⁻¹ by positivity)
  choose g hg using fun n => ready.solve endpoint (hv n)
  -- Index the representative by a rounded height to keep the
  -- choices locally finite.
  let height (z : V 4) := max (z 0) (x z)⁻¹
  refine ⟨fun z => g ⌈height z⌉₊ z, fun u T hu => ?_⟩
  obtain ⟨f, hf⟩ := ready.solve endpoint hu
  refine ready.replace hu hf (eventually_nhdsSet_iff_forall.mpr fun z hz => ?_)
  have xp := hu.good.x_pos hz
  have compare (n : ℕ) (hn : height z ≤ n+1) : f =ᶠ[𝓝 z] g n := by
    obtain ⟨t, c⟩ := max_le_iff.mp hn
    refine ready.agree hu (hv n) hf (hg n) hz ⟨⟨hz.1.1, t⟩, ?_, ?_⟩
    · exact ((hv n).good.b_mono t).trans ((b n).le.trans
        ((inv_le_comm₀ (by positivity) xp).mpr c))
    · exact hz.2.2.trans (hu.inner.trans (hv n).inner.symm).le
  have c : ContinuousAt height z := (continuous_apply 0).continuousAt.max
    (continuous_x.continuousAt.inv₀ xp.ne')
  obtain ⟨N, big⟩ := exists_nat_gt (height z)
  let S : Set ℕ := Iic N ∩ {n | height z ≤ n+1}
  have fin : S.Finite := (finite_Iic N).inter_of_left _
  have e : ∀ᶠ y in 𝓝 z, ∀ n ∈ S, f y = g n y :=
    (eventually_all_finite fin).mpr fun n hn => compare n hn.2
  filter_upwards [e, c.eventually (Icc_mem_nhds (sub_one_lt _) big)] with y e h
  exact e _ ⟨Nat.ceil_le.mpr h.2, sub_le_iff_le_add.mp (h.1.trans (Nat.le_ceil _))⟩

end Ready

public theorem from_endpoint [EvolutionAPI] [DivAPI] (e : Endpoint) : API :=
  ⟨fun _ _ ready => ready.global e⟩

end Problem

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Local
