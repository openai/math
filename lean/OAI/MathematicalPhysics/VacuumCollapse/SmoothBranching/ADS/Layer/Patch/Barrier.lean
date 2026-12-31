module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.Patch.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.Patch.Solve

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectWallSweepCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI

/-!
# Propagation on annular patches and patch API provider

* Drainage for annular patches: basin tops are temporal barriers.
* Propagation with a shrinking spacelike margin via a bootstrap,
  to be used up to the guard of ADh4.
* Assembles `API`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.Patch

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix
open CEFE _root_.Set _root_.Filter Ultra Sweep
open scoped _root_.Matrix _root_.ContDiff Matrix.Norms.Elementwise Topology
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-! ## Faces point into temporal cone -/

section
variable {f : V 4 → ℝ} {q : V 4}

lemma dot_parts (v : V 4) :
    parts f q ⬝ᵥ v = fderiv ℝ f q v := by
  rw [dotProduct_comm, fderiv_apply_eq_sum_pd]
  rfl

structure PlumbAt (m : V 4 → Mat 4 4) (d : Drum) (q : V 4) : Prop where
  cont : ContinuousWithinAt m d.tube q
  upright : Upright (m q)
  near : ∀ᶠ y in 𝓝[d.tube] q, Upright (m y)

variable {m : V 4 → Mat 4 4} {d : Drum}

lemma Face.temporal (h : Face True (m q) q f) (hp : PlumbAt m d q) :
    ∀ᶠ y in 𝓝[d.tube] q, (Lor.ofSlice m).WTimeAt f y := by
  have p (i) := (h.cd.pd i (m := 0) (by simp)).continuousAt
  have c : ContinuousWithinAt (parts f) d.tube q :=
    (continuousAt_pi.mpr p).continuousWithinAt
  have ci := hp.cont.matrix_inv hp.upright.sliced.det_ne
  filter_upwards [hp.near, (h.cd.eventually (by simp)).filter_mono nhdsWithin_le_nhds,
    (ci.bil c c).tendsto.eventually (gt_mem_nhds (h.norm trivial)),
    ((p 0).eventually (lt_mem_nhds h.up)).filter_mono nhdsWithin_le_nhds]
    with y up cd norm pos
  have t : (Cone.ofSlice (m y)).temporal (parts f y) := by
    refine (up.sliced.good.temporal_iff_bil up.time).mpr ⟨norm, ?_⟩
    rw [dot_parts, tx_single_zero]
    exact pos
  exact wTimeAt_of_fderiv cd fun v hv => by
    rw [← dot_parts]
    exact t.mono v hv

lemma PlumbAt.down_time (hp : PlumbAt m d q) (t : ℝ) (hq : q 0 ≤ t) :
    Down d (Lor.ofSlice m) {y | y 0 ≤ t} q := by
  apply down_barrier (f := fun y => y 0) _ (Eventually.of_forall fun _ hy => hy.trans hq)
  filter_upwards [hp.near] with y up
  refine wTimeAt_of_fderiv (cd_zero.contDiffAt) fun v hv => ?_
  rw [fderiv_zero_slot]
  exact up.sliced.causal_nonneg hv

lemma Barriers.down {K : Set (V 4)} {ok : Prop} (h : Barriers d K ok (m q) q)
    (hp : PlumbAt m d q) (ho : ok) : Down d (Lor.ofSlice m) K q := by
  obtain ⟨F, fin, face, loc⟩ := h
  have ev : ∀ᶠ y in 𝓝[d.tube] q, ∀ f ∈ F, (Lor.ofSlice m).WTimeAt f y :=
    (eventually_all_finite fin).mpr fun _ hf => ((face _ hf).mono (fun _ => ho)).temporal hp
  refine ⟨_, loc.and ev, fun y hy => hy.left_mem.1 fun f hf => ?_⟩
  exact hy.test_le fun _ hz => hz.2 f hf

end

/-! ## Bootstrap with shrinking margin -/

lemma Face.to_left {t : ℝ} {x : V 3} {f : V 4 → ℝ} {ok : Prop} {m : Mat 4 4}
    (h : Face ok m (tx t x) f) :
    ∀ᶠ s in 𝓝[<] t, f (tx s x) < f (tx t x) := by
  have hd := hasDerivAt_tx_left (h.cd.differentiableAt one_ne_zero)
  have p := (hasDerivAt_iff_tendsto_slope.mp hd).eventually (lt_mem_nhds h.up)
  filter_upwards [p.filter_mono (nhdsLT_le_nhdsNE _), self_mem_nhdsWithin] with s hs st
  rw [slope_comm, slope_def_field, div_pos_iff_of_pos_right (sub_pos.mpr st)] at hs
  exact sub_pos.mp hs

lemma Barriers.approach {K : Set (V 4)} {ok : Prop} {q : V 4} {d : Drum} {m : Mat 4 4}
    (h : Barriers d K ok m q) (hq : q ∈ d.tube) :
    q ∈ closure {y | y ∈ d.tube ∧ y ∈ K ∧ y 0 < q 0} := by
  obtain ⟨t, x, rfl⟩ : ∃ t x, tx t x = q := ⟨_, _, tx_sp q⟩
  have txc : Tendsto (fun s => tx s x) (𝓝[<] t) (𝓝 (tx t x)) :=
    (continuous_id.tx continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  apply mem_closure_of_tendsto txc
  obtain ⟨F, fin, face, loc⟩ := h
  have ev := (eventually_all_finite fin).mpr (fun _ hf => (face _ hf).to_left)
  rw [eventually_nhdsWithin_iff] at loc
  filter_upwards [txc.eventually loc, ev, self_mem_nhdsWithin] with s hs hv st
  have hx : tx s x ∈ d.tube := by rw [Drum.mem_tube, sp_tx] at hq ⊢; exact hq
  exact ⟨hx, hs hx (fun _ hf => (hv _ hf).le), by rw [tx_zero, tx_zero]; exact st⟩

lemma plumb {P : Problem} {d : Drum} {u : V 4 → State} {q : V 4}
    (hq : q ∈ d.tube) (sol : ∀ᶠ y in 𝓝[d.tube] q, P.Sol d u y) :
    PlumbAt (P.metric u) d q :=
  let h := sol.self_of_nhdsWithin hq
  ⟨h.cd_metric.continuousAt.continuousWithinAt, h.upright, sol.mono fun _ hy => hy.upright⟩

lemma bootstrap [Propagation] {d : Drum} {K E : Set (V 4)}
    {P : Problem} {u : V 4 → State} {κ : ℝ}
    (ck : IsCompact K) (sub : K ⊆ d.tube) (time : ∀ q ∈ K, 0 ≤ q 0)
    (ce : IsCompact E) (stop : E ⊆ K)
    (speed : P.α = 1) (hc : P.c ≠ 0)
    (sol : ∀ q ∈ K, ∀ᶠ y in 𝓝[d.tube] q, P.Sol d u y ∧ P.source u y = 0)
    (seed : ∀ q ∈ K, q 0 = 0 ∨ q ∈ E → ∀ᶠ y in 𝓝[d.tube] q, P.Full u κ y)
    (guard : ∀ q ∈ K \ E, 0 < q 0 → Barriers d K (P.Full u κ q) (P.metric u q) q) :
    ∀ q ∈ K, ∀ᶠ y in 𝓝[d.tube] q, P.Full u κ y := by
  intro x hx
  by_contra bad
  let O := {q | ∀ᶠ y in 𝓝[d.tube] q, P.Full u κ y}
  have op : IsOpen O := isOpen_iff_mem_nhds.mpr fun _ h => eventually_nhds_nhdsWithin.mpr h
  obtain ⟨w, hw, min⟩ :=
    (ck.diff op).exists_isMinOn ⟨x, hx, bad⟩ (continuous_apply 0).continuousOn
  let C := {q : V 4 | q 0 ≤ w 0}
  have cl : IsClosed C := isClosed_le (continuous_apply _) continuous_const
  have dr : DrainedTo d (P.lor u) (K ∩ C) (E ∩ C) := by
    refine ⟨ck.inter_right cl, inter_subset_left.trans sub,
      ce.inter_right cl, inter_subset_inter_left _ stop, ?_,
      fun q hq neg => (neg.not_ge (time q hq.1.1)).elim⟩
    intro q hq pos
    have b := guard q ⟨hq.1.1, fun he => hq.2 ⟨he, hq.1.2⟩⟩ pos
    have hqt := sub hq.1.1
    have hqs := (sol q hq.1.1).mono fun _ h => h.1
    have p := plumb hqt hqs
    refine (b.down p ?_).inter (p.down_time _ hq.1.2)
    -- Even at last time, pointwise fullness by vertical approach
    apply (hqs.self_of_nhdsWithin hqt).full_of_closure
    refine closure_mono ?_ (b.approach hqt)
    rintro y ⟨yt, yk, yl⟩
    have yo : y ∈ O := by
      by_contra no
      exact (yl.trans_le hq.1.2).not_ge (min ⟨yk, no⟩)
    exact Eventually.self_of_nhdsWithin yo yt
  -- Therefore propagate through this time
  apply hw.2
  refine Propagation.full_from_feet speed hc dr (fun q hq => sol q hq.1) ?_
    (fun q hq => seed q (stop hq.1) (.inr hq.1)) w ⟨hw.1, le_refl (w 0)⟩
  exact fun y hy => (d.tendsto_tx 0 y).eventually (seed _ hy.1 (.inl (tx_zero ..)))

/-! ## Checking faces by radial tests -/

section
variable {A : Rig} {p : V 4} {f : V 4 → ℝ}

-- PEC covector at limiting scale is radial

lemma TopAt.strict (top : TopAt A p f) (hp : 0 < radius p) :
    ∃ l : V 4, (∀ v, fderiv ℝ f p (A.push 0 p v) = l ⬝ᵥ v) ∧
      0 < l 0 ∧ bil (eta 4)⁻¹ l l < 0 := by
  obtain ⟨a, b, h⟩ : ∃ a b : ℝ, ∀ v,
      fderiv ℝ f p (A.push 0 p v) = tx a (b • angle p) ⬝ᵥ v := by
    let c := angle p ⬝ᵥ sp (parts f p)
    refine ⟨A.C * parts f p 0 + (A.t - A.C⁻¹) * c,
      -A.C * parts f p 0 - A.t * c, fun v => ?_⟩
    rw [← dot_parts, dotProduct_comm, Rig.push_zero, Rig.tx_dot, Rig.tx_dot,
      smul_dotProduct, smul_dotProduct, Rig.dU_dot, Rig.dD_dot, smul_eq_mul, smul_eq_mul]
    unfold c
    ring
  have d := rad_eq_one.mp (rad_angle hp)
  have o := top.out
  have i := top.inward
  rw [h, Rig.tx_dot, tx_zero, mul_one, sp_tx, smul_dotProduct, smul_eq_mul] at o i
  rw [d, mul_one] at o
  rw [dotProduct_neg, d, mul_neg_one, ← sub_eq_add_neg] at i
  refine ⟨_, h, ?_, ?_⟩
  · rw [tx_zero]; linarith only [o, i]
  · rw [inv_eta, bil_eta_tx, smul_dotProduct, dotProduct_smul, d]
    rw [smul_eq_mul, smul_eq_mul, mul_one]
    linarith only [mul_pos i o]

variable {α : Hy ℝ} {y : Hy (V 4)} {g : Hy (Mat 4 4)} {F : Hy (V 4 → ℝ)}

lemma face_of_top (hC : A.C ≠ 0) (hp : 0 < radius p) (top : TopAt A p f)
    (t : Tiny α) (hy : Near (𝓝 p) y) (hg : Near (𝓝 (eta 4)) g)
    (cd : Ev (ContDiffAt ℝ 1 F (A.cast α y)))
    (comp : Near (𝓝 (fderiv ℝ f p)) (fderiv ℝ (F ∘ A.cast α) y)) :
    Ev (Face True g (A.cast α y) F) := by
  have src := Rig.source_near hC t.near t.pos hy hp
  obtain ⟨l, hl, pos, norm⟩ := top.strict hp
  have hn : Near (𝓝 l) (parts F (A.cast α y)) := by
    apply near_pi.mpr
    intro j
    let v : V 4 := Pi.single j 1
    have hc : ContDiffAt ℝ 0 (fun z : ℝ × V 4 => A.push z.1 z.2 v) (0, p) :=
      A.cd_push contDiffAt_fst contDiffAt_snd contDiffAt_const rfl hp
    have hpush : Near (𝓝 (A.push 0 p v)) (A.push α y v) :=
      (t.near.prodMk hy).map hc.continuousAt
    have z := comp.clm_apply hpush
    rw [hl, show l ⬝ᵥ v = l j by unfold v; rw [dotProduct_single, mul_one]] at z
    apply z.congr
    filter_upwards [src, t.pos, cd] with i s ha c
    exact (s.fderiv_of_cast ha.ne'
      ((c.comp _ (A.cd_cast s.pos)).differentiableAt one_ne_zero) v).symm
  have c : ContinuousAt (fun z : Mat 4 4 × V 4 => bil z.1⁻¹ z.2 z.2) (eta 4, l) :=
    (continuousAt_fst.matrix_inv (lorentz_eta 4).det_ne).bil continuousAt_snd continuousAt_snd
  filter_upwards [cd, (hn.apply 0).ev (lt_mem_nhds pos),
    ((hg.prodMk hn).map c).ev (gt_mem_nhds norm)] with i c p n
  exact ⟨c, p, fun _ => n⟩

-- Apply when face is simply pullback from a tag top

lemma TopAt.face (top : TopAt A p f) (hp : 0 < radius p) (hC : A.C ≠ 0)
    (t : Tiny α) (hy : Near (𝓝 p) y) (hg : Near (𝓝 (eta 4)) g) :
    Ev (Face True g (A.cast α y) (f ∘ A.tag α)) := by
  have src := Rig.source_near hC t.near t.pos hy hp
  apply face_of_top hC hp top t hy hg
  · filter_upwards [src, hy.ev (top.cd.eventually (by simp))] with i s c
    exact (s.tag_cast.symm ▸ c).comp _ (A.cd_tag s.target.pos)
  · apply (hy.map (top.cd.continuousAt_fderiv one_ne_zero)).congr
    filter_upwards [src] with i s
    apply EventuallyEq.fderiv_eq
    exact s.eventually.mono fun _ hz => congrArg f hz.tag_cast.symm

end

/-! ## Basin drainage -/

section
open Ultra.Extensions
variable {wall : Bool} {A : Rig} {K : Set (V 4)}

public lemma Basin.barriers {α : Hy ℝ} {y : Hy (V 4)} {g : Hy (Mat 4 4)}
    (b : Basin wall A K) (t : Tiny α) (hy : Ev (y ∈ K)) (time : Ev (0 < A.T y))
    (hg : Near (𝓝 (eta 4)) g) :
    Ev (Barriers (drum wall α) (A.cast α '' K) True g (A.cast α y)) := by
  obtain ⟨p, hp, near⟩ := b.compact.exists_near hy
  obtain ⟨F, fin, top, loc⟩ := b.tops p hp
  have faces : Ev (∀ f ∈ F, Face True g (A.cast α y) (f ∘ A.tag α)) :=
    (eventually_all_finite fin).mpr fun f hf => (top f hf).face (b.positive p hp) b.ne t near hg
  have halo := b.toRegion.halo hy
  filter_upwards [faces, hy, time, t.pos, halo.source b.toRegion t, near.ev loc.eventually_nhds]
    with i face yk ht ha s rules
  refine ⟨_, fin.image (fun f => f ∘ A.tag α), forall_mem_image.mpr face, ?_⟩
  have fy := (rules.self_of_nhds (b.sub yk) ht.le).mp yk
  rw [eventually_nhdsWithin_iff, ← s.map_nhds, eventually_map]
  filter_upwards [rules, s.eventually,
    (A.cd_T (k := 0) s.pos).continuousAt.eventually (lt_mem_nhds ht)] with z hz sz tz
  intro zm low
  refine mem_image_of_mem _ ((hz ((cast_mem sz ha).mp zm) tz.le).mpr fun f hf => ?_)
  have e := low _ (mem_image_of_mem _ hf)
  rw [Function.comp_apply, Function.comp_apply, sz.tag_cast, s.tag_cast] at e
  exact e.trans (fy f hf)

end

public lemma near_metric {P : Hy Problem} {u : Hy (V 4 → State)} {q : Hy (V 4)}
    (h : Near (𝓝 1) (P.cof u q)) :
    Near (𝓝 (eta 4)) (P.metric u q) := by
  have c : Continuous (pull (eta 4) : Mat 4 4 → _) := continuous_const.pull continuous_id
  have w := h.map c.continuousAt
  rw [pull_one] at w
  exact w

lemma drains : Drains := by
  intro wall A K a P u b t sol hf
  have bar : Ev (∀ p ∈ K, 0 < A.T p →
      Barriers (drum wall a) (A.cast a '' K) True (P.metric u (A.cast a p)) (A.cast a p)) :=
    ev_forall.mpr fun p => ev_imp.mpr fun hp => ev_imp.mpr fun ht =>
      b.barriers t hp ht (near_metric (hf p hp))
  filter_upwards [bar, sol, b.toRegion.cast t] with i hb hs hm
  constructor
  · exact b.compact.image_of_continuousOn fun p hp =>
      (A.cd_cast (k := 0) (b.positive p hp)).continuousAt.continuousWithinAt
  · rintro _ ⟨p, hp, rfl⟩
    exact hm p hp
  · rintro _ ⟨p, hp, rfl⟩ ht
    rw [Rig.cast_zero] at ht
    exact (hb p hp ht).down (plumb (hm p hp) (hs p hp)) trivial
  · rintro _ ⟨p, hp, rfl⟩ ht
    rw [Rig.cast_zero] at ht
    exact (ht.not_ge (b.time p hp)).elim

/-! ## Provider -/

lemma calculus : Calculus where
  corner hy hn ha hv hs :=
    Problem.corner_of_sol hy hs hv.cd ha.cd hn (cd_slice hv.cd) .rfl
  congr hz hv hw he := hv.congr hz hw he

public theorem provide [TransformAPI] [Propagation] [WP] : API where
  solve := solve calculus drains
  drained := drains
  bootstrap := bootstrap
  face_of_top := face_of_top

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Layer.Patch.provide

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.Patch
