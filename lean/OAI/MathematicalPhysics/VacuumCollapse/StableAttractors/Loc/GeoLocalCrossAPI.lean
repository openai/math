module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Loc.GeoLocalCrossDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.QAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Loc.NullGap
import Mathlib.Analysis.Calculus.LocalExtr.Basic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalCalculus -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Loc.GeoLocalLocal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorNaturality

-- internal

/-!
# Crossing a cut

See `CrossDefs` for vocabulary.

* Uniformity in families (`evolve`, `match_gap`).
* Variant at the edge of the slice: data only assumed to agree up
  to a null boundary. Use a barrier for the first metric and
  footprint uniqueness strictly on the pre-side. Hence the pulled
  gap remains null in the second metric, giving exact identification
  of pre-side regions too.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Loc

set_option autoImplicit false
open scoped Accelerate FastAdditive -- internal

noncomputable section

open Set Filter Topology

open ER

-- begin internal

open Wave Wave.Energy

section
variable {Λ t : ℝ} {q : X 4} {x : X 3} {w : TenF} {S : Set (X 4)}
  {h k : X 3 → Mat 3}
  {g g' : Field4} {A : Harm} {l : ℕ∞}

lemma Net.evolve (n : Net S (tensor w) t q) (hq : t < q 0)
    (h : ∀ z ∈ S, Armed Λ t w h k z) : Einstein Λ (tensor w) q := by
  have hc := n.zero (Armed Λ t w _ _)
    (fun _ hy => (n.open_set.eventually_mem hy.left_mem.1).mono fun _ hz _ => h _ hz)
    (subsidiary_quiet fun _ a => a.ready) (fun _ a => a.floor)
  apply (h q n.mem).ready.self_of_nhds.vacuum
  filter_upwards [hc, (continuous_apply 0).continuousAt.eventually (lt_mem_nhds hq)]
    with _ hc hz using hc hz.le

variable {B : Type} [TopologicalSpace B] {b : B}

lemma pair_tail_tendsto :
    Tendsto (fun z => (z.1, z.2.tail)) (𝓝 (b, X.cons t x)) (𝓝 (b, x)) :=
  continuousAt_fst.tendsto.prodMk_nhds
    (tail_tendsto.comp continuousAt_snd)

/-! ## Comparison through a null boundary -/

variable {d : X 4 → ℝ}

def NullDeriv (g : Field4) (τ : X 4) (d : X 4 → ℝ) (q : X 4) : Prop :=
  Lightlike (g q) τ ((g q).inv.mv (fun i => pd i d q))

lemma NullDeriv.pull {τ τ' : X 4} {f : X 4 → X 4}
    (hn : NullDeriv g τ d (f q))
    (hd : DifferentiableAt ℝ d (f q))
    (hf : DifferentiableAt ℝ f q) (hdet : (jac f q).det ≠ 0)
    (e : pullMetric f g q = g' q)
    (ho : Oriented (g' q) τ')
    (hfut : ∀ v, Future (g (f q)) τ ((jac f q).mv v) → Future (g' q) τ' v) :
    NullDeriv g' τ' (d ∘ f) q := by
  let v := gradVec g' (d ∘ f) q
  have h : Lightlike (g (f q)) τ ((jac f q).mv v) := by
    have ev : v = gradVec (pullMetric f g) (d ∘ f) q := by rw [gradVec, e]; rfl
    rw [ev, gradVec_pull g hd hf hdet, pullVector, Mat.mv_inv_mv hdet]
    exact hn
  have hv : v ≠ 0 := fun e => h.ne (by rw [e, Mat.mv_zero])
  change Lightlike _ _ v
  exact ⟨by rw [← e, pullMetric, Mat.pull_bil]; exact h.1, ho.dot_pos (hfut v h.future) hv⟩

lemma gap_pull (e : q 0 = t)
    (hr : ∀ᶠ z in 𝓝 q, Right l g t A z)
    (hd : NullGap g d (Ici t) q) :
    NullGap A.H (d ∘ A.F) (Ici t) q := by
  have r := hr.self_of_nhds
  refine ⟨hd.mem, by rw [Function.comp_apply, r.fixed e, hd.zero], ?_, ?_⟩
  · exact ContDiffAt.comp q (by rw [r.fixed e]; exact hd.reg) r.reg2
  filter_upwards [hr, (right_tendsto r e).eventually (hd.reg.ev (by decide)),
    (right_tendsto r e).eventually hd.null] with z r reg n hz he
  exact NullDeriv.pull (n (r.side.mpr hz) he) (reg.diff (by decide)) r.diff
    r.iso.det r.iso.pull r.temporal (fun v => (r.iso.future v).mp)

lemma dense_pre (hd : NullGap g d (Ici t) q) (ht : Temporal (g q)) :
    ∃ᶠ z in 𝓝 q, z 0 = q 0 ∧ 0 < d z := by
  obtain ⟨v, hv, e⟩ := hd.spatial ht
  intro h
  have hm : IsLocalMaxOn d {z | z 0 = q 0} q := by
    filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z h ez
    exact (not_lt.mp fun hp => h ⟨ez, hp⟩).trans hd.zero.ge
  refine (e.symm ▸ zero_lt_one : 0 < fderiv ℝ d q v).not_ge
    (hm.hasFDerivWithinAt_nonpos
      (hd.reg.diff (by decide)).hasFDerivAt.hasFDerivWithinAt ?_)
  exact mem_posTangentConeAt_of_frequently_mem
    (Eventually.frequently (.of_forall (by simp [hv])))

lemma Net.positive (n : Net S g t q) {y : X 4}
    (hy : (ST.coord S g).LeIn (cut S t) y q)
    {b : X 4 → ℝ} (hq : 0 < d q)
    (h : ∀ z ∈ S, CAt 1 b z ∧ SignType.sign (b z) = SignType.sign (d z) ∧
      (t ≤ z 0 → ∀ v, Future (g z) dtCov v → fderiv ℝ b z v ≤ 0)) :
    0 < d y := by
  rw [← sign_eq_one_iff, ← (h y hy.left_mem.1).2.1, sign_eq_one_iff]
  rw [← sign_eq_one_iff, ← (h q n.mem).2.1, sign_eq_one_iff] at hq
  apply lt_of_lt_of_le hq
  obtain ⟨x, hx, m, e, e'⟩ := hy
  rw [← e, ← e']
  apply neg_le_neg_iff.mp
  refine hx.monotone_coord n.reg ordConnected_Icc (f := -b)
    (fun _ i => (h _ (m i).1).1.neg) (fun _ i v hv => ?_) (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) zero_le_one
  rw [fderiv_neg, neg_apply, neg_nonneg]
  exact (h _ (m i).1).2.2 (m i).2 v hv

lemma twin_gap_pos {w' : B → TenF}
    (e : q 0 = t) (ht : TemporalAt 1 (tensor w) q)
    (hd : NullGap (tensor w) d (Ici t) q)
    (tw : ∀ᶠ z in 𝓝 (b, q), t ≤ z.2 0 → 0 < d z.2 → Twin Λ t w (w' z.1) z.2) :
    ∀ᶠ z in 𝓝 (b, q), t ≤ z.2 0 → 0 < d z.2 →
      tensor w z.2 = tensor (w' z.1) z.2 := by
  obtain ⟨f, hf⟩ := hd.barrier ht
  have h := nets continuous_const e.symm (g := fun _ : B => tensor w)
    (ht.metricAt.reg.continuousAt.comp (f := Prod.snd) (x := (b, q))
      continuousAt_snd)
    (fun a y =>
      (t ≤ y 0 → 0 < d y → Twin Λ t w (w' a) y) ∧
      (CAt 1 f y ∧ SignType.sign (f y) = SignType.sign (d y) ∧
        (t ≤ y 0 → ∀ v, Future (tensor w y) dtCov v → fderiv ℝ f y v ≤ 0)) ∧ CAt 2 d y)
    (by
      filter_upwards [tw, continuousAt_snd.eventually
        ((ht.eventually (by decide)).and (hf.and (hd.reg.ev (by decide))))]
        with z tw ⟨ht, hf, r⟩ using ⟨ht, tw, hf, r⟩)
  filter_upwards [h] with ⟨a, z⟩ h hz hp
  obtain ⟨S, n, h⟩ := h hz
  apply (n.twin (Λ := Λ) _).self_of_nhds hz
  intro y hy
  have hpos := n.positive hy hp (fun z hz => (h z hz).2.1)
  filter_upwards [n.open_set.eventually_mem hy.left_mem.1,
    (h y hy.left_mem.1).2.2.continuousAt.eventually (lt_mem_nhds hpos)]
    with z hz hp he using (h z hz).1 he hp

lemma twin_gap {w' : B → TenF}
    (e : q 0 = t) (ht : TemporalAt 1 (tensor w) q)
    (hd : NullGap (tensor w) d (Ici t) q)
    (hc : ∀ᶠ z in 𝓝 (b, q), t ≤ z.2 0 → ContinuousAt (tensor (w' z.1)) z.2)
    (tw : ∀ᶠ z in 𝓝 (b, q), t ≤ z.2 0 → 0 < d z.2 → Twin Λ t w (w' z.1) z.2) :
    ∀ᶠ z in 𝓝 (b, q), t ≤ z.2 0 → 0 ≤ d z.2 →
      tensor w z.2 = tensor (w' z.1) z.2 := by
  filter_upwards [localize (twin_gap_pos e ht hd tw), hc, continuousAt_snd.eventually
    ((ht.eventually (by decide)).and ((hd.reg.ev (by decide)).and hd.null.eventually_nhds))]
    with ⟨a, z⟩ he hc ⟨ht, hr, hn⟩ hz hp
  rcases hp.lt_or_eq with hp | hp
  · exact he.self_of_nhds hz hp
  apply tendsto_nhds_unique_of_frequently_eq ht.metricAt.reg.continuousAt (hc hz)
  have gap : NullGap (tensor w) d (Ici t) z := ⟨hz, hp.symm, hr, hn⟩
  exact ((dense_pre gap ht.temporal).and_eventually he).mono
    fun y ⟨⟨e, h⟩, he⟩ => he (e.symm ▸ hz) h

end

-- end internal

/-! ## Harmonic comparison across a cut -/

public section

/-- Harmonic coordinates along a slice, at regular points. -/
theorem coords {N : ℕ} (hN : 35 ≤ N) (g : Field4) (t : ℝ) :
    ∃ A, ∀ x, TemporalAt N g (X.cons t x) →
      ∀ᶠ z in 𝓝 (X.cons t x), GoodAt (↑(N-15 : ℕ)) g t A z := /-impl-/ by
  obtain ⟨A, hA⟩ := along hN g t
  exact ⟨A, fun _ => hA _ rfl⟩

variable {B : Type} [TopologicalSpace B] {b : B} {w : B → TenF}
  {h k : B → X 3 → Mat 3} {Λ t : ℝ} {x : X 3}

/-- Vacuum propagation, uniform future germ. -/
theorem evolve
    (hc : ContinuousAt (Function.uncurry w) (b, X.cons t x))
    (hr : ∀ᶠ z in 𝓝 (b, X.cons t x), Ready Λ (w z.1) z.2)
    (hi : ∀ᶠ z in 𝓝 (b, x), Prepared (w z.1) t (h z.1) (k z.1) z.2 ∧
      (h z.1 z.2).PosDef ∧ (k z.1 z.2).Symm ∧ ConstraintsAt Λ (h z.1) (k z.1) z.2) :
    ∀ᶠ z in 𝓝 (b, X.cons t x), t < z.2 0 → Einstein Λ (tensor (w z.1)) z.2 := /-impl-/ by
  have n := nets (g := fun b => tensor (w b)) continuous_const (X.cons_zero t x).symm
    (continuous_unpack.continuousAt.comp hc)
    (fun b => Armed Λ t (w b) (h b) (k b)) (by
      filter_upwards [hr, localize hr, pair_tail_tendsto.eventually (localize hi)]
        with z r h i using ⟨tensor_temporal (r.reg.lower (by decide)) r.temp, h, i⟩)
  filter_upwards [n] with _ n hz
  obtain ⟨_, n, h⟩ := n hz.le
  exact n.evolve hz h

variable {J : ℕ∞} {g : Field4} {A : Harm} {d : X 4 → ℝ}

/-- Uniform match through a null boundary.

`g` solves vacuum on the pre-side of a horizon (`d ≥ 0`). Pass to
its harmonic coordinates. A second reduced metric (or a family)
which gets the same data on the pre-side must coincide there to the
future of the slice. -/
theorem match_gap (coords : ∀ᶠ z in 𝓝 (X.cons t x), Right J g t A z)
    (hd : NullGap g d (Ici t) (X.cons t x))
    (hg : ∀ᶠ z in 𝓝 (X.cons t x), t ≤ z 0 → 0 < d z → Einstein Λ g z)
    (hr : ∀ᶠ z in 𝓝 (b, X.cons t x), t ≤ z.2 0 → Ready Λ (w z.1) z.2)
    (hi : ∀ᶠ z in 𝓝 (b, x), 0 < d (X.cons t z.2) →
      Prepared (w z.1) t (h z.1) (k z.1) z.2 ∧
      data g t z.2 = (h z.1 z.2, k z.1 z.2)) :
    ∀ᶠ z in 𝓝 (b, X.cons t x), t ≤ z.2 0 → 0 ≤ d (A.F z.2) →
      tensor (w z.1) z.2 = A.H z.2 := /-impl-/ by
  have r := coords.self_of_nhds
  refine (twin_gap (b := b) (w' := w) (Λ := Λ) rfl r.temp1 (gap_pull rfl coords hd)
    (hr.mono fun _ h hz => (h hz).reg.tensor.continuousAt) ?_).mono fun _ e ht hp => (e ht hp).symm
  have hv := (right_tendsto r rfl).eventually hg
  filter_upwards [hr, pair_tail_tendsto.eventually (localize hi),
    continuousAt_snd.eventually
      (coords.eventually_nhds.and (hv.and (hd.reg.ev (by decide))))]
    with ⟨a, z⟩ hr hi ⟨r, hg, rd⟩ ht hp
  have rz := r.self_of_nhds
  refine twin_right (h := h a) (k := k a) r (hg (rz.side.mpr ht) hp) (hr ht) ?_
  intro e
  change 0 < d (A.F z) at hp
  rw [rz.fixed e] at hp
  have m := (tendsto_cons e).eventually (rd.continuousAt.eventually (lt_mem_nhds hp))
  have h := (hi.and m).mono fun _ h => h.1 h.2
  exact ⟨h.self_of_nhds.1, h.mono fun _ h => h.2⟩

/-- The gap remains null in the new coordinates. -/
theorem gap_coords (coords : ∀ᶠ z in 𝓝 (X.cons t x), Right J g t A z)
    (hd : NullGap g d (Ici t) (X.cons t x)) :
    NullGap A.H (d ∘ A.F) (Ici t) (X.cons t x) := /-impl-/
  gap_pull rfl coords hd

theorem pure_reg (Λ : ℝ) {p : X 4} {v : Ten ℝ} (ht : Temporal (unpack v)) :
    (pureGauge Λ).qeq.Reg J p v := /-impl-/
  qreg Λ ht

theorem pure_const (Λ : ℝ) (p q : X 4) :
    (pureGauge Λ).data p = (pureGauge Λ).data q := /-impl-/ by
  unfold pureGauge Frozen.data grad4
  simp only [pd_const]

end

-- begin internal

/-! ## Null edge gluing -/

variable {Λ t : ℝ} {x : X 3} {g g' : Field4} {A A' : Harm} {l : ℕ∞} {d d' : X 4 → ℝ}

namespace Pair
variable (H : Pair l g g' t A A' x)
include H
local notation "p" => (X.cons t x)

lemma edge_match (hd : NullGap g d (Ici t) p)
    (hg : ∀ᶠ z in 𝓝 p, t ≤ z 0 → 0 < d z → Einstein Λ g z)
    (hg' : ∀ᶠ z in 𝓝 p, t ≤ z 0 → Einstein Λ g' z)
    (hi : ∀ᶠ y in 𝓝 x, 0 < d (X.cons t y) → data g t y = data g' t y) :
    ∀ᶠ z in 𝓝 p, t ≤ z 0 → 0 ≤ d (A.F z) → A'.H z = A.H z := by
  let a y := (data g' t y).1
  let b y := (data g' t y).2
  refine (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
    (match_gap (b := ()) (w := fun _ => A'.w) (h := fun _ => a)
      (k := fun _ => b) H.a_right hd hg ?_ ?_)
  · have hv := (right_tendsto H.b_right.self_of_nhds rfl).eventually hg'
    filter_upwards [continuousAt_snd.eventually (H.b_right.eventually_nhds.and hv)]
      with _ ⟨r, hv⟩ ht
    exact ready_of_right r (hv (r.self_of_nhds.side.mpr ht))
  · filter_upwards [continuousAt_snd.eventually
        (hi.and (cons_cont.eventually H.b_right).eventually_nhds)]
      with _ ⟨e, r⟩ hp
    exact ⟨prepared_of_right r (.of_forall fun _ => rfl), e hp⟩

/-- Identification through the null edge. -/
lemma edge
    (hd : NullGap g d (Ici t) p) (hd' : NullGap g' d' (Ici t) p)
    (hg : ∀ᶠ z in 𝓝 p, t ≤ z 0 → 0 < d z → Einstein Λ g z)
    (hg' : ∀ᶠ z in 𝓝 p, t ≤ z 0 → Einstein Λ g' z)
    (hi : ∀ᶠ y in 𝓝 x, 0 < d (X.cons t y) → data g t y = data g' t y)
    (hs : ∀ᶠ y in 𝓝 x, SignType.sign (d (X.cons t y)) = SignType.sign (d' (X.cons t y))) :
    ∀ᶠ z in 𝓝 p, t ≤ z 0 →
      SignType.sign (d (bridge A A' z)) = SignType.sign (d' z) ∧
      (0 ≤ d' z → Iso g' g (bridge A A') z) := by
  have he := H.edge_match hd hg hg' hi
  have d₁ := gap_pull rfl H.a_right hd
  have d₁' : NullGap A'.H (d ∘ A.F) (Ici (p 0)) p := by
    refine ⟨d₁.mem, d₁.zero, d₁.reg, ?_⟩
    filter_upwards [d₁.null, he] with z h e ht hz
    rw [e ht hz.ge]
    exact h ht hz
  have hs' := d₁'.agree_future (gap_pull rfl H.b_right hd') H.b_right.self_of_nhds.temp1 (by
    filter_upwards [H.a_right, H.b_right, tail_tendsto.eventually hs] with z a b e hz
    rw [Function.comp_apply, Function.comp_apply, a.fixed hz, b.fixed hz]
    rwa [cons_tail_of (t := t) hz] at e)
  filter_upwards [H.b, H.tendsto_Y.eventually (H.a_right.and (he.and hs'))]
    with z b ⟨a, e, s⟩ hz
  have hy := b.left.side.mpr hz
  replace s := s hy
  rw [Function.comp_apply, Function.comp_apply, b.left.inverse] at s
  refine ⟨s, fun hp => b.left.trans a (e hy ?_)⟩
  rwa [← sign_nonneg_iff, s, sign_nonneg_iff]

end Pair

-- end internal

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Loc
