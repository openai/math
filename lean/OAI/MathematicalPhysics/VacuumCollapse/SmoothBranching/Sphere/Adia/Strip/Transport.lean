module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Adia.Strip.Lanes
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Transport on the strips

Continue from `Lanes`. The gas on the strip is constructed by injection
on both edges. We prove regularity, exactness in the wedge, bounds,
the radial area formula and stability for paired trials.

An issue through zero momentum is regularity where there are arbitrarily
old flights (injected very late). There we get a *germ* represented by
transport from a fixed late section, with its exact, regular gas.
Hence we have controls on compact times that are uniform over trials
(but at this step not required to be uniform in the slow-motion parameter).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Adia.Strip

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped RealArith

open Set Filter
open scoped Topology ContDiff FastInstances

variable {b ε A B H : ℝ} {m : ℕ} {C : ℝ → ℝ} {d : Side → Data} {r : Radial}
variable {v : Pot} {g : Gas} {a i : Side} {l : Lane}
variable {p : Phase} {s t u x y z : ℝ}

structure Feed (b ε : ℝ) (d : Side → Data) (A : ℝ) : Prop where
  nonneg : ∀ i w, 0 ≤ d i w
  support : ∀ i t u, d i (t,u) ≠ 0 →
    0 < u ∧ ∃ l, (sign i*ε,√u) ∈ corridor b l
  cap : ∀ i t u, u * d i (t,u)^2 ≤ A

/-- Full specification on the phase space; direct definition by cases,
using disjointness and unique hit times. -/
structure Law (b ε : ℝ) (C : ℝ → ℝ) (a : Side) (d : Side → Data)
    (A B : ℝ) (v : Pot) (g : Gas) : Prop extends Fine b ε C B v where
  feed : Feed b ε d A
  action : ∀ {p l t}, Hit b ε C a v p l t →
    g p = v.factor 1 p t * d (side a l) (t,v.U p t)
  witness : ∀ {p}, g p ≠ 0 → ∃ l t, Hit b ε C a v p l t

open Classical in
def run (b ε : ℝ) (C : ℝ → ℝ) (a : Side) (d : Side → Data) (v : Pot) : Gas :=
  fun p =>
    if hp : ∃ l t, Hit b ε C a v p l t then
      let t := hp.choose_spec.choose
      v.factor 1 p t * d (side a hp.choose) (t,v.U p t)
    else 0

lemma run_spec (a : Side) (h : Fine b ε C B v) (hf : Feed b ε d A) :
    Law b ε C a d A B v (run b ε C a d v) where
  toFine := h
  feed := hf
  action := by
    intro p l t ht
    unfold run; rw [dite_eq_left (show ∃ l t, Hit b ε C a v p l t from ⟨_,_,ht⟩)]
    generalize_proofs hp
    obtain ⟨hl,hr⟩ := h.unique hp.choose_spec.choose_spec ht
    simp only; rw [hr,hl]
  witness := by
    intro p hg
    by_contra hn; exact hg (by unfold run; rw [dite_eq_right hn])

namespace Law
variable (h : Law b ε C a d A B v g)
include h

lemma nonneg (p : Phase) : 0 ≤ g p := by
  by_cases hg : g p = 0
  · exact hg.ge
  obtain ⟨_,_,hp⟩ := h.witness hg
  rw [h.action hp]
  exact mul_nonneg (v.factor_pos ..).le (h.feed.nonneg ..)

lemma positive (hg : g p ≠ 0) : p.2 ∈ Ioc 0 (2*M b^2) := by
  obtain ⟨_,_,hp⟩ := h.witness hg
  exact ⟨h.momentum hp, h.momentum_le hp⟩

lemma vacuum (hn : p.2 ≤ 0) : g p = 0 := by
  by_contra hf; exact (h.positive hf).1.not_ge hn

lemma populated (hp : Hit b ε C a v p l t) (hg : g p ≠ 0) :
    d (side a l) (t,v.U p t) ≠ 0 := by
  rw [h.action hp, mul_ne_zero_iff] at hg; exact hg.2

lemma along_transport (hp : Hit b ε C a v p l t) (hs : t-s ∈ ages b ε l) :
    g p = v.factor 1 p s * g (v.fly p s) := by
  rw [h.action hp,h.action (h.shift hp hs),h.good.U_fly,← mul_assoc,h.good.factor_mul]

lemma anchor_at (he : p.1.2 = onEdge ε C a p.1.1) : g p = d a (p.1.1,p.2) := by
  by_cases hd : d a (p.1.1,p.2) = 0
  · by_contra hn
    obtain ⟨l,t,hp⟩ := h.witness (show g p ≠ 0 by rwa [← hd])
    obtain ⟨e,rfl⟩ := h.anchor_hit hp (by rw [here,he,onEdge,add_sub_cancel_left])
    exact hn (by rw [h.action hp,e,v.U_self,v.factor_self,one_mul])
  obtain ⟨hu,l,hc⟩ := h.feed.support _ _ _ hd
  have e : side a l = a := by
    cases l
    · rfl
    · exact h.corridor_side hc
  have hi := interior_subset (h.range_interior (h.base_momentum hc))
  rw [Real.sq_sqrt hu.le] at hi
  have hp := h.self (a:=a) (p:=p) (by rwa [e]) hi
  rw [h.action hp,e,v.U_self,v.factor_self,one_mul]

lemma early (hs : ∀ᶠ t in atBot, ∀ i u, d i (t,u) = 0) :
    ∀ᶠ s in atBot, ∀ y u, g ((s,y),u) ≠ 0 → |y-C s| < ε/2 := by
  obtain ⟨q,hq⟩ := eventually_atBot.mp hs
  filter_upwards [eventually_le_atBot (q - T b)] with s hs y u hg
  obtain ⟨l,t,hp⟩ := h.witness hg
  have ht : q < t := lt_of_not_ge fun hf => h.populated hp hg (hq t hf _ _)
  exact (h.old hp (by dsimp; rarith [hs,ht])).2.trans (by rarith [h.pos])

lemma active (hp : Hit b ε C a v p l t) (hg : g p ≠ 0) :
    (sign (side a l)*ε,√(v.U p t)) ∈ corridor b l := by
  obtain ⟨hu,l',hc⟩ := h.feed.support _ _ _ (h.populated hp hg)
  have h₁ := h.sqrt_range hp.inj
  have h₂ := h.base_momentum hc
  have hs : M b*ε < 1 := by rarith [h.slow',h.bnd.2]
  have e : l' = l := by
    cases l <;> cases l'
    · rfl
    · exact ((h₁.1.trans h₂.2.le).not_gt hs).elim
    · exact ((h₂.1.le.trans h₁.2).not_gt hs).elim
    · exact congrArg _ (h.corridor_side hc)
  exact e ▸ hc

lemma active_gap (hp : Hit b ε C a v p l t)
    (hc : (sign (side a l)*ε,√(v.U p t)) ∈ corridor b l) :
    v.U p t ∈ interior (rangeU b ε l) := by
  have hi := h.range_interior (h.base_momentum hc)
  rwa [Real.sq_sqrt (h.u_mem hp.inj).1.le] at hi

end Law

/-! ## Smooth feed ending in an exact profile -/

structure Final (b ε : ℝ) (C : ℝ → ℝ) (d : Side → Data)
    (m : ℕ) (H : ℝ) (r : Radial) : Prop where
  one : 1 ≤ m
  cd_C : ContDiff ℝ m C
  cd_data : ∀ i, ContDiff ℝ m (d i)
  data_eq : ∀ i s, H ≤ s → ∀ u, d i (s,u) = r.pulse.gas ((s,onEdge ε C i s),u)
  slope_at : ∀ s, H ≤ s → ∀ y, |y-C s| ≤ 2*ε → slope b (y-C s) (r.q y)
  frozen : ∀ s, H ≤ s → ∀ y, |y-C s| ≤ 2*ε → r.FrozenAt y
  cd_gas : ∀ p : Phase, H ≤ p.1.1 → |here C p| ≤ 2*ε → ContDiffAt ℝ m r.pulse.gas p
  band : ∀ p : Phase, H ≤ p.1.1 → |here C p| ≤ 2*ε → r.pulse.gas p ≠ 0 →
    0 < p.2 ∧ Band (r.q p.1.2) √p.2

def Exact (b ε : ℝ) (C : ℝ → ℝ) (a : Side) (H : ℝ) (r : Radial) (v : Pot) : Prop :=
  ∀ s y, (s,y) ∈ wedge b ε C a H → v.q (s,y) = r.q y ∧ v.k (s,y) = r.k y

lemma Final.le (hf : Final b ε C d m H r) : 1 ≤ (m : ℕ∞ω) := by exact_mod_cast hf.one

lemma Small.after (h : Small b ε) {q : ℝ × ℝ} (hw : q ∈ wedge b ε C a H) :
    H ≤ q.1 := ((h.isWedge ..).subset _ _ hw).1

namespace Law

variable (h : Law b ε C a d A B v g) (hf : Final b ε C d m H r) (he : Exact b ε C a H r v)
include h hf he

lemma path_exact (hw : p.1 ∈ wedge b ε C a H) (hp : Hit b ε C a v p l t)
    (s) (hs : s ∈ uIcc p.1.1 t) :
    r.FrozenAt (v.Y p s) ∧ v.q (s,v.Y p s) = r.q (v.Y p s) ∧ v.k (s,v.Y p s) = r.k (v.Y p s) := by
  have w := h.path_wedge hp hw hs
  exact ⟨hf.frozen _ (h.after w) _ w.1, he _ _ w⟩

lemma exact_gap (hw : p.1 ∈ wedge b ε C a H) (hc : (here C p, √p.2) ∈ corridor b l)
    (hp : Hit b ε C a v p l t) : v.U p t ∈ interior (rangeU b ε l) := by
  have hl := h.good.link (h.momentum hp) (h.path_exact hf he hw hp)
  have w := h.path_wedge hp hw right_mem_uIcc
  have hq := hf.slope_at t (h.after w) _ w.1
  rw [show v.Y p t - C t = sign (side a l)*ε from hp.X_edge] at hq
  have hq' := hf.slope_at _ (h.after hw) _ hw.1
  have hi := h.energy_gap hq (h.sqrt_range hp.inj)
    (hl.energy.symm ▸ h.energy_corridor hw.1 hq' hl.start hc)
  have hx := h.range_interior hi
  rwa [Real.sq_sqrt (h.u_mem hp.inj).1.le] at hx

lemma backfill (hw : p.1 ∈ wedge b ε C a H) (hg : r.pulse.gas p ≠ 0) :
    ∃ l t, Hit b ε C a v p l t := by
  obtain ⟨hu,hb⟩ := hf.band p (h.after hw) hw.1 hg
  have hz := Real.sqrt_pos.mpr hu
  obtain ⟨l,hc⟩ := h.on_corridor hw.1 (hf.slope_at _ (h.after hw) _ hw.1) hz hb
  let τ := fun x => p.1.1 - price b ε a (here C p) + price b ε a x
  have hτ : Continuous τ := continuous_const.add (cont_price ..)
  refine ⟨l, ?_⟩
  have ep : ((τ (here C p), C (τ (here C p)) + here C p),(√p.2)^2) = p := by
    simp [τ,here,Real.sq_sqrt hu.le]
  rw [← ep]
  refine h.cover (hf.cd_C.of_le hf.le) a hτ
    ⟨lt_min h.pos hz, min_le_left ..⟩ ?_ hw.1 (min_le_right ..) (interior_subset hc)
  intro x z hx hz' hc' t hp
  have hz'' := (lt_min h.pos hz).trans_le hz'
  refine h.exact_gap hf he ?_ ?_ hp
  · simp only [wedge,mem_ofPred_eq,add_sub_cancel_left]
    exact ⟨hx, by unfold τ here; rarith [hw.2]⟩
  · simpa only [here,add_sub_cancel_left, Real.sqrt_sq hz''.le]

lemma wedge_eq (hw : p.1 ∈ wedge b ε C a H) : g p = r.pulse.gas p := by
  by_cases hp : ∃ l t, Hit b ε C a v p l t
  · obtain ⟨l,t,hp⟩ := hp
    rw [h.action hp,hf.data_eq _ _ (h.after (h.path_wedge hp hw right_mem_uIcc)),
      ← hp.edge]
    exact (h.good.exact_gas (h.path_exact hf he hw hp)).symm
  have hg : g p = 0 := by by_contra hf; exact hp (h.witness hf)
  have hr : r.pulse.gas p = 0 := by by_contra hh; exact hp (h.backfill hf he hw hh)
  exact hg.trans hr.symm

end Law

/-! ## Regularity and boundedness

Germs at points reached by an interior label are straightforward, as are
germs outside the support. To cover the possible accumulation of old labels,
take a late time `L` and a bound `q` on age so large that, for larger ages,
the injection was later than `L+T`. At a point in the closed support, either:

* there is already a bounded-age visit with momentum in the corridor
  (a closed condition); or
* this does not happen even nearby, and population is transported
  through time `L`, giving a visit represented by the smooth gas there.

The case distinction is also quantitative on a compact time interval.
-/

def payload (d : Side → Data) (i : Side) (p : Phase) : ℝ := d i (p.1.1,p.2)

lemma Fine.deriv_edge (h : Fine b ε C B v) (i : Side) (s : ℝ) :
    HasDerivAt (onEdge ε C i) (deriv C s) s := (h.diff s).hasDerivAt.add_const _

lemma Final.cd_payload (hf : Final b ε C d m H r) (i : Side) :
    ContDiff ℝ m (payload d i) := (hf.cd_data i).comp (by fun_prop)

namespace Law

variable (h : Law b ε C a d A B v g) (hf : Final b ε C d m H r)
include h

include hf in
lemma visit_edge (hz : |here C p| ≤ 2*ε)
    (hp : Hit b ε C a v p l t)
    (hc : (sign (side a l)*ε,√(v.U p t)) ∈ corridor b l) :
    v.Visit 1 g m p t (Pot.edgeEq (onEdge ε C (side a l))) (payload d (side a l)) := by
  refine .edge hf.one hp.edge (hf.cd_C.add contDiff_const).contDiffAt ?_
    (hf.cd_payload _).contDiffAt ?_
  · rw [(h.deriv_edge ..).deriv]
    intro he
    have hw := h.transverse hp
    simp only [speed,Pot.fly] at hw
    rw [show v.q (t,v.Y p t) - deriv C t + v.U p t/2 = 0 by rarith [he], abs_zero] at hw
    rarith [hw,h.bε]
  · filter_upwards [h.nearby_hit hp hz (h.active_gap hp hc)] with w hw e
    exact h.action (hw e)

lemma closed_young {lo hi : ℝ} :
    IsClosed {p | ∃ l, ∃ t ∈ Icc lo hi, Hit b ε C a v p l t ∧
      (sign (side a l)*ε,√(v.U p t)) ∈ corridor b l} := by
  rw [ofPred_exists]
  exact isClosed_iUnion_of_finite (fun l => closed_proj isCompact_Icc ((h.closed_hit ..).inter
    ((closed_corridor ..).preimage
      ((continuous_const (y := sign (side a l)*ε)).prodMk h.good.cd_U.continuous.sqrt))))

lemma late_go (hs : p.1.1 ≤ s) (hp : Hit b ε C a v p l t) (ht : s + T b ≤ t) :
    |X C v p s| ≤ ε ∧ |v.U p s| ≤ 1/4 ∧
    g p = v.factor 1 p s * g (v.fly p s) := by
  have g' := h.along hp (Icc_subset_uIcc ⟨hs,by rarith [ht,h.T100]⟩)
  obtain ⟨⟨i,rfl⟩,hx⟩ := h.old g' (by dsimp only [Pot.fly]; rarith [ht])
  exact ⟨hx.le.trans (by rarith [h.pos]),(abs_of_pos (h.momentum g')).trans_le
    ((h.tail g').trans (by rarith [h.bε_le,h.tiny])), h.along_transport hp g'.age⟩

lemma late_return (hs : p.1.1 ≤ s) (hu : v.U p s < 1/2) (hg : g (v.fly p s) ≠ 0) :
    g p = v.factor 1 p s * g (v.fly p s) := by
  obtain ⟨l,t,hp⟩ := h.witness hg
  cases l with
  | none =>
    have hx : 3/4 ≤ v.U p s := h.fast hp
    rarith [hu,hx]
  | some i =>
    have ht : -T b ≤ t-s := hp.age
    have g' := h.shift hp (r:=p.1.1) (mem_Ici.mpr (by rarith [ht,hs]))
    rw [h.good.back] at g'
    exact h.along_transport g' hp.age

variable {L lo : ℝ} (he : Exact b ε C a H r v)
include hf he

lemma alternative (hw : ∀ y, |y-C L| ≤ 2*ε → (L,y) ∈ wedge b ε C a H)
    (hp : p.1.1 ∈ Ioo (lo+T b) L) :
    (∀ᶠ w in 𝓝 p, g w = 0) ∨
    (∃ l, ∃ t ∈ Icc lo (L+T b), Hit b ε C a v p l t ∧
      (sign (side a l)*ε,√(v.U p t)) ∈ corridor b l) ∨
    (v.Visit 1 g m p L (Pot.timeEq L) r.pulse.gas ∧
      |v.U p L| ≤ 1/4 ∧ ∀ s ∈ Ioc p.1.1 L, |X C v p s| ≤ ε) := by
  refine or_iff_not_imp_left.mpr fun hfq => or_iff_not_imp_left.mpr fun hy => ?_
  have key (s : ℝ) (hs : s ∈ Ioc p.1.1 L) :
      ∀ᶠ w in 𝓝 p, g w ≠ 0 → |X C v w s| ≤ ε ∧ |v.U w s| ≤ 1/4 ∧
      g w = v.factor 1 w s * g (v.fly w s) := by
    filter_upwards [continuousAt_fst.fst.eventually (Ioo_mem_nhds hp.1 hs.1),
      (h.closed_young (lo:=lo) (hi:=L+T b)).isOpen_compl.mem_nhds hy] with w hw hny hg
    obtain ⟨l,t,ht⟩ := h.witness hg
    apply h.late_go hw.2.le ht
    by_contra! hf
    exact hny ⟨_,_,⟨by rarith [hw.1,h.age_lower ht.age],by rarith [hf,hs.2]⟩,ht,h.active ht hg⟩
  have hX (s) : Continuous (fun w => |X C v w s|) :=
    ((h.good.cd_Y.continuous.comp (continuous_id.prodMk continuous_const)).sub continuous_const).abs
  have hU (s) : Continuous (fun w => |v.U w s|) :=
    (h.good.cd_U.continuous.comp (continuous_id.prodMk continuous_const)).abs
  have both (s) (hs : s ∈ Ioc p.1.1 L) : |X C v p s| ≤ ε ∧ |v.U p s| ≤ 1/4 := by
    by_contra hn
    have hc := (isClosed_le (hX s) (continuous_const (y:=ε))).inter
      (isClosed_le (hU s) (continuous_const (y:=1/4)))
    apply hfq
    filter_upwards [hc.isOpen_compl.mem_nhds (x:=p) hn,key s hs] with w hw hk
    by_contra hg
    exact hw ⟨(hk hg).1,(hk hg).2.1⟩
  have hL : L ∈ Ioc p.1.1 L := ⟨hp.2,le_rfl⟩
  obtain ⟨hx,hu⟩ := both L hL
  have hx' : |X C v p L| < 2*ε := by rarith [hx,h.pos]
  have hw' := hw _ hx'.le
  refine ⟨.time hf.one (hf.cd_gas _ (h.after hw') hx'.le) ?_,hu,fun s hs => (both s hs).1⟩
  filter_upwards [(hX L).continuousAt.eventually (gt_mem_nhds hx'),
    (hU L).continuousAt.eventually (gt_mem_nhds (hu.trans_lt (by rarith : (1:ℝ)/4 < 1/2))),
    continuousAt_fst.fst.eventually (gt_mem_nhds hp.2), key L hL] with w hx hu hs hk
  rw [← h.wedge_eq hf he (p:=v.fly w L) (hw _ hx.le)]
  by_cases hg : g w = 0
  · by_cases hg' : g (v.fly w L) = 0
    · rw [hg,hg',mul_zero]
    · exact h.late_return hs.le (abs_lt.mp hu).2 hg'
  · exact (hk hg).2.2

end Law

lemma Small.choose_late (h : Small b ε) (C : ℝ → ℝ) (a : Side) (H s : ℝ) :
    ∃ L, s < L ∧ H < L ∧ ∀ y, |y-C L| ≤ 2*ε → (L,y) ∈ wedge b ε C a H := by
  apply Eventually.exists (f:=atTop)
  filter_upwards [eventually_gt_atTop s,eventually_gt_atTop H,(h.isWedge C a H).late]
    with L hs hH hw
  exact ⟨hs,hH,fun _ hy => hw _ (mem_seg.mpr hy)⟩

namespace Law

variable (h : Law b ε C a d A B v g) (hf : Final b ε C d m H r) (he : Exact b ε C a H r v)
include h hf he

lemma visit (hp : |here C p| ≤ 2*ε) :
    ∃ t φ f, v.Visit 1 g m p t φ f ∧
      (|here C p| < 2*ε → ∀ s ∈ uIcc p.1.1 t, |X C v p s| < 2*ε) := by
  obtain ⟨L,hl,-,hw⟩ := h.choose_late C a H p.1.1
  rcases h.alternative hf he (lo:=p.1.1-T b-1) hw ⟨by rarith,hl⟩ with
    hz|⟨_,_,-,ht,hc⟩|⟨hv,-,hx⟩
  · refine ⟨_,_,_,.vacuum v 1 hf.one hz,fun h' => ?_⟩
    simp [X_self,h']
  · exact ⟨_,_,_,h.visit_edge hf hp ht hc,fun h' _ hs => h.path_lt ht h' hs⟩
  · refine ⟨_,_,_,hv,fun h' s hs => ?_⟩
    rw [uIcc_of_le hl.le] at hs
    rcases hs.1.eq_or_lt with rfl|hs'
    · rwa [X_self]
    · exact (hx _ ⟨hs',hs.2⟩).trans_lt (by rarith [h.pos])

lemma cd (hp : |here C p| ≤ 2*ε) : ContDiffAt ℝ 1 g p := by
  obtain ⟨_,_,_,hv,-⟩ := h.visit hf he hp
  exact hv.cd h.good

lemma gain {j : ℕ} (hj : j < m)
    (hs : ∀ s y, |y-C s| < 2*ε → v.Smooth j (s,y)) (hp : |here C p| < 2*ε) :
    ContDiffAt ℝ (j+1:ℕ) g p := by
  obtain ⟨_,_,_,hv,hx⟩ := h.visit hf he hp.le
  exact hv.gain h.good hj (fun _ ht => hs _ _ (hx hp _ ht))

lemma transport (hy : |y-C s| ≤ 2*ε) : v.Transport g (s,y) := by
  intro u
  obtain ⟨_,_,_,hv,-⟩ := h.visit hf he (p:=((s,y),u)) hy
  exact (hv.carries h.good).eqn

end Law

/-! ### Uniform bounds over trials -/

def tight {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (Z : ℝ) (f : E → ℝ) (x : E) : Prop :=
  |f x| ≤ Z ∧ ‖fderiv ℝ f x‖ ≤ Z

lemma tight_compact {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {J : Set E}
    (hj : IsCompact J) {f : E → ℝ} (hf : ∀ x ∈ J, ContDiffAt ℝ 1 f x) :
    ∀ᶠ Z in atTop, ∀ x ∈ J, tight Z f x := by
  obtain ⟨q,hq⟩ := hj.bddAbove_image (f:=fun x => max |f x| ‖fderiv ℝ f x‖) (fun x hx =>
    ContinuousAt.continuousWithinAt ((hf x hx).continuousAt.abs.max
      ((hf x hx).continuousAt_fderiv one_ne_zero).norm))
  filter_upwards [eventually_ge_atTop q] with Z hz x hx
  exact max_le_iff.mp ((hq (mem_image_of_mem _ hx)).trans hz)

structure Large (b ε Z : ℝ) : Prop where
  two : 2 ≤ Z
  speed : (b*ε/10)⁻¹ ≤ Z
  momentum : 2*M b^2 ≤ Z

lemma large (b ε : ℝ) : ∀ᶠ Z in atTop, Large b ε Z := by
  filter_upwards [eventually_ge_atTop _, eventually_ge_atTop _, eventually_ge_atTop _] with Z x y z
  exact ⟨x,y,z⟩

namespace Law

variable (h : Law b ε C a d A B v g) (hf : Final b ε C d m H r)
variable {Z : ℝ} (hz : Large b ε Z)
include h hz

lemma q_le (hy : |y-C s| ≤ 2*ε) : |v.q (s,y)| ≤ Z :=
  (h.q_small (hy.trans h.large.le)).trans (by rarith [hz.two])

lemma u_le (hg : g p ≠ 0) : |p.2| ≤ Z :=
  (abs_of_pos (h.positive hg).1).trans_le ((h.positive hg).2.trans hz.momentum)

include hf in
lemma cost_edge (hg : g p ≠ 0) (hx : |here C p| ≤ 2*ε)
    (hp : Hit b ε C a v p l t) (ht : |t-p.1.1| ≤ Z)
    (hd : ∀ i, ∀ u ∈ Ioc 0 (M b ^ 2), tight Z (d i) (t,u)) :
    v.VisitCost p t (Pot.edgeEq (onEdge ε C (side a l))) (payload d (side a l)) Z := by
  obtain ⟨hd,hd'⟩ := hd (side a l) _ (h.u_mem hp.inj)
  refine ⟨ht,h.u_le hz hg,h.q_le hz hx,h.q_le hz (h.path_le hp hx right_mem_uIcc),
    ?_,hd,?_,?_⟩
  · rw [Pot.speed_edgeEq _ (h.deriv_edge ..)]
    have htr := h.transverse hp
    unfold speed at htr
    rw [sub_add_eq_add_sub] at htr
    exact (inv_anti₀ (by rarith [h.bε]) htr).trans hz.speed
  · exact (Pot.grad_edgeEq (h.deriv_edge ..)).le.trans (by rarith [hz.two,h.deriv_le (v.fly p t).1.1,h.tiny])
  · let w := Grad.id (v.fly p t)
    have hdata : Grad (d (side a l)) (t,v.U p t) Z :=
      ⟨((hf.cd_data _).of_le hf.le).contDiffAt.differentiableAt_one,hd'⟩
    exact ((w.fst.fst.prod w.snd).andThen hdata rfl).le.trans (mul_one Z).le

lemma cost_late (hg : g p ≠ 0) (hx : |here C p| ≤ 2*ε)
    (hq : |X C v p t| ≤ 2*ε) (ht : |t-p.1.1| ≤ Z)
    (hd : tight Z r.pulse.gas (v.fly p t)) :
    v.VisitCost p t (Pot.timeEq t) r.pulse.gas Z := by
  have h1 : 1 ≤ Z := by rarith [hz.two]
  exact ⟨ht,h.u_le hz hg,h.q_le hz hx,h.q_le hz hq,by rwa [Pot.speed_timeEq,abs_one,inv_one],
    hd.1,(Pot.grad_timeEq ..).le.trans h1,hd.2⟩

end Law

/-- Locally in time. Bound not required to be standard. -/
lemma Final.uniform (hf : Final b ε C d m H r) (h : Small b ε)
    (a : Side) (A B S : ℝ) :
    ∃ Q, ∀ v g, Law b ε C a d A B v g → Exact b ε C a H r v →
      ∀ p : Phase, |p.1.1| ≤ S → |here C p| ≤ 2*ε → tight Q g p := by
  obtain ⟨L,hL,hH,hw⟩ := h.choose_late C a H S
  let lo := -S-T b-1
  have hd : ∀ᶠ Z in atTop, ∀ i, ∀ w ∈ Icc lo (L+T b) ×ˢ Icc 0 (M b^2), tight Z (d i) w :=
    eventually_all.mpr fun i => tight_compact (isCompact_Icc.prod isCompact_Icc)
      (fun _ _ => ((hf.cd_data i).of_le hf.le).contDiffAt)
  have hr : ∀ᶠ Z in atTop,
      ∀ p ∈ ({L} ×ˢ (box ε C a).seg L) ×ˢ Icc (-(1/4)) (1/4), tight Z r.pulse.gas p := by
    refine tight_compact ((isCompact_singleton.prod isCompact_Icc).prod isCompact_Icc) ?_
    rintro ⟨⟨s,y⟩,u⟩ ⟨⟨hs,hy⟩,-⟩
    obtain rfl : s = L := hs
    exact (hf.cd_gas _ hH.le (mem_seg.mp hy)).of_le hf.le
  obtain ⟨Z,⟨⟨hz,ht⟩,hd⟩,hr⟩ :=
    ((((large b ε).and (eventually_ge_atTop (L+T b-lo))).and hd).and hr).exists
  obtain ⟨Q,hQ,hb⟩ := Pot.Visit.bound 1 B Z
  refine ⟨Q,fun v g hv he p hs hx => bound_of_pop hQ (Eventually.of_forall hv.nonneg) fun hg => ?_⟩
  have hp : p.1.1 ∈ Ioo (lo+T b) L :=
    ⟨by unfold lo; rarith [(abs_le.mp hs).1],(abs_le.mp hs).2.trans_lt hL⟩
  have time : ∀ t ∈ Icc lo (L+T b), |t-p.1.1| ≤ Z := by
    intro t hh
    exact abs_le.mpr ⟨by rarith [hh.1,hp.2,h.T100,ht], by rarith [hh.2,hp.1,h.T100,ht]⟩
  rcases hv.alternative hf he hw hp with hvac|⟨_,_,hh,hi,hc⟩|⟨hl,hu,hy⟩
  · exact (hg hvac.self_of_nhds).elim
  · exact hb (hv.visit_edge hf hx hi hc) hv.good
      (hv.cost_edge hf hz hg hx hi (time _ hh)
        (fun _ _ hu => hd _ _ ⟨hh,Ioc_subset_Icc_self hu⟩))
  · have hx' := (hy L ⟨hp.2,le_rfl⟩).trans (by rarith [h.pos] : ε ≤ 2*ε)
    exact hb hl hv.good (hv.cost_late hz hg hx hx'
      (time L ⟨by rarith [hp.1,hp.2,h.T100],by rarith [h.T100]⟩)
      (hr _ ⟨⟨rfl,mem_seg.mpr hx'⟩,abs_le.mp hu⟩))

/-- At an edge, via a standard bound on data derivatives and values. -/
lemma Small.edge_uniform (h : Small b ε) (B P : ℝ) :
    ∃ Q, ∀ {C a d m H r A v g p},
      Final b ε C d m H r → Law b ε C a d A B v g →
      (∀ i t, ∀ u ∈ Ioc 0 (M b^2), tight P (d i) (t,u)) →
      |here C p| = ε → tight Q g p := by
  obtain ⟨Z,⟨hz,hP⟩,ht⟩ := (((Strip.large b ε).and (eventually_ge_atTop P)).and
    (eventually_ge_atTop (T b))).exists
  obtain ⟨Q,hQ,hb⟩ := Pot.Visit.bound 1 B Z
  refine ⟨Q,fun {C a d m H r A v g p} hf hv hd he =>
    bound_of_pop hQ (Eventually.of_forall hv.nonneg) fun hg => ?_⟩
  have hx := he.le.trans (by rarith [h.pos] : ε ≤ 2*ε)
  obtain ⟨_,_,hi⟩ := hv.witness hg
  apply hb (hv.visit_edge hf hx hi (hv.active hi hg)) hv.good
  refine hv.cost_edge hf hz hg hx hi ((abs_le.mpr ⟨h.age_lower hi.age,?_⟩).trans ht)
    (fun _ _ hu => ⟨(hd _ _ _ hu).1.trans hP,(hd _ _ _ hu).2.trans hP⟩)
  by_contra! hf
  rarith [(hv.old hi hf.le).2,he,h.pos]

/-! ## Area

Work at one observer time in both spaces: labels (elapsed time,
injection momentum) and strip observations (radius, final momentum).
The change of variables gives an area formula for weighted moments.
-/

open MeasureTheory

structure Bench where
  ε : ℝ
  C : ℝ → ℝ
  a : Side
  d : Side → Data
  s : ℝ

abbrev Plane := ℝ × ℝ

def labels (b ε : ℝ) (l : Lane) : Set Plane :=
  ages b ε l ×ˢ rangeU b ε l

lemma meas_labels (b ε : ℝ) (l : Lane) : MeasurableSet (labels b ε l) :=
  (closed_ages ..).measurableSet.prod measurableSet_Icc

namespace Bench

variable (c : Bench) (v : Pot)

def D := box c.ε c.C c.a
def seg := c.D.seg c.s
def anchor := c.D.a c.s
def edge (l : Lane) := onEdge c.ε c.C (side c.a l)

def start (l : Lane) (w : Plane) : Phase :=
  ((c.s+w.1, c.edge l (c.s+w.1)),w.2)

def sample (l : Lane) (w : Plane) := c.d (side c.a l) (c.s+w.1,w.2)

def flux (l : Lane) (w : Plane) := |speed c.C v (c.start l w)|

def land (l : Lane) := v.launch (c.edge l) c.s

def logU (l : Lane) (w : Plane) := v.age (c.start l w) c.s

def loss (l : Lane) (w : Plane) := Real.exp (-2*w.1 - c.logU v l w)

def mass (l : Lane) (w : Plane) :=
  (c.sample l w)^2 * c.flux v l w * c.loss v l w / 2

def cost (n : ℕ) (J : Set ℝ) (f : ℝ → ℝ) (l : Lane) (w : Plane) :=
  J.indicator f (c.land v l w).1 * (c.land v l w).2 ^ n * c.mass v l w

def obs (w : Plane) : Phase := ((c.s,w.1),w.2)

def look (g : Gas) (n : ℕ) (J : Set ℝ) (f : ℝ → ℝ) (w : Plane) :=
  J.indicator f w.1 * (w.2 ^ n * g (c.obs w)^2 / 2)

lemma mass_nonneg (l : Lane) (w : Plane) : 0 ≤ c.mass v l w :=
  div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (abs_nonneg _)) (Real.exp_pos _).le)
    (by norm_num)

lemma mem {y} : y ∈ c.seg ↔ |y-c.C c.s| ≤ 2*c.ε := mem_seg

end Bench

structure Run (b A B : ℝ) (c : Bench) (v : Pot) (g : Gas) : Prop
    extends Law b c.ε c.C c.a c.d A B v g where
  cont : ∀ p, |here c.C p| ≤ 2*c.ε → ContinuousAt g p

namespace Run

variable {c : Bench} (h : Run b A B c v g) {w : Plane}
include h

lemma back (l w) : v.fly (c.obs (c.land v l w)) (c.s+w.1) = c.start l w :=
  h.good.back _ _

lemma U_back (l w) : v.U (c.obs (c.land v l w)) (c.s+w.1) = w.2 :=
  congrArg Prod.snd (h.back l w)

lemma landed (hw : w ∈ labels b c.ε l) :
    Hit b c.ε c.C c.a v (c.obs (c.land v l w)) l (c.s+w.1) where
  edge := congrArg (fun z => z.1.2) (h.back l w)
  inj := (h.U_back l w).symm ▸ hw.2
  age := by simpa only [Bench.obs, add_sub_cancel_left] using hw.1

lemma positive_land (hw : w ∈ labels b c.ε l) : 0 < (c.land v l w).2 :=
  h.momentum (h.landed hw)

lemma age_land (l w) : v.age (c.obs (c.land v l w)) (c.s+w.1) = -c.logU v l w := by
  change v.age (v.fly (c.start l w) _) _ = _
  rw [h.good.age_fly,show v.age (c.start l w) (c.s+w.1) = 0 from v.age_self _,zero_sub]
  rfl

lemma gas_land (hw : w ∈ labels b c.ε l) :
    g (c.obs (c.land v l w)) =
      Real.exp (-w.1-2*c.logU v l w) * c.sample l w := by
  rw [h.action (h.landed hw), h.U_back, Pot.factor,h.age_land]
  rw [show (1 * ((c.obs (c.land v l w)).1.1 - (c.s+w.1)) + 2 * -c.logU v l w) =
    -w.1 - 2*c.logU v l w by unfold Bench.obs; dsimp only; ring]
  rfl

lemma unique_land {l' : Lane} {w' : Plane}
    (hw : w ∈ labels b c.ε l) (hw' : w' ∈ labels b c.ε l')
    (e : c.land v l w = c.land v l' w') :
    l = l' ∧ w = w' := by
  have hi := h.landed hw
  rw [e] at hi
  obtain ⟨hl,ht⟩ := h.unique hi (h.landed hw')
  exact ⟨hl,Prod.ext (add_left_cancel ht) (by rw [← h.U_back l w,e,ht,h.U_back])⟩

lemma disjoint : Pairwise (Function.onFun Disjoint (fun l => c.land v l '' labels b c.ε l)) := by
  intro _ _ hn
  apply disjoint_left.mpr
  rintro _ ⟨_,hw,rfl⟩ ⟨_,hw',e⟩
  exact hn (h.unique_land hw hw' e.symm).1

lemma inj (l) : InjOn (c.land v l) (labels b c.ε l) :=
  fun _ hw _ hw' e => (h.unique_land hw hw' e).2

lemma in_image (hg : g (c.obs w) ≠ 0) :
    w ∈ ⋃ l, c.land v l '' labels b c.ε l := by
  obtain ⟨l,t,hp⟩ := h.witness hg
  let z := (t-c.s,v.U (c.obs w) t)
  refine mem_iUnion.mpr ⟨l,z,⟨hp.age,hp.inj⟩,?_⟩
  have e : c.start l z = v.fly (c.obs w) t := by
    simp only [Bench.start,z,add_sub_cancel,Pot.fly,hp.edge]; rfl
  have hl : c.obs (c.land v l z) = c.obs w := by
    change v.fly (c.start l z) _ = _
    rw [e]; exact h.good.back ..
  exact congrArg (fun p => (p.1.2,p.2)) hl

lemma der (l) : ∀ w ∈ labels b c.ε l, HasFDerivWithinAt (c.land v l)
    (fderiv ℝ (c.land v l) w) (labels b c.ε l) w :=
  fun _ _ => (h.good.launch_rule _ _ _ (h.deriv_edge ..)).1.hasFDerivAt.hasFDerivWithinAt

lemma det (l w) : |(fderiv ℝ (c.land v l) w).det| =
    c.flux v l w * Real.exp (3*c.logU v l w) := by
  rw [Bench.land,Bench.edge, (h.good.launch_rule _ _ _ (h.deriv_edge ..)).2, abs_mul,
    abs_of_pos (Real.exp_pos _), abs_sub_comm, Bench.flux,speed,sub_add_eq_add_sub]
  rfl

variable {J : Set ℝ} {f : ℝ → ℝ}

lemma pullback (n) (J) (f) (hw : w ∈ labels b c.ε l) :
    |(fderiv ℝ (c.land v l) w).det| • c.look g n J f (c.land v l w) =
    c.cost v n J f l w := by
  have e : c.loss v l w = Real.exp (3*c.logU v l w) * Real.exp (-w.1-2*c.logU v l w)^2 := by
    rw [Bench.loss,pow_two,← Real.exp_add,← Real.exp_add]
    congr 1; ring
  rw [smul_eq_mul,h.det,Bench.look,h.gas_land hw,Bench.cost,Bench.mass,e]
  ring

lemma int_look (n) (hj : IsCompact J) (hs : J ⊆ c.seg) (hf : Continuous f) :
    Integrable (c.look g n J f) := by
  let K := J ×ˢ Icc 0 (2*M b^2)
  have hk : IsCompact K := hj.prod isCompact_Icc
  have e : c.look g n J f =
      K.indicator (fun w => f w.1 * (w.2^n * g (c.obs w)^2 / 2)) := by
    funext w
    unfold Bench.look
    by_cases hw : w ∈ K
    · rw [indicator_of_mem hw,indicator_of_mem hw.1]
    rw [indicator_of_notMem hw]
    by_cases hy : w.1 ∈ J
    · have hg : g (c.obs w) = 0 := by
        by_contra hn; exact hw ⟨hy,Ioc_subset_Icc_self (h.positive hn)⟩
      rw [hg]; ring
    · rw [indicator_of_notMem hy,zero_mul]
  rw [e,integrable_indicator_iff hk.measurableSet]
  refine ContinuousOn.integrableOn_compact hk (fun w hw => ContinuousAt.continuousWithinAt ?_)
  have ho : ContinuousAt c.obs w := by unfold Bench.obs; fun_prop
  have hg := (h.cont (c.obs w) (c.mem.mp (hs hw.1))).comp ho
  exact (hf.continuousAt.comp continuousAt_fst).mul
    (((continuousAt_snd.pow _).mul (hg.pow _)).div_const _)

omit h in
lemma radial (c : Bench) (g) (n) (J : Set ℝ) (f) :
    (fun y => ∫ u, c.look g n J f (y,u)) = J.indicator (fun y => f y * μ g n c.s y) := by
  funext y
  unfold Bench.look
  simp only [integral_const_mul,integral_div]
  by_cases hy : y ∈ J
  · rw [indicator_of_mem hy,indicator_of_mem hy]; rfl
  · rw [indicator_of_notMem hy,indicator_of_notMem hy,zero_mul]

lemma int_μ (n) (hj : IsCompact J) (hs : J ⊆ c.seg) (hf : Continuous f) :
    IntegrableOn (fun y => f y * μ g n c.s y) J := by
  rw [← integrable_indicator_iff hj.measurableSet,← radial]
  exact Integrable.integral_prod_left (h.int_look n hj hs hf)

local instance : (volume : Measure Plane).IsAddHaarMeasure :=
  inferInstanceAs ((volume.prod volume : Measure Plane).IsAddHaarMeasure)

lemma int_cost (n) (hj : IsCompact J) (hs : J ⊆ c.seg) (hf : Continuous f) (l) :
    IntegrableOn (c.cost v n J f l) (labels b c.ε l) :=
  ((integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume (meas_labels ..)
    (h.der l) (h.inj l) _).mp (h.int_look n hj hs hf).integrableOn).congr_fun
      (fun _ hw => h.pullback _ _ _ hw) (meas_labels ..)

lemma area (n) (hj : IsCompact J) (hs : J ⊆ c.seg) (hf : Continuous f) :
    ∫ y in J, f y * μ g n c.s y =
      ∑ l, ∫ w in labels b c.ε l, c.cost v n J f l w := by
  have hi := h.int_look n hj hs hf
  have hz : ∀ w ∉ ⋃ l, c.land v l '' labels b c.ε l, c.look g n J f w = 0 := by
    intro w hw
    have hg : g (c.obs w) = 0 := by by_contra he; exact hw (h.in_image he)
    rw [Bench.look,hg]; ring
  rw [← integral_indicator hj.measurableSet, ← radial, ← integral_prod _ hi]
  change ∫ w, c.look g n J f w ∂volume = _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    integral_iUnion_fintype (fun l =>
      measurable_image_of_fderivWithin (meas_labels ..) (h.der l) (h.inj l)) h.disjoint
      (fun _ => hi.integrableOn)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume (meas_labels ..) (h.der l) (h.inj l)]
  exact setIntegral_congr_fun (meas_labels ..) (fun _ hw => h.pullback _ _ _ hw)

end Run

/-! ### A bound for the first moment -/

namespace Law

variable (h : Law b ε C a d A B v g)
include h

lemma cap_nonneg : 0 ≤ A := by simpa only [zero_mul] using h.feed.cap a 0 0

lemma light (hp : Hit b ε C a v p l t) :
    √p.2 * (p.2 * g p ^ 2) ≤
      M b * A * Real.exp (2*T b-(t-p.1.1+T b)/2) := by
  obtain ⟨k,hk,e⟩ := h.rate_age hp
  let D := d (side a l) (t,v.U p t)
  let x := -2*(t-p.1.1)+v.age p t
  have ee : Real.exp (v.age p t) * Real.exp (2*v.age p t) * Real.exp x = (v.factor 1 p t)^2 := by
    rw [Pot.factor,pow_two,← Real.exp_add,← Real.exp_add,← Real.exp_add]
    congr 1; unfold x; ring
  calc
    _ = √(v.U p t) * (v.U p t * D^2) * Real.exp x := by
      unfold D
      rw [h.action hp, mul_pow, ← ee, h.good.sqrt_U,h.good.U_eq p t]
      ring
    _ ≤ _ := by
      have hu := h.u_mem hp.inj
      refine mul_le_mul (mul_le_mul ((Real.sqrt_le_sqrt hu.2).trans
        (Real.sqrt_sq h.Mpos.le).le) (h.feed.cap ..) (mul_nonneg hu.1.le (sq_nonneg _))
        h.Mpos.le) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
        (mul_nonneg h.Mpos.le h.cap_nonneg)
      unfold x
      rarith [e,hk.2 * h.age_lower hp.age,
        (h.bnd.1.trans_le hk.1) * (show 0 < T b by rarith [h.T100])]

lemma glow (p) : √p.2 * (p.2 * g p ^ 2) ≤ M b * A * Real.exp (2*T b) := by
  have hm := mul_nonneg h.Mpos.le h.cap_nonneg
  by_cases hg : g p = 0
  · simpa [hg] using mul_nonneg hm (Real.exp_pos (2*T b)).le
  obtain ⟨_,_,hp⟩ := h.witness hg
  exact (h.light hp).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by rarith [h.age_lower hp.age])) hm)

lemma μ_nonneg (n s y) : 0 ≤ μ g n s y := by
  refine div_nonneg (integral_nonneg fun u => ?_) (by norm_num)
  by_cases hg : g ((s,y),u) = 0
  · simp [hg]
  exact mul_nonneg (pow_nonneg (h.positive hg).1.le _) (sq_nonneg _)

end Law

def ceiling (b A : ℝ) := 2*M b * (M b * A * Real.exp (2*T b))

lemma Run.μ_le {c} (h : Run b A B c v g) (hy : y ∈ c.seg) :
    μ g 1 c.s y ≤ ceiling b A := by
  let f := fun u => u * g ((c.s,y),u)^2
  let Q := M b * A * Real.exp (2*T b)
  have hf : Continuous f :=
    continuous_iff_continuousAt.mpr (fun u => continuousAt_id.mul
      (((h.cont ((c.s,y),u) (c.mem.mp hy)).comp
        (continuousAt_const.prodMk_nhds continuousAt_id)).pow _))
  let m := 2*M b
  have hm : 0 ≤ m := by unfold m; rarith [h.Mpos]
  have hz : ∀ u ∉ Ioc ((0:ℝ)^2) (m^2), f u = 0 := by
    rw [zero_pow (by decide)]
    intro u hu
    have hg : g ((c.s,y),u) = 0 := by
      by_contra hg
      exact hu (Ioc_subset_Ioc_right (by unfold m; rarith [sq_nonneg (M b)]) (h.positive hg))
    simp [f,hg]
  simp only [μ,Pulse.moment,pow_one]
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    ← intervalIntegral.integral_of_le (pow_le_pow_left₀ le_rfl hm _),
    ← intervalIntegral.integral_comp_mul_deriv (f:=fun z => z^2) (f':=fun z => 2*z)
      (fun z _ => by simpa using hasDerivAt_pow 2 z) (by fun_prop) hf]
  have e : (∫ _ : ℝ in 0..m, 2*Q) = ceiling b A * 2 := by
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    change m*(2*Q) = m*Q*2
    ring
  rw [← e]
  refine intervalIntegral.integral_mono_on hm
    (((hf.comp (by fun_prop)).mul (by fun_prop)).intervalIntegrable _ _)
    intervalIntegrable_const (fun z hz => ?_)
  have hg : √(z^2) * f (z^2) ≤ Q := h.glow ((c.s,y),z^2)
  rw [Real.sqrt_sq hz.1] at hg
  simp only [Function.comp_apply]
  rarith [hg]

namespace Run

variable {c} (h : Run b A B c v g)
include h

lemma cost_nonneg (n J) {w} (hw : w ∈ labels b c.ε l) :
    0 ≤ c.cost v n J (fun _ => 1) l w :=
  mul_nonneg (mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)
    (pow_nonneg (h.positive_land hw).le _)) (c.mass_nonneg ..)

lemma charge {J} (hj : IsCompact J) (hs : J ⊆ c.seg) (l) :
    |∫ w in labels b c.ε l, c.cost v 1 J (fun _ => 1) l w| ≤
    volume.real J * ceiling b A := by
  have hp (l) := setIntegral_nonneg (μ:=volume) (meas_labels b c.ε l)
    (fun _ hw => h.cost_nonneg 1 J hw)
  have h1 := continuous_const (X:=ℝ) (y:=(1:ℝ))
  rw [abs_of_nonneg (hp l)]
  apply (Finset.single_le_sum (fun l _ => hp l) (Finset.mem_univ l)).trans
  rw [← h.area 1 hj hs h1,← smul_eq_mul,← setIntegral_const]
  exact setIntegral_mono_on (h.int_μ 1 hj hs h1)
    (integrableOn_const hj.measure_lt_top.ne) hj.measurableSet
      (fun _ hy => (one_mul _).trans_le (h.μ_le (hs hy)))

end Run

/-! ### A budget for label costs -/

def β (ε : ℝ) (l : Lane) (w : Plane) := Real.exp ((-1/4)*w.1) * (scale ε l)⁻¹

lemma int_age (b ε : ℝ) (l : Lane) :
    IntegrableOn (fun t => Real.exp ((-1/4)*t)) (ages b ε l) := by
  cases l
  · exact ContinuousOn.integrableOn_compact isCompact_Icc (by fun_prop)
  · rw [ages,integrableOn_Ici_iff_integrableOn_Ioi]
    exact integrableOn_exp_mul_Ioi (by norm_num) _

lemma int_β (b ε : ℝ) (l : Lane) : IntegrableOn (β ε l) (labels b ε l) := by
  rw [IntegrableOn,labels,Measure.volume_eq_prod,← Measure.prod_restrict]
  exact (int_age b ε l).integrable.mul_prod (integrableOn_const
    (isCompact_Icc.measure_lt_top (μ:=volume)).ne).integrable

namespace Small

variable (h : Small b ε)
include h

lemma β_pos (l w) : 0 < β ε l w :=
  mul_pos (Real.exp_pos _) (inv_pos.mpr (h.scale_mem l).1)

lemma age_total (l) :
    (∫ t in ages b ε l, Real.exp ((-1/4)*t)) * scale ε l ≤
      (200 * Real.exp ((-1/4)*(-T b))) * ε := by
  cases l
  · have h₁ := setIntegral_mono_on (int_age b ε none)
      (integrableOn_const isCompact_Icc.measure_lt_top.ne)
      measurableSet_Icc (fun _ ht =>
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (h.age_lower ht) (by norm_num)))
    rw [setIntegral_const,ages,Real.volume_real_Icc,
      max_eq_left (by rarith [h.pos]),smul_eq_mul] at h₁
    rw [ages,scale]
    rarith [h₁]
  · rw [ages,integral_Ici_eq_integral_Ioi,integral_exp_mul_Ioi (by norm_num),scale]
    rarith [Real.exp_pos ((-1/4)*(-T b)) * h.pos]

lemma β_total (l) :
    |∫ w in labels b ε l, β ε l w| ≤ (M b^2 * (200*Real.exp ((-1/4)*(-T b)))) * ε := by
  rw [abs_of_nonneg (integral_nonneg fun _ => (h.β_pos ..).le)]
  unfold β labels
  rw [Measure.volume_eq_prod,
    setIntegral_prod_mul (fun t => Real.exp ((-1/4)*t)) (fun _ => (scale ε l)⁻¹),
    setIntegral_const,smul_eq_mul]
  have hh : volume.real (rangeU b ε l) * (scale ε l)⁻¹ ≤ scale ε l * M b^2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (h.scale_mem l).1,rangeU,Real.volume_real_Icc,hi]
    exact max_le (by rarith [sq_nonneg (lo b ε l)])
      (by rarith [sq_nonneg (M b * scale ε l)])
  exact (mul_le_mul_of_nonneg_left hh (integral_nonneg fun _ => (Real.exp_pos _).le)).trans
    (by rarith [h.age_total l * sq_nonneg (M b)])

end Small

/-! ## Label stability for paired potentials

A Gronwall estimate using the sign of the radial gradient. This will
give uniform control, even of infinitely old flights. Feedback via
momentum is small thanks to the impulse estimate below.

We absorb the feedback for ε small enough in `Run.close`.
-/

lemma Small.kbig (h : Small b ε) : ε ≤ K b * ε := by rarith [h.pos,h.large]

/-- momentum × elapsed time. -/
lemma Fine.impulse (h : Fine b ε C B v) (hp : Hit b ε C a v p l t) :
    p.2 * |t-p.1.1| ≤ K b * ε := by
  cases l
  · exact (mul_le_mul (h.momentum_le hp) (abs_le.mpr hp.age) (abs_nonneg _)
      (by positivity)).trans (by rarith [K_big b * h.pos, sq_nonneg (M b) * h.pos,h.pos])
  apply le_trans _ h.kbig
  rcases le_total t p.1.1 with ht|ht
  · have he := mul_le_mul (h.tail hp)
      (abs_le.mpr ⟨h.age_lower hp.age, by rarith [ht,h.T100]⟩)
      (abs_nonneg _) (by rarith [h.bε])
    rarith [he,T_mul h.bnd.1 * ε]
  · rw [abs_of_nonneg (sub_nonneg.mpr ht)]
    obtain ⟨k,hk,ek⟩ := h.rate_age hp
    have e : b*(t-p.1.1) ≤ Real.exp (2*v.age p t) := by
      rarith [Real.add_one_le_exp (2*v.age p t),ek,hk.1 * ht,h.bnd.1 * ht]
    have hu : v.U p t ≤ b*ε/100 := h.tail (h.along hp right_mem_uIcc)
    rw [h.good.U_eq] at hu
    apply le_of_mul_le_mul_left _ h.bnd.1
    rarith [hu,h.momentum hp * e,h.bε]

lemma exp_sub_le (x y : ℝ) :
    |Real.exp x - Real.exp y| ≤ (Real.exp x + Real.exp y)*|x-y| := by
  apply mvt_abs Real.exp (fun z _ => Real.hasDerivAt_exp z)
  intro z hz
  rw [abs_of_pos (Real.exp_pos _)]
  rcases le_max_iff.mp hz.2 with hx | hy
  · exact (Real.exp_le_exp.mpr hx).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
  · exact (Real.exp_le_exp.mpr hy).trans (le_add_of_nonneg_right (Real.exp_pos _).le)

structure Subflight (b ε : ℝ) (C : ℝ → ℝ) (v : Pot) (p : Phase) (t : ℝ) : Prop where
  age : t-p.1.1 ≤ T b
  stays : |v.Y p t - C t| ≤ K b * ε
  pos : 0 < v.U p t
  kick : v.U p t * |t-p.1.1| ≤ K b * ε

lemma Run.subflight {c w} (h : Run b A B c v g) (hw : w ∈ labels b c.ε l)
    (ht : t ∈ uIcc (c.start l w).1.1 c.s) :
    Subflight b c.ε c.C v (c.start l w) t := by
  rw [uIcc_comm] at ht
  have hi : Hit b c.ε c.C c.a v (v.fly (c.start l w) t) l (c.start l w).1.1 := by
    have hi := h.along (h.landed hw) ht
    change Hit _ _ _ _ _ (v.fly (v.fly _ _) t) _ _ at hi
    rw [h.good.fly_fly] at hi
    exact hi
  refine ⟨?_,(h.stays hi).now,h.momentum hi,?_⟩
  · have hh : -T b ≤ (c.start l w).1.1 - t := h.age_lower hi.age
    rarith [hh]
  · rw [abs_sub_comm]; exact h.impulse hi

def gainK (b : ℝ) := 4*K b / b * Real.exp (3*T b)

namespace Fine

variable {v' : Pot} {L δ D : ℝ}
variable (h : Fine b ε C B v) (h' : Fine b ε C B v')
include h h'

lemma U_diff {P : ℝ} (hP : 0 ≤ P)
    (f : Subflight b ε C v p t) (f' : Subflight b ε C v' p t)
    (ha : |v.age p t - v'.age p t| ≤ P * |t-p.1.1|) :
    |v.U p t - v'.U p t| ≤ 4*K b*ε*P := by
  have hp := (h.good.U_pos ..).mp f.pos
  calc
    _ ≤ (v.U p t + v'.U p t) * (2*|v.age p t - v'.age p t|) := by
      rw [h.good.U_eq,h'.good.U_eq,← mul_sub,abs_mul,abs_of_pos hp,
        ← mul_add,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hp.le
      simpa only [← mul_sub,abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num)] using
        exp_sub_le (2*v.age p t) (2*v'.age p t)
    _ ≤ (v.U p t + v'.U p t) * (2*(P*|t-p.1.1|)) :=
      mul_le_mul_of_nonneg_left (by rarith [ha]) (add_nonneg f.pos.le f'.pos.le)
    _ ≤ _ := by rarith [f.kick * hP, f'.kick * hP]

variable (hp : Paired (box ε C a) L δ v v')
include hp

lemma age_diff (hd : ∀ r ∈ uIcc p.1.1 t, |v.Y p r - v'.Y p r| ≤ D) :
    |v.age p t - v'.age p t| ≤
      (3*δ*Real.exp (L * (4*ε)) + B*D) * |t-p.1.1| := by
  have e : v.age p p.1.1 - v'.age p p.1.1 = 0 := by rw [v.age_self,v'.age_self,sub_self]
  rw [← sub_zero (v.age p t - v'.age p t),← e]
  refine mvt_abs (f:=fun r => v.age p r - v'.age p r) _
    (fun r _ => (h.good.deriv_age p r).sub (h'.good.deriv_age p r)) ?_
  intro r hr
  rw [neg_sub_neg,abs_sub_comm]
  have ho := hp.outside r (v.Y p r)
  rw [box_width] at ho
  exact (abs_sub_le _ _ _).trans (add_le_add ho
    ((h'.good.k_lip ..).trans (mul_le_mul_of_nonneg_left (hd r hr) h.good.nonneg)))

lemma q_diff (hy : |y-C t| ≤ K b * ε)
    {P : ℝ} (hP : 3*δ*Real.exp (L * (4*ε)) ≤ P) :
    |v.q (t,y) - v'.q (t,y)| ≤ 2*K b*ε*P := by
  have ha : |(box ε C a).a t - C t| = ε := by
    dsimp [box,onEdge]; rw [add_sub_cancel_left,h.abs_edge]
  refine (hp.q_global h.good h'.good t y).trans ?_
  rw [box_width,mul_comm]
  refine mul_le_mul ?_ hP
    (mul_nonneg (by rarith [hp.nonneg]) (Real.exp_pos _).le) (by rarith [h.kbig,h.pos])
  rw [abs_sub_comm] at ha
  rarith [abs_sub_le y (C t) ((box ε C a).a t),hy,ha,h.kbig]

lemma Y_diff (f : ∀ r ∈ uIcc p.1.1 t, Subflight b ε C v p r)
    (f' : ∀ r ∈ uIcc p.1.1 t, Subflight b ε C v' p r)
    {P : ℝ} (hn : 0 ≤ P) (hP : 3*δ*Real.exp (L * (4*ε)) ≤ P)
    (hu : ∀ r ∈ uIcc p.1.1 t, |v.U p r - v'.U p r| ≤ 4*K b*ε*P) :
    |v.Y p t - v'.Y p t| ≤ gainK b * ε * P := by
  let S := 4*K b / b * ε * P
  have hs : 0 ≤ S := mul_nonneg (mul_nonneg
    (div_nonneg (by rarith [K_big b,sq_nonneg (M b)]) h.bnd.1.le) h.pos.le) hn
  calc
    _ ≤ S * Real.exp (3 * max (t-p.1.1) 0) := by
      refine stable (f:=fun r => v.Y p r - v'.Y p r) h.bnd
        (by rwa [v.Y_self,v'.Y_self,sub_self,abs_zero])
        (continuous_iff_continuousAt.mpr fun r =>
          ((h.good.deriv_Y p r).sub (h'.good.deriv_Y p r)).continuousAt) ?_
      intro r hr
      obtain ⟨k,hk,he⟩ := h.q_mvt (f _ hr).stays (f' _ hr).stays
      have hq := h.q_diff h' hp (f' _ hr).stays hP
      refine ⟨k, ⟨hk.1,hk.2.trans (by norm_num)⟩,
        v.q (r,v'.Y p r)-v'.q (r,v'.Y p r)+(v.U p r-v'.U p r)/2, ?_,
        ((h.good.deriv_Y p r).sub (h'.good.deriv_Y p r)).congr_deriv (by rarith [he])⟩
      have se : S*b = 4*K b*ε*P := by
        unfold S; rarith [div_mul_cancel₀ (4*K b) h.bnd.1.ne' * (ε * P)]
      rw [se,abs_le]
      constructor <;> rarith [abs_le.mp hq,abs_le.mp (hu r hr)]
    _ ≤ S * Real.exp (3*T b) := by
      have hm := max_le (f _ right_mem_uIcc).age (show 0 ≤ T b by rarith [h.T100])
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by rarith [hm])) hs
    _ = _ := by unfold S gainK; ring

end Fine

def mark (L : ℝ) := 6*Real.exp L

structure Close (b : ℝ) (c : Bench) (v v' : Pot) (l : Lane) (w : Plane) (R : ℝ) : Prop where
  logs : |c.logU v l w - c.logU v' l w| ≤ R * |w.1|
  flux : |c.flux v l w - c.flux v' l w| ≤ 2*K b*c.ε*R
  y : |(c.land v l w).1 - (c.land v' l w).1| ≤ gainK b * c.ε * R
  u : |(c.land v l w).2 - (c.land v' l w).2| ≤ 4*K b*c.ε*R

lemma K_pos (b) : 0 < K b := by rarith [K_big b,sq_nonneg (M b)]

lemma gainK_pos (hb : 0 < b) : 0 < gainK b :=
  mul_pos (div_pos (by rarith [K_pos b]) hb) (Real.exp_pos _)

lemma Small.anchor_le {c : Bench} (h : Small b c.ε) :
    |c.anchor - c.C c.s| ≤ 2*c.ε := by
  dsimp [Bench.anchor,Bench.D,box,onEdge]
  rw [add_sub_cancel_left,h.abs_edge]
  rarith [h.pos]

lemma Small.start_le {c : Bench} (h : Small b c.ε) (l w) :
    |(c.start l w).1.2 - c.C (c.start l w).1.1| ≤ K b * c.ε := by
  dsimp [Bench.start,Bench.edge,onEdge]
  rw [add_sub_cancel_left,h.abs_edge]
  exact h.kbig

lemma Run.close {c v' g' L δ w}
    (h : Run b A B c v g) (h' : Run b A B c v' g')
    (hp : Paired c.D L δ v v') (hL : 0 ≤ L)
    (hε : B * gainK b * c.ε ≤ 1/2)
    (hw : w ∈ labels b c.ε l) :
    Close b c v v' l w (mark L * δ) := by
  let p := c.start l w
  let J := uIcc p.1.1 c.s
  obtain ⟨t,ht,hm⟩ := isCompact_uIcc.exists_isMaxOn (s:=J) ⟨_,right_mem_uIcc⟩
    (f:=fun r => |v.Y p r - v'.Y p r|) (fun r _ =>
      (((h.good.deriv_Y p r).sub (h'.good.deriv_Y p r)).continuousAt.abs).continuousWithinAt)
  let D := |v.Y p t - v'.Y p t|
  let e := 3 * δ * Real.exp (L * (4*c.ε))
  let P := e + B*D
  have he : e ≤ P := le_add_of_nonneg_right (mul_nonneg h.good.nonneg (abs_nonneg _))
  have hn : 0 ≤ P :=
    (mul_nonneg (by rarith [hp.nonneg]) (Real.exp_pos _).le).trans he
  have ha : ∀ r ∈ J, |v.age p r - v'.age p r| ≤ P * |r-p.1.1| :=
    fun _ hr => h.age_diff h'.toFine hp (fun _ hx => hm (uIcc_subset_uIcc_left hr hx))
  have hu : ∀ r ∈ J, |v.U p r - v'.U p r| ≤ 4*K b*c.ε*P :=
    fun _ hr => h.U_diff h'.toFine hn (h.subflight hw hr) (h'.subflight hw hr) (ha _ hr)
  have hd : D ≤ gainK b * c.ε * P :=
    h.Y_diff h'.toFine hp
      (fun _ hr => h.subflight hw (uIcc_subset_uIcc_left ht hr))
      (fun _ hr => h'.subflight hw (uIcc_subset_uIcc_left ht hr))
      hn he (fun _ hr => hu _ (uIcc_subset_uIcc_left ht hr))
  -- Absorb
  have hpe : P ≤ 2*e := by
    rarith [show P = e + B*D by rfl,h.good.nonneg * hd,hε * hn]
  have hr : P ≤ mark L * δ := by
    apply hpe.trans
    have hL' : L * (4*c.ε) ≤ L := by rarith [hL * h.tiny,hL]
    unfold e mark; rarith [Real.exp_le_exp.mpr hL' * hp.nonneg]
  have hs : c.s ∈ J := right_mem_uIcc
  constructor
  · have hh := ha _ hs
    rw [show c.s - p.1.1 = -w.1 by simp [p,Bench.start],abs_neg] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hr (abs_nonneg _))
  · refine (abs_abs_sub_abs_le_abs_sub ..).trans ?_
    rw [speed,speed,add_sub_add_right_eq_sub,sub_sub_sub_cancel_right]
    exact h.q_diff h'.toFine hp (h.start_le l w) (he.trans hr)
  · exact (hm hs).trans (hd.trans (mul_le_mul_of_nonneg_left hr
      (mul_nonneg (gainK_pos h.bnd.1).le h.pos.le)))
  · exact (hu _ hs).trans (mul_le_mul_of_nonneg_left hr (by rarith [h.pos,h.kbig]))

namespace Run
variable {c : Bench} {w : Plane} (h : Run b A B c v g)
include h

/-- The loss is paid by the exponential factor in β, with room for the logarithm errors. -/
lemma loss (hw : w ∈ labels b c.ε l) :
    c.loss v l w * (1+|w.1|) ≤
    ((T b + 5)*Real.exp (2*T b)) * Real.exp ((-1/4)*w.1) := by
  obtain ⟨k,hk,e⟩ := h.rate_age (h.landed hw)
  rw [h.age_land] at e
  simp only [Bench.obs,add_sub_cancel_left] at e
  let x := (w.1+T b)/4
  have ht := h.age_lower hw.1
  have hx : 1 + |w.1| ≤ (T b + 5)*Real.exp x := by
    have he : |w.1| ≤ T b + 4*x := by
      rw [abs_le]; unfold x; constructor <;> rarith [ht,h.T100]
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp x) (by rarith [h.T100]))
    rarith [he,(show 0 ≤ T b + 1 by rarith [h.T100]) * (show 0 ≤ x by unfold x; rarith [ht])]
  apply (mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le).trans
  rw [mul_left_comm,mul_assoc (T b + 5),← Real.exp_add,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by rarith [h.T100])
  rw [Real.exp_le_exp]
  unfold x
  rarith [e,hk.2 * ht,(h.bnd.1.trans_le hk.1) * (show 0 ≤ T b by rarith [h.T100]),h.T100]

lemma sample (hw : w ∈ labels b c.ε l) :
    scale c.ε l ^ 2 * c.sample l w ^ 2 ≤ M b ^ 2 * A := by
  have hs : scale c.ε l ^ 2 ≤ M b ^ 2 * w.2 := by
    refine (pow_le_pow_left₀ (h.scale_mem l).1.le (h.scale_lo l) 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hw.2.1 (sq_nonneg _)
  have ha : w.2 * c.sample l w ^ 2 ≤ A := h.feed.cap ..
  rarith [hs * sq_nonneg (c.sample l w), sq_nonneg (M b) * ha]

lemma ε_scale (l) : c.ε ≤ scale c.ε l := by
  cases l
  · rw [scale]; rarith [h.tiny]
  · exact le_rfl

lemma flux (hw : w ∈ labels b c.ε l) :
    c.flux v l w ≤ (4 + 2*K b + M b^2) * scale c.ε l := by
  have hq := h.q_bound (h.start_le l w)
  have hd := h.deriv_le (c.start l w).1.1
  have hu : (c.start l w).2 ∈ Icc 0 (M b ^ 2 * scale c.ε l) := by
    refine ⟨(h.u_mem hw.2).1.le, hw.2.2.trans ?_⟩
    rw [hi,mul_pow]
    exact mul_le_mul_of_nonneg_left (by rarith [(h.scale_mem l).1 * (h.scale_mem l).2]) (sq_nonneg _)
  rw [Bench.flux,speed,abs_le]
  constructor <;> rarith [abs_le.mp hq,abs_le.mp hd,h.ε_scale l,K_pos b * h.ε_scale l,h.pos,
    hu.1,hu.2]

end Run

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Adia.Strip
