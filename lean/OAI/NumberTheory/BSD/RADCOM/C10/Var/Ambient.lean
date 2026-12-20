module

public import OAI.NumberTheory.BSD.RADCOM.C10.Var.Template
import OAI.NumberTheory.BSD.RADCOM.C10.Var.Approx
import OAI.NumberTheory.BSD.RADCOM.C10.Var.DivBasic
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Sorted
import OAI.NumberTheory.BSD.RADCOM.Pressure.Basic

/-!
# Ambient inequality by approximation
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Walk
open Filter Topology DualVar Drift OAI.NumberTheory.HeckeWeil.AR
open scoped RealInnerProductSpace

variable {s : Kit} {Ω : Samples} {D C : Type} {a : D → C}
  [Finite D] {G : Sheet} [G.Length]
  {N I J : Type} [Fintype N] [Fintype I] [Fintype J]

variable {α : Type*} {l : Filter α}

namespace Bound

section
variable {E X : Type*} [NormedAddCommGroup E]

private lemma const (f : X → E) : TendstoUniformly (fun _ => f) f l :=
  Metric.tendstoUniformly_iff.mpr fun _ h => Eventually.of_forall fun _ _ => by simpa

private lemma val {f : α → E} {v} (h : Tendsto f l (𝓝 v)) :
    TendstoUniformly (fun n (_ : X) => f n) (fun _ => v) l := by
  refine Metric.tendstoUniformly_iff.mpr fun ε he => ?_
  filter_upwards [h.eventually (Metric.ball_mem_nhds v he)] with n hn _
  exact Metric.mem_ball'.mp hn

private lemma sum {ι : Type*} {s : Finset ι} {f : ι → α → X → E} {g : ι → X → E}
    (h : ∀ i, TendstoUniformly (f i) (g i) l) :
    TendstoUniformly (fun n x => ∑ i ∈ s, f i n x) (fun x => ∑ i ∈ s, g i x) l := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact const _
  | @insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

private lemma smul [NormedSpace ℝ E] {f : α → X → ℝ} {g : X → ℝ}
    (h : TendstoUniformly f g l) (v : E) :
    TendstoUniformly (fun n x => f n x • v) (fun x => g x • v) l :=
  ((ContinuousLinearMap.id ℝ ℝ).smulRight v).lipschitzWith.uniformContinuous
    |>.comp_tendstoUniformly h

private lemma mul (c : ℝ) {f : α → X → ℝ} {g : X → ℝ} (h : TendstoUniformly f g l) :
    TendstoUniformly (fun n x => c * f n x) (fun x => c * g x) l := by
  simpa [mul_comm c] using smul h c

end


variable {H : QCol D → Deg G.Cut ℝ} (h : ∀ x, (H x).Feasible)
include h
omit [Finite D]

lemma pressure {p : Pens N G.Cut} {q : α → Pens N G.Cut}
    (hw : ∀ n, (q n).w = p.w)
    (ht : ∀ k, Tendsto (fun n => (q n).tgt k) l (𝓝 (p.tgt k))) :
    TendstoUniformly (fun n (x : Pair D) => (H x.1).P (q n) x.2)
      (fun x => (H x.1).P p x.2) l := by
  have h0 : Tendsto (fun n => ∑ k, |p.w k| * dist (p.tgt k) ((q n).tgt k)) l (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun k _ =>
      ((tendsto_const_nhds (x := p.tgt k)).dist (ht k)).const_mul |p.w k|)
  refine Metric.tendstoUniformly_iff.mpr fun ε he => ?_
  filter_upwards [h0.eventually (gt_mem_nhds he)] with n hn x
  obtain ⟨R, hR⟩ := (h x.1).host
  refine lt_of_le_of_lt ?_ hn
  simpa [hw, Real.dist_eq, DistRank.eq] using
    (h x.1).abs_P_sub_P_le (fun _ hu => len_mono (hR hu)) p (q n) x.2 x.2

variable {B : N → G.Cut} {b : α → N → G.Cut}
  (hb : ∀ k, Tendsto (b · k) l (𝓝 (B k)))
include hb

lemma deltaAt_limit (m : Move N) {x : α → G.Cut} {X} (hx : Tendsto x l (𝓝 X)) :
    TendstoUniformly (fun n => deltaAt H (b n) m (x n)) (deltaAt H B m X) l := by
  have hp {y : α → G.Cut} {Y} (hy : Tendsto y l (𝓝 Y)) :
      TendstoUniformly
        (fun n (p : Pair D) => (H p.1).P (m.pen (b n) (y n)) p.2)
        (fun p => (H p.1).P (m.pen B Y) p.2) l := by
    refine pressure h (fun _ => rfl) ?_
    rintro (k|_)
    · exact hb k
    · exact hy
  exact (hp hx).sub (hp (hb m.lo))

lemma delta_limit (m : Move N) :
    TendstoUniformly (fun n => delta H (b n) m) (delta H B m) l :=
  deltaAt_limit h hb m (hb m.hi)

lemma gain_limit (m : Move N)
    {o : Offer D G.Cut J} {u : α → Offer D G.Cut J}
    (hr : ∀ n, (u n).rate = o.rate) (hw : ∀ n, (u n).pen.w = o.pen.w)
    (ht : ∀ j, Tendsto (fun n => (u n).pen.tgt j) l (𝓝 (o.pen.tgt j))) :
    TendstoUniformly (fun n => gain H (b n) m (u n)) (gain H B m o) l := by
  unfold gain
  simp_rw [hr, hw]
  have hd := delta_limit h hb m
  exact (mul _ hd).sub (sum fun j => mul _ (hd.sub
    (deltaAt_limit h hb m ((hb m.lo).sup_nhds ((hb m.hi).inf_nhds (ht j))))))


lemma limit [l.NeBot] {r t : ℝ} {Y} {m : I → Move N}
    {o : I → Offer D G.Cut J} {u : α → I → Offer D G.Cut J}
    (hr : ∀ i n, (u n i).rate = (o i).rate) (hw : ∀ i n, (u n i).pen.w = (o i).pen.w)
    (ht : ∀ i j, Tendsto (fun n => (u n i).pen.tgt j) l (𝓝 ((o i).pen.tgt j)))
    (hd : ∀ i n, (u n i).twist = (o i).twist)
    {f : α → I → ℝ} {fees : I → ℝ} (hf : ∀ i, Tendsto (f · i) l (𝓝 (fees i)))
    {e : QCol D → ℝ}
    (hbound : ∀ᶠ n in l, Bound r t Y H m (b n) (u n) (f n) e) :
    Bound r t Y H m B o fees e := by
  unfold Bound at hbound ⊢
  refine DivBound.of_locallyUniform hbound
    (TendstoUniformlyOn.tendstoLocallyUniformlyOn (TendstoUniformly.tendstoUniformlyOn ?_))
    (TendstoUniformlyOn.tendstoLocallyUniformlyOn (TendstoUniformly.tendstoUniformlyOn ?_))
  · simp_rw [hd]
    exact sum fun i => smul (delta_limit h hb _) _
  · exact (sum fun i =>
      (val (hf i)).sub (gain_limit h hb _ (hr i) (hw i) (ht i))).sub (const _)

end Bound


namespace World

variable (w : World s Ω a G) {B : N → G.Cut}

omit [Fintype N] in
lemma tendsto_fee (m : Move N)
    {b : α → N → G.Cut} (hb : Tendsto (b · m.lo) l (𝓝 (B m.lo)))
    {o : Offer D G.Cut J} {u : α → Offer D G.Cut J}
    (hr : ∀ n, (u n).rate = o.rate) (hw : ∀ n, (u n).pen.w = o.pen.w)
    (ht : ∀ j, Tendsto (fun n => (u n).pen.tgt j) l (𝓝 (o.pen.tgt j)))
    {d : α → ℝ} (hd : Tendsto d l (𝓝 (w.v.deg (B m.lo)))) :
    Tendsto (fun n => w.fee m (b n) (u n) (d n)) l (𝓝 (cost w.vertical B m o)) := by
  have hp : Tendsto (fun n => (u n).pen) l (𝓝 o.pen) :=
    Pens.tendsto_iff.mpr ⟨by simp_rw [hw]; exact tendsto_const_nhds,
      tendsto_pi_nhds.mpr ht⟩
  have hl : Continuous (fun q : Pens J G.Cut × G.Cut => q.1.loss q.2) :=
    Pens.continuous_loss continuous_fst continuous_snd
  have he : cost w.vertical B m o = w.fee m B o (w.v.deg (B m.lo)) := by
    unfold cost fee pay vertical
    rw [Deg.pObj_shift, Deg.pObj]
    ring
  rw [he]
  unfold fee pay
  simp_rw [hr]
  exact tendsto_const_nhds.mul ((((w.vertical_feasible.tendsto_P hp tendsto_const_nhds).add
    ((hl.tendsto _).comp (hp.prodMk_nhds hb))).sub
    (tendsto_const_nhds.mul ((continuous_len.tendsto _).comp hb))).sub hd)


variable [s.Law] [s.FirstVar] [s.PosReturn] [s.EndpointLaw]
  [Finite C] [Nonempty D] {U : Ultrafilter (HMat D)} {k : w.r.Idx}
  [LinearOrder N] [OrderBot N] [OrderTop N] [Nontrivial N]

/-- Ambient vertical pressure and interval horizontal pressure,
for the actual visible targets. -/
lemma ambient (hU : Hess.Generic U) (F : w.frame k)
    {m : I → Move N} {t} (hm : DualVar.Path m t)
    (hB : Label B w.vertical (w.r.eval k F.K) (w.r.eval k F.T))
    {o : I → Offer D G.Cut J} (ho : ∀ i, (o i).Ok w.vertical) :
    Bound s.a t w.Y (w.H F) m B o
      (fun i => cost w.vertical B (m i) (o i))
      (fun x => correction F.mfun s.a w.g U x.cov w.Y) := by
  have hl : Label B w.v (w.r.eval k F.K) (w.r.eval k F.T) :=
    ⟨hB.reg, hB.mono, hB.bot, hB.top_eq⟩
  have hx : ∀ p : I × J, w.v.Reg ((o p.1).pen.tgt p.2) := fun p => (ho p.1).reg _
  obtain ⟨k', e, b, he, hn, hb, hq⟩ := w.approx_nodes hU hx F hl
  choose q hq using hq
  let u (n) (i) : Offer D (w.r.stage (k' n)).Tpl J :=
    ⟨(o i).rate, ⟨(o i).pen.w, fun j => q (i,j) n⟩, (o i).twist⟩
  let b' (n) := w.r.eval (k' n) ∘ b n
  let u' (n) := w.submit ∘ u n
  let f (n) (i) :=
    w.fee (m i) (b' n) (u' n i) (w.sigma U (b n (m i).lo))
  refine Bound.limit (l := atTop) (b := b') (u := u') (f := f)
    (w.H_feasible F) (fun l => (hb l).cut)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun i j => (hq (i,j)).cut)
    (fun _ _ => rfl) ?_ ?_
  · intro i
    exact w.tendsto_fee (b := b') (u := fun n => u' n i) (m i) (hb _).cut
      (fun _ => rfl) (fun _ => rfl) (fun j => (hq (i,j)).cut) (hb _).degree
  · refine Eventually.of_forall fun n => ?_
    have hH : w.H (F.lift (e n)) = w.H F :=
      congrArg₂ w.horiz (he n F.K) (he n F.T)
    rw [← hH, ← F.correction_lift (e n) hU]
    exact w.template hm (hn n) hU (o := u n) (fun i => (ho i).nonneg)

end World
end OAI.NumberTheory.BSD.RADCOM.C10.Walk
