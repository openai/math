module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Propagation.Venue
public import Mathlib.Topology.Homotopy.Lifting
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.UniversalCover
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.EtaleTopology
import Mathlib.Analysis.Convex.Contractible

/-!
The universal cover; local disks on it.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp
open BSD.Common CategoryTheory Set Filter Topology BSD.P2


open scoped BSD.Common.Analytic
open BasisRatio Metric
namespace Propagation
variable {T : Tower} {S U : DivTable T} {τ : Emb}


structure Hall (T : Tower) (τ : Emb) where
  D : Type
  [top : TopologicalSpace D]
  [sc : SimplyConnectedSpace D]
  [lpc : LocallyPathConnectedSpace D]
  p : D → T.O.pt τ
  cov : IsCoveringMap p
  surj : Function.Surjective p

namespace Hall
attribute [instance] top sc lpc
attribute [local instance] Tower.dimO Tower.dimC Tower.j_open

theorem exists_hall (x : T.O.pt τ) : Nonempty (Hall T τ) := by
  have := T.path τ x
  have := AlgebraicGeometry.SmoothOfRelativeDimension.smooth 1 T.O.scheme.hom
  have := T.O.locallyPathConnected_pt τ
  obtain ⟨D,i,p,i',i'',hc,hs⟩ := exists_universal_cover (T.O.pt τ) (by
    intro y
    obtain ⟨e,hy,-⟩ := T.O.exists_chart_one y
    obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds (e.map_source hy))
    let K := e.symm '' ball (e y) r
    have := (convex_ball _ _).contractibleSpace (nonempty_ball (x:=e y) |>.mpr hr)
    have : ContractibleSpace K := (e.symm.homeomorphOfImageSubsetSource hb rfl).symm.contractibleSpace
    exact ⟨K, ⟨e y,mem_ball_self hr,e.left_inv hy⟩,
      e.symm.isOpen_image_of_subset_source isOpen_ball hb, inferInstanceAs (SimplyConnectedSpace K)⟩)
  exact ⟨⟨D,p,hc,hs⟩⟩


variable (H : Hall T τ)

def foot (x : H.D) := T.j.app τ (H.p x)

lemma j_open : IsOpenEmbedding (T.j.app τ) := T.j.isOpenEmbedding_app τ

lemma local_foot : IsLocalHomeomorph H.foot :=
  (T.j.isLocalHomeomorph_app τ).comp H.cov.isLocalHomeomorph

lemma reflect {A : Type} [TopologicalSpace A] {f : A → H.D} {z : A} {g : A → T.C.pt τ}
    (hc : ContinuousAt f z) (he : H.foot ∘ f =ᶠ[𝓝 z] g)
    (h : map g (𝓝 z) = 𝓝 (g z)) :
    map f (𝓝 z) = 𝓝 (f z) := by
  obtain ⟨e,he0,he'⟩ := H.local_foot (f z)
  rw [he'] at he
  rw [← e.symm_map_nhds_eq he0,show e (f z) = _ from he.self_of_nhds,← h,map_map]
  apply Filter.map_congr
  filter_upwards [he,hc.eventually (e.open_source.eventually_mem he0)] with x hx hm
  rw [Function.comp_apply,← hx]; exact (e.left_inv hm).symm

lemma via {x : H.D} {v : ℂ → T.C.pt τ} {s : Set ℂ}
    (ha : ∀ z ∈ s, T.C.AnalyticPtAt v z) (hc : Convex ℝ s)
    (hv : ∀ z ∈ s, v z ∈ range (T.j.app τ))
    (hs : IsOpen s) (h0 : 0 ∈ s) (he : v 0 = H.foot x) :
    ∃ f : ℂ → H.D, IsPlot H.p f s ∧ f 0 = x ∧ EqOn (H.foot ∘ f) v s := by
  classical
  choose g hg using fun z : s => hv z z.prop
  have hgc : Continuous g := by
    apply j_open.isEmbedding.continuous_iff.mpr
    rw [show T.j.app τ ∘ g = s.domRestrict v from funext hg]
    exact _root_.continuousOn_iff_continuous_domRestrict.mp
      (fun z hz => (ha z hz).continuousAt.continuousWithinAt)
  have := hc.contractibleSpace ⟨_,h0⟩
  have := hs.locallyPathConnectedSpace
  obtain ⟨u, ⟨hu,heq⟩, -⟩ := H.cov.existsUnique_continuousMap_lifts
    ⟨g,hgc⟩ ⟨0,h0⟩ x (j_open.injective ((hg _).trans he).symm)
  let f (z : ℂ) := if h : z ∈ s then u ⟨z,h⟩ else x
  have hf : ContinuousOn f s := by
    rw [_root_.continuousOn_iff_continuous_domRestrict,
      show s.domRestrict f = u from funext fun z => _root_.dite_eq_left z.prop]
    exact u.continuous
  have hv' : EqOn (H.foot ∘ f) v s := by
    intro z hz
    rw [Function.comp_apply, show f z = _ from _root_.dite_eq_left hz]
    exact (congrArg _ (congrFun heq _)).trans (hg _)
  refine ⟨f,⟨hs,hf,fun z hz => ?_⟩, (_root_.dite_eq_left h0).trans hu,hv'⟩
  have hcont := H.cov.continuous.continuousAt.comp (hf.continuousAt (hs.mem_nhds hz))
  exact T.j.analyticPtAt_of_etale hcont
    ((ha z hz).congr ((hs.eventually_mem hz).mono fun y hy => (hv' hy).symm))

lemma chart {x : T.C.pt τ} {K} (hx : K ∈ 𝓝 x) {r : ℝ} (hr : 0 < r) :
    ∃ v : ℂ → T.C.pt τ, v 0 = x ∧ ∀ z ∈ ball 0 r,
      T.C.AnalyticPtAt v z ∧ v z ∈ K ∧ (v z = x → z = 0) ∧ map v (𝓝 z) = 𝓝 (v z) := by
  obtain ⟨e,he,h0,ha⟩ := T.C.exists_chart_one x
  obtain ⟨t,ht,hs⟩ := Metric.mem_nhds_iff.mp (inter_mem
    (e.open_target.mem_nhds (e.map_source he))
    (show e.symm ⁻¹' K ∈ 𝓝 (e x) by rw [← mem_map,e.symm_map_nhds_eq he]; exact hx))
  rw [h0] at hs
  have h : 0 < t/r := by positivity
  let g := Homeomorph.mulLeft₀ ((t/r : ℝ) : ℂ) (by exact_mod_cast h.ne')
  have hg0 : g 0 = e x := (mul_zero _).trans h0.symm
  refine ⟨e.symm ∘ g, by rw [Function.comp_apply,hg0,e.left_inv he],fun z hz => ?_⟩
  obtain ⟨hm,hk⟩ := hs (show g z ∈ ball 0 t by
    rw [mem_ball_zero_iff] at hz ⊢
    change ‖((t/r : ℝ) : ℂ) * z‖ < _
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg h.le]
    exact (mul_lt_mul_of_pos_left hz h).trans_eq (div_mul_cancel₀ _ hr.ne'))
  refine ⟨ha.symm_analytic hm (analyticAt_const.mul analyticAt_id), hk, fun hz => ?_, ?_⟩
  · exact g.injective ((e.right_inv hm).symm.trans ((congrArg e hz).trans hg0.symm))
  · rw [← map_map,g.map_nhds_eq,e.symm.map_nhds_eq hm,Function.comp_apply]

lemma disk (x : H.D) {K} (hx : K ∈ 𝓝 (H.foot x)) :
    ∃ f : ℂ → H.D, f 0 = x ∧ map f (𝓝 0) = 𝓝 (f 0) ∧ IsPlot H.p f (ball 0 2) ∧
      ∀ z ∈ ball 0 2, H.foot (f z) ∈ K ∧ (H.foot (f z) = H.foot x → z = 0) := by
  obtain ⟨v,h0,hv⟩ := chart (inter_mem hx
    (j_open.isOpen_range.mem_nhds ⟨_,rfl⟩)) two_pos
  have h := mem_ball_self (x:=(0:ℂ)) two_pos
  obtain ⟨f,hp,e,he⟩ := H.via (fun z hz => (hv z hz).1) (convex_ball ..)
    (fun z hz => (hv z hz).2.1.2) isOpen_ball h h0
  have h' := isOpen_ball.mem_nhds h
  refine ⟨f,e,H.reflect (hp.cont.continuousAt h') (he.eventuallyEq_of_mem h')
    (hv 0 h).2.2.2,hp,fun z hz => ?_⟩
  rw [show H.foot _ = _ from he hz]
  exact ⟨(hv z hz).2.1.1,(hv z hz).2.2.1⟩

lemma compact_mem (x : H.D) : ∃ K ∈ 𝓝 x, IsCompact K := by
  obtain ⟨f,rfl,e,hp,_⟩ := H.disk x univ_mem
  exact ⟨_, e ▸ image_mem_map (closedBall_mem_nhds _ zero_lt_one),
    (isCompact_closedBall ..).image_of_continuousOn
      (hp.cont.mono (closedBall_subset_ball one_lt_two))⟩

structure Move where
  val : H.D → H.D
  cont : Continuous val
  fix x : H.p (val x) = H.p x

variable {H} in
lemma Move.foot (g : H.Move) (x) : H.foot (g.val x) = H.foot x := congrArg (T.j.app τ) (g.fix x)

variable {H} in
lemma Move.map_nhds (g : H.Move) (x) : map g.val (𝓝 x) = 𝓝 (g.val x) :=
  H.reflect g.cont.continuousAt (Eventually.of_forall g.foot) (H.local_foot.map_nhds_eq x)

def stay : H.Move := ⟨id,continuous_id,fun _ => rfl⟩

lemma thru {x y : H.D} (h : H.foot x = H.foot y) : ∃ g : H.Move, g.val x = y := by
  obtain ⟨g,⟨hg,e⟩,-⟩ := H.cov.existsUnique_continuousMap_lifts ⟨H.p,H.cov.continuous⟩
    x y (j_open.injective h.symm)
  exact ⟨⟨g,g.continuous,congrFun e⟩,hg⟩

lemma below {x} (hx : x ∈ range (T.j.app τ)) : ∃ y, H.foot y = x := by
  obtain ⟨z,rfl⟩ := hx
  obtain ⟨y,rfl⟩ := H.surj z
  exact ⟨y,rfl⟩

include H in
lemma finite_compl : (range (T.j.app τ))ᶜ.Finite :=
  T.finite_compl τ (H.p Classical.ofNonempty)

structure Stamp (U : DivTable T) where
  r : ℝ
  pos : 0 < r
  short : r ≤ 1
  d : U.I → ℂ → H.D
  plot (a) : IsPlot H.p (d a) (ball 0 r)
  spread (a) : map (d a) (𝓝 0) = 𝓝 (d a 0)
  pt (a) : H.foot (d a 0) = U.here τ a
  radial : ∀ a, ∀ z ∈ ball 0 r, On T.refLow (H.foot (d a z)) ∧
    ratio T.refLow U.low (H.foot (d a z)) = z^U.mult a
  set : Set H.D
  compact : IsCompact set
  placed : ∀ a, ∀ z ∈ ball 0 r, d a z ∈ set

lemma stamp (U : DivTable T) : Nonempty (H.Stamp U) := by
  have hpt (a) : U.here τ a ∈ range (T.j.app τ) := ⟨_,(U.here_eq τ a).symm⟩
  have := AlgebraicGeometry.SmoothOfRelativeDimension.smooth 1 T.C.scheme.hom
  choose v h0 hm ha he using U.coord τ
  have small {K} (h : K ∈ 𝓝 (0:ℂ)) : ∃ r, 0 < r ∧ r ≤ 1 ∧ ball 0 r ⊆ K := by
    obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp h
    exact ⟨_,lt_min hr one_pos,min_le_right ..,(ball_subset_ball (min_le_left ..)).trans h⟩
  obtain ⟨r,hr,h1,h⟩ := small (eventually_all.mpr fun a =>
    (he a).and ((ha a).eventually.and ((ha a).continuousAt.eventually
      ((h0 a).symm ▸ inter_mem
        ((on_open T.refLow τ).mem_nhds (U.ref_here τ a)) (j_open.isOpen_range.mem_nhds (hpt a))))))
  choose x hx using fun a => H.below (hpt a)
  have hb := mem_ball_self (x:=(0:ℂ)) hr
  choose d hd _ eq using fun a => H.via
    (fun z hz => (h hz a).2.1) (convex_ball ..)
    (fun z hz => (h hz a).2.2.2) isOpen_ball hb ((h0 a).trans (hx a).symm)
  have hn := isOpen_ball.mem_nhds hb
  have hs : ball (0:ℂ) (r/2) ⊆ ball 0 r := ball_subset_ball (half_le_self hr.le)
  refine ⟨{
    r := r/2
    pos := half_pos hr
    short := by linarith
    d := d
    plot a := ⟨isOpen_ball,(hd a).cont.mono hs,fun z hz => (hd a).an z (hs hz)⟩
    spread a := H.reflect ((hd a).cont.continuousAt hn) ((eq a).eventuallyEq_of_mem hn) (hm a)
    pt a := (eq a hb).trans (h0 a)
    radial := fun a z hz => ?_
    set := ⋃ a, d a '' closedBall 0 (r/2)
    compact := isCompact_iUnion (fun a => (isCompact_closedBall ..).image_of_continuousOn
      ((hd a).cont.mono (closedBall_subset_ball (half_lt_self hr))))
    placed := fun a z hz => mem_iUnion.mpr ⟨a,z,ball_subset_closedBall hz,rfl⟩
  }⟩
  rw [show H.foot _ = _ from eq a (hs hz)]
  exact ⟨(h (hs hz) a).2.2.1,(h (hs hz) a).1⟩


lemma reversible {G : Set H.Move} (hG : G.Finite) :
    ∃ K, G ⊆ K ∧ K.Finite ∧
      ∀ g ∈ K, ∃ h ∈ K, Function.RightInverse h.val g.val := by
  have cancel (g h : H.Move) {x} (e : g.val (h.val x) = x) :
      Function.RightInverse h.val g.val :=
    congrFun (H.cov.eq_of_comp_eq (g.cont.comp h.cont) continuous_id
      (funext fun y => (g.fix _).trans (h.fix y)) x e)
  let x : H.D := Classical.ofNonempty
  choose k hk using fun g : H.Move => H.thru (g.foot x)
  refine ⟨_,subset_union_left,hG.union (hG.image k),?_⟩
  rintro g (hg|⟨g,hg,rfl⟩)
  · exact ⟨_,Or.inr ⟨_,hg,rfl⟩,cancel _ _ (congrArg g.val (hk g))⟩
  · exact ⟨_,Or.inl hg,cancel _ _ (hk g)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Propagation.Hall
