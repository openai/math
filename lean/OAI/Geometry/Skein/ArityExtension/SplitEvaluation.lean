import OAI.Geometry.Skein.ArityExtension.SeparatedPairs
import OAI.Geometry.Skein.CompactIsotopy

/-!
Evaluate a separated pair by cutting along an aligned subball. The value is invariant under
refinement and motions preserving the two sides of the wall.
-/

namespace OAI.Geometry.Skein.ArityExtension

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein SeparatingCut

noncomputable section

open ExoticSphere.ParallelCore Sector Sector.Region Sector.Region.Filling
open DiskReading BallSplitting BallSplitting.Substitution
variable {S : Ambient}

variable {f a b c : AmbientBall S} {L A B : FramedLink} {F : BallFilling f L}
  {s t : SeparatingCut.Slot S} {q : Normal}

lemma SeparatesPair.exists_aligned_cut {J : Set S.X}
    (p : SeparatesPair F s t b q)
    (k : b.inside ⊆ f.inside) (h : IsClosed J) (j : J ⊆ b.inside) :
    ∃ (a : AmbientBall S) (A : FramedLink), a.body ⊆ b.inside ∧ J ⊆ a.inside ∧
      SubballCut F [s, t] [] a A ∧ Aligned q a b := by
  obtain ⟨a, A, d, w, v, u, -⟩ :=
    exists_cut_aligned_both q q k (show F.slots=[s, t]++[] from p.slots_eq) (by simp)
    (union_self .. ▸ p.wall_disjoint) (h.union (bodies_closed _))
    (union_subset j (p.bodies_subset_slit.trans sdiff_subset)) subset_union_right
  exact ⟨_, _, d, subset_union_left.trans w, v, u⟩

lemma TruncatedEvaluation.cutMap_comp_unary {r : List (SeparatingCut.Slot S)}
    (P : TruncatedEvaluation S 1)
    (v : SubballCut F r [] b B)
    (w : SubballCut F r [] a A) (i : a.body ⊆ b.inside) :

    let y:SubballCut F (r++[]) [] b B:=by simpa using v
    P.cutMap w = (P.cutMap y).comp (P.cutMap (restrictCut (k := []) i y w)) := by
  intro y
  apply fiber_linearMap_ext
  intro j x; rw [LinearEvaluation.cutMap_inclusion, LinearMap.comp_apply, LinearEvaluation.cutMap_inclusion]; refine Eq.trans (P.eval_cut (cutAfterCollapse i y w (k := []) x) (by simp) le_rfl) ?_

  have g : P.cutMap (cutAfterCollapse (k := []) i y w x) = P.cutMap y :=
    fiber_linearMap_ext fun _ _=> by erw [LinearEvaluation.cutMap_inclusion,LinearEvaluation.cutMap_inclusion, collapse_cutAfterCollapse (k:=[]) i y w x]
  erw [g, inner_cutAfterCollapse (k := []) i y w x]

namespace SeparatedPairLaws
variable {P : TruncatedEvaluation S 1} {R : LinearEvaluation S} (Z : SeparatedPairLaws P R)

include Z
lemma pairCutEval_nested (p : SeparatesPair F s t b q)
    (v : SubballCut F [s, t] [] b B)
    (w : SubballCut F [s, t] [] a A) (i : a.body ⊆ b.inside) (u : Aligned q a b) :
    pairCutEval P R v = pairCutEval P R w := by
  rw [pairCutEval, pairCutEval, Z.eval_aligned_cut (separated_inner v p)
      (restrictCut (k := []) i v w) u,
    show P.cutMap w = _ from TruncatedEvaluation.cutMap_comp_unary P v w i]
  rw [LinearMap.comp_apply]; congr 3

def IsSplitValue (P : TruncatedEvaluation S 1) (R : LinearEvaluation S) (F : BallFilling f L)
    (b : AmbientBall S) (q : Normal)
    (z : Fiber S.ballData L) :=
  ∃ (s t : SeparatingCut.Slot S) (a : AmbientBall S) (A : FramedLink), ∃ w :
    SubballCut F [s, t] [] a A,
    a.body ⊆ b.inside ∧ Aligned q a b ∧ z = pairCutEval P R w

open Classical in
def splitEval (P : TruncatedEvaluation S 1) (R : LinearEvaluation S) (b : AmbientBall S)
    (q : Normal) (F : BallFilling f L) :=
  if h : ∃ z, IsSplitValue P R F b q z then Classical.choose h else 0

lemma splitEval_eq_of_aligned (p : SeparatesPair F s t b q) (w : SubballCut F [s, t] [] a A)
    (d : a.body ⊆ b.inside) (u : Aligned q a b) (k : b.inside ⊆ f.inside) :
    splitEval P R b q F = pairCutEval P R w := by
  have y : ∃ z, IsSplitValue P R F b q z := ⟨_, s, t, _, _, w, d, u, rfl⟩
  rw [splitEval, dite_eq_left y]
  obtain ⟨s', t', a', _, w', d', u', z⟩ := Classical.choose_spec y
  rw [z]
  obtain ⟨rfl,rfl⟩:s=s' ∧ t=t':=by simpa using p.slots_eq.symm.trans w'.slots_eq
  obtain ⟨g, G, i, j, v, o⟩ :=
    p.exists_aligned_cut k (a.body_closed.union a'.body_closed) (union_subset d d')
  have h := p.restrict (i.trans b.inside_sub) v o
  have ⟨z, n⟩ := union_subset_iff.mp j
  exact (Z.pairCutEval_nested h v w' n (u'.nested o (n.trans g.inside_sub))).symm.trans
    (Z.pairCutEval_nested h v w z (u.nested o (z.trans g.inside_sub)))

lemma splitEval_eq_cut (p : SeparatesPair F s t b q) (v : SubballCut F [s, t] [] b B) :
    splitEval P R b q F = pairCutEval P R v := by
  have k := b.inside_sub.trans v.ball_subset
  obtain ⟨a, A, d, -, w, u⟩ := p.exists_aligned_cut k isClosed_empty (empty_subset _)
  exact (Z.splitEval_eq_of_aligned p w d u k).trans (Z.pairCutEval_nested p v w d u).symm

end SeparatedPairLaws

end

end OAI.Geometry.Skein.ArityExtension

namespace OAI.Geometry.Skein.ArityExtension

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein SeparatingCut

noncomputable section

open ExoticSphere.ParallelCore Sector Sector.Region Sector.Region.Filling
open DiskReading BallSplitting BallSplitting.Substitution
variable {S : Ambient}

structure PreservesSides (q : Normal) (a b : AmbientBall S) (U : Set S.X) (ψ : S.X→S.X) : Prop where
  mapsTo_inside : MapsTo ψ U b.inside
  negative_iff x (_ : x ∈ U) : height a q x < 0 ↔ height b q (ψ x) < 0
  positive_iff x (_ : x ∈ U) : height a (-q) x < 0 ↔ height b (-q) (ψ x) < 0
  wall_subset_image : wall b q ⊆ ψ '' wall a q

lemma preservesSides_of_chart_eq {q : Normal} {a b : AmbientBall S} {ψ : S.X→S.X}
    (h : EqOn (ψ ∘ a.chart) b.chart (closedDisk 4)) :
    PreservesSides q a b a.inside ψ := by
  have i (x) (j : x ∈ a.inside) : b.chart.symm (ψ x) = a.chart.symm x := by
    obtain ⟨y, k, rfl⟩ := j
    rw [show ψ _ = _ from h (Metric.ball_subset_closedBall k), a.chart.symm_apply_apply
        (a.disk_subset_source (Metric.ball_subset_closedBall k)),
      b.chart.symm_apply_apply (b.disk_subset_source (Metric.ball_subset_closedBall k))]
  refine ⟨?_,fun x k=>by unfold height; simp only [comp_apply,i _ k],
    fun x k=>by unfold height; simp only [comp_apply,i _ k],?_⟩
  · rintro _ ⟨x, d, rfl⟩; exact ⟨_, d, (h (Metric.ball_subset_closedBall d)).symm⟩
  rintro _ ⟨⟨x, d, rfl⟩, k⟩; exact ⟨a.chart x, ⟨⟨_, d, rfl⟩, by
    change q (b.chart.symm _) = 0 at k; change q (a.chart.symm _) = 0
    rwa [a.chart.symm_apply_apply (a.disk_subset_source d), ← b.chart.symm_apply_apply (b.disk_subset_source d)]⟩, h d⟩

lemma TransportsSlot.image_body {ψ : AmbientChart S} {s t : SeparatingCut.Slot S}
    (i : TransportsSlot ψ s t) :
    ψ '' s.port.body = t.port.body := by
  rw [EmbeddedBall.body, EmbeddedBall.body, image_image]
  exact EqOn.image_eq (fun x w => (i.2 x w).self_of_nhds)

variable {f a b c g : AmbientBall S} {L A : FramedLink} {s t s' t' : SeparatingCut.Slot S}
  {F : BallFilling f L} {G : BallFilling g L} {q : Normal}
    (m : FillingTransport F G) (p : SeparatesPair F s t a q) (aa : a.body ⊆ f.body)

lemma FillingTransport.transports_pair (i : F.slots=[s, t]) (j : G.slots=[s', t']) :
    List.Forall₂ (TransportsSlot m.chart) [s,t] [s',t'] := by rw [←i,←j]; exact m.transports_slots

variable {D : Set S.X} (d : bodies [s, t] ⊆ D) (r : PreservesSides q a b D m.chart)
    (j : G.slots=[s', t'])
include d r j p aa

lemma SeparatesPair.transport : SeparatesPair G s' t' b q := by
  have t := m.transports_pair p.slots_eq j
  rw [List.forall₂_cons, List.forall₂_cons] at t
  rw [bodies_cons, bodies_cons, union_subset_iff, union_subset_iff] at d
  constructor
  · exact j
  · rw[← t.1.image_body]; exact image_subset_iff.mpr fun x k => ⟨r.mapsTo_inside (d.1 k), (r.negative_iff _ (d.1 k)).mp (p.first_negative k).2⟩
  · rw[← t.2.1.image_body]; exact image_subset_iff.mpr fun x k => ⟨r.mapsTo_inside (d.2.1 k), (r.positive_iff _ (d.2.1 k)).mp (p.second_positive k).2⟩
  apply disjoint_left.mpr
  intro x i
  obtain ⟨x, k, rfl⟩ := r.wall_subset_image i
  have e:¬m.chart x ∈ (F.sheet.pushforward m.chart).support :=
    mt (FramedSubmanifold.mem_pushforward_apply _ _ (m.body_subset_source (aa k.1))).mp (disjoint_left.mp p.wall_disjoint k)
  rw [←G.sheet.frame_ne, not_not]; exact ((m.frame_germ x (aa k.1)).self_of_nhds).trans
    (FramedSubmanifold.frame_zero_off_support _ _ e)

namespace SeparatedPairLaws
variable {P : TruncatedEvaluation S 1} {R : LinearEvaluation S} (Z : SeparatedPairLaws P R)
include Z

omit d aa r in
lemma pairCutEval_transport (v : SubballCut F [s, t] [] a A) :
    pairCutEval P R v = pairCutEval P R (m.pushCut v (l' := []) j
        (m.transports_pair p.slots_eq j) .nil) := by
  let w := m.pushCut v (l' := []) j (m.transports_pair p.slots_eq j) .nil
  rw [pairCutEval, pairCutEval, Z.eval_stationary_transport (separated_inner v p)
      (m.inner v (m.transports_pair p.slots_eq j) w) rfl,
    show P.cutMap v = P.cutMap w from fiber_linearMap_ext fun _ _ => by
      rw[LinearEvaluation.cutMap_inclusion, LinearEvaluation.cutMap_inclusion]
      exact P.eval_transport (m.collapse v .nil w ..)]

omit aa d in
lemma splitEval_transport (e : D = c.inside) (d : bodies [s, t] ⊆ D)
    (u : Aligned q c a) (i : c.inside ⊆ a.inside) (o : c.body ⊆ a.body)
    (k : a.body ⊆ f.inside) (b' : b.inside ⊆ g.inside) :
    splitEval P R a q F = splitEval P R b q G := by
  have l : SeparatesPair F s t c q := by
    rw [e, bodies_cons, bodies_cons, union_subset_iff, union_subset_iff] at d
    exact ⟨p.slots_eq, u.subset_negativeHalf d.1 p.first_negative,
        u.neg.subset_negativeHalf d.2.1 p.second_positive, p.wall_disjoint.mono_left
        (u.wall_subset o)⟩
  have z := a.inside_sub.trans k
  obtain ⟨h, L, d', -, v, t⟩ := l.exists_aligned_cut (i.trans z) isClosed_empty (empty_subset _)

  have x : h.body ⊆ D := e ▸ d'
  have n : Aligned q h a := t.trans (d'.trans c.inside_sub) u
  rw [Z.splitEval_eq_of_aligned p v (d'.trans i) n z, Z.splitEval_eq_of_aligned
      (SeparatesPair.transport m p (k.trans f.inside_sub) d r j)
    (m.pushCut v j (m.transports_pair p.slots_eq j) (l' := []) .nil)
    (by rw [FillingTransport.pushBall, EmbeddedBall.place_body];exact image_subset_iff.mpr fun _ t => r.mapsTo_inside (x t))
    (show Aligned q (m.pushBall v) b from Aligned.of_chart (fun y t => by
      have g : h.chart y ∈ h.body := ⟨y, t, rfl⟩
      have ng := n _ g
      simp only [height, Function.comp_apply, h.chart.symm_apply_apply
          (h.disk_subset_source t)] at ng
      exact ⟨ng.1.trans (r.negative_iff _ (x g)), ng.2.trans (r.positive_iff _ (x g))⟩))
    b']
  exact Z.pairCutEval_transport m (l.restrict (d'.trans c.inside_sub) v t) j v

end SeparatedPairLaws

end

end OAI.Geometry.Skein.ArityExtension

/-! ## `FillingTransport` for ambient root motions -/

namespace OAI.Geometry.Skein.ArityExtension

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein SeparatingCut

noncomputable section

open ExoticSphere.ParallelCore Sector Sector.Region Sector.Region.Filling
open DiskReading BallSplitting BallSplitting.Substitution
variable {S : Ambient}

lemma exists_diskIsotopy {f : AmbientBall S} {m : PositiveDiffeomorph S}
    (w : m.IsotopicIn f.inside) :
    ∃ d : DiskIsotopy, ∀ x ∈ closedDisk 4, (m.f ∘ f.chart) =ᶠ[𝓝 x] (f.chart ∘ d.diffeo) := by
  obtain ⟨β, k⟩ := w
  let φ (p : ℝ × S.X) := β.step p.1 p.2
  let V := closure {x | ∃ t : ℝ, β.step t x ≠ x}
  have g : V ⊆ f.inside := by
    intro x w; by_contra t
    rw [mem_closure_iff_nhds] at w
    obtain ⟨z, u, _, v⟩ := w _ (k x t); exact v (u _)
  have ok : ∀ t x, x∉V → φ (t,x)=x := fun s x m => by by_contra k; exact m (subset_closure (show x∈{x | ∃ t : ℝ, β.step t x ≠ x} from ⟨s,k⟩))
  have ti : ∀ t, FamilyInverse AmbientSpace φ (fun p : ℝ × S.X => (β.step p.1).symm p.2) t :=
    fun t => ⟨(β.step t).left_inv, (β.step t).right_inv, fun x => β.smooth (t, x), fun x => β.smooth_inv (t, x)⟩
  let c := f.chart.symm
  have i : V ⊆ c.source := g.trans (f.inside_sub.trans (body_subset_target _))
  have j : IsCompact V := isClosed_closure.isCompact
  have d (x : S.X) : φ (0,x)=x := by unfold φ; dsimp; rw [β.starts]; rfl
  obtain ⟨e, γ, h, r⟩ := CompactIsotopy.exists_chart_isotopy c i ti ok j d
  refine ⟨⟨_, γ.ends ▸ positive_step ℬ γ 1, γ, fun x n => ?_⟩, fun x a => ?_⟩
  · have p : x ∉ c '' V := by
      rintro ⟨_, q, rfl⟩; obtain ⟨x, y, z⟩ := g q; rw [←z] at n
      apply n
      change f.chart.symm _ ∈ _; rwa [f.chart.symm_apply_apply (f.disk_subset_source (Metric.ball_subset_closedBall y))]
    exact Eventually.mono ((j.image_of_continuousOn
          (c.continuousOn.mono i)).isClosed.isOpen_compl.mem_nhds p) fun x t z => r z x t
  filter_upwards [f.chart.open_source.mem_nhds (f.disk_subset_source a)] with y m'
  change m.f (f.chart y) = f.chart (e y)
  have n := f.chart.mem_target m'
  rw [←γ.ends, h, ←β.ends]
  convert (f.chart.apply_symm_apply ((CompactIsotopy.ChartTransport.source c i ti ok 1).mpr n)).symm using 2
  rw [CompactIsotopy.ChartTransport.carry_in c (show y ∈ c.target from m')]; rfl

namespace SeparatedPairLaws
variable {f a b c : AmbientBall S} {L : FramedLink} {F : BallFilling f L}
  {s t : SeparatingCut.Slot S} {q : Normal} {m : PositiveDiffeomorph S}
    {P : TruncatedEvaluation S 1} {R : LinearEvaluation S} (Z : SeparatedPairLaws P R)
include Z
lemma splitEval_move (k : a.body ⊆ f.inside) (d : b.body ⊆ f.inside)
    (p : SeparatesPair F s t a q) (w : m.IsotopicIn f.inside)
    (u : Aligned q c a) (i : c.inside ⊆ a.inside) (o : c.body ⊆ a.body)
    (C : bodies F.slots ⊆ c.inside)
    (r : PreservesSides q a b c.inside m.f) :
    SeparatesPair (F.push m w.within) (s.push m) (t.push m) b q ∧
      splitEval P R a q F = splitEval P R b q (F.push m w.within) := by
  obtain ⟨D, j⟩ := exists_diskIsotopy w
  let g : FillingTransport F (F.push m w.within) := ⟨D, m.chart, m.positive, subset_univ _, j,
    List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr (fun _ _ => ⟨rfl, fun _ _ => EventuallyEq.rfl⟩)), fun _ _ => EventuallyEq.rfl⟩
  rw [p.slots_eq] at C
  have y:(F.push m w.within).slots=[s.push m,t.push m] := by erw [push_slots,p.slots_eq];rfl
  exact ⟨SeparatesPair.transport g p (k.trans f.inside_sub) C r y,
    Z.splitEval_transport g p r y rfl C u i o k (b.inside_sub.trans d)⟩

lemma splitEval_of_slit_support (k : a.body ⊆ f.inside)
    (p : SeparatesPair F s t a q) (w : m.IsotopicIn f.inside) (l : m.IsotopicIn
        (a.inside\wall a q)) :
    SeparatesPair (F.push m w.within) (s.push m) (t.push m) a q ∧
      splitEval P R a q F = splitEval P R a q (F.push m w.within) := by
  refine Z.splitEval_move (c := a) k k p w (fun x _ => ⟨Iff.rfl, Iff.rfl⟩) Subset.rfl Subset.rfl
    (p.slots_eq ▸ p.bodies_subset_slit.trans sdiff_subset) ?_
  constructor
  · exact l.within.mapsTo sdiff_subset
  · intro x e; refine ⟨height_move_neg l (a.inside_sub e), fun y => m.f.symm_apply_apply x ▸ height_move_neg l.symm
      (a.inside_sub (l.within.mapsTo sdiff_subset e)) y⟩
  · have j:m.IsotopicIn (a.inside\wall a (-q)):=by rw[wall_neg];exact l
    intro x e; refine ⟨height_move_neg j (a.inside_sub e), fun y => m.f.symm_apply_apply x ▸ height_move_neg j.symm
      (a.inside_sub (l.within.mapsTo sdiff_subset e)) y⟩
  exact fun x i => ⟨x, i, l.within.apply (fun t => t.2 i)⟩

end SeparatedPairLaws

end

end OAI.Geometry.Skein.ArityExtension

namespace OAI.Geometry.Skein.ArityExtension

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein SeparatingCut

noncomputable section

open ExoticSphere.ParallelCore Sector Sector.Region Sector.Region.Filling
open DiskReading BallSplitting BallSplitting.Substitution
variable {S : Ambient}

open BallIsotopy BallIsotopy.Fragmentation Fragmented

def binaryCover {α} (A B : α) : Bool→α
  | false => A
  | true => B

lemma fragmented_of_fixes_centers {m : PositiveDiffeomorph S} {D A B : Set S.X}
    {l : List (SeparatingCut.Slot S)} (i : l.Pairwise SeparatingCut.Slot.Apart)
    (o : IsOpen D) (p : IsOpen A) (r : IsOpen B)
    (h : IsotopicRel m (A∪B) (centers l))
    (s : bodies l ⊆ D)
    (t : MapsTo m.f (bodies l) D) :
    BallIsotopy.Fragmented D (binaryCover A B) (bodies l) m := by
  let P := centers l
  have a : P ⊆ D := (centers_subset_bodies l).trans s
  let good (m : PositiveDiffeomorph S) :=
    EqOn m.f id P ∧ ∃ W, P ⊆ W ∧ IsOpen W ∧ BallIsotopy.Fragmented D (binaryCover A B) W m
  have : good m := by
    have y (k) : HoldsForIsotopies good (binaryCover A B k) P := by
      intro m h
      exact ⟨h.eqOn, D ∩ (m.f ⁻¹' D), subset_inter a
        (fun _ k => mem_preimage.mpr ((h.eqOn k).symm ▸ a k)), o.inter (o.preimage m.f.continuous),
        .step inter_subset_left (fun _ x => x.2) (Or.inr ⟨k, h.compactlyIsotopic⟩)⟩

    refine Fragmentation.holdsForIsotopies_union ⟨fun _ _ => rfl, _, a, o, .refl Subset.rfl⟩ ?_ p r
      (y false) (y true) h
    · rintro m n ⟨e, B, u, b, w⟩ ⟨d, V, r, v, s⟩
      refine ⟨fun _ k=> by rw [PositiveDiffeomorph.trans_apply,e k]; exact d k,
        B ∩ (m.f ⁻¹' V), ?_, b.inter (v.preimage m.f.continuous),
        (w.mono inter_subset_left).join (s.mono (image_subset_iff.mpr inter_subset_right))⟩
      exact subset_inter u (fun _ k => mem_preimage.mpr ((e k).symm ▸ r k))

  obtain ⟨W, y, r, z⟩ := this.2
  obtain ⟨n, b, q⟩ := exists_shrink i (o.inter (o.preimage m.f.continuous))
    (subset_inter s t) r y
  let v : BallIsotopy.Fragmented D (binaryCover A B) (bodies l) (n.trans m) :=
    Fragmented.join (.step s (mapsTo_iff_image_subset.mpr (q.trans z.subset))
      (Or.inl (b.mono inter_subset_left))) (z.mono q)
  have w := mapsTo_iff_image_subset.mp v.mapsTo
  let u := compactlyIsotopic_conjugate (b.symm.mono inter_subset_right)
  have a := Fragmented.join v (.step w ((u.within.mapsTo Subset.rfl).mono w Subset.rfl) (Or.inl u))
  rw [conjugateMove, ←PositiveDiffeomorph.trans_assoc, ←PositiveDiffeomorph.trans_assoc,
      PositiveDiffeomorph.trans_assoc n m m.symm,
    PositiveDiffeomorph.trans_symm, PositiveDiffeomorph.trans_refl, PositiveDiffeomorph.trans_symm, PositiveDiffeomorph.refl_trans] at a
  exact a

lemma Fragmented.compactlyIsotopic {W D f : Set S.X} {ι} {U : ι→Set S.X} {m}
    (d : D ⊆ f) (u : ∀ i, U i ⊆ f)
    (h : BallIsotopy.Fragmented D U W m) : m.IsotopicIn f := by
  induction h with
  | refl => exact PositiveDiffeomorph.isotopicIn_refl
  | step _ _ i =>
    rcases i with l|⟨k,h⟩; exact l.mono d; exact h.mono (u k)
  | join _ _ a b => exact a.trans b

def slitInterior (b : AmbientBall S) (q : Normal) := b.inside\wall b q

def slitExterior (f b c : AmbientBall S) (q : Normal) := (f.inside\ wall b q)\c.body

def slitSubball (b c : AmbientBall S) (q : Normal) := c.inside\wall b q

namespace SeparatedPairLaws
variable {f b c : AmbientBall S} {L : FramedLink} {F : BallFilling f L} {s t : SeparatingCut.Slot S}
  {q : Normal} {m : PositiveDiffeomorph S}
    {P : TruncatedEvaluation S 1} {R : LinearEvaluation S} (Z : SeparatedPairLaws P R)
    (k : b.body ⊆ f.inside)
    (j : c.body ⊆ b.inside) (g : Aligned q c b)
    (w : m.IsotopicIn f.inside)
    (p : SeparatesPair F s t b q)
include k j g Z p
lemma splitEval_fragmented {A : Set S.X}
    (y : bodies F.slots ⊆ A)
    (e : BallIsotopy.Fragmented (slitSubball b c q) (binaryCover (slitInterior b q)
          (slitExterior f b c q)) A m) :
    SeparatesPair (F.push m w.within) (s.push m) (t.push m) b q ∧
      splitEval P R b q F = splitEval P R b q (F.push m w.within) := by
  have d : slitSubball b c q ⊆ slitInterior b q := sdiff_subset_sdiff_left (c.inside_sub.trans j)
  have a : slitInterior b q ⊆ f.inside := sdiff_subset.trans (b.inside_sub.trans k)
  have u : ∀ i : Bool, binaryCover (slitInterior b q) (slitExterior f b c q) i ⊆ f.inside := by
    rintro (_|_); exact a; exact sdiff_subset.trans sdiff_subset
  induction e generalizing F s t with
  | refl => exact Z.splitEval_of_slit_support k p w PositiveDiffeomorph.isotopicIn_refl
  | @step A m l _ i =>
    rcases i with e|⟨(_|_),e⟩
    · exact Z.splitEval_of_slit_support k p w (e.mono d)
    · exact Z.splitEval_of_slit_support k p w e
    refine Z.splitEval_move k k p w g (c.inside_sub.trans j) (j.trans b.inside_sub)
      ((y.trans l).trans sdiff_subset) ?_
    have h {x} (v : x ∈ c.inside) : m.f x = x :=
      e.within.apply (fun z => z.2 (c.inside_sub v))
    exact ⟨fun x i=> by rw[h i]; exact j (c.inside_sub i),
      fun x i=>by rw[h i],fun x i=>by rw[h i],
      fun x i => ⟨x, i, e.within.apply (fun z => z.1.2 i)⟩⟩
  | @join A m n t₁ t₂ l r =>
    have k := Fragmented.compactlyIsotopic (d.trans a) u t₁; have i := Fragmented.compactlyIsotopic (d.trans a) u t₂
    obtain ⟨h, t₀⟩ := l k p y; obtain ⟨g, t'⟩ := r i h (by erw [push_slots, push_bodies];exact image_mono y)
    have h' : F.push _ w.within = (F.push m k.within).push n i.within :=
      Filling.push_trans ..
    rw [h', s.push_trans, t.push_trans]
    exact ⟨g, t₀.trans t'⟩

omit j g
lemma splitEval_of_fixes_centers (z : IsotopicRel m (f.inside\wall b q) (centers F.slots))
    {s' t' : SeparatingCut.Slot S}
    (v : SeparatesPair (F.push m w.within) s' t' b q) :
    splitEval P R b q F = splitEval P R b q (F.push m w.within) := by
  obtain ⟨c, -, j, y, -, g⟩ := p.exists_aligned_cut (b.inside_sub.trans k)
    ((bodies_closed [s, t]).union (bodies_closed [s', t']))
    (union_subset (p.bodies_subset_slit.trans sdiff_subset) (v.bodies_subset_slit.trans sdiff_subset))
  refine (Z.splitEval_fragmented k j g w p Subset.rfl (fragmented_of_fixes_centers F.apart
        (c.inside_open.sdiff isClosed_wall)
    (b.inside_open.sdiff isClosed_wall) ((f.inside_open.sdiff isClosed_wall).sdiff c.body_closed) ?_ ?_ ?_)).2
  · suffices g : f.inside\wall b q = slitInterior b q ∪ slitExterior f b c q from g ▸ z
    exact Subset.antisymm (fun x d => (em (x ∈ c.body)).elim (fun r => Or.inl ⟨j r, d.2⟩)
        (fun r => Or.inr ⟨d, r⟩))
      (union_subset (fun _ v => ⟨k (b.inside_sub v.1), v.2⟩) sdiff_subset)
  · exact p.slots_eq ▸ fun _ d => ⟨y (Or.inl d), (p.bodies_subset_slit d).2⟩
  rw [mapsTo_iff_image_subset, ←push_bodies, ←push_slots F m w.within, v.slots_eq]
  exact fun _ d => ⟨y (Or.inr d), (v.bodies_subset_slit d).2⟩

end SeparatedPairLaws

end

end OAI.Geometry.Skein.ArityExtension
