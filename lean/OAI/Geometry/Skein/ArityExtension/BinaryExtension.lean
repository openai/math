import OAI.Geometry.Skein.ArityExtension.ChartIsotopy
import OAI.Geometry.Skein.ArityExtension.SplitEvaluation
import OAI.Geometry.Skein.ArityExtension.Successor

/-!
Independence of the separating ball and its normal extends a unary evaluation to all pairs and
yields the signed compatibility needed at arity three.
-/

namespace OAI.Geometry.Skein.ArityExtension

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein SeparatingCut

noncomputable section

open ExoticSphere.ParallelCore Sector Sector.Region Sector.Region.Filling
open DiskReading BallSplitting BallSplitting.Substitution
variable {S : Ambient}

open BallIsotopy
variable {f a : AmbientBall S} {L : FramedLink} {F : BallFilling f L} {s t : SeparatingCut.Slot S}
  {q : Normal} {m : PositiveDiffeomorph S}
    (p : SeparatesPair F s t a q) (k : a.body ⊆ f.inside)

include p k
lemma SeparatesPair.wall_subset_freeRegion : wall a q ⊆ freeRegion F :=
  fun _ i => ⟨⟨k i.1, fun g => (p.bodies_subset_slit (p.slots_eq ▸ g)).2 i⟩,
      disjoint_left.mp p.wall_disjoint i⟩
omit k p
lemma mapsTo_freeRegion
    (w : m.IsotopicIn f.inside) :
    MapsTo m.f (freeRegion F) (freeRegion (F.push m w.within)) := by
  rintro x ⟨⟨i, u⟩, v⟩
  refine ⟨⟨w.within.mapsTo Subset.rfl i, ?_⟩, mt (F.sheet.mem_pushforward_apply m.chart
        (show x ∈ m.chart.source from trivial)).mp v⟩
  erw [push_slots, push_bodies]
  rintro ⟨z, n, r⟩; cases m.f.injective r; exact u n

namespace SeparatedPairLaws
variable {P : TruncatedEvaluation S 1} {R : LinearEvaluation S} (Z : SeparatedPairLaws P R)
    (w : m.IsotopicIn f.inside)
include p k Z
lemma splitEval_of_free_support (e : m.IsotopicIn (freeRegion F)) :
    SeparatesPair (F.push m w.within) (s.push m) (t.push m) a q ∧
    splitEval P R a q F = splitEval P R a q (F.push m w.within) := by
  let c : FillingTransport F (F.push m w.within) :=
    ⟨DiskIsotopy.refl, (PositiveDiffeomorph.refl S).chart,
    (PositiveDiffeomorph.refl S).positive, subset_univ _, fun _ _ => EventuallyEq.rfl,
    List.forall₂_map_right_iff.mpr
      (List.forall₂_same.mpr fun s i => ⟨rfl, pushPort_same m e.within
        (disjoint_left.mpr fun _ h d => d.1.2 ((mem_bodies _).mpr ⟨_, i, h⟩))⟩),
    fun x _ => by
      change _ =ᶠ[_] (F.sheet.pushforward (refl AmbientSpace S.X)).frame
      rw [FramedSubmanifold.pushforward_refl]
      by_cases i : x ∈ freeRegion F
      · filter_upwards [(isOpen_freeRegion F).mem_nhds i] with y j
        rw [show F.sheet.frame y = 0 from F.sheet.frame_zero_off_support y j.2]
        apply FramedSubmanifold.frame_zero_off_support; change y ∉ (F.sheet.pushforward m.chart).support;rw [show m.chart = m.f.toPartialDiffeomorph from rfl, F.sheet.pushforward_diff_support m.f]
        rintro ⟨z, u, rfl⟩;exact ((e.within.mem Subset.rfl).mp j).2 u
      exact e.within.fixed i F.sheet⟩
  have r : PreservesSides q a a a.inside c.chart := preservesSides_of_chart_eq fun _ _ => rfl
  have y:(F.push m w.within).slots=[s.push m,t.push m]:=by erw [push_slots,p.slots_eq];rfl
  exact ⟨SeparatesPair.transport c p (k.trans f.inside_sub)
      (p.bodies_subset_slit.trans sdiff_subset) r y,
    Z.splitEval_transport c p r y rfl (p.bodies_subset_slit.trans sdiff_subset) (fun _ _ => ⟨Iff.rfl, Iff.rfl⟩)
      Subset.rfl Subset.rfl k (a.inside_sub.trans k)⟩

lemma splitEval_of_fixed_centers (h : SeparatesPair (F.push m w.within) (s.push m) (t.push m) a q)
    (i : EqOn m.f id (centers F.slots)) :
    splitEval P R a q F = splitEval P R a q (F.push m w.within) := by
  let G := F.push m w.within
  let V := freeRegion G
  have t := centers_subset_bodies F.slots
  obtain ⟨n, e, r⟩ :=
    exists_isotopy_off_wall V (isOpen_freeRegion _) (isPreconnected_freeRegion _) (fun _ h => h.1.1)
    (disjoint_right.mpr fun x j h => h.1.2 (by
      unfold G
      erw[push_slots, push_bodies]; exact ⟨x, t j, i j⟩))
    (h.wall_subset_freeRegion k) (finite_centers _) (t.trans F.bodies) w
      ((mapsTo_freeRegion w).mono (p.wall_subset_freeRegion k) Subset.rfl) i

  have v := e.mono (show V ⊆ f.inside from fun _ j => j.1.1)
  obtain ⟨l, y⟩ := Z.splitEval_of_free_support h k v e
  erw [y, ←Filling.push_trans]
  refine Z.splitEval_of_fixes_centers k (w.trans v) p r (s' := (s.push m).push n)
    (t' := ((‹Slot S›).push m).push n) (by
    rw[Filling.push_trans _ _ w.within F v.within];exact l)

lemma splitEval_push
    (h : SeparatesPair (F.push m w.within) (s.push m) (t.push m) a q) :
    splitEval P R a q F = splitEval P R a q (F.push m w.within) := by
  let x := s.port.center S.orientation
  let y := t.port.center S.orientation
  have r : x ∈ negativeHalf a q := p.first_negative s.port.center_body
  have v : y ∈ negativeHalf a (-q) := p.second_positive t.port.center_body
  have d : m.f x ∈ negativeHalf a q := h.first_negative (s.push m).port.center_body
  have g : m.f y ∈ negativeHalf a (-q) := h.second_positive (t.push m).port.center_body
  obtain ⟨b, l, u⟩ :=
    exists_move_of_isPreconnected isPreconnected_negativeHalf d r isOpen_negativeHalf Subset.rfl
  obtain ⟨c, j, u'⟩ :=
    exists_move_of_isPreconnected isPreconnected_negativeHalf g v isOpen_negativeHalf Subset.rfl
  have l' := (l.mono negativeHalf_subset_slit).trans (j.mono positiveHalf_subset_slit)
  have i := l'.mono (sdiff_subset.trans (a.inside_sub.trans k))
  obtain ⟨h', e⟩ := Z.splitEval_of_slit_support k h i l'
  erw [e, ←Filling.push_trans]
  refine Z.splitEval_of_fixed_centers p k (w.trans i) ?_ ?_
  · rw [s.push_trans, t.push_trans]; convert h' using 1; exact Filling.push_trans ..
  rw [p.slots_eq]
  rintro _ ⟨t₀, u₀, rfl⟩
  rcases List.mem_pair.mp u₀ with rfl|rfl
  · change c.f (b.f (m.f x)) = x; rw[u, j.within.apply (mt mem_negativeHalf_neg.mp fun h => r.2.not_gt h.2)]
  change c.f (b.f (m.f y)) = y;rw[l.within.apply (show _ from fun t => t.2.not_gt (mem_negativeHalf_neg.mp g).2)]
  exact u'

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

variable {f a b : AmbientBall S} {L A B : FramedLink} {F : BallFilling f L}
  {s t : SeparatingCut.Slot S} {q : Normal}

lemma SeparatesPair.of_slots_eq (p : SeparatesPair F s t a q) {s' t'} (i : F.slots=[s', t']) :
    SeparatesPair F s' t' a q := by
  obtain ⟨rfl,rfl⟩: s=s' ∧ t=t' := by simpa using p.slots_eq.symm.trans i
  exact p

namespace SeparatedPairLaws
variable {P : TruncatedEvaluation S 1} {R : LinearEvaluation S} (Z : SeparatedPairLaws P R)
include Z

lemma pairCutEval_independent {s' t'}
    (i : SubballCut F [s, t] [] a A) (k : SubballCut F [s', t'] [] b B)
    (p : SeparatesPair F s t a q) (r : SeparatesPair F s' t' b q) :
    pairCutEval P R i = pairCutEval P R k := by
  obtain ⟨m, w, t⟩ := isotopicNear_charts_in_ball i.ball_subset k.ball_subset
  obtain ⟨g, j⟩ := Z.splitEval_move (c := a) i.ball_subset k.ball_subset p w
    (fun _ _ => ⟨Iff.rfl, Iff.rfl⟩) Subset.rfl Subset.rfl
    (p.slots_eq ▸ p.bodies_subset_slit.trans sdiff_subset)
    (preservesSides_of_chart_eq (b := b) fun _ h => (t _ h).self_of_nhds)
  rw [←Z.splitEval_eq_cut p i, ←Z.splitEval_eq_cut r k, j]
  exact (Z.splitEval_push (r.of_slots_eq p.slots_eq) k.ball_subset w g).symm

def IsPairValue (P : TruncatedEvaluation S 1) (R : LinearEvaluation S) (F : BallFilling f L)
    (x : Fiber S.ballData L) (q : Normal) :
    Prop :=
  ∃ (s t : SeparatingCut.Slot S) (a : AmbientBall S) (A : FramedLink), ∃ v :
    SubballCut F [s, t] [] a A,
    SeparatesPair F s t a q ∧ x = pairCutEval P R v

lemma change_normal {x} (y : IsPairValue P R F x q) {r} (n : r ≠ 0) :
    IsPairValue P R F x r := by
  refine of_intersecting_halfDisks (Z := IsPairValue P R F x) ?_ q r (by obtain ⟨_, _, _, _, _, p, _⟩ := y;exact p.normal_ne_zero) n y
  rintro i j g ⟨s, t, _, _, v, p, rfl⟩
  obtain ⟨_, _, w, p', d⟩ := exists_common_separation p.slots_eq i j g
  exact ⟨s, t, _, _, w, d, Z.pairCutEval_independent v w p p'⟩

open Classical in
def pairEval (P : TruncatedEvaluation S 1) (R : LinearEvaluation S) : Evaluation S :=
  fun F => if h : ∃ x q, IsPairValue P R F x q then Classical.choose h else P.eval F

omit Z in
lemma pairEval_of_ne_two (P : TruncatedEvaluation S 1) (R : LinearEvaluation S)
    (p : F.slots.length ≠ 2) :
    pairEval P R F = P.eval F := by
  rw[pairEval, dite_eq_right];rintro ⟨_, _, _, _, _, _, w, j, _⟩; exact p (j.slots_eq ▸ rfl)

lemma pairEval_eq_cut (p : SeparatesPair F s t a q) (v : SubballCut F [s, t] [] a A) :
    pairEval P R F = pairCutEval P R v := by
  have g : ∃ x r, IsPairValue P R F x r := ⟨_, q, _, _, _, _, v, p, rfl⟩
  rw [pairEval, dite_eq_left g]
  obtain ⟨_, y⟩ := Classical.choose_spec g
  obtain ⟨_, _, _, _, w, d, k⟩ := Z.change_normal y p.normal_ne_zero
  exact k.trans (Z.pairCutEval_independent w v d p)

lemma pairEval_separated (p : SeparatedPair F s t q) : pairEval P R F = R.eval F := by
  obtain ⟨a, _, y, -, v, n⟩ := p.exists_aligned_cut Subset.rfl isClosed_empty (empty_subset _)
  rw[Z.pairEval_eq_cut (p.restrict (y.trans f.inside_sub) v n) v, Z.eval_aligned_cut p v n];rfl

end SeparatedPairLaws

lemma exists_separating_cut (x : F.slots=[s, t]) :
    ∃ (a : AmbientBall S) (A : FramedLink), SubballCut F [s, t] [] a A ∧ SeparatesPair F s t a
      (Quadrants.coordNormal 0) := by
  obtain ⟨_, _, v, p, _⟩ :=
    exists_common_separation x (Quadrants.coordNormal 0) (Quadrants.coordNormal 0)
      (inter_self _ ▸ halfDisk_nonempty _ (Quadrants.coordNormal_ne_zero _))
  exact ⟨_, _, v, p⟩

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

namespace SeparatedPairLaws
variable {P : TruncatedEvaluation S 1} {R : LinearEvaluation S} (Z : SeparatedPairLaws P R)
    {f a : AmbientBall S} {L A : FramedLink} {F G J : BallFilling f L}
      {m : List (SeparatingCut.Slot S)}
include Z
lemma pairEval_linear_first (a : AmbientBall S) (A : FramedLink) (j : Bidegree)
    (x y : S.ballData.Label A j) (c d : ℂ)
    (i : F.slots = ⟨a, A, j, c • x + d • y⟩ :: m)
    (t : G.slots = ⟨a, A, j, x⟩ :: m)
    (u' : J.slots = ⟨a, A, j, y⟩ :: m)
    (e : F.sheet = G.sheet) (h : F.sheet = J.sheet) :
    pairEval P R F = c • pairEval P R G+d • pairEval P R J := by
  by_cases q : m.length = 1; swap
  · rw [pairEval_of_ne_two _ _ (by simp [i, q]), pairEval_of_ne_two _ _ (by simp [t, q]),
        pairEval_of_ne_two _ _ (by simp [u', q])]
    exact P.linear_first a A j x y c d i t u' e h
  obtain ⟨z, rfl⟩ := List.length_eq_one_iff.mp q
  obtain ⟨_, _, p, r⟩ := exists_separating_cut i
  let p' := Successor.replaceSlots (r' := [⟨a, A, j, x⟩, z]) (l' := []) p e t (by simp) rfl
  let p'' := Successor.replaceSlots (r' := [⟨a, A, j, y⟩, z]) (l' := []) p h u' (by simp) rfl
  rw [Z.pairEval_eq_cut r p,
      Z.pairEval_eq_cut ⟨t, r.first_negative, r.second_positive, e ▸ r.wall_disjoint⟩ p', Z.pairEval_eq_cut ⟨u', r.first_negative, r.second_positive, h ▸ r.wall_disjoint⟩ p'']
  rw [pairCutEval, pairCutEval, pairCutEval, ←Successor.cutMap_congr P p e p',
      ←Successor.cutMap_congr P p h p'']
  rw [R.linear_first (G := p'.inner) (J := p''.inner) a A j x y c d (m := [z]) rfl rfl rfl e h,
      map_add, map_smul, map_smul]

def linearEvaluation : LinearEvaluation S where
  eval := pairEval P R
  linear_first a b j := pairEval_linear_first Z a b j

variable {s t u v : SeparatingCut.Slot S}

lemma pairEval_swap (l r : List (SeparatingCut.Slot S)) (s t : SeparatingCut.Slot S)
    (x : F.slots = l++s::t::r) (y : G.slots = l++t::s::r) (i : F.sheet = G.sheet) :
    pairEval P R F = koszulSign s.deg.1 t.deg.1 • pairEval P R G := by
  by_cases h : l=[] ∧ r=[]; swap
  · rw[pairEval_of_ne_two _ _ (by simp [x];exact fun g => h ⟨List.length_eq_zero_iff.mp (by omega), List.length_eq_zero_iff.mp (by omega)⟩), pairEval_of_ne_two _ _ (by simp [y];exact fun g => h ⟨List.length_eq_zero_iff.mp (by omega), List.length_eq_zero_iff.mp (by omega)⟩)]
    exact P.eval_swap l r s t x y i
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨b, _, p, d⟩ := exists_separating_cut (show F.slots=[s, t] from x)
  let w := Successor.replaceSlots (r' := [t, s]) (l' := []) p i y (by simp[union_comm]) rfl
  rw [Z.pairEval_eq_cut d p, Z.pairEval_eq_cut (q := -(Quadrants.coordNormal 0))
      ⟨y,d.second_positive,by rw[neg_neg];exact d.first_negative,by rw[←i,wall_neg];exact d.wall_disjoint⟩ w]
  rw [pairCutEval, pairCutEval, Successor.cutMap_congr P p i w, Z.eval_swap (G := w.inner)
      (separated_inner p d) rfl i, map_smul]

omit Z in
private lemma exists_pair {α} {l : List α} (h : l.length = 2) : ∃ s t, l=[s, t] := by
  rcases l with _|⟨s,_|⟨t,_|l⟩⟩; cases h; cases h; exact ⟨_,_,rfl⟩; simp only [List.length_cons] at h;omega

lemma pairEval_transport {g : AmbientBall S} {G : BallFilling g L} (c : FillingTransport F G) :
    pairEval P R F = pairEval P R G := by
  by_cases h : F.slots.length = 2; swap
  · rw[pairEval_of_ne_two _ _ h, pairEval_of_ne_two _ _ (c.transports_slots.length_eq ▸ h)]; exact P.eval_transport c
  obtain ⟨s, t, e⟩ := exists_pair h
  obtain ⟨x, y, i⟩ := exists_pair (c.transports_slots.length_eq ▸ h)
  obtain ⟨_, _, v, d⟩ := exists_separating_cut e
  let w := c.pushCut v (l' := []) i (c.transports_pair e i) .nil
  rw [Z.pairEval_eq_cut d v, Z.pairEval_eq_cut (SeparatesPair.transport c d
        (v.ball_subset.trans f.inside_sub)
    (d.bodies_subset_slit.trans sdiff_subset) (preservesSides_of_chart_eq (b := c.pushBall v) fun _ _ => rfl)
    i) w]
  exact Z.pairCutEval_transport c d i v

lemma pairEval_reparam (p : F.Reparametrization G) :
    pairEval P R F = pairEval P R G := by
  by_cases h : F.slots.length = 2; swap
  · rw [pairEval_of_ne_two _ _ h, pairEval_of_ne_two _ _ (p.slots.length_eq ▸ h)]; exact P.eval_reparam p
  obtain ⟨s, t, e⟩ := exists_pair h
  obtain ⟨y, z, i⟩ := exists_pair (p.slots.length_eq ▸ h)
  obtain ⟨a, A, v, d⟩ := exists_separating_cut e
  have g:List.Forall₂ SeparatingCut.Slot.Reparam [s,t] [y,z] := by rw [←e,←i];exact p.slots
  let q := List.Forall₂.nil (R := @SeparatingCut.Slot.Reparam S)
  let w := reparamCut v p i g q

  have d' : SeparatesPair G y z a (Quadrants.coordNormal 0) := by
    rw [List.forall₂_cons, List.forall₂_cons] at g
    obtain ⟨_, u, -⟩ := g.1
    obtain ⟨_, u', -⟩ := g.2.1
    refine ⟨i, u.body ▸ d.first_negative, u'.body ▸ d.second_positive,
        disjoint_left.mpr fun x k => ?_⟩
    rw [←G.sheet.frame_ne, not_not, show G.sheet.frame x = F.sheet.frame x from (p.frame (x := x)
          (by
      refine ⟨f.inside_sub (v.ball_subset k.1), mt (fun g => holes_subset _ g) ?_⟩
      exact fun n => (d.bodies_subset_slit (e ▸ n)).2 k)).symm]
    exact F.sheet.frame_zero_off_support _ (disjoint_left.mp d.wall_disjoint k)
  rw [Z.pairEval_eq_cut d v, Z.pairEval_eq_cut d' w]
  have b : v.inner.Reparametrization w.inner := by
    refine ⟨g, fun x t => p.frame ⟨f.inside_sub (v.ball_subset t.1), ?_⟩⟩
    rw [v.slots_eq, holes_append]
    exact fun i => i.elim t.2 (mt (fun h => holes_subset ([] : List (SeparatingCut.Slot S)) h)
      (disjoint_left.mp v.outside_disjoint t.1))
  have t : P.cutMap v = P.cutMap w := by
    refine fiber_linearMap_ext fun j z => ?_

    rw [LinearEvaluation.cutMap_inclusion, LinearEvaluation.cutMap_inclusion]
    apply P.eval_reparam; refine ⟨.cons (_root_.refl _) q, fun x h => ?_⟩
    have m : x ∉ a.inside∪holes ([] : List (SeparatingCut.Slot S)) :=
      (holes_cons [] (Slot.mk a A j z)) ▸ h.2
    have i := mt Or.inl m
    rw [(v.frame_collapse_outside j z i).self_of_nhds,
        (w.frame_collapse_outside j z i).self_of_nhds]
    apply p.frame; refine ⟨h.1, ?_⟩
    rw [v.slots_eq, holes_append]
    exact mt (fun u => union_subset_union_left _ ((holes_subset [s, t]).trans v.inside_subset) u) m
  rw [pairCutEval, pairCutEval, t, Z.eval_reparam (separated_inner v d) b]

end SeparatedPairLaws

end

end OAI.Geometry.Skein.ArityExtension

/-! ## Cut laws -/

namespace OAI.Geometry.Skein.ArityExtension

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein SeparatingCut

noncomputable section

open ExoticSphere.ParallelCore Sector Sector.Region Sector.Region.Filling
open DiskReading BallSplitting BallSplitting.Substitution
variable {S : Ambient}

section
variable {f a b : AmbientBall S} {L A B : FramedLink} {F : BallFilling f L}
  {s t : SeparatingCut.Slot S}
    {r : List (SeparatingCut.Slot S)} {P : TruncatedEvaluation S 1} {R : LinearEvaluation S}
      (Z : SeparatedPairLaws P R)

namespace SeparatedPairLaws
include Z

private lemma cutMap_eq_of_nil (v : SubballCut F r [] b B) :
    Z.linearEvaluation.cutMap v = P.cutMap v :=
  fiber_linearMap_ext fun j x=> by rw [LinearEvaluation.cutMap_inclusion,LinearEvaluation.cutMap_inclusion]; exact pairEval_of_ne_two _ _ (by rw[v.slots_collapse];simp)

private lemma pairEval_enclosing_cut (v : SubballCut F r [] b B) (h : r.length ≤ 2) :
    pairEval P R F = Z.linearEvaluation.cutMap v (pairEval P R v.inner) := by
  rw [Z.cutMap_eq_of_nil v]
  rcases Nat.eq_or_lt_of_le h with k|k; swap
  · rw[pairEval_of_ne_two _ _ (by rw[v.slots_eq, List.append_nil];omega), pairEval_of_ne_two _ _ (by change r.length ≠ 2;omega)]
    exact P.eval_cut v (by simp;omega) (by simp)
  obtain ⟨s, t, rfl⟩ : ∃ s t, r=[s, t] := by
    rcases r with _|⟨s,_|⟨t,_|l⟩⟩; cases k; cases k; exact ⟨_,_,rfl⟩; simp at k
  obtain ⟨_, _, w, p⟩ := exists_separating_cut (show v.inner.slots=[s, t] from rfl)
  let z : SubballCut F [s, t] [] _ _ := extendCut (k := []) v w
  rw[Z.pairEval_eq_cut (q := Quadrants.coordNormal 0) ⟨v.slots_eq, p.first_negative,
        p.second_positive, p.wall_disjoint⟩ z, Z.pairEval_eq_cut p w, pairCutEval, pairCutEval,
    show P.cutMap z = _ from P.cutMap_comp_unary v z w.ball_subset]
  rw[LinearMap.comp_apply]
  congr 3

variable (u : SubballCut F r [t] a A) (y : r.length ≤ 1) {q : Normal}
  (i : a.body ⊆ negativeHalf f q)
    (j : t.port.body ⊆ negativeHalf f (-q)) (p : Disjoint (wall f q) F.sheet.support)

include y i j p u in
lemma pairEval_separated_cut :
    pairEval P R F = Z.linearEvaluation.cutMap u (pairEval P R u.inner) := by
  have h : pairEval P R F = R.eval F := by
    rcases r with _|⟨s,_|l⟩
    · exact (pairEval_of_ne_two _ _ (by simp [u.slots_eq])).trans
        (Z.eval_unary (by simp [u.slots_eq])).symm
    · exact Z.pairEval_separated ⟨u.slots_eq, (ball_subset_interior (s := s) u.inside_subset
            List.mem_cons_self).trans (a.inside_sub.trans i), j, p⟩
    simp at y
  rw [h, Z.eval_separated_cut y u i j p,
    show Z.linearEvaluation.cutMap u = R.cutMap u from fiber_linearMap_ext fun j₀ x => by
      rw[LinearEvaluation.cutMap_inclusion, LinearEvaluation.cutMap_inclusion]
      exact Z.pairEval_separated (s := Slot.mk a A j₀ x) ⟨rfl, i, j,
          wall_disjoint_collapse u q i p ..⟩,
    pairEval_of_ne_two _ _ (by change r.length≠2;omega)]

include u y in
private lemma pairEval_singleton_cut :
    pairEval P R F = Z.linearEvaluation.cutMap u (pairEval P R u.inner) := by
  let x : S.ballData.Label A 0 := 0
  obtain ⟨b, _, w, p⟩ :=
    exists_separating_cut (show (u.collapse 0 x).slots=[Slot.mk a A 0 x, t] from rfl)
  let h := cutBeforeCollapse (k := [t]) (l := []) u x w
  have i : a.body ⊆ b.inside := body_subset_of_collapse (k := [t]) (l := []) u x w
  have g : Disjoint (wall b (Quadrants.coordNormal 0)) h.inner.sheet.support := by
    apply disjoint_left.mpr;intro y d
    have n : y ∉ a.inside :=
      fun h => (negativeHalf_subset_slit (p.first_negative (a.inside_sub h))).2 d
    rw [←FramedSubmanifold.frame_ne, not_not]
    exact ((u.frame_collapse_outside 0 x n).self_of_nhds.symm).trans
      ((u.collapse ..).sheet.frame_zero_off_support _ (disjoint_left.mp p.wall_disjoint d))

  rw [Z.pairEval_enclosing_cut h (by simp;omega), Z.pairEval_separated_cut (restrictCut i h u) y p.first_negative p.second_positive g]
  have k :
      Z.linearEvaluation.cutMap u = (Z.linearEvaluation.cutMap h).comp
        (Z.linearEvaluation.cutMap (restrictCut i h u)) := by
    apply fiber_linearMap_ext; intro k t'
    rw [LinearMap.comp_apply, LinearEvaluation.cutMap_inclusion, LinearEvaluation.cutMap_inclusion]
    refine Eq.trans (Z.pairEval_enclosing_cut (cutAfterCollapse i h u t') (by simp)) ?_
    erw [inner_cutAfterCollapse i h u t',
      show Z.linearEvaluation.cutMap (cutAfterCollapse i h u t') =
        Z.linearEvaluation.cutMap h from fiber_linearMap_ext fun _ _ => by
        erw[LinearEvaluation.cutMap_inclusion, LinearEvaluation.cutMap_inclusion, collapse_cutAfterCollapse i h u t']];rfl
  rw[k, LinearMap.comp_apply]
  congr 3

end SeparatedPairLaws
end
namespace SeparatedPairLaws
variable {P : TruncatedEvaluation S 1} {R : LinearEvaluation S} (Z : SeparatedPairLaws P R)

def binaryExtension : TruncatedEvaluation S 2 where
  toLinearEvaluation := Z.linearEvaluation
  zero_of_gt {f L F} v := (pairEval_of_ne_two _ _ (by omega)).trans (P.zero_of_gt (by omega))
  eval_transport := Z.pairEval_transport
  eval_reparam := Z.pairEval_reparam
  eval_swap := Z.pairEval_swap
  eval_cut {f a L A F r l} v d k := by
    rcases l with _|⟨t,_|l⟩
    · exact Z.pairEval_enclosing_cut v (by simpa using d)
    · exact Z.pairEval_singleton_cut v (by simpa using d)
    simp at k

variable {f a : AmbientBall S} {L A : FramedLink} {F : BallFilling f L}
include Z
lemma evalCut_quadrant {s t r : SeparatingCut.Slot S} (w : SubballCut F [s, t] [r] a A) {i j}
    (g : QuadrantCut w i j) :
    evalCut Z.binaryExtension.toLinearEvaluation w = evalCut R w := by
  have u : Z.binaryExtension.cutMap w = R.cutMap w := by
    refine fiber_linearMap_ext fun _ _ => ?_
    rw[LinearEvaluation.cutMap_inclusion, LinearEvaluation.cutMap_inclusion]
    exact Z.pairEval_separated (g.separated_collapse ..)
  rw[evalCut, evalCut, u]
  exact congrArg _ (Z.pairEval_separated g.separated_inner)

theorem ternaryCompatibility : TernaryCompatibility Z.binaryExtension := by
  intro f L F G s t r k l d
  obtain ⟨_, _, v, v', ⟨_, _, w, g⟩, _, _, w', g'⟩ := exists_quadrant_cuts k l d.symm
  exact ⟨_, _, v, v', _, _, w, _, _, w', by
    rw [Z.evalCut_quadrant _ g, Z.evalCut_quadrant _ g', Z.quadrant_swap (show v.inner.sheet =
          v'.inner.sheet from d) _ _ g g',
      Successor.cutMap_congr Z.binaryExtension v d v', map_smul]⟩

end SeparatedPairLaws

end

end OAI.Geometry.Skein.ArityExtension
