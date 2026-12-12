import OAI.Geometry.Skein.ArityExtension.KunnethProduct

/-!
A Künneth product compatible with unary cuts gives a degree-preserving evaluation of separated
pairs. Graded interchange gives the signed swap in a quadrant cut.
-/

/-! ## Independence and linearity of separated values -/

namespace OAI.Geometry.Skein.ArityExtension

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein SeparatingCut

noncomputable section

open ExoticSphere.ParallelCore Sector Sector.Region Sector.Region.Filling
open DiskReading BallSplitting BallSplitting.Substitution
variable {S : Ambient}

namespace ProductCompatibility
open Classical

variable {q t : Normal} {f a : AmbientBall S} {L A : FramedLink} {F G : BallFilling f L}
  {s u : SeparatingCut.Slot S} {r l : List (SeparatingCut.Slot S)}
    {b : BallLawsUpTo S.ballData 1} {K : KunnethProduct S} (e : EulerShift.HasEulerShift S.ballData)
      (n : ProductCompatibility b K)

def HasSeparatedPair (F : BallFilling f L) := ∃ s u q, SeparatedPair F s u q

def separatedEval (b : BallLawsUpTo S.ballData 1) (K : KunnethProduct S) (F : BallFilling f L) :=
  if h : HasSeparatedPair F then
    productEval b K (h.choose_spec.choose_spec.choose_spec.halfSplit)
  else b.truncatedEvaluation.eval F

include n e
lemma separatedEval_eq_product (p : SeparatedPair F s u q) :
    separatedEval b K F = productEval b K p.halfSplit := by
  have h : HasSeparatedPair F := ⟨s, u, q, p⟩
  rw[separatedEval, dite_eq_left h]
  suffices ∀ {t s' u'}, (y : SeparatedPair F s' u'
        t) → productEval b K y.halfSplit = productEval b K p.halfSplit from
    this h.choose_spec.choose_spec.choose_spec
  intro t s' u' y
  obtain ⟨rfl,rfl⟩:s=s'∧u=u':=by simpa using p.slots_eq.symm.trans y.slots_eq

  let m : HalfSplit p.halfSplit.negativeFilling t [s] [] :=
    ⟨List.Perm.refl _, y.halfSplit.negative_subset, by simp, p.halfSplit.wall_disjoint_negativeFilling y.wall_disjoint⟩
  let o : HalfSplit p.halfSplit.neg.negativeFilling t [] [u] :=
    ⟨List.Perm.refl _, by simp, y.halfSplit.positive_subset, p.halfSplit.neg.wall_disjoint_negativeFilling y.wall_disjoint⟩
  let g : HalfSplit y.halfSplit.negativeFilling q [s] [] :=
    ⟨List.Perm.refl _, p.halfSplit.negative_subset, by simp, y.halfSplit.wall_disjoint_negativeFilling p.wall_disjoint⟩
  let w : HalfSplit y.halfSplit.neg.negativeFilling q [] [u] :=
    ⟨List.Perm.refl _, by simp, p.halfSplit.positive_subset, y.halfSplit.neg.wall_disjoint_negativeFilling p.wall_disjoint⟩
  have k :=
    productEval_interchange b K e rfl p.normal_ne_zero y.normal_ne_zero p.halfSplit y.halfSplit m o
      g w (by simp) (by simp)
  simp [koszulSign, productEval] at k
  unfold productEval
  rw [n.unary_product y.normal_ne_zero m le_rfl, n.unary_product y.normal_ne_zero o le_rfl,
      n.unary_product p.normal_ne_zero g le_rfl, n.unary_product p.normal_ne_zero w le_rfl]
  exact k.symm

omit e n in
lemma separatedEval_unary (b : BallLawsUpTo S.ballData 1) (K : KunnethProduct S)
    (h : F.slots.length ≤ 1) :
    separatedEval b K F = b.truncatedEvaluation.eval F := dite_eq_right (by rintro ⟨_, _, _, p⟩;simp [p.slots_eq] at h)

omit e n in
lemma separatedPair_relabel {w : SeparatingCut.Slot S}
   (i : F.slots = s::r) (j : G.slots = w::r) (p : s.port = w.port)
   (z : F.sheet = G.sheet) (h : SeparatedPair F s u q) : SeparatedPair G w u q :=
   ⟨(List.cons.inj (i.symm.trans h.slots_eq)).2 ▸ j, p ▸ h.first_negative, h.second_positive,
       z ▸ h.wall_disjoint⟩

omit e n in
lemma hasSeparatedPair_relabel {w : SeparatingCut.Slot S}
   (i : F.slots = s::r) (j : G.slots = w::r) (p : s.port = w.port)
   (z : F.sheet = G.sheet) : HasSeparatedPair F → HasSeparatedPair G := by
  rintro ⟨s', u, q, h⟩
  obtain ⟨rfl, -⟩ := List.cons.inj (i.symm.trans h.slots_eq)
  exact ⟨_, _, _, separatedPair_relabel i j p z h⟩

def linearEvaluation (e : EulerShift.HasEulerShift S.ballData) (n : ProductCompatibility b K) :
    LinearEvaluation S where
  eval := separatedEval b K
  linear_first {f L F G J m} a A j x y c d i g k z l := by
    by_cases h : HasSeparatedPair F
    · obtain ⟨s, u, q, p⟩ := h
      obtain ⟨rfl, rfl⟩ := List.cons.inj (i.symm.trans p.slots_eq)
      have r := separatedPair_relabel i g rfl z p
      have w := separatedPair_relabel i k rfl l p
      rw [n.separatedEval_eq_product e p, n.separatedEval_eq_product e r,
          n.separatedEval_eq_product e w]
      have t:r.halfSplit.neg.negativeFilling=p.halfSplit.neg.negativeFilling:=by apply Region.Filling.ext;rfl; simp [HalfSplit.negativeFilling,z]
      have u':w.halfSplit.neg.negativeFilling=p.halfSplit.neg.negativeFilling:=by apply Region.Filling.ext;rfl;simp [HalfSplit.negativeFilling,l]

      unfold productEval
      rw[t, u', b.truncatedEvaluation.linear_first (G := r.halfSplit.negativeFilling)
          (J := w.halfSplit.negativeFilling) a A j x y c d
         (show p.halfSplit.negativeFilling.slots = _::[] from rfl) rfl rfl
         (by simp [HalfSplit.negativeFilling,z]) (by simp [HalfSplit.negativeFilling,l])]
      simp
    rw [separatedEval, dite_eq_right h, separatedEval, dite_eq_right
        (mt (hasSeparatedPair_relabel g i rfl z.symm) h),
         separatedEval, dite_eq_right (mt (hasSeparatedPair_relabel k i rfl l.symm) h)]
    exact b.truncatedEvaluation.linear_first a A j x y c d i g k z l

lemma eval_eq_product (p : SeparatedPair F s u q) :
    (n.linearEvaluation e).eval F = productEval b K p.halfSplit := n.separatedEval_eq_product e p

lemma eval_unary (h : F.slots.length ≤ 1) :
    (n.linearEvaluation e).eval F = b.truncatedEvaluation.eval F := separatedEval_unary _ _ h

lemma eval_swap (p : SeparatedPair F s u q) (y : G.slots=[u, s]) (z : F.sheet = G.sheet) :
    (n.linearEvaluation e).eval F = koszulSign s.deg.1 u.deg.1 • (n.linearEvaluation e).eval G := by
  have h : SeparatedPair G u s (-q) := ⟨y, p.second_positive, by rw [neg_neg];exact p.first_negative, by rw [wall_neg, ←z]; exact p.wall_disjoint⟩
  rw [n.eval_eq_product e p, n.eval_eq_product e h]
  have k :=
    (K.graded_comm p.halfSplit.avoidsEquator p.normal_ne_zero
        (homologicalDegree_negativeEval b e p.halfSplit le_rfl)
      (homologicalDegree_negativeEval b e p.halfSplit.neg le_rfl))

  rw [castFiber_eval b (F := p.halfSplit.negativeFilling) (G := h.halfSplit.neg.negativeFilling) _
      rfl
    (by simp [HalfSplit.negativeFilling,z]),show p.halfSplit.neg.negativeFilling=h.halfSplit.negativeFilling by apply Region.Filling.ext;rfl; simp [HalfSplit.negativeFilling,z]] at k
  unfold productEval
  rw [show p.halfSplit.neg.negativeFilling = h.halfSplit.negativeFilling by apply Region.Filling.ext;rfl;simp [HalfSplit.negativeFilling, z]]
  simpa using k

end ProductCompatibility

end

end OAI.Geometry.Skein.ArityExtension

/-! ## K product covariance -/

namespace OAI.Geometry.Skein.ArityExtension

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein SeparatingCut

noncomputable section

open ExoticSphere.ParallelCore Sector Sector.Region Sector.Region.Filling
open DiskReading BallSplitting BallSplitting.Substitution
variable {S : Ambient}

namespace ProductCompatibility

variable {q t : Normal} {f a : AmbientBall S} {L A : FramedLink} {F G : BallFilling f L}
  {s u : SeparatingCut.Slot S} {r l : List (SeparatingCut.Slot S)}
    {b : BallLawsUpTo S.ballData 1} {K : KunnethProduct S} (e : EulerShift.HasEulerShift S.ballData)
      (n : ProductCompatibility b K)

private lemma negativeFilling_reparam
   (p : F.Reparametrization G)
   (v : HalfSplit F q r l) {m k} (w : HalfSplit G q m k)
     (g : List.Forall₂ SeparatingCut.Slot.Reparam r m) :
   v.negativeFilling.Reparametrization w.negativeFilling := by
  refine ⟨g, fun x i => ?_⟩
  rw[show v.negativeFilling.frame x = (negativeSheet F.sheet f q).frame x from rfl,
    show w.negativeFilling.frame x = (negativeSheet G.sheet f q).frame x from rfl,
    frame_negativeSheet _ (body_subset_target _ i.1), frame_negativeSheet _ (body_subset_target _ i.1)]
  split_ifs with h; swap; · rfl
  exact p.frame ⟨i.1,by rw [v.holes_eq_union]
                        exact fun t => t.elim i.2
                          fun j => h.not_gt (mem_negativeHalf_neg.mp (v.positive_subset (holes_subset _ j))).2⟩

lemma eval_reparam (c : SeparatedPair F s u q) (p : F.Reparametrization G) :
    (n.linearEvaluation e).eval F = (n.linearEvaluation e).eval G := by
  obtain ⟨y, z, i⟩ := List.length_eq_two.mp
    (show G.slots.length = 2 by rw [←p.slots.length_eq, c.slots_eq];rfl)
  have h := p.slots;rw [c.slots_eq, i, List.forall₂_cons, List.forall₂_cons] at h
  have d : SeparatedPair G y z q := by
    obtain ⟨_, t, -⟩ := h.1
    obtain ⟨_, j, -⟩ := h.2.1
    refine ⟨i, t.body ▸ c.first_negative, j.body ▸ c.second_positive,
        disjoint_left.mpr fun x k => ?_⟩

    rw [←G.sheet.frame_ne, not_not, show G.sheet.frame x = F.sheet.frame x from (p.frame (x := x)
          (by
      refine ⟨k.1, mt (fun g => holes_subset _ g) ?_⟩
      exact fun n => (c.bodies_subset_slit (c.slots_eq ▸ n)).2 k)).symm]
    exact F.sheet.frame_zero_off_support _ (disjoint_left.mp c.wall_disjoint k)
  rw [n.eval_eq_product e c, n.eval_eq_product e d, productEval, productEval,
      b.truncatedEvaluation.eval_reparam
    (negativeFilling_reparam p c.halfSplit d.halfSplit (.cons h.1 .nil)),
    b.truncatedEvaluation.eval_reparam (negativeFilling_reparam p c.halfSplit.neg d.halfSplit.neg (.cons h.2.1 .nil))]

def negativeTransport {g : AmbientBall S} {G : BallFilling g L}
    (m : FillingTransport F G) (i : m.diskIsotopy = DiskIsotopy.refl) (d : HalfSplit F q r l)
    {k j} (w : HalfSplit G q k j)
    (x : List.Forall₂ (TransportsSlot m.chart) r k) : FillingTransport d.negativeFilling
      w.negativeFilling where
  chart := m.chart
  diskIsotopy := m.diskIsotopy
  oriented := m.oriented
  body_subset_source := m.body_subset_source
  chart_comp := m.chart_comp
  transports_slots := x
  frame_germ t h := by
    obtain ⟨a, p, rfl⟩ := h
    have b : f.chart a ∈ f.body := ⟨a, p, rfl⟩
    apply (m.chart.eventually_iff_comp (m.body_subset_source b)).mpr
    apply (f.chart.eventually_iff_comp (f.disk_subset_source p)).mpr
    have v := m.chart_comp a p; rw[i] at v
    filter_upwards [((m.chart.continuousAt (m.body_subset_source b)).comp
          (f.chart.continuousAt (f.disk_subset_source p))).eventually (m.frame_germ _ b),
      f.chart.open_source.mem_nhds (f.disk_subset_source p), g.chart.open_source.mem_nhds (g.disk_subset_source p),

      (f.chart.continuousAt (f.disk_subset_source p)).eventually (m.chart.open_source.mem_nhds (m.body_subset_source b)), v] with z eq l r s k
    let y := m.chart (f.chart z)
    have k : y = g.chart z := k
    have o : y ∈ m.chart.target := m.chart.mem_target s
    change (negativeSheet G.sheet g q).frame y =
      ((negativeSheet F.sheet f q).pushforward m.chart).frame y
    rw [FramedSubmanifold.pushforward_frame _ _ o, show m.chart.symm y =
        _ from m.chart.symm_apply_apply s,
        frame_negativeSheet _ (f.chart.mem_target l), frame_negativeSheet _ (k.symm ▸ g.chart.mem_target r),
        show height g q y=q z by rw[k];exact congrArg q (g.chart.symm_apply_apply r),
        show height f q (f.chart z) = q z from congrArg q (f.chart.symm_apply_apply l)]
    split_ifs; swap; · rfl
    rw[show G.sheet.frame y = (F.sheet.pushforward m.chart).frame y from eq,
        FramedSubmanifold.pushforward_frame _ _ o, show m.chart.symm y =
        _ from m.chart.symm_apply_apply s]

lemma eval_stationary_transport {g : AmbientBall S} {G : BallFilling g L}
    (p : SeparatedPair F s u q) (m : FillingTransport F G) (i : m.diskIsotopy = DiskIsotopy.refl) :
    (n.linearEvaluation e).eval F = (n.linearEvaluation e).eval G := by
  obtain ⟨y, z, j⟩ := List.length_eq_two.mp
    (show G.slots.length = 2 by rw [←m.transports_slots.length_eq, p.slots_eq];rfl)
  have h := m.transports_slots;rw [p.slots_eq, j, List.forall₂_cons, List.forall₂_cons] at h

  have d : SeparatedPair G y z q :=
    SeparatesPair.transport m p Subset.rfl (p.bodies_subset_slit.trans sdiff_subset)
    (preservesSides_of_chart_eq fun x h => by have r := (m.chart_comp x h).self_of_nhds; rw[i] at r;exact r) j
  rw [n.eval_eq_product e p, n.eval_eq_product e d, productEval, productEval,
      b.truncatedEvaluation.eval_transport
    (negativeTransport m i p.halfSplit d.halfSplit (.cons h.1 .nil)),
    b.truncatedEvaluation.eval_transport (negativeTransport m i p.halfSplit.neg d.halfSplit.neg (.cons h.2.1 .nil))]

end ProductCompatibility

end

end OAI.Geometry.Skein.ArityExtension

/-! ## Simultaneous upright restriction -/

namespace OAI.Geometry.Skein.ArityExtension

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein SeparatingCut

noncomputable section

open ExoticSphere.ParallelCore Sector Sector.Region Sector.Region.Filling
open DiskReading BallSplitting BallSplitting.Substitution
variable {S : Ambient}

variable {q t : Normal} {f a : AmbientBall S} {L A : FramedLink} {F G : BallFilling f L}
  {s u : SeparatingCut.Slot S} {r l : List (SeparatingCut.Slot S)}
    {b : BallLawsUpTo S.ballData 1} {K : KunnethProduct S} (e : EulerShift.HasEulerShift S.ballData)
      (n : ProductCompatibility b K)

lemma frame_eventually_zero {x}
    (i : x ∈ f.boundary) (h : x ∉ (L.cone.pushforward f.chart).support) :
    (L.cone.pushforward f.chart).frame=ᶠ[𝓝 x] 0 := by
  obtain ⟨z, m, rfl⟩ := i
  have k := f.disk_subset_source (Metric.sphere_subset_closedBall m)
  have d : z ∈ (closure L.cone.support)ᶜ := fun t => h ((L.cone.mem_pushforward_apply _ k).mpr
    (L.cone_closed_away_from_zero (by exact Metric.ne_of_mem_sphere m (by norm_num)) t))
  apply (f.chart.eventually_iff_comp k).mpr
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds d, f.chart.open_source.mem_nhds k] with y e
    s
  exact FramedSubmanifold.frame_zero_off_support _ _ fun p => e
    (subset_closure ((FramedSubmanifold.mem_pushforward_apply _ _ s).mp p))

namespace HalfSplit
variable {m : List (SeparatingCut.Slot S)} (d : HalfSplit F q r l) (v : SubballCut F m [] a A)
    (h : Aligned q a f)
include h d v
lemma split_inner : HalfSplit v.inner q r l := by
  have i:m=F.slots:=by rw[v.slots_eq,List.append_nil]
  have z := v.inside_subset
  rw [i, show bodies F.slots = bodies
      (r++l) by simp only [SeparatingCut.bodies, d.slots_perm.mem_iff], bodies_append, union_subset_iff] at z
  exact ⟨(show m.Perm _ by rw[i];exact d.slots_perm), h.subset_negativeHalf z.1 d.negative_subset, h.neg.subset_negativeHalf z.2 d.positive_subset, d.wall_disjoint.mono_left (h.wall_subset (v.ball_subset.trans f.inside_sub))⟩

lemma frame_negative_inner {x} (i : x ∈ a.body) :
    d.negativeFilling.frame x = (d.split_inner v h).negativeFilling.frame x := by
  rw [show d.negativeFilling.frame x = _ from frame_negativeSheet (q := q) F.sheet
      (body_subset_target _ (f.inside_sub (v.ball_subset i))),
      show (d.split_inner v h).negativeFilling.frame x = _ from frame_negativeSheet (q := q) F.sheet (body_subset_target _ i)]
  simp only [(h x i).1]

lemma negativeCut :
    SubballCut d.negativeFilling r [] a (negativeLink q A) := by
  have g := d.split_inner v h
  refine ⟨v.ball_subset, (List.append_nil _).symm,
          g.negative_subset.trans inter_subset_left,by simp,?_⟩
  intro x i
  refine EventuallyEq.trans (g := (negativeSheet F.sheet a q).frame) ?_
    ((collar_negativeSheet _ _ v.matches_link g.wall_disjoint) _ i)
  have p := a.boundary_sub i
  suffices ∀ᶠ y in 𝓝 x, (height f q y < 0 ↔ height a q y < 0) ∨ F.sheet.frame y = 0 from by
    filter_upwards [this, a.chart.open_target.mem_nhds (body_subset_target _ p),
      f.chart.open_target.mem_nhds (body_subset_target _ (f.inside_sub (v.ball_subset p)))] with y k o w
    simp only [negativeFilling, Filling.frame, frame_negativeSheet F.sheet w,
        frame_negativeSheet F.sheet o]
    rcases k with k|k
    · simp only [k]
    rw[k];simp
  rcases lt_trichotomy (height a q x) 0 with j|j|j
  · filter_upwards [isOpen_negativeRegion.mem_nhds (negativeHalf_subset_region
          (show x ∈ negativeHalf f q from ⟨v.ball_subset p, (h _ p).1.mp j⟩)),
      isOpen_negativeRegion.mem_nhds (show x ∈ negativeRegion a q from ⟨body_subset_target _ p, j⟩)]
      with _ z b using .inl (iff_of_true z.2 b.2)

  · have t := frame_eventually_zero i (show x ∉ (A.cone.pushforward a.chart).support by
                     rw [←FramedSubmanifold.frame_ne, ←(v.matches_link x i).self_of_nhds]
                     exact mt (FramedSubmanifold.frame_ne (x := x) v.inner.sheet).mp
                       (disjoint_left.mp g.wall_disjoint ⟨p, j⟩))
    filter_upwards [(v.matches_link x i).trans t] with y m using .inr m
  filter_upwards [isOpen_negativeRegion.mem_nhds (negativeHalf_subset_region
        (show x ∈ negativeHalf f (-q) from ⟨v.ball_subset p, (h _ p).2.mp (neg_neg_of_pos j)⟩)),
      isOpen_negativeRegion.mem_nhds (show x ∈ negativeRegion a (-q) from ⟨body_subset_target _ p, neg_neg_of_pos j⟩)]
      with y z b
  have z' : 0 < height f q y := pos_of_neg_neg z.2
  have r' : 0 < height a q y := pos_of_neg_neg b.2
  exact .inl (iff_of_false z'.not_gt r'.not_gt)

variable (b)

lemma negativeEval_eq_cut (p : r.length ≤ 1) :
    b.truncatedEvaluation.eval d.negativeFilling = b.truncatedEvaluation.cutMap (d.negativeCut v h)
      (b.truncatedEvaluation.eval (d.split_inner v h).negativeFilling) := by
  rw [b.truncatedEvaluation.eval_cut (d.negativeCut v h) (by simpa) (by simp),
      b.truncatedEvaluation.eval_reparam
    (show (d.negativeCut v h).inner.Reparametrization (d.split_inner v h).negativeFilling from
     ⟨?_, fun _ i => d.frame_negative_inner v h i.1⟩)]
  exact List.forall₂_refl r

end HalfSplit

namespace ProductCompatibility
include n
lemma productEval_aligned_cut (p : SeparatedPair F s u q)
   (v : SubballCut F [s, u] [] a A) (h : Aligned q a f)
   (g : SeparatedPair v.inner s u q) :
   productEval b K p.halfSplit = b.truncatedEvaluation.cutMap v (productEval b K g.halfSplit) := by
  unfold productEval
  rw[p.halfSplit.negativeEval_eq_cut b v h le_rfl, p.halfSplit.neg.negativeEval_eq_cut b v h.neg
      le_rfl]
  exact (n.cutMap_product p.normal_ne_zero p.halfSplit v h (p.halfSplit.negativeCut v h)
      (p.halfSplit.neg.negativeCut v h.neg) _ _).symm

lemma eval_aligned_cut (p : SeparatedPair F s u q)
   (v : SubballCut F [s, u] [] a A) (h : Aligned q a f) :
   (n.linearEvaluation e).eval F = b.truncatedEvaluation.cutMap v
     ((n.linearEvaluation e).eval v.inner) := by
  let g := separated_inner v (p.restrict (v.ball_subset.trans f.inside_sub) v h)
  rw[n.eval_eq_product e p, n.eval_eq_product e g, n.productEval_aligned_cut p v h g]

end ProductCompatibility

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

variable {q t : Normal} {f a : AmbientBall S} {L A : FramedLink} {F G : BallFilling f L}
  {s u : SeparatingCut.Slot S} {r l : List (SeparatingCut.Slot S)}
    {b : BallLawsUpTo S.ballData 1} {K : KunnethProduct S} (e : EulerShift.HasEulerShift S.ballData)
      (n : ProductCompatibility b K)

namespace HalfSplit
variable (d : HalfSplit F q r [u]) (v : SubballCut F r [u] a A)
    (h : a.body ⊆ negativeHalf f q)

include v h
lemma restrictCut : SubballCut d.negativeFilling r [] a A :=
  ⟨v.ball_subset,(List.append_nil _).symm,v.inside_subset,by simp,fun x i=>
   (d.frame_negativeFilling (h (a.boundary_sub i))).trans (v.matches_link x i)⟩

lemma inner_restrictCut : v.inner.Reparametrization (d.restrictCut v h).inner :=
  ⟨List.forall₂_refl r, fun _ i => (d.frame_negativeFilling (h i.1)).self_of_nhds.symm⟩

variable (j : Bidegree) (x : S.ballData.Label A j)
include d
lemma separated_collapse : SeparatedPair (v.collapse j x) (Slot.mk a _ j x) u q :=
  ⟨rfl, h, by simpa using d.positive_subset, wall_disjoint_collapse v _ h d.wall_disjoint _ _⟩

lemma negative_collapse :
    (d.separated_collapse v h j x).halfSplit.negativeFilling.Reparametrization
      ((d.restrictCut v h).collapse j x) := by
  refine ⟨List.forall₂_refl [Slot.mk a _ j x], fun y i => ?_⟩
  have k : y ∉ a.inside :=
    fun r => i.2 ((mem_holes _).mpr ⟨_, show Slot.mk a _ j x ∈
          [Slot.mk a _ j x] from List.mem_cons_self, r⟩)
  rw [((d.restrictCut v h).frame_collapse_outside j x k).self_of_nhds]
  change (negativeSheet (v.collapse j x).sheet f q).frame y = (negativeSheet F.sheet f q).frame y
  rw [frame_negativeSheet _ (body_subset_target _ i.1), frame_negativeSheet _
      (body_subset_target _ i.1), show _ = _ from
    (show (v.collapse j x).sheet.frame _ = F.sheet.frame _ from (v.frame_collapse_outside j x k).self_of_nhds)]

lemma positive_collapse :
    (d.separated_collapse v h j x).halfSplit.neg.negativeFilling.Reparametrization
      d.neg.negativeFilling := by
  refine ⟨List.forall₂_refl [u], fun y i => ?_⟩
  change (negativeSheet (v.collapse j x).sheet f (-q)).frame y =
    (negativeSheet F.sheet f (-q)).frame y
  rw [frame_negativeSheet _ (body_subset_target _ i.1), frame_negativeSheet _
      (body_subset_target _ i.1)]
  split_ifs with t;swap;· rfl
  exact (v.frame_collapse_outside j x fun p => (h (a.inside_sub p)).2.not_gt
     (pos_of_neg_neg t)).self_of_nhds

end HalfSplit
namespace ProductCompatibility

lemma cutMap_eq_product (d : HalfSplit F q r [u]) (v : SubballCut F r [u] a A)
    (h : a.body ⊆ negativeHalf f q) (x : Fiber S.ballData A) :
    (n.linearEvaluation e).cutMap v x = K.product q L (b.truncatedEvaluation.cutMap
        (d.restrictCut v h) x)
      (b.truncatedEvaluation.eval d.neg.negativeFilling) := by
  let t : Fiber S.ballData A→ₗ[ℂ] _ :=
    ((K.product q L).flip (b.truncatedEvaluation.eval d.neg.negativeFilling)).comp
      (b.truncatedEvaluation.cutMap (d.restrictCut v h))
  have k : (n.linearEvaluation e).cutMap v = t := fiber_linearMap_ext fun j y => by
    change _ = K.product q L (b.truncatedEvaluation.cutMap (d.restrictCut v h) _) _
    rw [LinearEvaluation.cutMap_inclusion, LinearEvaluation.cutMap_inclusion,
        n.eval_eq_product e (d.separated_collapse v h j y), productEval,
        b.truncatedEvaluation.eval_reparam (d.negative_collapse v h j y), b.truncatedEvaluation.eval_reparam (d.positive_collapse v h j y)]
  rw[k];rfl

lemma eval_separated_cut (v : SubballCut F r [u] a A) (p : r.length ≤ 1)
    (h : a.body ⊆ negativeHalf f q) (m : u.port.body ⊆ negativeHalf f (-q))
      (s : Disjoint (wall f q) F.sheet.support) :
    (n.linearEvaluation e).eval F = (n.linearEvaluation e).cutMap v
      (b.truncatedEvaluation.eval v.inner) := by
  let d : HalfSplit F q r [u] :=
    ⟨List.Perm.of_eq v.slots_eq, (v.inside_subset.trans a.inside_sub).trans h, by simpa, s⟩
  suffices w : (n.linearEvaluation e).eval F = productEval b K d from by
    rw[n.cutMap_eq_product e d v h, w, productEval, b.truncatedEvaluation.eval_cut
        (d.restrictCut v h) (by simpa) (by simp), b.truncatedEvaluation.eval_reparam
        (d.inner_restrictCut v h)]

  rcases Nat.eq_zero_or_pos r.length with i|i
  · let t:F.slots.length≤1:=by simp[v.slots_eq,i]
    rw [n.eval_unary e t, n.unary_product (d.separated_collapse v h 0 0).normal_ne_zero d t];rfl
  obtain ⟨g, k⟩ := List.length_eq_one_iff.mp (show r.length = 1 by omega)
  subst r
  exact n.eval_eq_product e (show SeparatedPair F g u
      q from ⟨v.slots_eq, by simpa using d.negative_subset, m, s⟩)

end ProductCompatibility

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

variable {q t : Normal} {f a : AmbientBall S} {L A : FramedLink} {F G : BallFilling f L}
  {s u : SeparatingCut.Slot S} {r l : List (SeparatingCut.Slot S)}
    {b : BallLawsUpTo S.ballData 1} {K : KunnethProduct S} (e : EulerShift.HasEulerShift S.ballData)
      (n : ProductCompatibility b K)

namespace QuadrantCut
open Quadrants
variable {j k : Fin 4} {x : SeparatingCut.Slot S} {v : SubballCut F [s, x] [u] a A}
    (p : QuadrantCut v j k)
include p
lemma halfSplit : HalfSplit F (coordNormal j) [s, x] [u] :=
  ⟨List.Perm.of_eq v.slots_eq, (v.inside_subset.trans a.inside_sub).trans p.subball_negative,
   by simpa using p.third_positive,p.outerWall_disjoint⟩

lemma separated_negative : SeparatedPair p.halfSplit.negativeFilling s x (coordNormal k) :=
  ⟨rfl, p.first_negative, p.second_positive, p.halfSplit.wall_disjoint_negativeFilling
      p.innerWall_disjoint⟩

lemma split_positive (h : u.port.body ⊆ negativeHalf f (coordNormal k)) :
    HalfSplit p.halfSplit.neg.negativeFilling (coordNormal k) [u] [] :=
  ⟨List.Perm.refl
      _, by simpa, by simp, p.halfSplit.neg.wall_disjoint_negativeFilling p.innerWall_disjoint⟩

include e n
lemma evalCut_eq_product (h : u.port.body ⊆ negativeHalf f (coordNormal k)) :
    evalCut (n.linearEvaluation e) v = K.product (coordNormal j) L
       (productEval b K p.separated_negative.halfSplit) (productEval b K (p.split_positive h)) := by
  rw [evalCut, n.cutMap_eq_product e p.halfSplit v p.subball_negative]
  conv_lhs => rw [n.unary_product (Quadrants.coordNormal_ne_zero k) (p.split_positive h) le_rfl]
  rw [show (n.linearEvaluation e).eval v.inner = (n.linearEvaluation e).eval
      (p.halfSplit.restrictCut v p.subball_negative).inner from
      n.eval_reparam e p.separated_inner (p.halfSplit.inner_restrictCut v p.subball_negative),
      ←n.eval_aligned_cut e p.separated_negative _ p.aligned, n.eval_eq_product e p.separated_negative]
  rfl

end QuadrantCut
namespace ProductCompatibility
open Quadrants

lemma quadrant_swap {x : SeparatingCut.Slot S} {D : AmbientBall S} {T : FramedLink}
    (z : F.sheet = G.sheet)
    (v : SubballCut F [s, x] [u] a A) (w : SubballCut G [s, u] [x] D T)
    (p : QuadrantCut v 0 1) (j : QuadrantCut w 1 0) :
    evalCut (n.linearEvaluation e) v = koszulSign x.deg.1 u.deg.1 • evalCut
      (n.linearEvaluation e) w := by
  have g := p.halfSplit.negative_subset;rw [bodies_cons, bodies_cons, bodies_nil, union_empty, union_subset_iff] at g
  have r := j.halfSplit.negative_subset;rw [bodies_cons, bodies_cons, bodies_nil, union_empty, union_subset_iff] at r
  rw[p.evalCut_eq_product e n r.2, j.evalCut_eq_product e n g.2]
  simpa using productEval_interchange b K e z (Quadrants.coordNormal_ne_zero _)
    (Quadrants.coordNormal_ne_zero _)
      p.halfSplit j.halfSplit p.separated_negative.halfSplit (p.split_positive r.2) j.separated_negative.halfSplit
      (j.split_positive g.2) le_rfl le_rfl

lemma separatedPairLaws : SeparatedPairLaws b.truncatedEvaluation (n.linearEvaluation e) where
  eval_unary := n.eval_unary e
  eval_swap := n.eval_swap e
  eval_reparam := n.eval_reparam e
  eval_stationary_transport := n.eval_stationary_transport e
  eval_aligned_cut := n.eval_aligned_cut e
  eval_separated_cut m v := n.eval_separated_cut e v m
  quadrant_swap := n.quadrant_swap e

end ProductCompatibility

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

open EulerShift OAI.Topology.AlexanderSpanier OAI.Topology.NeighborhoodRetract

variable {q t : Normal} {f a : AmbientBall S} {L A : FramedLink} {F G : BallFilling f L}
  {s u : SeparatingCut.Slot S} {r l : List (SeparatingCut.Slot S)}
    {b : BallLawsUpTo S.ballData 1} {K : KunnethProduct S} (e : HasEulerShift S.ballData)
      (n : ProductCompatibility b K)

variable [TopologicalSpace.MetrizableSpace S.X]

lemma degree_additive (p : SeparatedPair F s u q) :
    degree p.halfSplit.negativeFilling+degree p.halfSplit.neg.negativeFilling = degree F := by
  let d := p.halfSplit
  let U := surface d.negativeFilling
  let V := surface d.neg.negativeFilling
  have k : U = surface F∩HalfSplit.closedHalf _ q := d.negative_surface_eq
  have y : V = surface F∩HalfSplit.closedHalf _ (-q) := d.neg.negative_surface_eq
  have t : U ∩ V = ∅:=by
    rw[k, y]; apply (disjoint_iff_inter_eq_empty.mp);apply disjoint_left.mpr
    intro x a b
    exact disjoint_left.mp d.wall_disjoint
      ⟨b.2.1, by exact le_antisymm a.2.2 (nonneg_of_neg_nonpos b.2.2)⟩ a.1.1
  have h : U∪V = surface F := by
    rw[k, y, ←inter_union_distrib_left, inter_eq_left]
    intro x i
    rcases le_total (height f q x) 0 with j|j
    · exact .inl ⟨i.2.1, j⟩
    · exact .inr ⟨i.2.1, neg_nonpos.mpr j⟩
  have g : χ (U∪V : Set S.X) = χ U+χ V-0 := (hasEuler_union
     d.negativeFilling.bound d.neg.negativeFilling.bound ⟨ArityExtension.finiteCohomology_surface d.negativeFilling, rfl⟩ ⟨ArityExtension.finiteCohomology_surface d.neg.negativeFilling, rfl⟩
     (show HasEuler (U∩V : Set S.X) 0 from t ▸ hasEuler_empty)).2

  unfold degree exteriorShift
  rw [h] at g
  rw[p.slots_eq, g];unfold U V d
  ext <;> simp [HalfSplit.negativeFilling]
  abel

lemma ProductCompatibility.preservesDegreeOnPairs :
    PreservesDegreeOnPairs (n.linearEvaluation e) := by
  intro _ _ _ _ _ _ p
  rw [n.eval_eq_product e p, ←degree_additive p]
  exact K.graded p.halfSplit.avoidsEquator p.normal_ne_zero (unaryEval_graded b e le_rfl)
    (unaryEval_graded b e le_rfl)

end

end OAI.Geometry.Skein.ArityExtension

/-! ## Off-center identity labels -/

namespace OAI.Geometry.Skein.ArityExtension

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein SeparatingCut

noncomputable section

open ExoticSphere.ParallelCore Sector Sector.Region Sector.Region.Filling
open DiskReading BallSplitting BallSplitting.Substitution
variable {S : Ambient}

variable {q : Normal} (b : BallLawsUpTo S.ballData 1)

variable {H : BallOperations} {L : FramedLink}

open CompactIsotopy

lemma exists_height_decreasing_isotopy (q : Normal) (h : q ≠ 0) :
    ∃ d : DiskIsotopy, (∀ x, q (d.diffeo x) ≤ q x) ∧ q (d.diffeo 0) < 0 := by
  obtain ⟨u, a, w⟩ := halfDisk_nonempty q h
  let D := Metric.ball (0 : AmbientSpace) (1/2)
  obtain ⟨ρ, m, y, f, g⟩ :=
    Manifold.exists_smooth_cutoff (𝓡 4) (s := Dᶜ) Metric.isOpen_ball.isClosed_compl
    (isClosed_singleton (X := AmbientSpace)) (show Disjoint Dᶜ {0} by simp [D])
  let r := fun x : ℝ×AmbientSpace => x.2 + (x.1*ρ x.2) • u
  have t : ContMDiff (TimeProductModel AmbientSpace) (𝓡 4) ∞ r := by
    exact contMDiff_snd.add ((contMDiff_fst.mul (m.comp contMDiff_snd)).smul contMDiff_const)

  let C := Metric.closedBall (0 : AmbientSpace) (1/2)
  have i : C ⊆ disk 4 := Metric.closedBall_subset_ball (by norm_num)
  have hr := SmallDeformation.realize (K := C) (t := 0) (isCompact_closedBall _ _)
    (fun _ => Eventually.of_forall t) (by simp [r])
    (fun s x k => by rw [show r _ = x+(s*ρ x)•u from rfl, (f _ (mt (fun h => Metric.ball_subset_closedBall h) k)).self_of_nhds];simp)
  obtain ⟨s, d, l, p, z, k⟩ := ((show ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s from self_mem_nhdsWithin).and
    (hr.filter_mono nhdsWithin_le_nhds)).exists
  have hp := positive_step ℬ p 1
  rw[p.ends] at hp
  have j (x):q (l x)=q x+(s*ρ x)*q u:=by simp [←p.ends,k,r]
  exact ⟨⟨l, hp, p, fun _ v => Eventually.mono
    (Metric.isClosed_closedBall.isOpen_compl.mem_nhds (mt (fun x => i x) v))
    fun _ c _ => z _ _ c⟩,
    fun x => (j x).trans_le (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg d.le (y x).1) w.le)), (j _).trans_lt (by simpa [(g _ rfl).self_of_nhds] using
        (mul_neg_of_pos_of_neg d w))⟩

end

end OAI.Geometry.Skein.ArityExtension
