import OAI.Geometry.Skein.Projection.CrossingColors
import OAI.Geometry.Skein.Projection.TiledMap

/-!
Compare the sign from the conormal frame with the order of the two branches and the sign in the
tangle word.
-/

namespace OAI.Geometry.Skein.Projection

noncomputable section

open Lee.Diagram Lee.BasedTangle Set Filter
open scoped Classical _root_.Topology

variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
 {σ : J→FramedCurve} {p : J} {a : ℝ} {A : OrientedBoundary}

omit [FiniteDimensional ℝ J] in
lemma RegularChart.agree_with_graph {b : ℝ} (f : StrandGraphs (σ p).curve b a A) (i)
  {u : J×ℝ→TransversePlane} (h : RegularChart σ p a (f.graph a i) u) :
   (∀ᶠx in 𝓝[uIcc b a] a, u (p, x) = f.graph x i) ∧
   A.directions i = decide (0 < vx ((σ p).conormal (a, f.graph a i))) := by
   have d : ∀ᶠx in 𝓝[uIcc b a] a, u (p, x) = f.graph x i := by
     have t : Tendsto (fun x => (p, x, f.graph x i)) (𝓝[uIcc b a] a) (𝓝 (p, a, f.graph a i)) :=
        continuousWithinAt_const.prodMk (continuousWithinAt_id.prodMk (f.continuousOn _ _ right_mem_uIcc))
     exact ((t.eventually h.unique).and self_mem_nhdsWithin).mono fun x d => d.1
       (if y : x = a then y.symm ▸ f.limit_mem i else (f.sorted _ d.2 y).mem _)

   refine ⟨d, ?_⟩
   obtain ⟨F, inst, m, k⟩ := StrandGraphs.exists_approach_filter f.ne
   obtain ⟨z, t, e, j⟩ :=
     ((d.filter_mono m).and ((continuousWithinAt_const.prodMk
             continuousWithinAt_id).tendsto.eventually h.mem_and_direction |>.filter_mono m |>.and
           k)).exists
   simp only [id_eq] at e; rw[t] at e
   exact Option.some.inj (((f.sorted _ j.1 j.2).directions i).symm.trans e.2)

variable {b : ℝ}

lemma slope_order (f : StrandGraphs (σ p).curve b a A) (s : b < a) (i j)
  (n : i < j)(q : (f.graph a i).1 = (f.graph a j).1)
  (pin : GenericFiberAt σ p a) (d : (σ p).transverse a)
  (v : f.graph a i ≠ f.graph a j) :
   (σ p).slope (a, f.graph a i) > (σ p).slope (a, f.graph a j) := by
 have b1 := f.limit_mem i
 have b2 := f.limit_mem j
 obtain h|h:=(pin.generic.crossing _ _ b2 b1 v.symm q.symm).1.lt_or_gt
 · exact h
 obtain ⟨x, m⟩ := regular_chart (pin.locallyImplicit _ b1) b1 (d _ b1)
 obtain ⟨y, k⟩ := regular_chart (pin.locallyImplicit _ b2) b2 (d _ b2)
 obtain ⟨_, _, t⟩ := exists_crossing_branches k m q.symm v.symm h

 obtain ⟨F, inst, u, e⟩ := StrandGraphs.exists_approach_filter f.ne
 obtain ⟨z, w₁, w₂, w₃, r⟩ := (((m.agree_with_graph ..).1.filter_mono u).and
        (((k.agree_with_graph ..).1.filter_mono u).and
          (((continuousWithinAt_const.prodMk continuousWithinAt_id).tendsto.eventually t.order |>.filter_mono u).and e))).exists
 simp only [id_eq, t.corner, w₁, w₂] at w₃
 exact False.elim (((f.sorted _ r.1 r.2).strictMono_y n).not_gt
    (w₃.1 (lt_of_le_of_ne (uIcc_of_lt s ▸ r.1 : Icc _ _ z).2 r.2)))

lemma FoldLimits.separated {n} {i : Position n} {x y} {f : StrandGraphs (σ p).curve b a ⟨n, x⟩}
 {d} {g : StrandGraphs (σ p).curve d a ⟨n+2, y⟩} (h : FoldLimits i f g)
   (pin : GenericFiberAt σ p a) :
    (σ p).separated a := by
 by_cases s : vx ((σ p).conormal (a, g.graph a i.top)) = 0
 · exact (pin.generic.fold _ (g.limit_mem _) s).2.2.2
 obtain ⟨u, n⟩ := regular_chart (pin.locallyImplicit _ (g.limit_mem _)) (g.limit_mem _) s
 obtain ⟨F, inst, l, w⟩ := StrandGraphs.exists_approach_filter g.ne
 have k := h.fold ▸ n
 obtain ⟨_, e, j, v⟩ :=
    (((n.agree_with_graph ..).1.filter_mono l).and (((k.agree_with_graph ..).1.filter_mono l).and w)).exists
 exact (Position.top_ne_bot i ((g.sorted _ v.1 v.2).strictMono_y.injective
       (congrArg Prod.fst (e.symm.trans j)))).elim

open Lee.Diagram.Position Lee.Diagram.CrossingStates

def crossingOrientation (v w : Frame) := decide (vx v*vy w < vx w*vy v)

lemma crossingOrientation_eq {V W : Frame} {n} (i : Position n) (x : Orientations (n+2))
 (u : vx V ≠ 0) (v : vx W ≠ 0)
 (p : vy V/vx V > vy W/vx W)
 (g : x i.top = decide (0 < vx V))(h : x i.bot = decide (0 < vx W)) :
 crossingOrientation V W = isolatedResolution i true x ∧ crossingOrientation W V =
   isolatedResolution i false x := by
 have q : (vy V/vx V-vy W/vx W)*(vx V *vx W) = vx W*vy V-vx V*vy W := by
   field_simp
 rcases lt_or_gt_of_ne u with m|m <;> rcases lt_or_gt_of_ne v with n|n <;>
   simp [crossingOrientation, isolatedResolution, Parallel, g, h, m, n]
 all_goals try simp [not_lt_of_gt m]
 all_goals try simp [not_lt_of_gt n]
 all_goals try constructor
 all_goals first
   | nlinarith [mul_pos (sub_pos.mpr p)
      (mul_pos_iff.mpr (by first|left; exact ⟨m,n⟩|right;exact ⟨m,n⟩) : 0<vx V*vx W)]
   | nlinarith [mul_neg_of_pos_of_neg (sub_pos.mpr p)
      (mul_neg_iff.mpr (by first|left; exact ⟨m,n⟩|right;exact ⟨m,n⟩) : vx V*vx W<0)]

namespace CrossingDiagram.Realization
variable {D : CrossingDiagram} {E : D.Realization}

structure CompatibleFraming (D : CrossingDiagram) (E : D.Realization) (L : FramedCurve) : Prop where
  surface : E.curve = L.curve
  branch_eq {v} (n : v ∈ D.support)(x : v ∉ D.offCrossings)(w) :
     (D.branchFilter v w).NeBot ∧
        (if w = decide (0 < vx (L.conormal (E.toCurve v))) then
           ∀ᶠp in D.branchFilter v w, (E.toCurve v).1 < (E.toCurve p).1
         else
           ∀ᶠp in D.branchFilter v w, (E.toCurve v).1 > (E.toCurve p).1)
  crossingSign_eq : ∀t ∈ D.crossings, D.crossingSign t = crossingOrientation (L.conormal (E.toCurve t.1)) (L.conormal (E.toCurve t.2))

structure OrientedBranch (E : D.Realization) (l c r : ℝ) (v : Space) (bit : Bool) : Prop where
 mem_support : v ∈ D.support
 at_crossing : v ∉ D.offCrossings
 branch_filter (w) : (D.branchFilter v w).NeBot ∧ ∀ᶠp in D.branchFilter v w, (E.toCurve p).1 ∈ uIcc (if w = bit then r else l) c

lemma CompatibleFraming.orientedBranch {L} (o : CompatibleFraming D E L) {l c r v bit}
    (n : v ∈ D.support)(x : v ∉ D.offCrossings) (e : (E.toCurve v).1 = c)
    (p : l < c)(q : c < r) (h : bit = decide (0 < vx (L.conormal (E.toCurve v)))) :
    E.OrientedBranch l c r v bit := by
   subst c bit
   refine ⟨n, x, fun w => ?_⟩
   have j:{u∈D.offCrossings|D.branchSide v u=w}⊆D.support:=fun _ k=>k.1.1

   have t := (((E.continuousOn_toCurve _ n).mono j).fst.tendsto).eventually (Ioo_mem_nhds p q)
   obtain ⟨m, b⟩ := o.branch_eq n x w
   refine ⟨m, ?_⟩
   split at b
   · rename_i a; rw [ite_eq_left a]
     exact (t.and b).mono fun _ k => mem_uIcc.mpr (.inr ⟨k.2.le, k.1.2.le⟩)
   rename_i a; rw [ite_eq_right a]
   exact (t.and b).mono fun _ k => mem_uIcc.mpr (.inl ⟨k.1.1.le, k.2.le⟩)

variable {l c r : ℝ} {n : ℕ}

structure CrossingBranches (E : D.Realization) (l c r : ℝ) {n} (i : Position n) (e : Bool)
    (x : Orientations (n+2))
     (f : StrandGraphs E.curve l c ⟨n+2, x⟩) (v w : Space)(j : PointPair) : Prop where
 pair_eq : j = (if e then (v, w) else (w, v))
 crossings_eq : (E.strip l r).crossings = {j}
 sign_eq : D.crossingSign j = isolatedResolution i e x
 top : E.toCurve v = f.param i.top c
 bot : E.toCurve w = f.param i.bot c
 upper_branch : E.OrientedBranch l c r v (x i.top)
 lower_branch : E.OrientedBranch l c r w (x i.bot)
 rest (a : Fin n) : E.fromCurve (f.param (i.skipPair a) c) ∈ D.offCrossings

lemma unique_crossing {u v : TransversePlane} {a}
  (s : v.2 < u.2)

  (t : ∀w ∈ E.curve.fiber a, w ≠ v→w ≠ u→ ∀p ∈ E.curve.fiber a, p ≠ w→p.1 ≠ w.1) :
    ∀j, j ∈ D.crossings → (E.toCurve j.1).1 = a →
      j = (E.fromCurve (a, v), E.fromCurve (a, u)) := by
 rintro ⟨x, y⟩ h g
 obtain ⟨b, d, e, w, n⟩ := E.crossing_iff.mp h
 have m : (E.toCurve x).2 ∈ E.curve.fiber a := g ▸ (show _ ∈ E.curve.fiber _ from E.mapsTo_curve b)
 have k : (E.toCurve y).2 ∈ E.curve.fiber a :=
   (e.symm.trans g) ▸ (show _ ∈ E.curve.fiber _ from E.mapsTo_curve d)
 have mm : (E.toCurve x).2 = v ∨ (E.toCurve x).2 = u :=
    or_iff_not_imp_left.mpr fun h => of_not_not fun j => t _ m h j _ k
     (fun l => n.ne (congrArg Prod.snd l.symm)) w.symm
 have nn : (E.toCurve y).2 = v ∨ (E.toCurve y).2 = u :=
   or_iff_not_imp_left.mpr fun h => of_not_not fun j => t _ k h j _ m
     (fun l => n.ne (congrArg Prod.snd l)) w
 obtain ⟨h,k⟩: (E.toCurve x).2=v ∧ (E.toCurve y).2=u:=by grind
 exact Prod.ext ((E.invOn.1 b).symm.trans (congrArg _ (Prod.ext g h)))
    ((E.invOn.1 d).symm.trans (congrArg _ (Prod.ext (e.symm.trans g) k)))

lemma fold_sign {i : Position n} {x y} {v w : ℝ}
   (f : StrandGraphs E.curve v c ⟨n, x⟩)
   (g : StrandGraphs E.curve w c ⟨n+2, y⟩) (b : FoldLimits i f g)
   (t : ∀u ∈ Icc l r, ¬RegularFiber E.curve u→ u = c)
   (o : CompatibleFraming D E (σ p)) (pin : GenericFiberAt σ p c) :
   (E.strip l r).crossings=∅:=by
 have j : (σ p).separated c := by
    have e : ∀ (S) (f : StrandGraphs S v c ⟨n, x⟩)
     (g : StrandGraphs S w c ⟨n+2, y⟩), FoldLimits i f g→ S = (σ p).curve → (σ p).separated c :=
      fun S _ _ b m=>by subst S; exact b.separated pin
    exact e _ _ _ b o.surface
 rw [FramedCurve.separated, FramedCurve.fiber, ←o.surface] at j
 apply Finset.eq_empty_iff_forall_notMem.mpr
 rintro ⟨x, y⟩ n
 obtain ⟨k, q⟩ := E.mem_strip_crossings.mp n
 cases (t _ q (fun c => E.regular_ne_crossing c k rfl)).symm
 obtain ⟨u, w, d, l, m⟩ := E.crossing_iff.mp k
 exact m.ne (congrArg Prod.snd
   (j (show (E.toCurve x).2 ∈ E.curve.fiber _ from E.mapsTo_curve u)
      (d ▸ (show _ ∈ E.curve.fiber _ from E.mapsTo_curve w)) l))

lemma slope_order {S : OrientedCurve} {b : ℝ} {A : OrientedBoundary} (f : StrandGraphs S b c A)
    (s : b < c)
    (i j)(n : i < j)(q : (f.graph c i).1 = (f.graph c j).1)
  (pin : GenericFiberAt σ p c) (d : S = (σ p).curve)
  (v : f.graph c i ≠ f.graph c j) :
   (∀k ∈ (σ p).fiber c, vx ((σ p).conormal (c, k)) ≠ 0) ∧
    A.directions i = decide (0 < vx ((σ p).conormal (f.param i c))) ∧
    A.directions j = decide (0 < vx ((σ p).conormal (f.param j c))) ∧
   (σ p).slope (c, f.graph c i) > (σ p).slope (c, f.graph c j) := by
   subst S
   have h : (σ p).transverse c := fun _ k r =>
     v ((pin.generic.fold _ k r).2.2.2 (f.limit_mem i) (f.limit_mem j) q)
   exact ⟨h, (regular_chart (pin.locallyImplicit _ (f.limit_mem i)) (f.limit_mem i)
      (h _ (f.limit_mem i))).choose_spec.agree_with_graph .. |>.2,
      (regular_chart (pin.locallyImplicit _ (f.limit_mem j)) (f.limit_mem j)
      (h _ (f.limit_mem j))).choose_spec.agree_with_graph .. |>.2,
      Projection.slope_order f s _ _ n q pin h v⟩

set_option maxHeartbeats 400000 in
lemma crossing_branches {i : Position n} {e : Bool} {x y}
    (u : SingularFiber E.curve l c r ⟨_, x⟩ ⟨_, y⟩)
    (d : CrossingLimits i e u.left u.right)
    (o : CompatibleFraming D E (σ p)) (pin : GenericFiberAt σ p c) :
    ∃v w j, E.CrossingBranches l c r i e x u.left v w j := by
 let V := u.left.graph c i.top
 let W := u.left.graph c i.bot
 let v := E.fromCurve (c, V); let w := E.fromCurve (c, W)
 have h : V ≠ W := fun g => i.top_ne_bot (d.inj g)
 obtain ⟨z, x1, x2, x3⟩ :=
   Realization.slope_order u.left u.lower _ _ (Fin.lt_def.mpr (Nat.lt_succ_self _))
    d.eq_y pin o.surface h
 have a:V∈(σ p).curve.fiber c:=by rw [←o.surface];exact u.left.limit_mem _
 have b:W∈(σ p).curve.fiber c:=by rw [←o.surface];exact u.left.limit_mem _
 have s := crossingOrientation_eq i x (z _ a) (z _ b) x3 x1 x2

 have vp : v ∈ D.support := E.mapsTo_support (u.left.limit_mem i.top)
 have wp : w ∈ D.support := E.mapsTo_support (u.left.limit_mem i.bot)
 have q : E.toCurve v = (c, V) := E.invOn.2 (u.left.limit_mem i.top)
 have k : E.toCurve w = (c, W) := E.invOn.2 (u.left.limit_mem i.bot)
 let j := if e then (v, w) else (w, v)
 have prime (U T)(r : U ∈ (σ p).fiber c)(g : T ∈ (σ p).fiber c)
    (a : U.1 = T.1)(b : U.2 < T.2) :=
    unique_crossing (E:=E) b (by simp only [o.surface]; exact (pin.generic.crossing U T r g
         (fun l => b.ne (congrArg Prod.snd l)) a).2) (a := c)

 obtain ⟨m, t⟩ :
    j ∈ D.crossings ∧ ∀n ∈ D.crossings, (E.toCurve n.1).1 = c → n = j := by
    rcases lt_or_gt_of_ne (show V.2≠W.2 from fun m=>h (Prod.ext d.eq_y m)) with m|m
    · cases (decide_eq_true m).symm.trans d.depth_order
      change (v, w) ∈ _ ∧ _
      rw [E.crossing_iff, q, k]
      exact ⟨⟨vp, wp, rfl, d.eq_y, m⟩, prime _ _ a b d.eq_y m⟩
    cases (decide_eq_false m.not_gt).symm.trans d.depth_order
    change (w, v) ∈ _ ∧ _
    rw [E.crossing_iff, q, k]
    exact ⟨⟨wp, vp, rfl, d.eq_y.symm, m⟩, prime _ _ b a d.eq_y.symm m⟩
 have n1 : v ∉ D.offCrossings ∧ w ∉ D.offCrossings := by
   cases e
   · exact ⟨fun f => f.2 (.inr ⟨_, m, rfl⟩), fun f => f.2 (.inl ⟨_, m, rfl⟩)⟩
   exact ⟨fun f => f.2 (.inl ⟨_, m, rfl⟩), fun f => f.2 (.inr ⟨_, m, rfl⟩)⟩
 refine ⟨v, w, j, rfl, ?_, ?_, q, k, o.orientedBranch vp n1.1 (congrArg Prod.fst q) u.lower u.upper (by rw [q];exact x1),
    o.orientedBranch wp n1.2 (congrArg Prod.fst k) u.lower u.upper (by rw [k];exact x2),?_⟩

 · ext n
   rw [E.mem_strip_crossings, Finset.mem_singleton]
   refine ⟨fun g => t _ g.1 (u.unique_singular g.2 (fun h => E.regular_ne_crossing h g.1 rfl)), ?_⟩
   rintro rfl
   refine ⟨m, ?_⟩
   cases e <;> simp [j, k, q, u.lower.le, u.upper.le]
 · rw [o.crossingSign_eq _ m]
   rcases e with _|_ <;> simp only [j,Bool.false_eq_true, ↓reduceIte,q,k,s]
 intro n
 let p := E.fromCurve (u.left.param (i.skipPair n) c)
 have g : E.toCurve p = (c, _) := E.invOn.2 (u.left.limit_mem (i.skipPair n))
 have nn : p ≠ v ∧ p ≠ w := by
   rw [ne_eq, ne_eq]
   exact ⟨fun e => not_top i n (d.inj (congrArg Prod.snd ((g.symm.trans (congrArg _ e)).trans q))),
          fun e => not_bot i n (d.inj (congrArg Prod.snd ((g.symm.trans (congrArg _ e)).trans k)))⟩
 refine ⟨E.mapsTo_support (u.left.limit_mem (i.skipPair n)), ?_⟩
 rintro (⟨z,f,m⟩ | ⟨z,f,m⟩)
 · rw [t z f (congrArg Prod.fst ((congrArg E.toCurve m).trans g))] at m
   cases e; exact nn.2 m.symm;exact nn.1 m.symm
 rw [t z f (((E.crossing_iff.mp f).2.2.1).trans (congrArg Prod.fst
         ((congrArg E.toCurve m).trans g)))] at m
 cases e; exact nn.1 m.symm;exact nn.2 m.symm

end CrossingDiagram.Realization

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section

open Lee.Diagram Lee.BasedTangle Set Filter
open scoped Classical _root_.Topology

open Lee.Diagram.Position Lee.Diagram.CrossingStates
namespace CrossingDiagram.Realization
variable {D : CrossingDiagram} {E : D.Realization}
variable {l c r : ℝ} {n : ℕ}

def pick (d b x y : Bool) := if b = d then y else x

lemma match_iff {e b d g x y u v : Bool} :
   (∀w, pick d w x u = pick g (if b = (if d = g then e else !e) then !w else w) y v) ↔
       (if e = b then x = v ∧ y = u else x = y ∧ v = u) := by
   cases e<;>cases b<;>cases d<;>cases g<;>simp[pick, Bool.forall_bool]<;> grind

def resolvedColors (i : Position n) (e q : Bool) (a b : Orientations (n+2)) :=
    (if e = q then a (top i) = b (top i) ∧ a (bot i) = b (bot i)
     else a (top i) = a (bot i) ∧ b (top i) = b (bot i))

lemma branchColor_eq {x y} {v e i d k b m}
    {u : SingularFiber E.curve l c r ⟨n+2, x⟩ ⟨n+2, y⟩}
    (h : CrossingLimits i e u.left u.right)
    (t : E.OrientedBranch l c r v d) (f)
    (n : E.toCurve v = u.left.param k c)
    (L : E.StrandColorExtension u.left f b) (R : E.StrandColorExtension u.right f m)
    (w) :
    D.HasBranchColor f v w ∧ D.branchColor f v w = pick d w (b k) (m (Permutation.swap i k)) := by
 obtain ⟨r, y⟩ := t.branch_filter w
 by_cases s : w = d
 · simp only [pick, ite_eq_left s] at *
   have q : E.curve.fiber c = range (u.right.graph c) := by
      rw [h.fiber_eq_range]; suffices u.right.graph c=u.left.graph c∘Permutation.swap i from by rw [this, Set.range_comp,(Permutation.swap i).surjective.range_eq,image_univ]
      exact funext h.eq_swap
   exact R.branchColor_eq r _ t.mem_support
    (by rw [n];exact Prod.ext rfl ((h.eq_swap _).trans (congrArg _ (Equiv.swap_apply_self ..)))) q y
 simp only [pick, ite_eq_right s] at *
 exact L.branchColor_eq r _ t.mem_support n.symm h.fiber_eq_range y

lemma resolution_iff {x y} {i e a d v w j}
   {u : SingularFiber E.curve l c r ⟨n+2, x⟩ ⟨n+2, y⟩}
   (h : CrossingLimits i e u.left u.right)
   (n : E.CrossingBranches l c r i e x u.left v w j)
   {f} (L : E.StrandColorExtension u.left f a)(R : E.StrandColorExtension u.right f d)
   (b : Projection.Resolution) :
    (D.RespectsResolution f b j ↔ resolvedColors i e (b j) a d) ∧

    (a i.top = a i.bot → d i.top = a i.top → d i.bot = a i.top →
      D.branchColor f j.1 true=a i.top):=by
   have p := branchColor_eq h n.upper_branch f n.top L R
   have q := branchColor_eq h n.lower_branch f n.bot L R
   simp only [Permutation.swap_top, Permutation.swap_bot] at p q
   have r := n.pair_eq
   constructor
   · rw [resolvedColors, ←match_iff (d := x i.top) (g := x i.bot), RespectsResolution]
     simp only [n.sign_eq, isolatedResolution, Parallel]
     subst j
     by_cases t : e = true
     · rw [ite_eq_left t]
       simp only [(p _).1, (p _).2, (q _).1, (q _).2, true_and]
       by_cases he : x i.top = x i.bot <;> simp +instances [he]
     rw [ite_eq_right t]
     simp only [(p _).1, (p _).2, (q _).1, (q _).2, true_and]
     by_cases he : x i.top = x i.bot <;> simp +instances [he, Bool.forall_bool] <;> cases b (w, v) <;> cases e <;> simp_all [eq_comm, and_comm]
   intro x y z
   rw [r]
   split <;> simp [(p _).2, (q _).2, pick, ←x, y, z]

lemma correspondence_crossing {x y} {i : Position n} {e}
   (o : SingularFiber E.curve l c r ⟨_, x⟩ ⟨_, y⟩)
   (h : CrossingLimits i e o.left o.right)
   {v w j} (n : E.CrossingBranches l c r i e x o.left v w j)
   (y' : y = x∘Permutation.swap i) :
    E.StateCorrespondence l r (singletonWord (Step.cross i e x y y')) := by
 have out : RealizesStep (Step.cross i e x y y') o := h
 have ii : Function.Injective (o.right.graph c) :=
   fun _ _ k => (Permutation.swap i).injective (h.inj (((h.eq_swap _).symm.trans k).trans (h.eq_swap _)))
 have eq : (E.strip l r).visibleArcs = (D.offCrossings∩ E.toCurve ⁻¹' o.left.support) ∪
        (D.offCrossings∩ E.toCurve ⁻¹' o.right.support) := by
    rw[←inter_union_distrib_left, ←preimage_union, ←realizesStep_surface out]
    ext v; exact ⟨fun i => ⟨i.1, E.mapsTo_curve i.1.1, uIcc_of_lt (o.lower.trans o.upper) ▸ i.2⟩,
       fun i => ⟨i.1, uIcc_of_lt (o.lower.trans o.upper) ▸ i.2.2⟩⟩

 have mk {f b} (p : E.CompatibleColoring l r b f) :=
    extends_colors f (p.cont.mono (eq ▸ subset_union_left)) h.inj
 have md {f b} (p : E.CompatibleColoring l r b f) :=
    extends_colors f (p.cont.mono (eq ▸ subset_union_right)) ii
 have ch {f b} (p : E.CompatibleColoring l r b f) : resolvedColors i e (b j) .. :=
    (resolution_iff h n (mk p) (md p) b).1.mp (p.uses _ (by simp [n.crossings_eq]))
 apply SingleCrossing.closes (j := j) _ o out
 refine ⟨n.crossings_eq, ?_, n.sign_eq, fun {b f} p => ⟨?_, ch p⟩, ?_, ?_⟩
 · rw[n.pair_eq];split
   exacts [congrArg Prod.fst n.top, congrArg Prod.fst n.bot]
 · ext m
   have t : o.right.param (i.skipPair m) c = o.left.param (i.skipPair m) c :=
     Prod.ext rfl ((h.eq_swap _).trans
      (congrArg _ (Permutation.swap_skipPair _ _)))
   rw [Function.comp_apply, Function.comp_apply, ←(mk p).color _ _ right_mem_uIcc (n.rest m),
       ←(md p).color (i.skipPair m) _ right_mem_uIcc (by rw [t];exact n.rest m), t]
 · intro b a d z
   obtain ⟨f, t, L, R⟩ := exists_shared_coloring o out a d h.inj ii (by
     intro k y m r
     rcases cover i k with p|p|⟨n,p⟩
     · exact False.elim (n.upper_branch.at_crossing (show v ∈
             _ from E.invOn.1 n.upper_branch.mem_support ▸ (n.top.symm ▸ p ▸ r)))

     · exact False.elim (n.lower_branch.at_crossing (show w ∈
             _ from E.invOn.1 n.lower_branch.mem_support ▸ (n.bot.symm ▸ p ▸ r)))
     have q : y = i.skipPair n :=
       (Permutation.swap i).injective ((h.inj ((h.eq_swap _).symm.trans m.symm)).trans
        (p.trans (Permutation.swap_skipPair _ _).symm))
     rw [p, q];exact congrFun z.1 n)
   exact ⟨f, ⟨t, by rw [n.crossings_eq]; simp; exact (resolution_iff h n L R b).1.mpr z.2⟩, L.colorsAt_eq, R.colorsAt_eq⟩
 intro b f g q u v t k
 rw [eq]
 refine ⟨fun s h => h.elim (fun x => (StrandColorExtension.same (t ▸ mk u) (mk v)) x)
     (fun x => (StrandColorExtension.same (k ▸ md u) (md v)) x), ?_⟩
 intro z
 have m:e=b j∨e=q j:=by generalize b j=x,q j=y at *; cases x<;>cases y<;>cases e<;>simp_all
 have c₁ := ch u
 have c₂ := ch v
 rw[←t, ←k]at c₂
 unfold resolvedColors at c₁ c₂
 apply (resolution_iff h n (mk u) (md u) b).2
 all_goals split at c₁ <;> split at c₂<;> grind

variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
 {σ : J→FramedCurve} {p : J}

lemma correspondence_step {A B : OrientedBoundary}
  (d : CompatibleFraming D E (σ p))
  {f W q}
  (k : ReadsStates E.curve f l r (A := A) (B := B) W q)
  (p : ∀c, GenericFiberAt σ p c) :
  E.StateCorrespondence l r W := by
 induction k with
 | box a=>
    cases a with
    | regularStrip t=>exact correspondence_nil t
    | @box _ c u s h=>
      cases s
      · exact correspondence_of_crossingFree u h trivial (fold_sign _ _ h
            (fun _ => u.unique_singular) d (p c))
      · exact correspondence_of_crossingFree u h trivial (fold_sign _ _ h
            (fun _ => u.unique_singular) d (p c))
      obtain ⟨v, w, _, m⟩ := crossing_branches u h d (p c)
      exact correspondence_crossing u h m _
 | chain t v a b=> exact a.append b

end CrossingDiagram.Realization

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section

open Lee.Diagram Lee.BasedTangle Set Filter
open scoped Classical _root_.Topology

namespace CrossingDiagram.Realization
variable {D : CrossingDiagram} {E F : D.Realization}
variable {A B : OrientedBoundary} {l r : ℝ} {x y : Word A B}

def GlobalColoring (D : CrossingDiagram) (b : Projection.Resolution) (g : StrandColoring) :=
    ContinuousOn g D.offCrossings ∧ ∀i ∈ D.crossings, D.RespectsResolution g b i

structure BoundaryDeterminesColors (E : D.Realization) (l r : ℝ) : Prop where
  dye : ∀{f g : StrandColoring}, ContinuousOn f (E.strip l r).visibleArcs →
      ContinuousOn g (E.strip l r).visibleArcs →
      (∀x ∈ ({l, r} : Set ℝ), ∀z ∈ E.curve.fiber x, f (E.fromCurve (x, z)) = g (E.fromCurve (x, z))) →
        EqOn f g (E.strip l r).visibleArcs
  actual : ∀{f g : StrandColoring}, ContinuousOn f (E.curve.band l r) → ContinuousOn g (E.curve.band l r) →
      (∀x ∈ ({l, r} : Set ℝ), ∀z ∈ E.curve.fiber x, f (x, z) = g (x, z)) →
        EqOn f g (E.curve.band l r)

variable (h : E.StateCorrespondence l r x)
variable (u : E.BoundaryDeterminesColors l r)
include h u

lemma eqOn_iff_boundary_eq {b c f g} (j : E.CompatibleColoring l r b f)
    (q : E.CompatibleColoring l r c g) :
    EqOn f g (E.strip l r).visibleArcs ↔
    E.colorsAt f l A = E.colorsAt g l A ∧ E.colorsAt f r B = E.colorsAt g r B := by
  obtain ⟨z, p, d⟩ := h.readings.ends

  exact ⟨fun n => ⟨E.colorsAt_agree p (left_mem_Icc.mpr z.le) n, E.colorsAt_agree d
        (right_mem_Icc.mpr z.le) n⟩,
    fun n => u.dye j.cont q.cont (by
       rintro a (rfl|y)
       · exact colors_eq p.choose_spec n.1
       cases y; exact colors_eq d.choose_spec n.2)⟩

lemma clean : DeterminedByEnds x.basedComplex := by
   intro i j x a b
   obtain ⟨_, _, p⟩ := h.exists_coloring i; obtain ⟨_, _, q⟩ := h.exists_coloring j
   exact (h.sign.state_iff p q x).mpr ((eqOn_iff_boundary_eq h u p.compatibleColoring
         q.compatibleColoring).mpr
      ⟨p.left_eq.trans ((congrArg _ a).trans q.left_eq.symm), p.right_eq.trans ((congrArg _ b).trans q.right_eq.symm)⟩)

lemma thin : BasedEquiv.Thin x.basedComplex := by
  intro i j y
  obtain ⟨z, p, d⟩ := h.readings.ends
  obtain ⟨f, s, t⟩ := h.readings.realizes_state i; obtain ⟨g, v, w⟩ := h.readings.realizes_state j
  exact (ColoredReading.state_eq_iff_colors_eq s t v w).mpr (u.actual t w (by
    rintro a (rfl|m)
    · exact colors_eq p.choose_spec (s.2.symm.trans ((congrArg _ y.1).trans v.2))
    cases m; exact colors_eq d.choose_spec (s.right.symm.trans ((congrArg _ y.2).trans v.right))))

omit h u

structure SharedColoring (E F : D.Realization) (A B : OrientedBoundary) (l r : ℝ)
    (b : Projection.Resolution) (g : StrandColoring) :
    Prop where
   source : E.CompatibleColoring l r b g
   target : F.CompatibleColoring l r b g
   left_eq : E.colorsAt g l A = F.colorsAt g l A
   right_eq : E.colorsAt g r B = F.colorsAt g r B

def ExtendsToShared (E F : D.Realization) (A B : OrientedBoundary) (l r : ℝ) :=
   ∀b g, E.CompatibleColoring l r b g →
     ∃ f, SharedColoring E F A B l r b f ∧ EqOn g f (E.strip l r).visibleArcs

abbrev sharesState (E F : D.Realization) (l r : ℝ) (x y : Word A B) (i : x.State) (j : y.State) :=
   ∃b g, SharedColoring E F A B l r b g ∧ E.Encodes l r x i b g ∧ F.Encodes l r y j b g

lemma exists_shared_state (h : E.StateCorrespondence l r x)
 (k : F.StateCorrespondence l r y)
 (s : ExtendsToShared E F A B l r) :
   ∀i, ∃j, sharesState E F l r x y i j := by
 intro i
 obtain ⟨b, w, p⟩ := h.exists_coloring i
 obtain ⟨v, a, u⟩ := s _ _ p.compatibleColoring
 obtain ⟨j, q⟩ := k.exists_state a.target
 exact ⟨j, b, v, a, p.congr E h.readings u (eqOn_refl ..), q⟩

lemma endpoints_eq {i j b f}
   (h : E.Encodes l r x i b f)
   (k : F.Encodes l r y j b f)
   (s : E.colorsAt f l A = F.colorsAt f l A)
   (t : E.colorsAt f r B = F.colorsAt f r B) : leftColors i = leftColors j ∧ rightColors i =
     rightColors j :=
   ⟨(colorVector _).injective (h.left_eq.symm.trans (s.trans k.left_eq)),
       (colorVector _).injective (h.right_eq.symm.trans (t.trans k.right_eq))⟩

lemma boundary_eq_of_common {i j} (p : sharesState E F l r x y i j) :
    leftColors i = leftColors j ∧ rightColors i = rightColors j := by
   obtain ⟨b, f, c, h, k⟩ := p;exact endpoints_eq h k c.left_eq c.right_eq

lemma short_match
 (h : E.StateCorrespondence l r x)
 (k : F.StateCorrespondence l r y)
 (u : BoundaryDeterminesColors E l r)
 (v : BoundaryDeterminesColors F l r)
 (t : (E.strip l r).crossings = (F.strip l r).crossings)
 {i j i' j'}
 (p : sharesState E F l r x y i j)
 (q : sharesState E F l r x y i' j') :
    i = i' ↔ j = j' := by
 obtain ⟨_, _, _, a, b⟩ := id p
 obtain ⟨_, _, _, c, d⟩ := id q
 have z : i.1 = i'.1 ↔ j.1 = j'.1 :=
     ((h.sign.vertex_iff a c).trans (t.symm ▸ (k.sign.vertex_iff b d).symm))
 constructor
 · rintro rfl
   exact clean k v _ _ (z.mp rfl)
    ((boundary_eq_of_common p).1.symm.trans (boundary_eq_of_common q).1) ((boundary_eq_of_common p).2.symm.trans (boundary_eq_of_common q).2)
 rintro rfl
 exact clean h u _ _ (z.mpr rfl)
    ((boundary_eq_of_common p).1.trans (boundary_eq_of_common q).1.symm) ((boundary_eq_of_common p).2.trans (boundary_eq_of_common q).2.symm)

open Lee Lee.Complexes

lemma exists_compatible_map (h : E.StateCorrespondence l r x)
 (k : F.StateCorrespondence l r y)
 (u : BoundaryDeterminesColors E l r)
 (v : BoundaryDeterminesColors F l r)
 (t : (E.strip l r).crossings = (F.strip l r).crossings)
 (a : ExtendsToShared E F A B l r)
 (c : ExtendsToShared F E A B l r) :
   ∃f ∈ x.basedComplex.complex.Hom y.basedComplex.complex 0 0,
     f y.basedComplex.baseState.val x.basedComplex.baseState.val = 1 ∧
    ∀b g, SharedColoring E F A B l r b g→ ∀i j, f j i ≠ 0→
      E.Encodes l r x i b g → F.Encodes l r y j b g := by
 have g := exists_shared_state h k a
 choose m r using g
 have e := @short_match _ _ _ _ _ _ _ _ _ h k u v t
 have w : Function.Bijective m :=
   ⟨fun _ _ => (e (r _) (r _)).mpr, fun j => by
      obtain ⟨i, b, f, d, g, h⟩ := exists_shared_state k h c j
      exact ⟨_, (e (r i) ⟨_, _, ⟨d.target, d.source, d.left_eq.symm, d.right_eq.symm⟩, h, g⟩).mp rfl⟩⟩
 let p := Equiv.ofBijective m w
 have w (i) := boundary_eq_of_common (r i)
 obtain ⟨z, s, x', y'⟩ := exists_gradedEquiv h.sign k.sign h.strict k.strict (clean h u) (clean k v)
     p w t rfl (fun i => by obtain ⟨_, _, _, u⟩ := r i; exact ⟨_, _, u⟩)

     (by
       rintro i b f j c g ⟨s, t⟩ ⟨d, y⟩
       rw [eqOn_iff_boundary_eq h u s.compatibleColoring d.compatibleColoring,
           eqOn_iff_boundary_eq k v t.compatibleColoring y.compatibleColoring, s.left_eq,
           s.right_eq, t.left_eq, t.right_eq, d.left_eq, d.right_eq, y.left_eq, y.right_eq]
       change _ ↔ colorVector _ (leftColors (m i)) = colorVector _ (leftColors (m j)) ∧
         colorVector _ (rightColors (m i)) = colorVector _ (rightColors (m j))
       rw [←(w i).1, ←(w i).2, ←(w j).1, ←(w j).2]) rfl
 rw [DegreeBounds.preserves_start _ _ p x' s (thin k v)] at y'
 refine ⟨_, x', y', fun b g d i j n l => ?_⟩
 obtain ⟨a, w⟩ := k.exists_state d.target
 have y : p i = a := (e (r i) ⟨_, _, d, l, w⟩).mp rfl
 have j' : j = a :=
   by_contra fun t => n (z.forward_eq_zero _ _ (fun u => t (u.trans ((congrArg (· i) s).trans y))))
 exact j' ▸ w

end CrossingDiagram.Realization

end

end OAI.Geometry.Skein.Projection
