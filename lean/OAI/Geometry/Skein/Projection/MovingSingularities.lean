import OAI.Geometry.Skein.Projection.CompactFamilies
import OAI.Geometry.Skein.Projection.ReadingIndependence

/-!
Regular strands, folds and transverse crossings persist in a family. The local description gives
stability of the projected word.
-/

namespace OAI.Geometry.Skein.Projection

noncomputable section

open scoped ContDiff _root_.Topology Classical
open Set Filter
variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
  {σ : J→FramedCurve} {p : J} {w : Space}

open FramedCurve Lee.Diagram

variable {n : ℕ} {a : ℝ}

lemma enumerate_fiber {Y : Set TransversePlane} (t : Y.Finite) (h : InjOn Prod.fst Y) :
    ∃ n, ∃ y : Fin n →TransversePlane, StrictMono (fun i => (y i).1) ∧ range y = Y := by

 let T := Prod.fst '' Y
 let : Fintype T := (t.image Prod.fst).fintype
 let k := Fintype.orderIsoFinOfCardEq T rfl
 have l i : ∃z ∈ Y, z.1 = (k i).val := (k i).property
 choose u b m using l
 exact ⟨_, u,
    fun i j w=> show (u i).1<(u j).1 by rw [m,m];exact k.strictMono w,
    le_antisymm (range_subset_iff.mpr b) (fun z n =>
       have r : z.1 ∈ T := mem_image_of_mem _ n
       ⟨_, h (b (k.symm ⟨z.1, r⟩)) n ((m _).trans (congrArg Subtype.val (k.apply_symm_apply _)))⟩) ⟩

lemma exists_gap {v : Fin n→ℝ} {a} (s : StrictMono v)
  (h : ∀i, v i ≠ a) : ∃ g : Position n, ∀i, (i.val < g.val ∧ v i < a ∨ i.val ≥ g.val ∧ a <
      v i) := by

 by_cases j : ∃i, a < v i
 · obtain ⟨g, m, w⟩ : ∃i, a < v i ∧ ∀k, a < v k→i ≤ k :=
        let S := Finset.univ.filter fun i => a < v i
        have q : S.Nonempty := ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.choose_spec⟩⟩
        ⟨_, (Finset.mem_filter.mp (S.min'_mem q)).2,
          fun k u => S.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ k, u⟩)⟩
   exact ⟨⟨g, by omega⟩, fun i => (lt_or_gt_of_ne (h _)).imp
          (fun p => ⟨s.lt_iff_lt.mp (p.trans m), p⟩) (fun u => ⟨w _ u, u⟩)⟩

 exact ⟨⟨n, by omega⟩, fun i => Or.inl ⟨i.isLt, lt_of_le_of_ne (le_of_not_gt fun u => j ⟨i, u⟩)
       (h _)⟩⟩

structure OrderedBranches (σ : J→FramedCurve) (z : J×ℝ) (A : OrientedBoundary)
    (f : Fin A.n→J×ℝ→TransversePlane) :
    Prop where
 cont (i) : ContinuousAt (f i) z
 mem_fiber (i) : f i z ∈ (σ z.1).fiber z.2
 reg (i) : (σ z.1).curve.direction (z.2, f i z) = some (A.directions i)
 y : StrictMono (fun i => (f i z).1)

structure LocalBranches (σ : J→FramedCurve) (p : J) (a : ℝ) (K : Set TransversePlane)
    (A : OrientedBoundary) (f : Fin A.n → J×ℝ → TransversePlane) : Prop where
  range_eq : range (fun i => f i (p, a)) = K
  orderedBranches : ∀ᶠ z in 𝓝 (p, a), OrderedBranches σ z A f
  covers (u) (j : u ∈ K) :
    ∀ᶠ z in 𝓝 (p, a, u), z.2 ∈ (σ z.1).support → z.2.2 ∈ range (fun i => f i (z.1, z.2.1))

lemma exists_localBranches {K : Set TransversePlane} (h : GenericFiberAt σ p a)
    (t : K ⊆ (σ p).fiber a)
  (j : InjOn Prod.fst K) (d : ∀i ∈ K, vx ((σ p).conormal (a, i)) ≠ 0) :
 ∃ A f, LocalBranches σ p a K A f := by

 obtain ⟨n, x, v, k⟩ := enumerate_fiber (h.finite_fiber.subset t) j
 have l (i : Fin n) := regular_chart (h.locallyImplicit _ (t (k ▸ mem_range_self i)))
    (t (k ▸ mem_range_self i)) (d _ (k ▸ mem_range_self i))
 choose w e using l
 let A : OrientedBoundary := ⟨_, fun i => decide (0 < vx ((σ p).conormal (a, x i)))⟩
 refine ⟨A, w, (congrArg range (show (fun i => w i (p, a)) =
         x from funext fun i => (e i).root)).trans k,
   ?_, ?_⟩
 · have s : ∀ᶠ z in 𝓝 (p, a), ∀i j : Fin n, i < j→(w i z).1 < (w j z).1 := by
     refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
     by_cases c : i < j
     · exact ((e i).chart_cOne.continuousAt.fst.eventually_lt (e j).chart_cOne.continuousAt.fst
           (by rw [(e i).root,(e j).root];exact v c)).mono fun _ i _=>i
     exact Eventually.of_forall fun _ d => (c d).elim
   filter_upwards [s,
     eventually_all.mpr (fun i=> ((e i).chart_cOne.eventually (by decide)).and (e i).mem_and_direction)] with z b i
   exact ⟨fun j => (i j).1.continuousAt, fun j => (i j).2.1, fun j => (i j).2.2, fun i j => b _ _⟩
 intro u s
 rw [←k] at s; obtain ⟨i, rfl⟩ := s
 exact (e i).unique.mono fun _ h y => ⟨i, h y⟩

def InGap (i : Position n) (f : Fin n→TransversePlane) (v : TransversePlane) : Prop :=
  ∀k : Fin n, (k.val < i.val→(f k).1 < v.1) ∧ (i.val ≤ k.val→ v.1 < (f k).1)

omit [NormedSpace ℝ J] [FiniteDimensional ℝ J] in
lemma eventually_inGap {K : Set TransversePlane} {A : OrientedBoundary} {f}
    {v w : J×ℝ→TransversePlane}
   (m : LocalBranches σ p a K A f) (x : ContinuousAt v (p, a)) (y : ContinuousAt w (p, a))
   (eq : (v (p, a)).1 = (w (p, a)).1) (k : ∀z ∈ K, z.1 ≠ (v (p, a)).1) :
   ∃ i : Position A.n, ∀ᶠ z in 𝓝 (p, a), InGap i (fun j => f j z) (v z) ∧ InGap i (fun j => f j z)
     (w z) := by
 have h := m.orderedBranches.self_of_nhds
 obtain ⟨i, q⟩ := exists_gap h.y (fun j => k _ (m.range_eq ▸ (mem_range_self j)) )

 have l {b : J×ℝ→TransversePlane} (c : ContinuousAt b (p, a)) (s : (v (p, a)).1 = (b (p, a)).1) :
      ∀ᶠ z in 𝓝 (p, a), InGap i (fun j => f j z) (b z) := by
    apply eventually_all.mpr
    intro j
    rcases q j with ⟨t,d⟩|⟨t,d⟩
    · exact ((h.cont j).fst.eventually_lt c.fst (d.trans_eq s)).mono fun _ y =>
        ⟨fun _ => y, fun e => (t.not_ge e).elim⟩
    exact (c.fst.eventually_lt (h.cont j).fst (s.symm.trans_lt d)).mono fun _ y =>
       ⟨fun e => (t.not_gt e).elim, fun _ => y⟩
 exact ⟨_, (l x rfl).and (l y eq)⟩

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section

open scoped ContDiff _root_.Topology Classical
open Set Filter

open FramedCurve Lee.Diagram Lee.Diagram.Position
variable {Z : Type*} {n : ℕ}

def insertPair (i : Position n) (f : Fin n→Z) (t u : Z) : Fin (n+2)→Z :=
 (Sum.elim f (fun b => if b then t else u)) ∘ (insertPairEquiv i).symm

@[simp] lemma insertPair_upper (i : Position n) (f : Fin n→Z) (t u) :
   insertPair i f t u (top i) = t := congrArg _ ((insertPairEquiv i).symm_apply_apply (.inr true))

@[simp] lemma insertPair_lower (i : Position n) (f : Fin n→Z) (t u) :
   insertPair i f t u (bot i) = u := congrArg _ ((insertPairEquiv i).symm_apply_apply (.inr false))

@[simp] lemma insertPair_other (i : Position n) (f : Fin n→Z) (t u j) :
   insertPair i f t u (skipPair i j) = f j := congrArg _ ((insertPairEquiv i).symm_apply_apply
       (.inl j))

lemma insertPair_swap (i : Position n) (f : Fin n→Z) (t u) :
   insertPair i f u t = insertPair i f t u ∘ Permutation.swap i := by
 funext j; rcases cover i j with rfl|rfl|⟨_,rfl⟩<;>simp

lemma mem_insertPair {i : Position n} {f : Fin n→Z} {t u z : Z} :
     z ∈ range (insertPair i f t u) ↔ z = t ∨ z = u ∨ z ∈ range f := by
 constructor
 · rintro ⟨j, rfl⟩
   rcases cover i j with rfl|rfl|⟨_,rfl⟩<;>simp
 rintro (rfl|rfl|⟨j,rfl⟩)
 exacts [⟨_, insertPair_upper ..⟩, ⟨_, insertPair_lower ..⟩, ⟨_, insertPair_other ..⟩]

variable {i : Position n} {f : Fin n→TransversePlane} {t u : TransversePlane}

lemma insertPair_mono
    (s : StrictMono (fun j => (f j).1))
    (h : InGap i f t) (g : InGap i f u)
    (j k : Fin (n+2)) (p : j < k) (d:¬ (insertPair i f t u j).1 < (insertPair i f t u k).1) :
   j = top i ∧ k = bot i := by
 rcases cover i j with rfl|rfl|⟨v,rfl⟩<;>
   rcases cover i k with rfl|rfl|⟨r,rfl⟩
   <;> simp only [insertPair_upper, insertPair_other, insertPair_lower] at d
 all_goals try constructor <;> rfl
 all_goals simp only [skipPair, top, bot, Fin.lt_def] at p
 all_goals try omega
 · exact (d ((h r).2 (by split_ifs at p<;>omega))).elim
 · exact (d ((g r).2 (by split_ifs at p<;>omega))).elim
 · exact (d ((h v).1 (by split_ifs at p<;>omega))).elim

 · exact (d ((g v).1 (by split_ifs at p<;>omega))).elim
 · exact (d (s (by split_ifs at p<;>omega))).elim

lemma insertPair_strictMono (s : StrictMono (fun j => (f j).1))
    (h : InGap i f t) (g : InGap i f u) (n : t.1 < u.1) :
      StrictMono fun j => (insertPair i f t u j).1 := by
    intro j k a
    by_contra! d
    obtain ⟨rfl, rfl⟩ := insertPair_mono s h g j k a (not_lt.mpr d)
    simp [n.not_ge] at d

def insertDirections (i : Position n) (x : Orientations n) (r s : Bool) : OrientedBoundary :=
  ⟨_, insertPair i x r s⟩

lemma orderedFiber_insertPair {S : FramedCurve} {a : ℝ} {x} {r s : Bool}
    (cover : S.fiber a = range (insertPair i f t u))
    (o : StrictMono (fun j => (f j).1)) (v : ∀j, S.curve.direction (a, f j) = some (x j))
    (h : InGap i f t) (g : InGap i f u)
    (w : t.1 < u.1 ∧ S.curve.direction (a, t) = some r ∧ S.curve.direction (a, u) = some s) :
   OrderedFiber S.curve a (insertDirections i x r s) (insertPair i f t u) := by
   refine ⟨cover, insertPair_strictMono o h g w.1, fun j => ?_⟩
   rcases Position.cover i j with rfl|rfl|⟨_,rfl⟩<;>simp [w,v,insertDirections]

lemma continuous_insertPair {R : Type*} [TopologicalSpace R] {x : R} {t u : R→TransversePlane}
    {f : Fin n→R→TransversePlane}
    (i : Position n)
    (q : ∀j, ContinuousAt (f j) x)
    (a : ContinuousAt t x) (b : ContinuousAt u x) (j : Fin (n+2)) :
    ContinuousAt (fun z => insertPair i (fun k => f k z) (t z) (u z) j) x := by
 rcases cover i j with rfl|rfl|⟨_,rfl⟩
 all_goals simp [a, b, q]

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section

open scoped ContDiff _root_.Topology Classical
open Set Filter

open FramedCurve Lee.Diagram
variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
 {σ : J→FramedCurve} {p : J} {a : ℝ} {A B : OrientedBoundary}

def curves (σ : J→FramedCurve) : J→OrientedCurve := fun j => (σ j).curve

structure StableGraphs (σ : J→FramedCurve) (p : J) (a : ℝ) (A : OrientedBoundary)
    (w : J×ℝ→Fin A.n→TransversePlane) :
    Prop where
 eventually_sorted : ∀ᶠ z in 𝓝 (p, a),
       OrderedFiber (σ z.1).curve z.2 A (w z) ∧ ∀i, ContinuousAt (fun y => w y i) z

structure EventLimits (L : FramedCurve) (a : ℝ) (s : Step A B)
     (v : Fin A.n→TransversePlane) (w : Fin B.n→TransversePlane) : Prop where
  left_mem (i) : v i ∈ L.fiber a
  right_mem (i) : w i ∈ L.fiber a
  singular : ¬RegularFiber L.curve a
  realizes {l r} (f : SingularFiber L.curve l a r A B)
     (h : f.left.graph a = v) (g : f.right.graph a = w) : RealizesStep s f

structure MovingEvent (σ : J→FramedCurve) (p : J) (a : ℝ)
   (c : J→ℝ) (s : Step A B)
   (v : J×ℝ→Fin A.n→TransversePlane) (w : J×ℝ→Fin B.n→TransversePlane) : Prop where
  center_eq : c p = a
  continuousAt_center : ContinuousAt c p
  local_limits : ∀ᶠ z in 𝓝 (p, a),
    (∀i, ContinuousAt (fun y => v y i) z) ∧
    (∀i, ContinuousAt (fun y => w y i) z) ∧
    (z.2 < c z.1 → OrderedFiber (σ z.1).curve z.2 A (v z)) ∧
    (z.2 > c z.1 → OrderedFiber (σ z.1).curve z.2 B (w z)) ∧
    (z.2 = c z.1 → EventLimits (σ z.1) z.2 s (v z) (w z))

def HasMovingEvent (σ : J→FramedCurve) (p : J) (a : ℝ) :=
  ∃ (A B : OrientedBoundary) (c : J→ℝ) (s : Step A B), ∃ v w, MovingEvent σ p a c s v w

section
omit [NormedSpace ℝ J] [FiniteDimensional ℝ J]
lemma exists_interval {P : J×ℝ→Prop} (h : ∀ᶠ z in 𝓝 (p, a), P z) :
    ∃U∈𝓝 a, (∀ᶠq in 𝓝 p, ∀x ∈ U, P (q, x)) ∧
   OrdConnected U := by
 obtain ⟨Q, w, V, y, k⟩ := mem_nhds_prod_iff.mp h
 obtain ⟨l, r, _, b, j⟩ := exists_Icc_mem_subset_of_mem_nhds y
 exact ⟨_, b, (eventually_mem_set.mpr w).mono fun _ v _ n => k ⟨v, j n⟩, ordConnected_Icc⟩

variable {l r : ℝ} {v : J×ℝ→Fin A.n→TransversePlane} {w : J×ℝ→Fin B.n→TransversePlane} {q : J}

lemma continuousOn_branches {S : Set ℝ} (d : uIcc l r ⊆ S)
    (k : ∀x ∈ S, ∀j, ContinuousAt (fun z => v z j) (q, x)) :
   ∀j, ContinuousOn (fun x => v (q, x) j) (uIcc l r) := fun _j _y m =>
   ((k _ (d m) _).comp (f := fun x => (q, x)) (continuousAt_const.prodMk
         continuousAt_id)).continuousWithinAt

lemma stableStep_of_interval (d : l < r)
   (k : ∀ᶠ q in 𝓝 p, ∀x ∈ Icc l r, OrderedFiber (σ q).curve x A (v (q, x)) ∧
      ∀j, ContinuousAt (fun z => v z j) (q, x)) :
 StableStep (curves σ) p l r := by
 refine ⟨_, _, Word.nil A, ?_⟩
 filter_upwards [k] with q h
 have b := (h _ (right_mem_Icc.mpr d.le)).1
 exact ElementaryStrip.regularStrip
   ⟨⟨fun x => v (q, x), d.ne, continuousOn_branches (uIcc_of_lt d ▸ (Set.Subset.rfl : Icc l r ⊆ Icc l r))
       (fun x y => (h x y).2), fun _ => b.mem _, fun _ x _ => (h _ (uIcc_of_lt d ▸ x)).1⟩, d, b⟩

lemma StableGraphs.localStability (e : StableGraphs σ p a A v) : LocalStability (curves σ) p a := by
 obtain ⟨U, m, t, h⟩ := exists_interval e.eventually_sorted

 refine ⟨?_, fun _ => ?_, _, m, ?_⟩
 · exact Eventually.frequently
     ((eventually_mem_set.mpr (mem_nhdsWithin_of_mem_nhds m)).mono fun _ s =>
        ⟨_, _, (t.self_of_nhds _ s).1⟩)
 · exact ⟨_, fun j => v (j, a), t.mono fun _ y => (y a (mem_of_mem_nhds m)).1,
     fun _ => (e.eventually_sorted.self_of_nhds.2 _).comp (f := fun j => (j, a))
          (continuousAt_id.prodMk continuousAt_const)⟩
 exact fun x i y j d _ _ => stableStep_of_interval d (t.mono fun _ z _ k => z _ (h.out i j k))

lemma HasMovingEvent.localStability : HasMovingEvent σ p a → LocalStability (curves σ) p a := by
 rintro ⟨A, B, c, s, v, w, n⟩
 obtain ⟨U, m, t, h⟩ := exists_interval n.local_limits
 have b := (n.local_limits.self_of_nhds.2.2.2.2 n.center_eq.symm)
 refine ⟨?_, fun x => (b.singular x).elim, _, m, ?_⟩
 · exact Eventually.frequently
     (((eventually_mem_set.mpr (mem_nhdsWithin_of_mem_nhds m)).and
       (eventually_mem_set.mpr self_mem_nhdsWithin)).mono fun _ y =>
        ⟨_, _, (t.self_of_nhds _ y.1).2.2.2.1 (n.center_eq.trans_lt y.2)⟩)
 intro l i r j d q g
 rcases lt_or_gt_of_ne (show l≠c p from fun y=>b.singular ((y.trans n.center_eq) ▸ q)) with e|e
 · rcases lt_or_gt_of_ne (show r≠c p from fun y=>b.singular ((y.trans n.center_eq) ▸ g)) with k|k
   · exact stableStep_of_interval d ((t.and (n.continuousAt_center.tendsto.eventually
             (lt_mem_nhds k))).mono fun _ u _ y =>
       ⟨(u.1 _ (h.out i j y)).2.2.1 (y.2.trans_lt u.2), (u.1 _ (h.out i j y)).1⟩)

   refine ⟨A, B, singletonWord s, ?_⟩
   filter_upwards [t, n.continuousAt_center.tendsto.eventually (lt_mem_nhds e),
       n.continuousAt_center.tendsto.eventually (gt_mem_nhds k)] with q t e k
   change l < c q at e
   change c q < r at k
   have H := h.out i j (show c q ∈ _ from ⟨e.le, k.le⟩)
   have u: uIcc l (c q)⊆U:=by rw [uIcc_of_lt e];exact h.out i H
   have z: uIcc r (c q)⊆U:=by rw [uIcc_of_gt k];exact h.out H j
   have x := (t _ H).2.2.2.2 rfl
   let f : StrandGraphs (σ q).curve l (c q) A :=
     ⟨_, e.ne, continuousOn_branches u (fun _ i => (t _ i).1), x.left_mem,
      fun y b p => (t _ (u b)).2.2.1 (lt_of_le_of_ne ((uIcc_of_lt e ▸ b) : _ ∈ Icc l _).2 p)⟩
   let g : StrandGraphs (σ q).curve r (c q) B :=
     ⟨_, k.ne', continuousOn_branches z (fun _ i => (t _ i).2.1), x.right_mem,
      fun y b p => (t _ (z b)).2.2.2.1 (lt_of_le_of_ne ((uIcc_of_gt k ▸ b) : _ ∈ Icc _ r).1 p.symm)⟩
   exact .box ⟨e, k, f, g, x.singular⟩ (x.realizes _ rfl rfl)

 exact stableStep_of_interval d ((t.and (n.continuousAt_center.tendsto.eventually
         (gt_mem_nhds e))).mono fun _ u _ y =>
       ⟨(u.1 _ (h.out i j y)).2.2.2.1 (u.2.trans_le y.1), (u.1 _ (h.out i j y)).2.1⟩)

lemma StableGraphs.regularFiber (e : StableGraphs σ p a A v) : RegularFiber ((σ p).curve) a :=
  ⟨_, _, e.eventually_sorted.self_of_nhds.1⟩

variable {L : FramedCurve}

lemma regularFiber_params (h : RegularFiber L.curve a) : transverse L a ∧ separated L a := by
 obtain ⟨A, p, s⟩ := h
 unfold transverse separated fiber; rw [s.range_eq_fiber]
 constructor
 · rintro _ ⟨i, rfl⟩ z
   simpa [FramedCurve.curve, signOption, z] using s.directions i
 rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ e
 exact congrArg p (s.strictMono_y.injective e)

lemma regularFiber_dir (h : RegularFiber L.curve a) {x} (y : x ∈ L.fiber a) :
    L.curve.direction (a, x) ≠ none := by
 simp [FramedCurve.curve, signOption, (regularFiber_params h).1 _ y]

end

lemma GenericFiberAt.regular_branches (h : GenericFiberAt σ p a) (v : transverse (σ p) a)
    (c : separated (σ p) a) :
   ∃A w, StableGraphs σ p a A w := by
 obtain ⟨A, w, n⟩ := exists_localBranches h (Subset.refl _) c v
 refine ⟨A, fun z i => w i z, ?_⟩
 constructor
 filter_upwards [h.upperCompact.throughOn (fun z x => x ∈ range (fun i => w i z)) n.covers,
     n.orderedBranches]
    with z b t
 exact ⟨⟨le_antisymm b (range_subset_iff.mpr t.mem_fiber), t.y, t.reg⟩, t.cont⟩

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section

open scoped ContDiff _root_.Topology Classical
open Set Filter

open FramedCurve Lee.Diagram
variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
 {σ : J→FramedCurve} {p : J} {a : ℝ} {A B : OrientedBoundary}

variable {n : ℕ} {i : Position n}

lemma compatible_insertDirections (x : Orientations n) (r) :
    CupDirections i x (insertPair i x r (!r)) := by
  exact ⟨by simp, funext (insertPair_other i _ r _)⟩

def cupStep (i : Position n) (x : Orientations n) (r : Bool) :=
  Step.cup i x _ (compatible_insertDirections x r)

def capStep (i : Position n) (x : Orientations n) (r : Bool) :=
  Step.cap i x _ (compatible_insertDirections x r)

/-- `EventLimits` for either direction of a turn. -/
lemma fold_step {S : FramedCurve}
    (x : Orientations n) (r : Bool)
    (f : Fin n→TransversePlane) (t : TransversePlane) (h : InGap i f t)
      (y : StrictMono (fun j => (f j).1))
    (s : S.fiber a = range (insertPair i f t t)) (q : S.curve.direction (a, t) = none) :
   EventLimits S a (cupStep i x r) f (insertPair i f t t) ∧
    EventLimits S a (capStep i x r) (insertPair i f t t) f := by
 have hit : ∀j, f j ∈ S.fiber a := fun j => s.symm ▸ ⟨_, insertPair_other i f t t j⟩
 have m : ∀j, insertPair i f t t j ∈ S.fiber a := s ▸ fun _ => mem_range_self _
 have no:¬RegularFiber S.curve a := fun e => regularFiber_dir e (s ▸ ⟨_, insertPair_upper ..⟩) q

 have go {l b}
    (u : StrandGraphs S.curve l a ⟨_, x⟩)
    (v : StrandGraphs S.curve b a (insertDirections i x r (!r))) (e : u.graph a = f) (g : v.graph a = insertPair i f t t) : FoldLimits i u v :=
   ⟨g.symm ▸ s,fun j=>by rw [e,g];exact (insertPair_other ..).symm,
     by rw [g,insertPair_upper,insertPair_lower],
     fun {_z _w} k j=>insertPair_mono y h h _z _w k (by rw [←g,j];simp)⟩
 exact ⟨⟨hit, m, no, fun _ j k => go _ _ j k⟩, ⟨m, hit, no, fun _ j k => go _ _ k j⟩⟩

set_option maxHeartbeats 400000 in
lemma GenericFiberAt.fold_event (h : GenericFiberAt σ p a) {b} (m : b ∈ (σ p).fiber a)
   (d : vx ((σ p).conormal (a, b)) = 0) : HasMovingEvent σ p a := by
 obtain ⟨y, g, t, k⟩ := h.generic.fold _ m d
 obtain ⟨c, u, v, d, r, Qf⟩ := exists_foldBranches (h.locallyImplicit _ m) m d y g
 let K := (σ p).fiber a \ {b}
 obtain ⟨⟨n, x⟩, f, nf⟩ := exists_localBranches h (K := K) sdiff_subset (k.mono sdiff_subset)
     (fun i e => t _ e.1 e.2)
 have b₀ := Qf.branches.self_of_nhds
 obtain ⟨i, l⟩ := eventually_inGap nf (v := u) (w := v) b₀.1 b₀.2.1
    (congrArg Prod.fst (b₀.2.2.2.1 Qf.corner.symm).1) (by
       rw [Qf.root]; intro z s w; exact s.2 (k s.1 m w))
 let F z j := f j z
 let U z := insertPair i (F z) (u z) (v z)

 have C := h.upperCompact.throughOn
    (fun z x => x ∈ range (F z) ∨ (d*c z.1 ≤ d*z.2 ∧ (x = u z ∨ x = v z))) (by
      intro w e; by_cases j : w = b
      · subst w;exact Qf.covers.mono fun _ i y => Or.inr ⟨(i y).1, (i y).2.imp Eq.symm Eq.symm⟩
      exact (nf.covers w ⟨e, j⟩).mono fun _ i y => Or.inl (i y))
 have facts : ∀ᶠ z in 𝓝 (p, a),
    (∀j, ContinuousAt (fun q => F q j) z) ∧
    (∀j, ContinuousAt (fun q => U q j) z) ∧
    (d*z.2 < d*c z.1→OrderedFiber (σ z.1).curve z.2 ⟨n, x⟩ (F z)) ∧
    (d*c z.1 < d*z.2→OrderedFiber (σ z.1).curve z.2 (insertDirections i x r (!r)) (U z)) ∧
    (z.2 = c z.1→
        EventLimits (σ z.1) z.2 (cupStep i x r) (F z) (U z) ∧
        EventLimits (σ z.1) z.2 (capStep i x r) (U z) (F z)):=by
   filter_upwards [C, l, Qf.branches, nf.orderedBranches] with z C l N q
   have sub : (σ z.1).fiber z.2 ⊆ range (U z) := fun w y =>
      mem_insertPair.mpr (Or.elim (C w y)
        (fun p => Or.inr (.inr p)) (fun p => p.2.imp_right .inl))

   have cov (a : d*c z.1 ≤ d*z.2) :
         (σ z.1).fiber z.2 = range (U z) := by
     refine le_antisymm sub ?_
     intro w s
     rcases mem_insertPair.mp s with t|t|⟨j,rfl⟩
     exacts [t ▸ (N.2.2.1 a).1, t ▸ (N.2.2.1 a).2, q.mem_fiber j]
   refine ⟨q.cont, continuous_insertPair _ q.cont N.1 N.2.1,
       fun a => ⟨le_antisymm (fun y w => (C _ w).resolve_right (fun b => a.not_ge b.1))
               (range_subset_iff.mpr q.mem_fiber), q.y, q.reg⟩,
       fun a => orderedFiber_insertPair (cov a.le) q.y q.reg l.1 l.2 (N.2.2.2.2 a), ?_⟩
   intro e
   obtain ⟨g, b⟩ := N.2.2.2.1 e
   have y' : U z = insertPair i (F z) (u z) (u z) := congrArg (insertPair i (F z) (u z)) g.symm
   rw [y']
   exact fold_step x r _ _ l.1 q.y (cov (e ▸ le_rfl) |>.trans (congrArg range y')) b

 rcases lt_or_gt_of_ne Qf.nonzero with t|t
 · exact ⟨_, _, _, capStep i x r, U, F, Qf.corner, Qf.cont, facts.mono (fun _ k =>
      ⟨k.2.1, k.1, fun e => k.2.2.2.1 (mul_lt_mul_of_neg_left e t),
        fun e => k.2.2.1 (mul_lt_mul_of_neg_left e t), fun e => (k.2.2.2.2 e).2⟩)⟩
 exact ⟨_, _, _, cupStep i x r, F, U, Qf.corner, Qf.cont, facts.mono (fun _ k =>
     ⟨k.1, k.2.1, fun e => k.2.2.1 (mul_lt_mul_of_pos_left e t),
        fun e => k.2.2.2.1 (mul_lt_mul_of_pos_left e t), fun e => (k.2.2.2.2 e).1⟩)⟩

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section

open scoped ContDiff _root_.Topology Classical
open Set Filter

open FramedCurve Lee.Diagram
variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
 {σ : J→FramedCurve} {p : J} {a : ℝ} {A B : OrientedBoundary}

variable {n : ℕ}

def crossingStep (i : Position n) (e : Bool) (x : Orientations n) (r s : Bool) :=
  Step.cross i e _ _ (insertPair_swap _ x r s)

lemma crossing_step (i : Position n) (e : Bool) (x : Orientations n) (r s : Bool)
   {u v : TransversePlane} {f} {L : FramedCurve}
   (eq : L.fiber a = range (insertPair i f u v))
   (y : StrictMono (fun j => (f j).1))
   (o : InGap i f u) (p : InGap i f v)
   (k : u.1 = v.1 ∧ u ≠ v ∧ decide (u.2 < v.2) = e) :
    EventLimits L a (crossingStep i e x r s)
       (insertPair i f u v) (insertPair i f v u) := by
 have in_ j : insertPair i f u v j ∈ L.fiber a := eq ▸ mem_range_self _
 have u₀ : u ∈ L.fiber a := (insertPair_upper i f u v) ▸ in_ _
 have v₀ : v ∈ L.fiber a := (insertPair_lower i f u v) ▸ in_ _
 have g := insertPair_swap i f u v
 refine ⟨in_, fun j => (congrFun g j) ▸ in_ _,
    fun h => k.2.1 ((regularFiber_params h).2 u₀ v₀ k.1), ?_⟩
 intro l t z d₁ d₂
 refine ⟨d₁ ▸ eq,?_,fun j=> by rw [d₁,d₂,g];rfl,
      by rw [d₁,insertPair_upper,insertPair_lower];exact k.1,
      by rw [d₁,insertPair_upper,insertPair_lower];exact k.2.2⟩

 rw [d₁]
 intro j w e
 have b {j w} (l : j < w) (e : insertPair i f u v j = insertPair i f u v w) : False := by
    obtain ⟨rfl, rfl⟩ := insertPair_mono y o p j w l (e ▸ lt_irrefl _)
    rw [insertPair_upper, insertPair_lower] at e; exact k.2.1 e
 exact Classical.byContradiction fun d => (lt_or_gt_of_ne d).elim (fun g => b g e)
   (fun g => b g e.symm)

set_option maxHeartbeats 400000 in
lemma GenericFiberAt.tie_aux (h : GenericFiberAt σ p a) (l : transverse (σ p) a)
   {b d} (m : b ∈ (σ p).fiber a) (t : d ∈ (σ p).fiber a) (j : b ≠ d)
    (o : b.1 = d.1) (f : (σ p).slope (a, d) < (σ p).slope (a, b)) :
   HasMovingEvent σ p a := by
 obtain ⟨u, g⟩ := regular_chart (h.locallyImplicit _ m) m (l _ m)
 obtain ⟨v, k⟩ := regular_chart (h.locallyImplicit _ t) t (l _ t)
 obtain ⟨c, e, f'⟩ := exists_crossing_branches g k o j f
 let K : Set TransversePlane := ((σ p).fiber a \ {b}) \ {d}
 have s : K ⊆ _ := Subset.trans sdiff_subset sdiff_subset
 have y {x} (a₀ : x ∈ K) : ∀u ∈ (σ p).fiber a, u ≠ x → u.1 ≠ x.1 :=
   (h.generic.crossing _ _ m t j o).2 x a₀.1.1 a₀.1.2 a₀.2

 obtain ⟨⟨n, x⟩, w, q⟩ := exists_localBranches h s
    (fun _ a _ b t => Classical.byContradiction fun e => y b _ (s a) e t)
    (fun _ y => l _ (s y))
 obtain ⟨i, r⟩ := eventually_inGap q g.chart_cOne.continuousAt k.chart_cOne.continuousAt
    (by rw [g.root, k.root];exact o)
    (fun _ e => g.root ▸ (Ne.symm (y e b m (Ne.symm e.1.2))))
 let F z j := w j z
 let U z := insertPair i (F z) (u z) (v z)
 let V z := insertPair i (F z) (v z) (u z)
 have C := h.upperCompact.throughOn (fun z y => y ∈ range (U z)) (by
   intro w a
   by_cases l : w = b
   · subst w; exact g.unique.mono fun _ t x => mem_insertPair.mpr (.inl (t x).symm)
   by_cases l' : w = d
   · subst w; exact k.unique.mono fun _ t x => mem_insertPair.mpr (.inr (.inl (t x).symm))
   exact (q.covers w ⟨⟨a, l⟩, l'⟩).mono fun _ t x => mem_insertPair.mpr (.inr (.inr (t x))))
 refine ⟨_, _, _, crossingStep i e x (decide (0 < vx ((σ p).conormal (a, b))))
     (decide (0 < vx ((σ p).conormal (a, d)))),
     U, V, f'.corner, f'.cont, ?_⟩

 filter_upwards [C, r, g.mem_and_direction, k.mem_and_direction, g.chart_cOne.eventually
     (by decide),
    k.chart_cOne.eventually (by decide),q.orderedBranches,f'.order] with z C r m a b d j f
 have U' : (σ z.1).fiber z.2 = range (U z) :=
    le_antisymm C fun t w => ((mem_insertPair.mp w).elim
        (fun e => e.symm ▸ m.1) (fun p => p.elim (fun e => e.symm ▸ a.1)
        (fun q => range_subset_iff.mpr j.mem_fiber q)))
 have V' : (σ z.1).fiber z.2 = range (V z) := by
    rw [U'];ext;unfold U V;rw [mem_insertPair, mem_insertPair];tauto
 exact ⟨continuous_insertPair _ j.cont b.continuousAt d.continuousAt,
        continuous_insertPair _ j.cont d.continuousAt b.continuousAt,
        fun y => orderedFiber_insertPair U' j.y j.reg r.1 r.2 ⟨f.1 y, m.2, a.2⟩,
        fun y => orderedFiber_insertPair V' j.y j.reg r.2 r.1 ⟨f.2.2 y, a.2, m.2⟩,
        fun y => crossing_step i _ _ _ _ U' j.y r.1 r.2 (f.2.1 y)⟩

theorem GenericFiberAt.generic_event (h : GenericFiberAt σ p a) :
    LocalStability (curves σ) p a := by
 by_cases k : transverse (σ p) a
 · by_cases x : separated (σ p) a
   · obtain ⟨_, _, e⟩ := h.regular_branches k x
     exact e.localStability
   apply HasMovingEvent.localStability
   unfold separated InjOn at x
   push Not at x
   obtain ⟨b, m, d, t, o, j⟩ := x
   rcases lt_or_gt_of_ne (h.generic.crossing _ _ m t j o).1 with q|q
   exacts [h.tie_aux k t m j.symm o.symm q, h.tie_aux k m t j o q]
 unfold transverse at k
 push Not at k
 obtain ⟨b, m, d⟩ := k
 exact HasMovingEvent.localStability (h.fold_event m d)

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section

open scoped ContDiff _root_.Topology Classical
open Set Filter

abbrev SpaceTime := ℝ × Space

abbrev SurfaceColoring := SpaceTime → Bool

abbrev SurfaceFrame := SpaceTime →L[ℝ] TransversePlane

structure FramedSurface where
 support : Set SpaceTime
 conormal : SpaceTime→SurfaceFrame

namespace FramedSurface
variable (W : FramedSurface) (a b l r t x : ℝ)

def slice (W : FramedSurface) (t : ℝ) : FramedCurve where
 support:= {v|(t,v)∈W.support}
 conormal v := W.conormal (t, v) ∘L .inr ℝ ℝ Space

def slab (W:FramedSurface) (a b:ℝ) :Set SpaceTime:= {u | u.1∈Icc a b ∧ u∈W.support}

def rectangle (W:FramedSurface) (a b l r:ℝ) :Set SpaceTime:= W.slab a b ∩ {u|u.2.1 ∈ Icc l r}

abbrev fiber (W : FramedSurface) (t x : ℝ) : Set TransversePlane := (W.slice t).fiber x

def genericOn (W : FramedSurface) (t l r : ℝ) := ∀ x ∈ Icc l r, (W.slice t).GenericAt x

def regularSide (W : FramedSurface) (a b x : ℝ) := ∀t ∈ Icc a b, RegularFiber (W.slice t).curve x

end FramedSurface

variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
  (σ : J→FramedSurface)

def locallyImplicitSurface (p : J) (u : SpaceTime) :=
  ∃ f : J×SpaceTime → TransversePlane, SmoothNear f (p, u) ∧
   (∀ᶠ z in 𝓝 (p, u), z.2 ∈ (σ z.1).support ↔ f z = 0) ∧
   ∀ᶠ z in 𝓝 (p, u), z.2 ∈ (σ z.1).support → fiberDeriv f z = (σ z.1).conormal z.2

def framedSlices : J × ℝ → FramedCurve := fun q => (σ q.1).slice q.2

structure RegularSlice (σ : J→FramedSurface) (p : J) (t : ℝ) : Prop where
 upperCompact : UpperCompactAt (fun q => (framedSlices σ q).support) (p, t)
 rank (v : Space) (e : (t, v) ∈ (σ p).support) : Function.Surjective ((σ p).conormal (t, v))
 implicitSurface (v : Space) (e : (t, v) ∈ (σ p).support) : locallyImplicitSurface σ p (t, v)

abbrev RegularSlab (σ : J→FramedSurface) (p : J) (a b : ℝ) := ∀t ∈ Icc a b, RegularSlice σ p t

section
omit [FiniteDimensional ℝ J]
variable {σ} {p : J} {a b l r t : ℝ}

lemma RegularSlab.compact_slab (s : RegularSlab σ p a b) :
    UpperCompactAt (fun y => (σ y).slab a b) p :=
  UpperCompactAt.around isCompact_Icc fun _ w => (s _ w).upperCompact

lemma RegularSlab.compact_rectangle (s : RegularSlab σ p a b) :
     UpperCompactAt (fun y => (σ y).rectangle a b l r) p :=
 s.compact_slab.inter {q|q.2.2.1 ∈ Icc l r} (isClosed_Icc.preimage continuous_snd.snd.fst)

lemma RegularSlice.upperCompactFiber (s : RegularSlice σ p t) (x) :
    UpperCompactFiberAt (framedSlices σ) (p, t) x := by
 have e : (fun q => ((framedSlices σ) q.1).fiber q.2) =
     fun q:(J×ℝ)×ℝ=>Prod.snd '' {v∈(framedSlices σ q.1).support| q.2=v.1} := by
   funext q
   ext u
   exact ⟨fun j => ⟨_, ⟨j, rfl⟩, rfl⟩, by rintro ⟨⟨w, y⟩, ⟨v, rfl⟩, rfl⟩;exact v⟩
 unfold UpperCompactFiberAt;rw [e]
 exact UpperCompactAt.image _ continuous_snd (UpperCompactAt.inter
    (s.upperCompact.back (d := ((p, t), x)) Prod.fst continuousAt_fst)
    {q:((J×ℝ)×ℝ)×Space| q.1.2=q.2.1} (isClosed_eq continuous_fst.snd continuous_snd.fst))

lemma RegularSlice.genericFiberAt (s : RegularSlice σ p t) (x)
    (h : FramedCurve.GenericAt ((σ p).slice t) x) :
    GenericFiberAt (framedSlices σ) (p, t) x where
  generic := h
  upperCompact := s.upperCompactFiber x
  locallyImplicit v j := by
    obtain ⟨f, c, u, y⟩ := s.implicitSurface _ j
    let k : (J × ℝ) × Space → J × SpaceTime := fun z => (z.1.1, z.1.2, z.2)
    have d : ContDiff ℝ ∞ k := contDiff_fst.fst.prodMk (contDiff_fst.snd.prodMk contDiff_snd)
    have e : Tendsto k (𝓝 ((p, t), x, v)) (𝓝 (p, t, x, v)) := d.continuous.continuousAt
    refine ⟨f ∘ k, (e.eventually c).mono fun _ h => h.comp _ d.contDiffAt, e.eventually u, ?_⟩
    filter_upwards [e.eventually y, e.eventually c] with z h b a
    have g := hasFiberDeriv (b.differentiableAt (by simp))
    rw [h a] at g
    exact (g.comp z.2 ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))).fderiv

end

variable {σ} {p : J} {a b t x : ℝ}
open Lee.Diagram

lemma RegularSlice.exists_stableGraphs (h : RegularSlice σ p t)
    (c : RegularFiber ((σ p).slice t).curve x) :
      ∃ A v, StableGraphs (framedSlices σ) (p, t) x A v := by
 have ⟨d, e⟩ := regularFiber_params c
 exact (h.genericFiberAt x (FramedCurve.generic_of_regular _ _ d e)).regular_branches d e

lemma RegularSlice.continuousAt_orderedPoint {A : OrientedBoundary} (h : RegularSlice σ p t) {v}
   (c : OrderedFiber ((σ p).slice t).curve x A v) :
  ∀ᶠ z in 𝓝 (p, t), OrderedFiber ((σ z.1).slice z.2).curve x A
    (orderedPoint ((σ z.1).slice z.2).curve x A) ∧
       ∀i, ContinuousAt (fun y : J×ℝ => orderedPoint ((σ y.1).slice y.2).curve x A i) z := by
 obtain ⟨B, w, n⟩ := h.exists_stableGraphs ⟨_, _, c⟩
 cases c.boundary_eq n.eventually_sorted.self_of_nhds.1
 have e := (continuousAt_id.prodMk (continuousAt_const (y := x)) |>.eventually n.eventually_sorted)
 filter_upwards [e.eventually_nhds] with z d
 have l := d.self_of_nhds
 exact ⟨l.1.orderedPoint_eq ▸ l.1, fun i =>
    ((l.2 i).comp (f := fun y => (y, x)) (continuousAt_id.prodMk continuousAt_const)).congr_of_eventuallyEq
       (d.mono fun _ h => congrFun h.1.orderedPoint_eq i)⟩

section

variable {Y : Type} [TopologicalSpace Y] {I : Set Y}

lemma locally_constant {Z : Type} (g : Y→Z)
 (h : ∀y ∈ I, g =ᶠ[𝓝 y] fun _ => g y) (c : IsPreconnected I)
 {m n : Y} (a : m ∈ I) (b : n ∈ I) : g m = g n := by
 let : TopologicalSpace Z := ⊥
 have : DiscreteTopology Z := ⟨rfl⟩
 exact c.constant (f := g) (fun y d =>
   (continuousAt_const.congr_of_eventuallyEq (h y d)).continuousWithinAt) a b

end

def boundaryPoint (W : FramedSurface) (x : ℝ) (A : OrientedBoundary) : ℝ→ Fin A.n→TransversePlane :=
  fun t => orderedPoint (W.slice t).curve x A

structure BoundaryStrands (W : FramedSurface) (a b x : ℝ) (A : OrientedBoundary) : Prop where
 all (t : ℝ) (h : t ∈ Icc a b) : OrderedFiber (W.slice t).curve x A (boundaryPoint W x A t)
 cont (i : Fin A.n) : ContinuousOn (fun t => boundaryPoint W x A t i) (Icc a b)

lemma RegularSlab.exists_boundaryStrands (h : RegularSlab σ p a b) (d : a ≤ b)
     (k : (σ p).regularSide a b x) : ∃A, ∀ᶠ q in 𝓝 p, BoundaryStrands (σ q) a b x A := by
 obtain ⟨A, I⟩ := k _ (left_mem_Icc.mpr d)
 choose B w l using k
 let f : ℝ→Bool := fun t => decide (∃v, OrderedFiber ((σ p).slice t).curve x A v)
 have b' : ∀t ∈ Icc a b, f =ᶠ[𝓝 t] fun _ => f t := by
   intro t m
   have s : ∀z : ℝ, ∀ {w}, OrderedFiber ((σ p).slice z).curve x (B t m) w →
             f z = decide (A = B t m) := by
     intro z w s
     unfold f; simp; exact ⟨by rintro ⟨_, k⟩; exact k.boundary_eq s, fun e => e.symm ▸ ⟨_, s⟩⟩
   exact ((continuousAt_const.prodMk continuousAt_id).eventually
      ((h _ m).continuousAt_orderedPoint (l t m))).mono fun z g => (s z g.1).trans (s t (l _ m)).symm

 have c : ∀t ∈ Icc a b, ∃v, OrderedFiber ((σ p).slice t).curve x A v := by
    intro t e
    exact of_decide_eq_true ((locally_constant f b' isPreconnected_Icc e (left_mem_Icc.mpr d)).trans
      (decide_eq_true I))

 have e :=
   UpperCompactAt.near_uniform (p := p) (P := fun q z => OrderedFiber ((σ q).slice z).curve x A
       (boundaryPoint (σ q) x A z) ∧
       ∀i, ContinuousAt (fun y : J×ℝ => boundaryPoint (σ y.1) x A y.2 i) (q, z))
       isCompact_Icc fun t m => (h _ m).continuousAt_orderedPoint (c t m).choose_spec
 exact ⟨_, e.mono fun q l =>
      ⟨fun _ m => (l _ m).1, fun _ _ m => (((l _ m).2 _).comp
        (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt⟩⟩

variable {W : FramedSurface} {A : OrientedBoundary}

lemma BoundaryStrands.order_invariant (s : BoundaryStrands W a b x A) {h : ℝ}
    (j : ∀t ∈ Icc a b, DistinctDepth (W.slice t).curve h x) (d : a ≤ b)
    {m : Permutation A.n} (k : DepthOrder (W.slice a).curve h x (A := A) m) :
        DepthOrder (W.slice b).curve h x (A := A) m := by
 intro i l
 rw [←k i l]
 by_contra u
 let c := fun i z => shearedDepth h (boundaryPoint W x A z i)
 obtain ⟨t, e, y⟩ := intermediate_value_uIcc
    (uIcc_of_le d ▸ (((continuous_shearedDepth h).comp_continuousOn (s.cont i)).sub
      ((continuous_shearedDepth h).comp_continuousOn (s.cont l))))
      (mem_uIcc (a := (0 : ℝ))|>.mpr (by
         change ¬(c i b < c l b ↔ c i a < c l a) at u
         change c i a-c l a ≤ 0 ∧ 0 ≤ c i b-c l b ∨ c i b-c l b ≤ 0 ∧ 0 ≤ c i a-c l a
         push Not at u; grind))
 have g := s.all _ (uIcc_of_le d ▸ e)
 have f := j _ (uIcc_of_le d ▸ e) (g.mem _) (g.mem _) (sub_eq_zero.mp y)
 exact u (by simp [g.strictMono_y.injective (congrArg Prod.fst f)])

end

end OAI.Geometry.Skein.Projection
