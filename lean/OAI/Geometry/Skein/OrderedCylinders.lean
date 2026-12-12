import OAI.Geometry.Skein.Cylinder.Reconstruction

/-!
An ordered stack of cylinders determines a glued field by restriction to its intervals and gaps.
Reindexing and concatenation preserve this description.
-/

/-! Vertical operations with exact matching (including phases). -/

namespace OAI.Geometry.Skein.Cylinder

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open TangleCategory EnhancedSewing FramedFamily PhasedTangle

open CylinderReparam LittleDisks

variable {h : PhaseMode} {ι : Type} {Y : Manifold.Collars.OrientedManifold 2}

abbrev ExactComposableAlong (a : ι → Cylinder.Boundary h Y) :=
  ComposableAlong (fun i => (a i).src) (fun i => (a i).tgt)

structure OrderedStack (a : ι → Cylinder.Boundary h Y) (b : Cylinder.Boundary h Y) (l : List ι)
    (g : ι → Interval) : Prop where
  full : ∀ i, i ∈ l
  order : l.Pairwise fun i j => (g i).hi ≤ (g j).lo
  matchesEnds : ExactComposableAlong a b.src l b.tgt

abbrev ramp (Y : Manifold.Collars.OrientedManifold 2) (g : Interval) : Rect Y Y := ⟨.refl _, g⟩

abbrev stackMarks (a : ι → Cylinder.Boundary h Y) (b : Cylinder.Boundary h Y)
    (g : ι → Interval) (u : ι → Field (infiniteCylinder Y)) :=
  glueMarks a b (ramp Y ∘ g) 0 u

theorem ramp_push (g : Interval) (p : Field (infiniteCylinder Y)) :
    (ramp Y g).push p = g.pushMark p := rfl

private def rescale (g : Interval) : (infiniteCylinder Y).X → (infiniteCylinder Y).X :=
  Prod.map id g.toHomothety⁻¹.f

theorem ConstantEnds.reparam_west {e : Cylinder.Boundary h Y} {u : Field (infiniteCylinder Y)}
    {d : ℝ}
    (hu : ConstantEnds e u d) {g : Interval} {z} (hz : g.toHomothety⁻¹.f z.2 ≤ -d) :
    g.pushMark u z = e.sourceMark z := by
  rw [Boundary.sourceMark, constantInTime, ← Interval.pushMark_pick g, Interval.pushMark_def,
      Interval.pushMark_def]
  exact pull_mono ((hu.west (Cylinder.rescale g z) hz).trans (congrFun (gaugePull_one ..) _))

theorem ConstantEnds.reparam_east {e : Cylinder.Boundary h Y} {u : Field (infiniteCylinder Y)}
    {d : ℝ}
    (hu : ConstantEnds e u d) {g : Interval} {z} (hz : d ≤ g.toHomothety⁻¹.f z.2) :
    g.pushMark u z = e.targetMark z := by
  rw [Boundary.targetMark, constantInTime, ← Interval.pushMark_pick g, Interval.pushMark_def,
      Interval.pushMark_def]
  exact pull_mono ((hu.east (Cylinder.rescale g z) hz).trans (congrFun (gaugePull_one ..) _))

namespace OrderedStack

variable {a : ι → Cylinder.Boundary h Y} {b : Cylinder.Boundary h Y} {l : List ι} {g : ι → Interval}

theorem forget (m : OrderedStack a b l g) :
    OrderedStack (fun i => (a i).forget) b.forget l g :=
  ⟨m.full, m.order, by
    simpa only [List.map_id] using!
      m.matchesEnds.map (s' := fun i => (a i).forget.src)
        (t' := fun i => (a i).forget.tgt) PhasedTangle.Boundary.forget id
        (fun _ _ => rfl) (fun _ _ => rfl)⟩

theorem nodup (m : OrderedStack a b l g) : l.Nodup :=
  m.order.imp (fun {i j} h => by rintro rfl; exact (g i).lo_lt_hi.not_ge h)

theorem pivot (m : OrderedStack a b l g) (i) : ∃ s t, l = s ++ i :: t :=
  List.append_of_mem (m.full i)

theorem split (m : OrderedStack a b l g) {s t i} (h : l = s ++ i :: t) :
    ExactComposableAlong a b.src s (a i).src ∧ ExactComposableAlong a (a i).tgt t b.tgt := by
  subst l
  obtain ⟨_, L, rfl, R⟩ := ComposableAlong.append_iff.mp m.matchesEnds
  exact ⟨L, R⟩

theorem ordered (m : OrderedStack a b l g) {s t i} (h : l = s ++ i :: t) :
    (∀ j ∈ s, (g j).hi ≤ (g i).lo) ∧ (∀ j ∈ t, (g i).hi ≤ (g j).lo) := by
  subst l
  obtain ⟨_, R, e⟩ := List.pairwise_append.mp m.order
  exact ⟨fun j hj => e j hj _ List.mem_cons_self, (List.pairwise_cons.mp R).1⟩

theorem bg (m : OrderedStack a b l g) (i) : (a i).src.phases = b.src.phases := by
  obtain ⟨s, t, h⟩ := m.pivot i
  suffices ∀ p q s, ExactComposableAlong a p s q → q.phases = p.phases from this _ _ _ (m.split h).1
  intro p q s
  induction s generalizing p with
  | nil => intro h; exact congrArg Boundary.phases (Eq.symm h)
  | cons j s ih =>
    rintro ⟨rfl, h⟩
    exact (ih _ h).trans (a j).same

theorem disjoint_images (m : OrderedStack a b l g) :
    Pairwise fun i j =>
      Disjoint (range (ramp Y (g i)).placement.f) (range (ramp Y (g j)).placement.f) := by
  intro i j hij
  refine disjoint_left.mpr ?_
  have bounds k (z : (cylinder Y).X) (hz : z ∈ range (ramp Y (g k)).placement.f) :
      (g k).lo < z.2.val ∧ z.2.val < (g k).hi := by
    obtain ⟨w, rfl⟩ := hz
    exact ⟨(g k).mono w.2.property.1, (g k).mono w.2.property.2⟩
  intro z hi hj
  obtain ⟨s, t, h⟩ := m.pivot i
  obtain ⟨L, R⟩ := m.ordered h
  have hm := m.full j
  rw [h, List.mem_append, List.mem_cons] at hm
  rcases hm with h | (h | h)
  · exact (bounds i _ hi).1.not_ge ((bounds j _ hj).2.le.trans (L _ h))
  · exact hij h.symm
  · exact (bounds j _ hj).1.not_ge ((bounds i _ hi).2.le.trans (R _ h))

private theorem tail_sum {p q : Endpoint h Y} {s : List ι}
    (w : ExactComposableAlong a p s q) {v : ι → Field (infiniteCylinder Y)} {z}
    (hv : ∀ i ∈ s, v i z = (a i).targetMark z) :
    constantInTime p.field z + (s.map fun i => v i z - (a i).sourceMark z).sum =
      constantInTime q.field z := by
  induction s generalizing p with
  | nil =>
    change p = q at w
    rw [w, List.map_nil, List.sum_nil, add_zero]
  | cons i s ih =>
    obtain ⟨rfl, w⟩ := w
    rw [List.map_cons, List.sum_cons, hv _ List.mem_cons_self, ← add_assoc]
    have : constantInTime (a i).src.field z + ((a i).targetMark z - (a i).sourceMark z) =
        constantInTime (a i).tgt.field z := add_sub_cancel ..
    rw [this]
    exact ih w (fun _ hj => hv _ (List.mem_cons_of_mem _ hj))

private theorem head_sum {t : List ι} {v : ι → Field (infiniteCylinder Y)} {z}
    (hv : ∀ i ∈ t, v i z = (a i).sourceMark z) :
    (t.map fun i => v i z - (a i).sourceMark z).sum = 0 := by
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  rw [hv _ hi, sub_self]

variable [Finite ι]

theorem fold_list (m : OrderedStack a b l g) (u) (z) :
    stackMarks a b g u z =
      b.sourceMark z + (l.map fun i => (g i).pushMark (u i) z - (a i).sourceMark z).sum := by
  classical
  let := Fintype.ofFinite ι
  have e : l.toFinset = Finset.univ :=
    Finset.eq_univ_of_forall (fun i => List.mem_toFinset.mpr (m.full i))
  rw [stackMarks, glueMarks, zero_add, finsum_eq_sum_of_fintype, Pi.add_apply, Finset.sum_apply,
    ← List.sum_toFinset _ m.nodup, e]
  apply congrArg (b.sourceMark z + ·)
  refine Finset.sum_congr rfl (fun i _ => ?_)
  change (g i).pushMark (u i - pull _ _ _) z = _
  rw [map_sub, Interval.pushMark_pick]
  rfl

theorem active (m : OrderedStack a b l g) {s t i} (h : l = s ++ i :: t)
    {u : ι → Field (infiniteCylinder Y)} {z}
    (L : ∀ j ∈ s, (g j).pushMark (u j) z = (a j).targetMark z)
    (R : ∀ j ∈ t, (g j).pushMark (u j) z = (a j).sourceMark z) :
    stackMarks a b g u z = (g i).pushMark (u i) z := by
  let v := fun j => (g j).pushMark (u j)
  rw [m.fold_list, h, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
    head_sum (v := v) R, add_zero, ← add_assoc]
  exact (congrArg (· + (v i z - (a i).sourceMark z))
    (OrderedStack.tail_sum (m.split h).1 (v := v) L)).trans (add_sub_cancel ..)

theorem gap (m : OrderedStack a b l g) {s t} (h : l = s ++ t)
    {p} (walk : ExactComposableAlong a b.src s p)
    {u : ι → Field (infiniteCylinder Y)} {z}
    (L : ∀ j ∈ s, (g j).pushMark (u j) z = (a j).targetMark z)
    (R : ∀ j ∈ t, (g j).pushMark (u j) z = (a j).sourceMark z) :
    stackMarks a b g u z = constantInTime p.field z := by
  let v := fun j => (g j).pushMark (u j)
  rw [m.fold_list, h, List.map_append, List.sum_append,
    head_sum (v := v) R, add_zero]
  exact OrderedStack.tail_sum walk (v := v) L

theorem first (m : OrderedStack a b l g)
    {u : ι → Field (infiniteCylinder Y)} {z}
    (R : ∀ j, (g j).pushMark (u j) z = (a j).sourceMark z) :
    stackMarks a b g u z = b.sourceMark z :=
  m.gap (s := []) rfl (ComposableAlong.nil _) (fun _ hh => by cases hh) (fun j _ => R j)

theorem last (m : OrderedStack a b l g)
    {u : ι → Field (infiniteCylinder Y)} {z}
    (L : ∀ j, (g j).pushMark (u j) z = (a j).targetMark z) :
    stackMarks a b g u z = b.targetMark z :=
  m.gap (List.append_nil l).symm m.matchesEnds (fun j _ => L j) (fun _ hh => by cases hh)

variable {u : ι → Field (infiniteCylinder Y)}

theorem gap_at (m : OrderedStack a b l g) {s t} (e : l = s ++ t)
    {p} (walk : ExactComposableAlong a b.src s p)
    (hu : ∀ i, FixedEnds (a i) (u i)) {z : (infiniteCylinder Y).X}
    (L : ∀ j ∈ s, (g j).hi ≤ z.2)
    (R : ∀ j ∈ t, z.2 ≤ (g j).lo) :
    stackMarks a b g u z = constantInTime p.field z :=
  m.gap e walk
    (fun j hj => (hu j).reparam_east (((g j).high _).mpr (L j hj)))
    (fun j hj => (hu j).reparam_west (((g j).low _).mpr (R j hj)))

theorem on_slot (m : OrderedStack a b l g) (hu : ∀ i, FixedEnds (a i) (u i))
    (i : ι) {z : (infiniteCylinder Y).X} (h : z.2 ∈ Icc (g i).lo (g i).hi) :
    stackMarks a b g u z = (g i).pushMark (u i) z := by
  obtain ⟨_, _, e⟩ := m.pivot i
  obtain ⟨L, R⟩ := m.ordered e
  exact m.active e
    (fun j hj => (hu j).reparam_east (((g j).high _).mpr ((L j hj).trans h.1)))
    (fun j hj => (hu j).reparam_west (((g j).low _).mpr (h.2.trans (R j hj))))

theorem fixedEnds (m : OrderedStack a b l g) (hu : ∀ i, FixedEnds (a i) (u i)) :
    FixedEnds b (stackMarks a b g u) where
  west z hz := by
    rw [gaugePull_one]
    exact m.first (fun j => (hu j).reparam_west (((g j).low _).mpr (hz.trans (g j).neg_one_le_lo)))
  east z hz := by
    rw [gaugePull_one]
    exact m.last (fun j => (hu j).reparam_east (((g j).high _).mpr ((g j).hi_le_one.trans hz)))

theorem read (m : OrderedStack a b l g) (hu : ∀ i, FixedEnds (a i) (u i)) (i) :
    gaugePull (cylinder Y) (ramp Y (g i)).placement.f 1 (restrictBand (stackMarks a b g u)) =
      restrictBand (u i) := by
  rw [gaugePull_one, pick_rect]
  funext z
  refine pull_mono ?_
  have hx := z.2.property
  exact (pull_mono (f := (ramp Y (g i)).post.f) (m.on_slot hu i (z := (ramp Y (g i)).post.f
          (bandIncl z))
    ⟨(g i).mono.monotone hx.1.le, (g i).mono.monotone hx.2.le⟩)).trans
    (congrFun ((ramp Y (g i)).post.pull_push (u i)) (bandIncl z))

omit [Finite ι] in
private theorem exists_interval_or_past {x : ℝ} {s : List ι}
    (ho : s.Pairwise fun i j => (g i).hi ≤ (g j).lo) :
    (∀ j ∈ s, (g j).hi ≤ x) ∨
      ∃ l i t, s = l ++ i :: t ∧
        (∀ j ∈ l, (g j).hi ≤ x) ∧ (∀ j ∈ t, x ≤ (g j).lo) := by
  induction s with
  | nil => exact .inl (by simp)
  | cons i s ih =>
    obtain ⟨H, ho⟩ := List.pairwise_cons.mp ho
    rcases le_total x (g i).hi with h | h
    · exact .inr ⟨[], i, s, rfl, by simp, fun j hj => h.trans (H j hj)⟩
    rcases ih ho with L | ⟨l,k,t,rfl,L,R⟩
    · left; simp only [List.mem_cons, forall_eq_or_imp]; exact ⟨h, L⟩
    · right
      refine ⟨i :: l, k, t, rfl, ?_, R⟩
      simp only [List.mem_cons, forall_eq_or_imp]; exact ⟨h, L⟩

end OrderedStack

variable {k : ℕ} {P : OpenManifold k} {s : Set P.X}

theorem HeightFamily.ramp {g : P.X → Interval} (hg : HeightFamily P s g) :
    RectFamily P s (fun p => ramp Y (g p)) :=
  ⟨.const _, hg⟩

private theorem reparam_time {g : P.X → Interval} (hg : HeightFamily P s g)
    (z : P.X × (infiniteCylinder Y).X) (hz : z.1 ∈ s) :
    ContinuousWithinAt (fun w : P.X × (infiniteCylinder Y).X => (g w.1).toHomothety⁻¹.f w.2.2)
      (Prod.fst ⁻¹' s) z := by
  have hm : z ∈ Prod.fst ⁻¹' s := hz
  have t := ((hg z.1 hz).inv hz).comp (A := P.prod (infiniteCylinder Y))
    (a := z) (t := Prod.fst ⁻¹' s) smoothAt_fst.smoothGermWithin hm self_mem_nhdsWithin
  have t' : SmoothGermWithin (P.prod (infiniteCylinder Y)) straightR (fun w => w.2.2)
      (Prod.fst ⁻¹' s) z := smoothAt_snd.snd.smoothGermWithin
  exact (t.f t').continuous hm

section Single

variable {g : P.X → Interval}
variable {a : P.X → Cylinder.Boundary h Y} {x : ∀ p, ExtendedDecoration (a p)}
variable {z : P.X × (infiniteCylinder Y).X}

private theorem reparam_west (hg : HeightFamily P s g) (hx : ExtendedDecorationFamily P s x)
    (hz : z.1 ∈ s) (h : z.2.2 ≤ (g z.1).lo) :
    ∀ᶠ w in fiberNhds s z, (g w.1).pushMark (x w.1).field w.2 = (a w.1).sourceMark w.2 := by
  obtain ⟨d, _, hd, H⟩ := hx.constantEnds
  have e := (((g z.1).low _).mpr h).trans_lt (neg_lt_neg hd)
  filter_upwards [self_mem_nhdsWithin,
    (reparam_time hg z hz).tendsto.eventually (gt_mem_nhds e)] with w hw he
  exact (H _ hw).reparam_west he.le

private theorem reparam_east (hg : HeightFamily P s g) (hx : ExtendedDecorationFamily P s x)
    (hz : z.1 ∈ s) (h : (g z.1).hi ≤ z.2.2) :
    ∀ᶠ w in fiberNhds s z, (g w.1).pushMark (x w.1).field w.2 = (a w.1).targetMark w.2 := by
  obtain ⟨d, _, hd, H⟩ := hx.constantEnds
  have e := hd.trans_le (((g z.1).high _).mpr h)
  filter_upwards [self_mem_nhdsWithin,
    (reparam_time hg z hz).tendsto.eventually (lt_mem_nhds e)] with w hw he
  exact (H _ hw).reparam_east he.le

private theorem reparam_constantEnds (hs : IsCompact s) (hg : HeightFamily P s g)
    (hx : ExtendedDecorationFamily P s x) :
    ∃ d < 1, ∀ p ∈ s, ConstantEnds (a p) ((g p).pushMark (x p).field) d := by
  obtain ⟨d, _, hd, H⟩ := hx.constantEnds
  obtain ⟨δ, hδ, K⟩ := hg.collar hs (sub_pos.mpr hd)
  refine ⟨1-δ/2, by linarith, fun p hp => ⟨fun z hz => ?_, fun z hz => ?_⟩⟩
  · rw [gaugePull_one]
    have h := (K p hp z.2).1 (by linarith)
    exact (H p hp).reparam_west (g := g p) (by linarith)
  · rw [gaugePull_one]
    have h := (K p hp z.2).2 (by linarith)
    exact (H p hp).reparam_east (g := g p) (by linarith)

private theorem reparam_small (hx : ExtendedDecorationFamily P s x) (g : P.X → Interval) :
    ∀ᶠ y in cocompact Y.X, ∀ p ∈ s, ∀ t, (g p).pushMark (x p).field (y, t) = 0 :=
  hx.small.mono fun _ hy p hp _ => by
    rw [Interval.pushMark_def]
    exact pull_zero (hy p hp _)

private theorem reparam_phased (hg : HeightFamily P s g) (hx : ExtendedDecorationFamily P s x) :
    PhasedOn h P (infiniteCylinder Y) s (fun p => (a p).src.phases ∘ Prod.fst)
      (fun p => (g p).pushMark (x p).field) := by
  rintro ⟨p, v⟩ hp

  let F (w : P.X × (infiniteCylinder Y).X) := (ramp Y (g w.1)).post.f w.2
  obtain ⟨z, ez⟩ := ((ramp Y (g p)).post_range v).mpr ⟨_, rfl⟩
  have hf : FiberwiseDiffeoAt P (infiniteCylinder Y) (infiniteCylinder Y) F s (p, z) :=
    ⟨hp, hg.ramp.post _ hp, (ramp Y (g p)).post.smoothAt _⟩
  rw [← ez]
  refine (extendedDecoration_phased hx (p, z) hp).pushforward hf rfl (funext fun q => ?_)
  exact (gaugePull_one (ramp Y (g q)).post.f _).trans
    ((ramp Y (g q)).post.pull_push (x q).field)

private theorem tip_phased (ha : Cylinder.BoundaryFamily P s a) :
    PhasedOn h P (infiniteCylinder Y) s (fun p => (a p).src.phases ∘ Prod.fst)
      (fun p => (a p).targetMark) := by
  rw [show (fun p => (a p).targetMark) =
      fun p => (ExtendedDecoration.through (a p).tgt).field
    from funext fun p => (gaugePull_one ..).symm]
  simp only [← fun p => (a p).same]
  exact extendedDecoration_phased (ExtendedDecorationFamily.through ha.tgt)

end Single

variable [Finite ι]

namespace OrderedStack

variable {a : P.X → ι → Cylinder.Boundary h Y}
variable {b : P.X → Cylinder.Boundary h Y} {l : List ι} {g : P.X → ι → Interval}
variable {x : ∀ p i, ExtendedDecoration (a p i)}

set_option maxHeartbeats 1200000 in
theorem admissibleMarks (m : ∀ p, OrderedStack (a p) (b p) l (g p)) (hs : IsCompact s)
    (hb : Cylinder.BoundaryFamily P s b) (hg : ∀ i, HeightFamily P s (fun p => g p i))
    (hx : ∀ i, ExtendedDecorationFamily P s (fun p => x p i)) :
    AdmissibleMarks P s b (fun p => stackMarks (a p) (b p) (g p) (fun i => (x p i).field)) := by
  let vi (w : P.X × (infiniteCylinder Y).X) (i : ι) := (g w.1 i).pushMark (x w.1 i).field w.2
  constructor
  · apply PhasedOn.phaseCondition
    intro z hz
    have east (i) (h : (g z.1 i).hi ≤ z.2.2) :
        ∀ᶠ w in fiberNhds s z, vi w i = (a w.1 i).targetMark w.2 :=
      reparam_east (hg i) (hx i) hz h
    rcases exists_interval_or_past (x := z.2.2) (m z.1).order with all | ⟨s',i,t,e,L,R⟩
    · refine (tip_phased hb z hz).congr hz (.refl ..) ?_
      exact (eventually_all.mpr (fun i => east i (all i ((m z.1).full i)))).mono
        fun w h => ((m w.1).last (u := fun i => (x w.1 i).field) (z := w.2) h).symm

    · refine (reparam_phased (hg i) (hx i) z hz).congr hz
        (.of_forall fun w => congrFun ((m w.1).bg i) _) ?_
      have left : ∀ᶠ w in fiberNhds s z, ∀ j ∈ s', vi w j = (a w.1 j).targetMark w.2 :=
        eventually_all.mpr fun j => eventually_all.mpr fun hj => east j (L j hj)
      have right : ∀ᶠ w in fiberNhds s z, ∀ j ∈ t, vi w j = (a w.1 j).sourceMark w.2 :=
        eventually_all.mpr fun j => eventually_all.mpr fun hj =>
          reparam_west (z := z) (g := fun p => g p j) (x := fun p => x p j) (hg j) (hx j) hz (R j hj)
      exact (left.and right).mono fun w h =>
        ((m w.1).active (u := fun i => (x w.1 i).field) (z := w.2) e h.1 h.2).symm
  · filter_upwards [hb.src.trivialAtInfinity,
      eventually_all.mpr (fun i => (hx i).boundary.src.trivialAtInfinity),
      eventually_all.mpr (fun i => reparam_small (hx i) (fun p => g p i))]
      with y hb hr hs p hp t
    exact ((m p).first (u := fun i => (x p i).field) (z := (y,t)) fun i =>
      (hs i p hp t).trans (pull_zero (hr i p hp).2).symm).trans (pull_zero (hb p hp).2)
  · obtain ⟨d, hd, d₁, H⟩ := common_collar
      (fun i d => ∀ p ∈ s, ConstantEnds (a p i) ((g p i).pushMark (x p i).field) d)
      (fun i => let ⟨_, h, k⟩ := reparam_constantEnds hs (hg i) (hx i)
                ⟨_, h, fun _ e _ hp => (k _ hp).mono e⟩)
    refine ⟨d, hd, d₁, fun p hp => ⟨fun z hz => ?_, fun z hz => ?_⟩⟩

    · rw [gaugePull_one]
      exact (m p).first fun i => ((H i p hp).west _ hz).trans (congrFun (gaugePull_one ..) _)
    · rw [gaugePull_one]
      exact (m p).last fun i => ((H i p hp).east _ hz).trans (congrFun (gaugePull_one ..) _)

theorem respectsSupports (m : ∀ p, OrderedStack (a p) (b p) l (g p))
    (hb : Cylinder.BoundaryFamily P s b) (hg : ∀ i, HeightFamily P s (fun p => g p i)) :
    RespectsSupports P s a b (fun p i => ramp Y (g p i)) 0 :=
  fun hf hs _ hx => admissibleMarks (fun _ => m _) hs (hb.reparam hf)
    (fun i => (hg i).reparam hf) hx

end OrderedStack

namespace OrderedStack

variable {a : ι → Cylinder.Boundary h Y} {b : Cylinder.Boundary h Y} {l : List ι} {g : ι → Interval}

theorem gluingData (m : OrderedStack a b l g) :
    GluingData a b (ramp Y ∘ g) 0 1 where
  disjointImages := m.disjoint_images
  phaseCompat i := by
    have e : b.signature.phases ∘ ((ramp Y ∘ g) i).placement.f = (a i).signature.phases :=
      funext fun _ => congrFun (m.bg i).symm _
    rw [e]
    exact GaugeOn.refl
  fixedEnds := m.fixedEnds
  read := m.read
  realize x := AdmissibleMarks.point
    (OrderedStack.admissibleMarks (fun _ => m) isCompact_singleton ⟨.const _, .const _⟩
      (fun _ => .const _) (x := fun _ => x) (fun _ => .const _))

def op (m : OrderedStack a b l g) : Insertion (fun i => (a i).signature) b.signature :=
  m.gluingData.op m.forget.gluingData (map_zero _)

theorem realizes (m : OrderedStack a b l g) : Realizes (ramp Y ∘ g) 0 m.op :=
  m.gluingData.op_realizes m.forget.gluingData (map_zero _)

theorem op_forget (m : OrderedStack a b l g) : m.op.forget = m.forget.op :=
  m.realizes.forget.unique m.forget.realizes

theorem act_fold (m : OrderedStack a b l g) (x) :
    (m.op.insert x).flat.field = stackMarks a b g (fun i => (x i).flat.field) :=
  m.realizes.act x

theorem defect (m : OrderedStack a b l g) (x) :
    CylinderReparam.defect (m.op.insert x) = ∑ᶠ i, (g i).pushMark (CylinderReparam.defect
        (x i)) := by
  rw [CylinderReparam.defect, act_fold, stackMarks, glueMarks, zero_add]
  exact add_sub_cancel_left _ _

end OrderedStack

theorem OrderedStack.op_family {a : P.X → ι → Cylinder.Boundary h Y}
    {b : P.X → Cylinder.Boundary h Y}
    {l : List ι} {g : P.X → ι → Interval}
    (m : ∀ p, OrderedStack (a p) (b p) l (g p))
    (ha : ∀ i, Cylinder.BoundaryFamily P s (fun p => a p i)) (hb : Cylinder.BoundaryFamily P s b)
    (hg : ∀ i, HeightFamily P s (fun p => g p i)) :
    InsertionFamilyOn P s (fun p => (m p).op) := by
  refine Realizes.family (fun p => (m p).realizes) ha hb
    (fun i => (hg i).ramp) ?_ (respectsSupports m hb hg)
    (respectsSupports (fun p => (m p).forget) hb.forget hg)
  intro i
  rw [show (fun z : P.X × (cylinder Y).X =>
        (b z.1).signature.phases (((ramp Y ∘ g z.1) i).placement.f z.2)) =
      fun z => (a z.1 i).signature.phases z.2 from funext fun z => congrFun ((m z.1).bg i).symm _]
  exact GaugeOn.refl

theorem OrderedStack.op_piecewiseSmooth {P : Topology.Prism} {a : P → ι → Cylinder.Boundary h Y}
    {b : P → Cylinder.Boundary h Y}
    {l : List ι} (g : ι → CouponArray.Height P)
    (m : ∀ p, OrderedStack (a p) (b p) l (fun i => (g i).get p))
    (ha : ∀ i, BoundaryPiecewiseSmooth (fun p => a p i)) (hb : BoundaryPiecewiseSmooth b) :
    InsertionPlot (fun p => (m p).op) := by
  rw [op_plotFilter]
  filter_upwards [eventually_all.mpr (fun i => boundary_plotFilter.mp (ha i)),
    boundary_plotFilter.mp hb, eventually_all.mpr (fun i => height_plotFilter (g i))]
    with q ha hb hg
  exact op_family _ ha hb hg

theorem OrderedStack.fit (a : Cylinder.Boundary h Y) (g : Interval) :
    OrderedStack (fun _ => a) a [()] (fun _ => g) :=
  ⟨by simp, by simp, ComposableAlong.singleton _⟩

def both {A : Type} (x y : A) : Bool → A
  | false => x
  | true => y

theorem OrderedStack.join {a b : Cylinder.Boundary h Y} (e : a.tgt = b.src) (g : OrderedPair) :
    OrderedStack (both a b) (a.seq b e) [false, true] (both g.l g.r) :=
  ⟨by decide,
    by simp only [List.pairwise_cons]; simp [both,g.le],
    ⟨rfl, e, rfl⟩⟩

end

end OAI.Geometry.Skein.Cylinder

/-! Canonical realization of spacing. -/

namespace OAI.Geometry.Skein.CylinderReparam

noncomputable section

set_option backward.isDefEq.respectTransparency false

open LittleDisks Cylinder Set Manifold.Gluing Manifold.Cutting
open FramedFamily PhasedTangle PhasedTangle.OpenInclusion TangleCategory EnhancedSewing

variable {h : PhaseMode} {ι : Type} {M : ι → Manifold.Collars.CollaredPiece 2}
  {N : Manifold.Collars.CollaredPiece 2}
variable {Y : Manifold.Collars.OrientedManifold 2} {e d : Cylinder.Boundary h Y}

section
variable {a b : (i : ι) → Background h (M i)} {c : Background h N}

/-- Transport on op inputs. -/
def reindex (g : Insertion a c) (k : a = b) : Insertion b c := k ▸ g

lemma reindex_e (g : Insertion a c) (k : a = b) : (reindex g k).placements = g.placements := by
  subst k; rfl

lemma reindex_g (g : Insertion a c) (k : a = b) : (reindex g k).gauges = g.gauges := by subst k; rfl

lemma reindex_act (g : Insertion a c) (k : a = b) (x : (i : ι) → DecoratedTangle (b i)) :
    (reindex g k).insert x = g.insert (fun i => (congrFun k i).symm ▸ x i) := by subst k; rfl

end

variable {n : ℕ} {P : OpenManifold n} {s : Set P.X}

lemma reindex_family {a b : P.X → (i : ι) → Background h (M i)} {c : P.X → Background h N}
    {g : (p : P.X) → Insertion (a p) (c p)} (wide : InsertionFamilyOn P s g) (k : ∀ p, a p = b p) :
    InsertionFamilyOn P s (fun p => reindex (g p) (k p)) := by cases funext k; exact wide

lemma both_eq_inputs : (fun i => (both e d i).signature) = inputs e d := by
  funext i; cases i <;> rfl

def orderedStackPair (a : DecoratedTangle e.signature) (b : DecoratedTangle d.signature)
    (i : Bool) :
    DecoratedTangle (both e d i).signature := Bool.rec a b i

lemma reindex_pair {c : Background h N} (g : Insertion (fun i => (both e d i).signature) c)
    (a : DecoratedTangle e.signature) (b : DecoratedTangle d.signature) :
    (reindex g both_eq_inputs).insert (pair a b) = g.insert (orderedStackPair a b) := by
  rw [reindex_act]
  congr 1
  funext i
  cases i <;> rfl

@[implicit_reducible] def intervalActions : IntervalOperations where
  rescaleOp e g := (OrderedStack.fit e g).op
  joinOp ed g := reindex (OrderedStack.join ed g).op both_eq_inputs
  rescaleSpec e g := ⟨rfl, rfl, fun _ => by rw [OrderedStack.defect, finsum_unique]⟩
  joinSpec ed g := by
    refine ⟨?_, ?_, ?_, fun _ _ => ?_⟩
    · rw [reindex_e]; rfl
    · rw [reindex_e]; rfl
    · rw [reindex_g]; rfl
    · rw [reindex_pair, OrderedStack.defect, finsum_eq_sum_of_fintype, Fintype.sum_bool,
        add_comm]; rfl
  rescaleFamily _ he hg := OrderedStack.op_family _ (fun _ => he) he (fun _ => hg)
  joinFamily ed g _ he hd hg := reindex_family
    (OrderedStack.op_family (fun p => OrderedStack.join (ed p) (g p)) (fun | false => he | true => hd)
      ⟨he.src,hd.tgt⟩ (fun | false => hg.l | true => hg.r)) _

variable [IntervalOperations]

lemma concat_orderedStack (a : DecoratedTangle e.signature) (b : DecoratedTangle d.signature)
    (ed : e.tgt = d.src) (g : OrderedPair) :
    concat a b ed g = (OrderedStack.join ed g).op.insert (orderedStackPair a b) :=
  defect_inj (by
    rw [OrderedStack.defect, finsum_eq_sum_of_fintype, Fintype.sum_bool, add_comm]
    exact (joinSpec ..).charge a b)

end

end OAI.Geometry.Skein.CylinderReparam
