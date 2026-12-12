import OAI.Geometry.Skein.Lee.CubeEquivalence
import OAI.Geometry.Skein.Projection.StrandColors

/-!
A resolution assigns a Boolean value to each crossing. Its admissible strand colorings are specified
by the limiting colors on the four branches.
-/

namespace OAI.Geometry.Skein.Projection

noncomputable section

open Lee.Diagram Lee.BasedTangle Set Filter
open scoped Classical _root_.Topology

abbrev PointPair := Space×Space

abbrev Resolution := PointPair→Bool

abbrev StrandColoring := Space→Bool

structure CrossingDiagram where
 support : Set Space
 compact : IsCompact support
 crossings : Finset PointPair
 crossingSign : Projection.Resolution
 branchSide : Space→Space→Bool

namespace CrossingDiagram
variable (D : CrossingDiagram) (p : Space) (w : Bool)

def offCrossings : Set Space :=
 D.support \ ((Prod.fst '' (D.crossings : Set PointPair))∪(Prod.snd '' (D.crossings :
         Set PointPair)))

def branchFilter (p:Space) (w:Bool) := 𝓝[{v∈D.offCrossings| D.branchSide p v=w}] p

def branchColor (f : StrandColoring) (p : Space) (w : Bool) : Bool :=
  decide (∀ᶠv in D.branchFilter p w, f v = true)

def HasBranchColor (f : StrandColoring) (p : Space) (w : Bool) :=
  ∀ᶠv in D.branchFilter p w, f v = D.branchColor f p w

def RespectsResolution (f : StrandColoring) (b : Projection.Resolution) (j : PointPair) :=
 ∀w, D.HasBranchColor f j.1 w ∧ D.HasBranchColor f j.2 w ∧
   D.branchColor f j.1 w = D.branchColor f j.2 (if b j = D.crossingSign j then !w else w)

def charge (j : PointPair) (f : StrandColoring) : Bool := D.branchColor f j.1 true

lemma transport {f g b d j}
  (h : D.RespectsResolution f b j) (i : b j = d j)
  (p : ∀w, f=ᶠ[D.branchFilter j.1 w] g)
  (q : ∀w, f=ᶠ[D.branchFilter j.2 w] g) :
  D.RespectsResolution g d j := by
  have t (k e)(r : f=ᶠ[D.branchFilter k e]g) :
    D.branchColor f k e = D.branchColor g k e := by
     simp [branchColor];exact eventually_congr (r.mono fun _ h => by simp [h])
  intro w
  exact ⟨((p w).and (h w).1).mono fun _ n => n.1.symm.trans (n.2.trans (t _ _ (p w))),
         ((q w).and (h w).2.1).mono fun _ n => n.1.symm.trans (n.2.trans (t _ _ (q w))),
         by rw [←t _ _ (p w),←t _ _ (q _),←i];exact (h w).2.2⟩

structure Realization where
 toCurve : Space→Space
 curve : OrientedCurve
 fromCurve : Space→Space
 continuousOn_toCurve : ContinuousOn toCurve D.support
 continuousOn_fromCurve : ContinuousOn fromCurve curve.support
 mapsTo_curve : MapsTo toCurve D.support curve.support
 mapsTo_support : MapsTo fromCurve curve.support D.support
 invOn : InvOn fromCurve toCurve D.support curve.support
 crossing_iff {v w} : (v, w) ∈ D.crossings ↔ v ∈ D.support ∧ w ∈ D.support ∧ (toCurve v).1 = (toCurve w).1 ∧
    (toCurve v).2.1 = (toCurve w).2.1 ∧ (toCurve v).2.2 < (toCurve w).2.2

namespace Realization
local instance : DecidableEq PointPair := fun _ _=> Classical.propDecidable _
variable {D : CrossingDiagram} (E : D.Realization)
variable {l r a t : ℝ}

def strip (l r : ℝ) : CrossingOrder PointPair Space where
 crossings := D.crossings.filter (fun j => (E.toCurve j.1).1 ∈ Icc l r)
 visibleArcs:=D.offCrossings∩ E.toCurve ⁻¹' {v| v.1∈Icc l r}
 position := fun j => (E.toCurve j.1).1
 shift := fun j => if D.crossingSign j then 1 else 0
 edgeLabel := D.charge

lemma regular_ne_crossing {j} (c : RegularFiber E.curve a) (e : j ∈ D.crossings) :
    a ≠ (E.toCurve j.1).1 := by
  obtain ⟨v, w⟩ := j
  have k := E.crossing_iff.mp e
  rintro rfl
  obtain ⟨_, _, p⟩ := c
  have u : (E.toCurve v).2 ∈ E.curve.fiber (E.toCurve v).1 := E.mapsTo_curve k.1
  have s : (E.toCurve w).2 ∈ E.curve.fiber (E.toCurve v).1 :=
    k.2.2.1.symm ▸ (show _ ∈ E.curve.fiber (E.toCurve w).1 from E.mapsTo_curve k.2.1)
  have y := k.2.2.2.1;have z := k.2.2.2.2
  obtain ⟨_, m⟩ := p.range_eq_fiber ▸ u
  obtain ⟨_, n⟩ := p.range_eq_fiber ▸ s
  rw [←n, ←m] at y z; exact z.ne (by rw [p.strictMono_y.injective y])

lemma mem_offCrossings {p} (c : RegularFiber E.curve a) (e : p ∈ E.curve.fiber a) :
    E.fromCurve (a, p) ∈ D.offCrossings := by
   let v := E.fromCurve (a, p)
   refine ⟨E.mapsTo_support e, fun h => ?_⟩
   have b:a=(E.toCurve v).1:= by rw [show E.toCurve v=_ from E.invOn.2 e]
   rcases h with (⟨⟨x,y⟩,m,h⟩|⟨⟨x,y⟩,m,h⟩)
   · cases h; exact E.regular_ne_crossing c m b
   cases h
   exact E.regular_ne_crossing c m (b.trans (E.crossing_iff.mp m).2.2.1.symm)

lemma mem_strip_crossings {j} :
    j ∈ (E.strip l r).crossings ↔ j ∈ D.crossings ∧ (E.toCurve j.1).1 ∈ Icc l r :=
   Finset.mem_filter

lemma above (c : RegularFiber E.curve a) (u : l ≤ a) (v : a ≤ r) :
    Combines (E.strip l a) (E.strip a r) (E.strip l r) := by
 have lt :
     ∀i ∈ (E.strip l a).crossings, ∀j ∈ (E.strip a r).crossings, (E.toCurve i.1).1 <
       (E.toCurve j.1).1 := by
    intro i m j n
    exact (((E.mem_strip_crossings.mp m).2.2).lt_of_ne
        (Ne.symm (E.regular_ne_crossing c (E.mem_strip_crossings.mp m).1))).trans_le
      (E.mem_strip_crossings.mp n).2.1
 refine ⟨Finset.disjoint_left.mpr (fun i p q => (lt_irrefl _ (lt _ p _ q))), ?_, ?_, rfl, rfl, rfl,
     rfl, rfl, rfl, lt⟩
 · ext i; simp only [Finset.mem_union, mem_strip_crossings]
   rw [←and_or_left, ←Set.mem_union, Icc_union_Icc_eq_Icc u v]
 ext x; simp only [strip, mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_union, ←and_or_left]
 rw [←Set.mem_union, Icc_union_Icc_eq_Icc u v]

structure CompatibleColoring (l r : ℝ) (b : Projection.Resolution) (f : StrandColoring) : Prop where
 cont : ContinuousOn f (E.strip l r).visibleArcs
 uses : ∀i ∈ (E.strip l r).crossings, D.RespectsResolution f b i

lemma seen (j) (m : j ∈ D.support) (d : (E.toCurve j).1 ∈ Ioo l r) (w : Bool) :
    ∀ᶠv in D.branchFilter j w, v ∈ (E.strip l r).visibleArcs := by
   have q : {v∈D.offCrossings|D.branchSide j v=w}⊆D.support:=fun _ k=>k.1.1
   have t := (((E.continuousOn_toCurve _ m).mono q).fst.tendsto).eventually (Ioo_mem_nhds d.1 d.2)
   exact (Filter.Eventually.and self_mem_nhdsWithin t).mono fun _ p => ⟨p.1.1,
       Ioo_subset_Icc_self p.2⟩

lemma congr_coloring (cl : RegularFiber E.curve l) (cr : RegularFiber E.curve r) {b c f g}
   (p : E.CompatibleColoring l r b f)
   (e : EqOn b c (E.strip l r).crossings)(t : EqOn f g (E.strip l r).visibleArcs) :
   E.CompatibleColoring l r c g := by
   refine ⟨p.cont.congr t.symm, ?_⟩
   rintro ⟨x, y⟩ h; obtain ⟨n, d⟩ := E.mem_strip_crossings.mp h
   obtain ⟨xm, ym, e', _⟩ := E.crossing_iff.mp n
   have j : (E.toCurve x).1 ∈ Ioo l r :=
     ⟨lt_of_le_of_ne d.1 (E.regular_ne_crossing cl n), lt_of_le_of_ne d.2
         (E.regular_ne_crossing cr n).symm⟩
   exact D.transport (p.uses _ h) (e h)
     (fun w => (E.seen _ xm j w).mono fun _ y => t y)
     (fun w => (E.seen _ ym (e' ▸ j) w).mono fun _ y => t y)

lemma union_compatibleColoring {b f} (cl : RegularFiber E.curve a) (u : l ≤ a) (v : a ≤ r) :
    E.CompatibleColoring l r b f ↔ E.CompatibleColoring l a b f ∧ E.CompatibleColoring a r b f := by
   obtain ⟨_, x, y, _⟩ := E.above cl u v
   constructor
   · rintro ⟨p, w⟩; rw [x, Finset.forall_mem_union] at w; rw [y] at p
     exact ⟨⟨p.mono subset_union_left, w.1⟩, ⟨p.mono subset_union_right, w.2⟩⟩
   rintro ⟨⟨p, i⟩, ⟨q, k⟩⟩
   refine ⟨?_, x.symm ▸ ((Finset.forall_mem_union).mpr ⟨i, k⟩)⟩
   -- Split continuous on relatively closed.
   intro j n
   have w : ContinuousWithinAt (fun y => (E.toCurve y).1) (E.strip l r).visibleArcs j :=
     ((E.continuousOn_toCurve _ n.1.1).mono (fun _ k => k.1.1)).fst
   rcases lt_trichotomy (E.toCurve j).1 a with t|t|t
   · apply (p j ⟨n.1, n.2.1, t.le⟩).mono_of_mem_nhdsWithin
     exact (Filter.Eventually.and self_mem_nhdsWithin (w.tendsto.eventually (Iio_mem_nhds t))).mono
       fun _ i => ⟨i.1.1, i.1.2.1, i.2.le⟩
   · rw [y]
     exact (p j ⟨n.1, n.2.1, t.le⟩).union (q j ⟨n.1, t.ge, n.2.2⟩)
   apply (q j ⟨n.1, t.le, n.2.2⟩).mono_of_mem_nhdsWithin
   exact (Filter.Eventually.and self_mem_nhdsWithin (w.tendsto.eventually (Ioi_mem_nhds t))).mono
     fun _ i => ⟨i.1.1, i.2.le, i.1.2.2⟩

end Realization
end CrossingDiagram

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section

open Lee.Diagram Lee.BasedTangle Set Filter
open scoped Classical _root_.Topology

variable {A B C : OrientedBoundary}

def crossingResolution : (s : Step A B)→ State s.complex→Option Bool
 | .cross ..,i=>some i.1
 | _,_=>none

lemma state_eq (s : Step A B) (i j : State s.complex)
    (a : leftColors i = leftColors j) (b : rightColors i = rightColors j)
      (e : Projection.crossingResolution s i = Projection.crossingResolution s j) : i = j := by
 have sameBare (t : s.complex.d = 0) : i = j := by
   have v: ∀z,Lee.Contraction.Isolated s.basedComplex.complex.d z:=by rw [show s.basedComplex.complex.d=0 from t];exact Lee.Contraction.zero
   exact congrArg Subtype.val (s.orientationData.thin ⟨i, v _⟩ ⟨j, v _⟩ ⟨a, b⟩)
 cases s
 · exact sameBare rfl
 · exact sameBare rfl
 exact CrossingStates.state_ext _ _ _ (Option.some.inj e) ⟨congrArg (colour _) a,
     congrArg (colour _) b⟩

namespace CrossingDiagram.Realization
variable {D : CrossingDiagram} (E : D.Realization)

def ResolutionAt (b : Projection.Resolution) (c : ℝ) : Option Bool :=
 if h : ∃j ∈ D.crossings, (E.toCurve j.1).1 = c then some (b h.choose) else none

def colorsAt (f : StrandColoring) (x : ℝ) (A : OrientedBoundary) : Orientations A.n :=
  fiberColors E.curve x A (f∘E.fromCurve)

lemma colorsAt_agree {l r} {p q : StrandColoring} {x A} (sort : ∃v, OrderedFiber E.curve x A v)
    (j : x ∈ Icc l r)
  (eq : EqOn p q (E.strip l r).visibleArcs) : E.colorsAt p x A = E.colorsAt q x A := by
 obtain ⟨v, a⟩ := sort
 unfold colorsAt fiberColors; rw[a.orderedPoint_eq]
 funext i; exact eq ⟨E.mem_offCrossings ⟨_, _, a⟩ (a.mem _), show (E.toCurve (E.fromCurve _)).1 ∈ Icc l r from (E.invOn.2 (a.mem i)).symm ▸ j⟩

variable {b : Projection.Resolution} {f : StrandColoring} {p q : LocalState}

def RecordsResolution (b : Projection.Resolution) (f : StrandColoring) (p : ℝ×LocalState) : Prop :=
 E.ResolutionAt b p.1 = Projection.crossingResolution p.2.step p.2.state ∧
 (∀ᶠt in 𝓝[<] p.1, (∃v, OrderedFiber E.curve t p.2.source v) ∧ E.colorsAt f t p.2.source =
     sourceColors p.2.state.2) ∧
 (∀ᶠt in 𝓝[>] p.1, (∃v, OrderedFiber E.curve t p.2.target v) ∧ E.colorsAt f t p.2.target =
     targetColors p.2.state.2)

variable {l r : ℝ} {W : Word A B}

structure Encodes (l r) (W : Word A B) (i : W.State) (b : Projection.Resolution)
    (f : StrandColoring) :
    Prop where
  compatibleColoring : E.CompatibleColoring l r b f
  left_eq : E.colorsAt f l A = sourceColors i.2
  right_eq : E.colorsAt f r B = targetColors i.2
  exists_reading : ∃s : List (ℝ×LocalState), s.map Prod.snd = W.localStates i ∧
      (s.map Prod.fst).Pairwise (·<·) ∧
      (∀c, c ∈ s.map Prod.fst ↔ c ∈ Ioo l r ∧ ¬RegularFiber E.curve c) ∧
      ∀p ∈ s, E.RecordsResolution b f p

lemma Encodes.eq {i j : W.State} (p : E.Encodes l r W i b f)
   (q : E.Encodes l r W j b f) : i = j := by
 obtain ⟨s, e, a, t, g⟩ := p.exists_reading;obtain ⟨u, d, x, y, z⟩ := q.exists_reading
 have m := a.eq_of_mem_iff x (fun i => (t i).trans (y i).symm)
 apply W.state_ext ((colorVector _).injective (p.left_eq.symm.trans q.left_eq))
 clear a x p q y t
 induction W generalizing s u with
 | nil=> simp [Word.localStates]
 | @cons A B C k v ih =>
   cases s <;>cases u<;>simp [Word.localStates] at d e
   rename_i r s n u
   rcases r with ⟨c, _⟩; rcases n with ⟨a, _⟩
   rcases e with ⟨rfl, e⟩; rcases d with ⟨rfl, d⟩
   simp only [List.map_cons, List.cons.injEq] at m
   cases m.1
   have h := g _ (List.mem_cons_self ..); have w := z _ (List.mem_cons_self ..)
   have l := (h.2.1.and w.2.1).exists; have r := (h.2.2.and w.2.2).exists
   obtain ⟨_, ⟨_, hl⟩, _, gl⟩ := l
   obtain ⟨_, ⟨_, hr⟩, _, gr⟩ := r
   rw [Word.localStates, Word.localStates, List.cons.injEq]
   exact ⟨congrArg _ (state_eq k _ _
         ((colorVector _).injective (hl.symm.trans gl))
         ((colorVector _).injective (hr.symm.trans gr)) (h.1.symm.trans w.1)),
       ih s e (fun _ x => g _ (List.mem_cons_of_mem _ x))
         u d (fun _ x => z _ (List.mem_cons_of_mem _ x)) m.2⟩

lemma Encodes.congr {i : W.State} {g : StrandColoring} {c : Projection.Resolution}
  (p : E.Encodes l r W i b f)
  (m : ReadsMovie E.curve l r W)
  (t : EqOn f g (E.strip l r).visibleArcs)(u : EqOn b c (↑(E.strip l r).crossings)) :
  E.Encodes l r W i c g := by
 obtain ⟨s, a, d, e, j⟩ := p.exists_reading
 refine ⟨E.congr_coloring ⟨_, m.ends.2.1⟩ ⟨_, m.ends.2.2⟩ p.compatibleColoring u t,
     (E.colorsAt_agree m.ends.2.1 (left_mem_Icc.mpr m.ends.1.le) t).symm.trans p.left_eq,
     (E.colorsAt_agree m.ends.2.2 (right_mem_Icc.mpr m.ends.1.le) t).symm.trans p.right_eq,
     s, a, d, e, ?_⟩
 intro q v
 have k := j q v
 have r := ((e _).mp (List.mem_map.mpr ⟨_, v, rfl⟩)).1
 refine ⟨?_, ?_, ?_⟩
 · rw [←k.1]; unfold ResolutionAt
   split
   · rename_i h
     rw [u ((E.mem_strip_crossings.mpr ⟨h.choose_spec.1, h.choose_spec.2.symm ▸ Ioo_subset_Icc_self
             r⟩))]
   rfl
 · filter_upwards [k.2.1, mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds r.1 r.2)]
   rintro y ⟨s, z⟩ o;exact ⟨s, (E.colorsAt_agree s o t).symm.trans z⟩
 filter_upwards [k.2.2, mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds r.1 r.2)]
 rintro y ⟨s, z⟩ o;exact ⟨s, (E.colorsAt_agree s o t).symm.trans z⟩

lemma Encodes.append {i : W.State} {Y : Word B C} {j : Y.State} {a : ℝ}
  (m : ReadsMovie E.curve l a W) (n : ReadsMovie E.curve a r Y)
  (p : E.Encodes l a W i b f)
  (q : E.Encodes a r Y j b f) (h) :
  E.Encodes l r (W.cat Y) (W.glueStates Y i j h) b f := by
 obtain ⟨s, c, d, e, u⟩ := p.exists_reading
 obtain ⟨t, g, v, w, z⟩ := q.exists_reading
 have cl : RegularFiber E.curve a := ⟨_, n.ends.2.1⟩
 refine ⟨(E.union_compatibleColoring cl m.ends.1.le n.ends.1.le).mpr ⟨p.compatibleColoring,
       q.compatibleColoring⟩,
    p.left_eq.trans (congrArg (colorVector _) (Word.left_glueStates ..).symm),
    q.right_eq.trans (congrArg (colorVector _) (Word.right_glueStates ..).symm), s++t,
    by rw[List.map_append,c,g,(Word.pair_glueStates ..).2.2],?_,?_,?_⟩
 · rw [List.map_append, List.pairwise_append]
   exact ⟨d, v, fun i h j u => ((e _).mp h).1.2.trans ((w _).mp u).1.1⟩
 · intro x; rw [List.map_append, List.mem_append, e, w]
   constructor
   · rintro (⟨m,c⟩|⟨n,c⟩)
     exacts [⟨⟨m.1, m.2.trans n.ends.1⟩, c⟩, ⟨⟨m.ends.1.trans n.1, n.2⟩, c⟩]
   rintro ⟨m, c⟩
   rcases lt_trichotomy x a with l|rfl|r
   exacts [.inl ⟨⟨m.1, l⟩, c⟩, (c cl).elim, .inr ⟨⟨r, m.2⟩, c⟩]
 intro p h; exact (List.mem_append.mp h).elim (u _) (z _)

end CrossingDiagram.Realization

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section

open Lee.Diagram Lee.BasedTangle Set Filter
open scoped Classical _root_.Topology

variable {A B C : OrientedBoundary}
namespace CrossingDiagram.Realization
variable {D : CrossingDiagram} {E : D.Realization}
variable {b : Projection.Resolution} {f : StrandColoring} {l r a : ℝ} {W : Word A B}

structure StateCorrespondence (E : D.Realization) (l r) (W : Word A B) : Prop where
 readings : ReadsMovie E.curve l r W
 exists_state {b f : _} : E.CompatibleColoring l r b f→ ∃i, E.Encodes l r W i b f
 exists_coloring (i) : ∃b f, E.Encodes l r W i b f
 sign : CubePresentation (E.strip l r) (X := W.basedComplex) (E.Encodes l r W)
 strict : (E.strip l r).strict

variable {Y : Word B C}

lemma boundary_eq {i j} (p : E.Encodes l a W i b f)
  (q : E.Encodes a r Y j b f) :
  rightColors i = leftColors j := (colorVector _).injective (p.right_eq.symm.trans q.left_eq)

lemma StateCorrespondence.unpair
   (p : E.StateCorrespondence l a W)
   (q : E.StateCorrespondence a r Y)
   {i : (W.cat Y).State}
   (h : E.Encodes l r (W.cat Y) i b f) :
   E.Encodes l a W (W.firstState Y i) b f ∧ E.Encodes a r Y (W.secondState Y i) b f := by
 obtain ⟨u, v⟩ := (E.union_compatibleColoring
     ⟨_, q.readings.ends.2.1⟩ p.readings.ends.1.le q.readings.ends.1.le).mp h.compatibleColoring
 obtain ⟨m, g⟩ := p.exists_state u
 obtain ⟨n, j⟩ := q.exists_state v
 rw [Encodes.eq E h (g.append E p.readings q.readings j (boundary_eq g j)),
     Word.first_glueStates, Word.second_glueStates]
 exact ⟨g, j⟩

local instance : DecidableEq PointPair:=fun _ _=>Classical.propDecidable _
lemma StateCorrespondence.append (p : E.StateCorrespondence l a W)
   (q : E.StateCorrespondence a r Y) : E.StateCorrespondence l r (W.cat Y) := by
 let c : RegularFiber E.curve a := ⟨_, q.readings.ends.2.1⟩
 let h := E.above c p.readings.ends.1.le q.readings.ends.1.le
 refine ⟨p.readings.append q.readings, ?_, ?_, p.sign.cat h q.sign
      (fun _ _ _ i => p.unpair q i), ?_⟩
 · intro b f n
   obtain ⟨e, w⟩ := (E.union_compatibleColoring c p.readings.ends.1.le q.readings.ends.1.le).mp n
   obtain ⟨i, j⟩ := p.exists_state e; obtain ⟨x, z⟩ := q.exists_state w
   exact ⟨_, j.append E p.readings q.readings z (boundary_eq j z)⟩
 · intro i
   obtain ⟨b, f, t⟩ := p.exists_coloring (W.firstState Y i)
   obtain ⟨d, g, u⟩ := q.exists_coloring (W.secondState Y i)
   have e := t.right_eq.trans ((congrArg (colorVector _) (W.shared Y i)).trans u.left_eq.symm)
   have m : EqOn f g ((E.strip l a).visibleArcs ∩ (E.strip a r).visibleArcs) := by
     intro z j
     have w : (E.toCurve z).1 = a := le_antisymm j.1.2.2 j.2.2.1
     obtain ⟨k, w⟩ : ∃k, E.toCurve z = (a, k) := ⟨_, Prod.ext w rfl⟩
     have v := w ▸ E.mapsTo_curve j.1.1.1
     obtain ⟨_, o⟩ := p.readings.ends.2.2
     unfold colorsAt fiberColors at e; rw [o.orderedPoint_eq] at e
     obtain ⟨i, rfl⟩ := o.range_eq_fiber ▸ (show k ∈ E.curve.fiber a from v)
     rw [←E.invOn.1 j.1.1.1, w]
     exact congrFun e i
   let s := ((E.strip l a).visibleArcs).piecewise f g
   let v := ((E.strip l a).crossings : Set PointPair).piecewise b d
   have w := t.congr E (c := v) (g := s) p.readings
     (fun {z} j => by simp [s, j])
     (fun {z} j => by simp only [v, j, piecewise_eq_of_mem])
   have n := u.congr E (c := v) (g := s) q.readings
     (fun {z} j => by
                  unfold s; by_cases t : z ∈ (E.strip l a).visibleArcs
                  · rw[piecewise_eq_of_mem _ _ _ t]; exact (m ⟨t, j⟩).symm
                  rw [piecewise_eq_of_notMem _ _ _ t])
     (fun {z} j=>by rw[show v z=d z from piecewise_eq_of_notMem _ _ _
                       (Finset.disjoint_right.mp h.1 j)])
   refine ⟨v, s, ?_⟩
   have d := w.append E p.readings q.readings n (W.shared Y i)

   let j := W.glueStates Y (W.firstState Y i) (W.secondState Y i) (W.shared Y i)
   rw [show i = j from (W.cat Y).state_ext
       ((W.first Y i).trans (W.left_glueStates ..).symm)
       (((W.pair_components Y i).2.2).trans ((W.pair_glueStates ..).2.2).symm)]
   exact d
 intro i t j u d
 obtain ⟨_, m, _, _, _, _, _, _, _, v⟩ := h
 simp only [Finset.mem_coe, m, Finset.mem_union] at t u
 rcases t with t|t <;>rcases u with u|u
 exacts [p.strict t u d, (ne_of_lt (v _ t _ u) d).elim,
         (ne_of_gt (v _ u _ t) d).elim, q.strict t u d]

end CrossingDiagram.Realization

end

end OAI.Geometry.Skein.Projection
