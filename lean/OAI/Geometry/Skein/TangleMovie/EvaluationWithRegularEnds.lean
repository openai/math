import OAI.Geometry.Skein.Projection.TimeChange
import OAI.Geometry.Skein.TangleMovie.Composition
import OAI.Geometry.Skein.TangleMovie.PerturbationWithRegularEnds

/-!
The equivariant evaluation on a rectangle depends only on the movie inside it. The subdivision and
evaluation rules extend to tangles with regular ends.
-/

namespace OAI.Geometry.Skein.TangleMovie.Equivariant

noncomputable section
open scoped Matrix
open Lee Lee.Complexes Lee.Complexes.Matching Lee.Tangle Lee.Tangle.Boundary Lee.BasedTangle
  Lee.Diagram
open Classical

attribute [-simp] sign_of_ne

variable {A B C D : OrientedBoundary}
open Foam

open Projection
open Set Filter Function GenericProjection
open scoped ContDiff _root_.Topology
variable {a b t l r x : ℝ} {W Z : FramedSurface}

/-- Equivalence exactly on the rectangle. -/
def AgreeOnBox (W Z : FramedSurface) (a b l r : ℝ) : Prop :=
    ∀ t ∈ Icc a b, ∀x ∈ Icc l r, ∀y,
      ((t, x, y) ∈ W.support ↔ (t, x, y) ∈ Z.support) ∧
         ((t, x, y) ∈ W.support → W.conormal (t, x, y) = Z.conormal (t, x, y))

namespace AgreeOnBox
variable (h : AgreeOnBox W Z a b l r)
include h

lemma symm : AgreeOnBox Z W a b l r :=
    fun p g x k y => let z := h p g x k y;⟨z.1.symm, fun i => (z.2 (z.1.mpr i)).symm⟩

lemma slice (i : t ∈ Icc a b) (j : x ∈ Icc l r) :
   FramedCurve.AgreeOnFiber (W.slice t) (Z.slice t) x :=
  ⟨Set.ext fun y => (h t i x j y).1,
    fun y m => by
      dsimp only [FramedSurface.slice]
      rw [(h t i x j y).2 m]⟩

lemma support_eq : W.rectangle a b l r = Z.rectangle a b l r :=
   Set.ext fun _ => ⟨fun m => ⟨⟨m.1.1, (h _ m.1.1 _ m.2 _).1.mp m.1.2⟩, m.2⟩,
     fun m => ⟨⟨m.1.1, (h _ m.1.1 _ m.2 _).1.mpr m.1.2⟩, m.2⟩⟩

open Projection.OrientedCurve

lemma extendsColors (g : a ≤ b) {u v : Word A B} {f i j}
    (m : ExtendsColors W a b l r u v f i j) :
    ExtendsColors Z a b l r u v f i j :=
   ⟨h.support_eq ▸ m.cont, coloredReading_congr m.bottom
       (fun _ k => (h.slice (left_mem_Icc.mpr g) k).view),
            coloredReading_congr m.top (fun _ k => (h.slice (right_mem_Icc.mpr g) k).view)⟩

lemma boundaryStrands (j : x ∈ Icc l r)
    (k : BoundaryStrands W a b x A) : BoundaryStrands Z a b x A := by
    have g (t) (m : t ∈ Icc a b) := (h.slice m j).view.sort (k.all _ m)
    constructor
    · intro t m;rw [show boundaryPoint Z x A t = _ from (g _ m).orderedPoint_eq];exact g _ m
    intro i
    exact (k.cont i).congr fun y m => congrFun (g y m).orderedPoint_eq i

omit h in
private lemma sharp_of_boundary (k : BoundaryStrands Z a b x A) (t) (g : t ∈ Icc a b) :
    (Z.slice t).GenericAt x := by
   let s := k.all t g
   let q := Z.slice t
   have e : q.fiber x = _ := s.range_eq_fiber
   refine FramedCurve.generic_of_regular _ _ (fun y m d => ?_) ?_
   · obtain ⟨i, rfl⟩ := e ▸ m
     have u := s.directions i
     change signOption (vx ((Z.slice t).conormal _)) = some _ at u
     rw [d] at u
     simp [signOption] at u
   rw [show FramedCurve.separated .. ↔ InjOn Prod.fst (q.fiber x) from Iff.rfl, e]
   rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ y
   exact congrArg _ (s.strictMono_y.injective y)

lemma good_slice (g : l ≤ r)
    (p : BoundaryStrands W a b l A)
    (q : BoundaryStrands W a b r B)
    (t) (m : t ∈ Icc a b)
    (o : W.genericOn t l r) : Z.genericOn t l r := by
   intro x j
   rcases lt_or_eq_of_le j.1 with u|rfl
   · rcases lt_or_eq_of_le j.2 with v|rfl
     · exact FramedCurve.generic_of_agreement (o _ j)
         (Eventually.mono (Icc_mem_nhds u v) (fun _ z => h.slice m z))
     exact sharp_of_boundary (h.boundaryStrands (right_mem_Icc.mpr g) q) _ m
   exact sharp_of_boundary (h.boundaryStrands (left_mem_Icc.mpr g) p) _ m

lemma realizesMap {i : Diagram.MovieMap A B} (k : RealizesMap W a b l r i)
    (u : W.genericOn a l r) (v : W.genericOn b l r) : RealizesMap Z a b l r i := by
   let x := k.boundaryReadings
   refine ⟨⟨x.time_lt, h.boundaryStrands (left_mem_Icc.mpr x.wide.le) x.west,
            h.boundaryStrands (right_mem_Icc.mpr x.wide.le) x.east,
            scan_congr x.south (fun _ m => (h.slice x.start_mem m).view),
            scan_congr x.north (fun _ m => (h.slice x.end_mem m).view),
            (h.good_slice x.wide.le x.west x.east a x.start_mem u).ten,
            (h.good_slice x.wide.le x.west x.east b x.end_mem v).ten⟩,
           h.support_eq ▸ k.eulerCount, fun j =>
             ⟨_, h.extendsColors x.time_lt.le (k.support j).choose_spec⟩, ?_,
           fun r => k.degree_eq (h.symm.extendsColors x.time_lt.le r)⟩
   intro _ _ f v d
   exact k.unique_coeff (h.symm.extendsColors x.time_lt.le v)
     (fun g w => h.support_eq.symm ▸ d _ (h.extendsColors x.time_lt.le w))

lemma thinBox (k : AdmitsProjection W a b l r) : AdmitsProjection Z a b l r := by
   have z : W.support∩cube a b l r = Z.support∩cube a b l r :=
     Set.ext fun x => ⟨fun y => ⟨(h _ y.2.1 _ y.2.2 _).1.mp y.1, y.2⟩,
       fun y => ⟨(h _ y.2.1 _ y.2.2 _).1.mpr y.1, y.2⟩⟩

   obtain ⟨p, e, g⟩ := k
   refine ⟨p, ?_, z ▸ g⟩
   rintro ⟨x, y, v⟩ t
   rw [←z] at t
   rw [←(h x t.2.1 y t.2.2 v).2 t.1]
   exact e _ t

lemma restrict {c d s t} (i : a ≤ c) (j : d ≤ b) (g : l ≤ s) (k : t ≤ r) : AgreeOnBox W Z c d s t :=
   fun _ m _ n => h _ (Icc_subset_Icc i j m) _ (Icc_subset_Icc g k n)

lemma tiledMap {i : Diagram.MovieMap A B} (k : TiledMap true W a b l r i) :
    TiledMap true Z a b l r i := by
   induction k with
   | single v w n =>
     let x := v.boundaryReadings
     exact .single (h.realizesMap v (n rfl).1 (n rfl).2) (h.thinBox w)
       (fun _ => ⟨h.good_slice x.wide.le x.west x.east _ x.start_mem (n rfl).1,
            h.good_slice x.wide.le x.west x.east _ x.end_mem (n rfl).2⟩)
   | v s t i j =>
       exact (i (h.restrict le_rfl t.lt.le le_rfl le_rfl)).v
         (j (h.restrict s.lt.le le_rfl le_rfl le_rfl))
   | row s t i j =>
       exact (i (h.restrict le_rfl le_rfl le_rfl t.wide.le)).row
          (j (h.restrict le_rfl le_rfl s.wide.le le_rfl))
   | eqv _ e i=>exact (i h).eqv e

lemma pullback {f} (u : SupportedIsotopy (RegularSides.constraints a b l r) f) (s) :
    AgreeOnBox (W.pullback (f s)) (Z.pullback (f s)) a b l r :=
  fun t m x n v =>
    let w := (isotopy_mem_box_iff u s (t, x, v)).mpr ⟨m, n⟩
    let i := h _ w.1 _ w.2 (f s (t, x, v)).2.2
    ⟨i.1, fun y => congrArg (fun z => ContinuousLinearMap.comp z (fderiv ℝ (f s) (t, x, v)))
        (i.2 y)⟩

/-- Locality among open regions. -/
theorem represents {f : Equivariant.MovieMap A B} (p : Represents W a b l r f)
    (k : RegularSides Z a b l r) : Represents Z a b l r f :=
   let ⟨_, ui, g, _⟩ := p.sides.exists_generic_isotopy
   represents_iff_ordinary.mpr ⟨_, k.deforms ui, (h.pullback ui 1).tiledMap
      (p.ordinary.tiledMap_of_subdivision (p.sides.deforms ui) g)⟩

end AgreeOnBox

end

end OAI.Geometry.Skein.TangleMovie.Equivariant

/-! ## Disks and gaps -/

namespace OAI.Geometry.Skein.TangleMovie.RegularEnds

noncomputable section
open Projection
open Set Filter Function
open scoped Classical _root_.Topology ContDiff

open scoped RegularEndTransfer
open GenericProjection

transfer_to_regular_ends GenericProjection.locallyCompact_verticalFiber =>
  locallyCompact_verticalFiber
transfer_to_regular_ends GenericProjection.exists_disk_box => exists_disk_box
transfer_to_regular_ends GenericProjection.BoxChart.disks => BoxChart.disks
transfer_to_regular_ends GenericProjection.SeparatedEvents.eventually_separatedMorse =>
  SeparatedEvents.eventually_separatedMorse

variable {W : FramedSurface} {a b : ℝ} (p : GenericProjection.SeparatedEvents W a b)

include p
lemma SeparatedEvents.event_time_isolated (h : RegularEnds.RegularSlab (fun _ : ℝ => W) 0 a b)
    (t : ℝ) :
    ∀ᶠ u in 𝓝 t, ∀ v ∈ events W (W.slab a b), v.1 = u → u = t := by
  have act : ∀p ∈ W.slab a b, RegularPoint W p := fun _ e => RegularSlice.regularPoint (h _ e.1) e.2
  obtain ⟨R, e⟩ := exists_regular_tails (σ := fun _ : ℝ => W)
    (show IsCompact ({0} ×ˢ Icc a b) from isCompact_singleton.prod isCompact_Icc) (by
      rintro ⟨_, t⟩ ⟨rfl, v⟩;exact h t v)
  let K := W.rectangle a b (-R) R
  have s : K ⊆ W.slab a b := inter_subset_left
  have f :=
    (p.genericEvents_slab.mono s).events_finite (fun _ m => act _ (s m))
      (RegularEnds.RegularSlab.compact_rectangle h).compact
  have bound (x : SpaceTime) (i : x ∈ W.slab a b) (j : projectedTangent (W.conormal x) = 0 ∨
      ∃ y∈W.slab a b,Coincide x y) : x∈K:=by
    refine ⟨i, abs_le.mp (le_of_not_gt fun u => ?_)⟩
    have a := e (0, x.1) ⟨rfl, i.1⟩ (dx x) (le_of_lt u)
    rcases j with m|⟨_,⟨_,w⟩,d⟩
    · exact (regularFiber_params a).1 _ i.2 (congrArg Prod.fst m)
    rw [d.coordinates.1] at w
    exact d.coordinates.2.1 ((regularFiber_params a).2 i.2 w d.coordinates.2.2)
  have sub : events W (W.slab a b) ⊆ events W K := by
    rintro _ ⟨p, ⟨x, h⟩, rfl⟩
    rcases h with m|⟨q,y,g,j⟩|⟨q,y,r,z,g,h,k⟩
    · exact ⟨_, ⟨bound p x (.inl m), .inl m⟩, rfl⟩
    · exact ⟨_, ⟨bound p x (.inr ⟨_, y, g⟩), .inr (.inl ⟨_,
       bound q y (.inr ⟨_, x, g.symm⟩), g, j⟩)⟩, rfl⟩
    exact ⟨_, ⟨bound p x (.inr ⟨_, y, g⟩), .inr (.inr ⟨_,
      bound q y (.inr ⟨_, x, g.symm⟩), _,
      bound r z (.inr ⟨_, x, h.symm⟩), g, h, k⟩)⟩, rfl⟩
  have g : IsClosed (Prod.fst '' events W K \ {t}) :=
    ((f.image Prod.fst).subset sdiff_subset).isClosed
  exact (g.isOpen_compl.eventually_mem (show t ∉ _ from fun j => j.2 rfl)).mono fun u e v y b =>
    by_contra fun i => e ⟨⟨v, sub y, b⟩, i⟩

regular_end_substitution GenericProjection.SeparatedEvents.event_time_isolated =>
  RegularEnds.SeparatedEvents.event_time_isolated

end

end OAI.Geometry.Skein.TangleMovie.RegularEnds

namespace OAI.Geometry.Skein.TangleMovie.RegularEnds

noncomputable section
open scoped Matrix
open Lee Lee.Complexes Lee.Complexes.Matching Lee.Tangle Lee.Tangle.Boundary Lee.BasedTangle
  Lee.Diagram
open Classical

open Projection Projection.RectangleMap
open OAI.Topology.AlexanderSpanier
open scoped RegularEndTransfer

structure RegularTile (A B : OrientedBoundary) (u v : Word A B) where
 box : Rectangle
 boundary : Projection.BoundaryReadings box.W box.a box.b box.l box.r u v
 measure : RectangleEulerCount (box.W.rectangle box.a box.b box.l box.r) (box.W.border box.a box.b box.l box.r)
 thin : AdmitsProjection box.W box.a box.b box.l box.r

regular_end_substitution Projection.RectangleMap.RegularTile => RegularEnds.RegularTile
regular_end_substitution Projection.RectangleMap.RegularTile.box => RegularEnds.RegularTile.box
regular_end_substitution Projection.RectangleMap.RegularTile.boundary =>
  RegularEnds.RegularTile.boundary
regular_end_substitution Projection.RectangleMap.RegularTile.thin => RegularEnds.RegularTile.thin

transfer_to_regular_ends Projection.RectangleMap.RegularTile.support => RegularTile.support
transfer_to_regular_ends Projection.RectangleMap.RegularTile.border => RegularTile.border
transfer_to_regular_ends Projection.RectangleMap.RegularTile.quantumDegree =>
  RegularTile.quantumDegree
regular_end_substitution Projection.RectangleMap.RegularTile.measure =>
  RegularEnds.RegularTile.measure

open GenericProjection Equivariant

structure ElementaryTile {A B : OrientedBoundary} {u v : Word A B}
    (e : RegularEnds.RegularTile A B u v) :
    Prop where
  diagram : Elementary e.box.W e.box.a e.box.b e.box.l e.box.r
  regular_ends : e.box.W.genericOn e.box.a e.box.l e.box.r ∧ e.box.W.genericOn e.box.b e.box.l e.box.r
  disks : b0 e.support = b0 e.border

regular_end_substitution GenericProjection.ElementaryTile => RegularEnds.ElementaryTile
regular_end_substitution GenericProjection.ElementaryTile.mk => RegularEnds.ElementaryTile.mk
regular_end_substitution GenericProjection.ElementaryTile.disks => RegularEnds.ElementaryTile.disks
regular_end_substitution GenericProjection.ElementaryTile.regular_ends =>
  RegularEnds.ElementaryTile.regular_ends
regular_end_substitution GenericProjection.ElementaryTile.diagram =>
  RegularEnds.ElementaryTile.diagram

variable {A B : OrientedBoundary} {u v : Word A B} {e : RegularEnds.RegularTile A B u v}

structure ElementaryMap (e : RegularEnds.RegularTile A B u v)
    (_ : RegularEnds.ElementaryTile e) where
  matrix : WordMaps u v
  isCycle : Cycle 0 e.quantumDegree matrix
  normalized : Normalized matrix

regular_end_substitution Equivariant.ElementaryMap => RegularEnds.ElementaryMap
regular_end_substitution Equivariant.ElementaryMap.mk => RegularEnds.ElementaryMap.mk
regular_end_substitution Equivariant.ElementaryMap.isCycle => RegularEnds.ElementaryMap.isCycle
regular_end_substitution Equivariant.ElementaryMap.normalized =>
  RegularEnds.ElementaryMap.normalized
regular_end_substitution Equivariant.ElementaryMap.matrix => RegularEnds.ElementaryMap.matrix

transfer_to_regular_ends Equivariant.ElementaryMap.movieMap => ElementaryMap.movieMap

section
variable {s : RegularEnds.ElementaryTile e} (x y : RegularEnds.ElementaryMap e s)

lemma ElementaryMap.realizesMap :
    Projection.RealizesMap e.box.W e.box.a e.box.b e.box.l e.box.r x.movieMap.ordinary :=
   (e.boundary.realizesMap_iff_component_condition e.measure e.thin rfl
       x.isCycle.toOrdinary_mem).mpr
    ⟨(normalized_iff_ordinary _).mp x.normalized,
      fun v _ => (e.boundary.colorRelation_iff_points e.measure v).mp
        (e.boundary.colorRelation_full e.measure s.disks v)⟩

theorem ElementaryMap.tiledMap :
    Projection.TiledMap true e.box.W e.box.a e.box.b e.box.l e.box.r x.movieMap.ordinary :=
  .single x.realizesMap e.thin (fun _ => s.regular_ends)

open Lee.ModFour Lee.ModFour.GradedSum
open Foam

theorem ElementaryMap.nonempty_map (s : RegularEnds.ElementaryTile e) :
    Nonempty (RegularEnds.ElementaryMap e s) := by
   obtain ⟨⟨x, y, q, f, i⟩, p, d, h⟩ := e.boundary.exists_realizingMap e.measure e.thin
   change x = u at p;change y = v at d; subst x; subst y
   have eq : q = e.quantumDegree := h.q_eq
   subst q
   let p := MovieMap.mk _ _ _ f i
   have t : p.Homotopic p.project := (h.fits e.measure e.thin).update p
   have n :=
     e.boundary.realizesMap_iff_component_condition e.measure e.thin rfl p.project.isChainMap |>.mp
       (h.transport t)
   refine ⟨⟨fromOrdinary p.project.f, cycle_iff.mpr ?_, (normalized_iff_ordinary _).mpr ?_⟩⟩
   · erw [toOrdinary_fromOrdinary]
     exact ⟨p.project.isChainMap, p.homogeneous_project⟩
   erw [toOrdinary_fromOrdinary]; exact n.1

theorem ElementaryMap.homotopic : Homotopic 0 e.quantumDegree x.matrix y.matrix := by
   have h := x.realizesMap.equivalent y.realizesMap e.measure e.thin
   apply (homotopic_iff_ordinary x.isCycle.degree y.isCycle.degree).mpr
   cases h
   assumption

end

regular_end_substitution Equivariant.ElementaryMap.tiledMap => RegularEnds.ElementaryMap.tiledMap
regular_end_substitution Equivariant.ElementaryMap.nonempty_map =>
  RegularEnds.ElementaryMap.nonempty_map
regular_end_substitution Equivariant.ElementaryMap.homotopic => RegularEnds.ElementaryMap.homotopic

end

end OAI.Geometry.Skein.TangleMovie.RegularEnds

namespace OAI.Geometry.Skein.TangleMovie.RegularEnds

noncomputable section
open scoped Matrix
open Lee Lee.Complexes Lee.Complexes.Matching Lee.Tangle Lee.Tangle.Boundary Lee.BasedTangle
  Lee.Diagram
open Classical

open Projection Projection.RectangleMap
open GenericProjection Equivariant
open scoped RegularEndTransfer

inductive Subdivision : FramedSurface→ℝ→ℝ→ℝ→ℝ→Type where
  | tile {A B:OrientedBoundary} {u v:Word A B} (e:RegularEnds.RegularTile A B u v) (x:RegularEnds.ElementaryTile e):
      RegularEnds.Subdivision e.box.W e.box.a e.box.b e.box.l e.box.r
  | vertical {W:FramedSurface} {a b t l r:ℝ} (i:RegularEnds.Subdivision W a t l r) (j:RegularEnds.Subdivision W t b l r):
      RegularEnds.Subdivision W a b l r
  | horizontal {W:FramedSurface} {a b x l r:ℝ} (i:RegularEnds.Subdivision W a b l x) (j:RegularEnds.Subdivision W a b x r):
      RegularEnds.Subdivision W a b l r

variable {W : FramedSurface} {a b l r : ℝ}

def Subdivision.Tight : RegularEnds.Subdivision W a b l r → Prop :=
  Subdivision.rec
    (motive := fun _ _ _ _ _ _ => Prop)
    (fun e _ => SeparatedMorse e.box.W e.support)
    (fun _ _ => And)
    (fun _ _ => And)

abbrev HasTightSubdivision (W : FramedSurface) (a b l r : ℝ) :=
  ∃ x : RegularEnds.Subdivision W a b l r, x.Tight

lemma HasTightSubdivision.vertical {t : ℝ}
    (h : RegularEnds.HasTightSubdivision W a t l r) (k : RegularEnds.HasTightSubdivision W t b l
        r) : RegularEnds.HasTightSubdivision W a b l r := by
  obtain ⟨i, t⟩ := h
  obtain ⟨j, u⟩ := k
  exact ⟨i.vertical j, show i.Tight ∧ j.Tight from ⟨t, u⟩⟩

lemma HasTightSubdivision.horizontal {x : ℝ}
    (h : RegularEnds.HasTightSubdivision W a b l x) (k : RegularEnds.HasTightSubdivision W a b x
        r) : RegularEnds.HasTightSubdivision W a b l r := by
  obtain ⟨i, t⟩ := h
  obtain ⟨j, u⟩ := k
  exact ⟨i.horizontal j, show i.Tight ∧ j.Tight from ⟨t, u⟩⟩

variable {A B C D : OrientedBoundary}

inductive Evaluates :
   {W : FramedSurface} → {a b l r : ℝ} → RegularEnds.Subdivision W a b l r →
      {A B : OrientedBoundary} → Equivariant.MovieMap A B → Prop where
  | move {A B:OrientedBoundary} {u v:Word A B} {e:RegularEnds.RegularTile A B u v} {s:RegularEnds.ElementaryTile e}
      (z : RegularEnds.ElementaryMap e s) :
     RegularEnds.Evaluates (Subdivision.tile e s) z.movieMap
  | vertical {W:FramedSurface} {a b c l r}
      {x : RegularEnds.Subdivision W a b l r} {y : RegularEnds.Subdivision W b c l r}
      {A B : OrientedBoundary} {f g : Equivariant.MovieMap A B} (u : RegularEnds.Evaluates x f) (v : RegularEnds.Evaluates y g)
      (t : f.target = g.source) :
     RegularEnds.Evaluates (x.vertical y) (f.vertical g t)
  | horizontal {W:FramedSurface} {a b l r t}
      {x : RegularEnds.Subdivision W a b l t} {y : RegularEnds.Subdivision W a b t r}
      {A B C : OrientedBoundary} {f : Equivariant.MovieMap A B}{g : Equivariant.MovieMap B C}
      (u : RegularEnds.Evaluates x f)(v : RegularEnds.Evaluates y g) :
     RegularEnds.Evaluates (x.horizontal y) (f.horizontal g)

theorem Evaluates.tiledMap {x : RegularEnds.Subdivision W a b l r} {p : Equivariant.MovieMap A B}
    (h : RegularEnds.Evaluates x p) :
   Projection.TiledMap true W a b l r p.ordinary := by
  induction h with
  | move z => exact z.tiledMap
  | vertical _ _ _ i j => rw [MovieMap.ordinary_vertical];exact i.v j
  | horizontal _ _ i j => rw [MovieMap.ordinary_horizontal];exact i.row j

inductive ChosenMaps :
    {W : FramedSurface} → {a b l r : ℝ} → RegularEnds.Subdivision W a b l r →Type 1 where
  | move {A B:OrientedBoundary} {u v:Word A B} {e:RegularEnds.RegularTile A B u v} {s:RegularEnds.ElementaryTile e}
      (z : RegularEnds.ElementaryMap e s) :
     RegularEnds.ChosenMaps (Subdivision.tile e s)
  | vertical {W:FramedSurface} {a b c l r}
      {x : RegularEnds.Subdivision W a b l r} {y : RegularEnds.Subdivision W b c l r}
       (u : RegularEnds.ChosenMaps x) (v : RegularEnds.ChosenMaps y) :
     RegularEnds.ChosenMaps (x.vertical y)
  | horizontal {W:FramedSurface} {a b l r t}
      {x : RegularEnds.Subdivision W a b l t} {y : RegularEnds.Subdivision W a b t r}
       (u : RegularEnds.ChosenMaps x) (v : RegularEnds.ChosenMaps y) :
     RegularEnds.ChosenMaps (x.horizontal y)

theorem nonempty_chosenMaps (x : RegularEnds.Subdivision W a b l r) :
    Nonempty (RegularEnds.ChosenMaps x) := by
   induction x with
   | tile e s=>exact ⟨.move (Classical.choice (RegularEnds.ElementaryMap.nonempty_map s))⟩
   | vertical x y i j => exact ⟨.vertical (Classical.choice i) (Classical.choice j)⟩
   | horizontal x y i j => exact ⟨.horizontal (Classical.choice i) (Classical.choice j)⟩

inductive EvaluatesWith :
    {W : FramedSurface}→{a b l r : ℝ}→{x : RegularEnds.Subdivision W a b l r}→RegularEnds.ChosenMaps
      x→
     {A B : OrientedBoundary}→Equivariant.MovieMap A B→Prop where
  | move {A B:OrientedBoundary} {u v:Word A B} {e:RegularEnds.RegularTile A B u v} {s:RegularEnds.ElementaryTile e}
      (z : RegularEnds.ElementaryMap e s) :
     RegularEnds.EvaluatesWith (.move z) z.movieMap
  | vertical {W:FramedSurface} {a b c l r}
      {x : RegularEnds.Subdivision W a b l r} {y : RegularEnds.Subdivision W b c l r}
      {A B : OrientedBoundary} {f g : Equivariant.MovieMap A B} {j : RegularEnds.ChosenMaps x} {k : RegularEnds.ChosenMaps y}
      (u : RegularEnds.EvaluatesWith j f) (v : RegularEnds.EvaluatesWith k g)
      (t : f.target = g.source) :
     RegularEnds.EvaluatesWith (.vertical j k) (f.vertical g t)
  | horizontal {W:FramedSurface} {a b l r t}
      {x : RegularEnds.Subdivision W a b l t} {y : RegularEnds.Subdivision W a b t r} {j : RegularEnds.ChosenMaps x} {k : RegularEnds.ChosenMaps y}
      {A B C : OrientedBoundary} {f : Equivariant.MovieMap A B}{g : Equivariant.MovieMap B C}
      (u : RegularEnds.EvaluatesWith j f)(v : RegularEnds.EvaluatesWith k g) :
     RegularEnds.EvaluatesWith (.horizontal j k) (f.horizontal g)

theorem EvaluatesWith.evaluates {x : RegularEnds.Subdivision W a b l r}
    {s : RegularEnds.ChosenMaps x}
    {f : Equivariant.MovieMap A B} (i : RegularEnds.EvaluatesWith s f) :
      RegularEnds.Evaluates x f := by
   induction i with
   | move z => exact .move _
   | vertical _ _ t a b => exact .vertical a b t
   | horizontal _ _ a b => exact .horizontal a b

theorem exists_evaluationWith {x : RegularEnds.Subdivision W a b l r}
    (s : RegularEnds.ChosenMaps x) :
    ∃ A B, ∃ f : Equivariant.MovieMap A B, RegularEnds.EvaluatesWith s f := by
   induction s with
   | move z => exact ⟨_,_,_,.move z⟩
   | horizontal i j a b=>
      obtain ⟨_, _, _, v⟩ := a; obtain ⟨_, _, _, w⟩ := b
      cases v.evaluates.tiledMap.boundaryReadings.east.boundary_eq w.evaluates.tiledMap.boundaryReadings.west v.evaluates.tiledMap.lt.le
      exact ⟨_, _, _, .horizontal v w⟩
   | vertical i j a b =>
      obtain ⟨_, _, _, v⟩ := a; obtain ⟨_, _, _, w⟩ := b
      have I := v.evaluates.tiledMap.boundaryReadings; have J := w.evaluates.tiledMap.boundaryReadings
      cases (I.west.all _ (Set.right_mem_Icc.mpr I.time_lt.le)).boundary_eq
            (J.west.all _ (Set.left_mem_Icc.mpr J.time_lt.le))
      cases (I.east.all _ (Set.right_mem_Icc.mpr I.time_lt.le)).boundary_eq
            (J.east.all _ (Set.left_mem_Icc.mpr J.time_lt.le))
      exact ⟨_, _, _, .vertical v w (v.evaluates.tiledMap.boundaries_match w.evaluates.tiledMap)⟩

theorem exists_evaluation (x : RegularEnds.Subdivision W a b l r) :
    ∃ A B, ∃ f : Equivariant.MovieMap A B, RegularEnds.Evaluates x f :=
   let ⟨_, _, _, k⟩ := RegularEnds.exists_evaluationWith (Classical.choice (RegularEnds.nonempty_chosenMaps x)); ⟨_, _, _, k.evaluates⟩

regular_end_substitution GenericProjection.Subdivision => RegularEnds.Subdivision
regular_end_substitution GenericProjection.Subdivision.tile => RegularEnds.Subdivision.tile
regular_end_substitution GenericProjection.Subdivision.horizontal =>
  RegularEnds.Subdivision.horizontal
regular_end_substitution GenericProjection.Subdivision.vertical => RegularEnds.Subdivision.vertical
regular_end_substitution GenericProjection.Subdivision.Tight => RegularEnds.Subdivision.Tight
regular_end_substitution GenericProjection.HasTightSubdivision => RegularEnds.HasTightSubdivision
regular_end_substitution GenericProjection.HasTightSubdivision.vertical =>
  RegularEnds.HasTightSubdivision.vertical
regular_end_substitution GenericProjection.HasTightSubdivision.horizontal =>
  RegularEnds.HasTightSubdivision.horizontal
regular_end_substitution Equivariant.Evaluates => RegularEnds.Evaluates
regular_end_substitution Equivariant.Evaluates.move => RegularEnds.Evaluates.move
regular_end_substitution Equivariant.Evaluates.vertical => RegularEnds.Evaluates.vertical
regular_end_substitution Equivariant.Evaluates.horizontal => RegularEnds.Evaluates.horizontal
regular_end_substitution Equivariant.Evaluates.tiledMap => RegularEnds.Evaluates.tiledMap
regular_end_substitution Equivariant.ChosenMaps => RegularEnds.ChosenMaps
regular_end_substitution Equivariant.ChosenMaps.move => RegularEnds.ChosenMaps.move
regular_end_substitution Equivariant.ChosenMaps.vertical => RegularEnds.ChosenMaps.vertical
regular_end_substitution Equivariant.ChosenMaps.horizontal => RegularEnds.ChosenMaps.horizontal
regular_end_substitution Equivariant.nonempty_chosenMaps => RegularEnds.nonempty_chosenMaps
regular_end_substitution Equivariant.EvaluatesWith => RegularEnds.EvaluatesWith
regular_end_substitution Equivariant.EvaluatesWith.move => RegularEnds.EvaluatesWith.move
regular_end_substitution Equivariant.EvaluatesWith.vertical => RegularEnds.EvaluatesWith.vertical
regular_end_substitution Equivariant.EvaluatesWith.horizontal =>
  RegularEnds.EvaluatesWith.horizontal
regular_end_substitution Equivariant.EvaluatesWith.evaluates => RegularEnds.EvaluatesWith.evaluates
regular_end_substitution Equivariant.exists_evaluationWith => RegularEnds.exists_evaluationWith
regular_end_substitution Equivariant.exists_evaluation => RegularEnds.exists_evaluation

variable {u v : Word A B}

def regularTile
    (b : Rectangle) (o : Projection.BoundaryReadings b.W b.a b.b b.l b.r u v)
    (g : RegularEnds.RegularSlab (fun _ : ℝ => b.W) 0 b.a b.b)
    (d : AdmitsProjection b.W b.a b.b b.l b.r) :
    RegularEnds.RegularTile A B u v :=
  ⟨b, o, RegularEnds.rectangleEulerCount (σ := fun _ : ℝ => b.W) g o.regularBoundary d
      o.eulerCount_boundary, d⟩

regular_end_substitution Projection.RectangleMap.RegularTile.mk => RegularEnds.regularTile
transfer_to_regular_ends GenericProjection.SeparatedEvents.subdivision_of_elementary =>
  SeparatedEvents.subdivision_of_elementary
transfer_to_regular_ends GenericProjection.SeparatedEvents.LocallySubdivisible =>
  SeparatedEvents.LocallySubdivisible
transfer_to_regular_ends GenericProjection.SeparatedEvents.locallySubdivisible =>
  SeparatedEvents.locallySubdivisible
transfer_to_regular_ends GenericProjection.SeparatedEvents.hasTightSubdivision =>
  SeparatedEvents.hasTightSubdivision
transfer_to_regular_ends GenericProjection.exists_subdivided_isotopy => exists_subdivided_isotopy

end

end OAI.Geometry.Skein.TangleMovie.RegularEnds

namespace OAI.Geometry.Skein.TangleMovie.RegularEnds

open scoped RegularEndTransfer
open Equivariant GenericProjection

transfer_to_regular_ends GenericProjection.RegularOutside.unrestricted =>
  RegularOutside.unrestricted
transfer_to_regular_ends Projection.RegularMovie.glue => RegularMovie.glue
transfer_to_regular_ends Equivariant.RegularSides.preserved => RegularSides.preserved
transfer_to_regular_ends Equivariant.Isotopy.deforms_restrict => Isotopy.deforms_restrict
transfer_to_regular_ends Equivariant.Isotopy.deforms => Isotopy.deforms
transfer_to_regular_ends Equivariant.RegularSides.deforms => RegularSides.deforms
transfer_to_regular_ends Equivariant.RegularSides.exists_generic_isotopy =>
  RegularSides.exists_generic_isotopy

transfer_to_regular_ends Equivariant.DirectEvaluation => DirectEvaluation
transfer_to_regular_ends Equivariant.Represents => Represents
transfer_to_regular_ends Equivariant.RepresentsOrdinary => RepresentsOrdinary

transfer_to_regular_ends Equivariant.RepresentsOrdinary.sides => RepresentsOrdinary.sides
transfer_to_regular_ends Equivariant.RepresentsOrdinary.unique => RepresentsOrdinary.unique
transfer_to_regular_ends Equivariant.RepresentsOrdinary.of_deforms => RepresentsOrdinary.of_deforms

transfer_to_regular_ends Equivariant.RepresentsOrdinary.tiledMap => RepresentsOrdinary.tiledMap
open Projection
open Lee.Diagram

variable {A B : OrientedBoundary} {a b t l r x : ℝ} {W Z : FramedSurface}

theorem RepresentsOrdinary.tiledMap_of_subdivision {i : Lee.Diagram.MovieMap A B}
    (h : RegularEnds.RepresentsOrdinary W a b l r i) {Z : FramedSurface}
    (p : RegularEnds.Deforms W Z a b l r) (x : RegularEnds.Subdivision Z a b l r) :
   Projection.TiledMap true Z a b l r i :=
   let ⟨_, _, _, z⟩ := RegularEnds.exists_evaluation x
   (h.of_deforms p.symm).tiledMap ⟨_, _, _, z.tiledMap⟩
regular_end_substitution Equivariant.RepresentsOrdinary.tiledMap_of_subdivision =>
  RegularEnds.RepresentsOrdinary.tiledMap_of_subdivision

variable {f : Equivariant.MovieMap A B}

lemma DirectEvaluation.tiledMap (h : RegularEnds.DirectEvaluation W a b l r f) :
    Projection.TiledMap true W a b l r f.ordinary :=
   let ⟨_, _, z, w⟩ := h
   z.tiledMap.eqv (MovieMap.equivalent_iff_ordinary.mp w)
regular_end_substitution Equivariant.DirectEvaluation.tiledMap =>
  RegularEnds.DirectEvaluation.tiledMap
transfer_to_regular_ends Equivariant.DirectEvaluation.of_evaluation =>
  DirectEvaluation.of_evaluation

lemma DirectEvaluation.exists_equivalent (h : RegularEnds.RepresentsOrdinary W a b l r f.ordinary)
    (x : RegularEnds.Subdivision W a b l r) :
    ∃ g, RegularEnds.Evaluates x g ∧ g.Equivalent f := by
   have t := h.tiledMap_of_subdivision h.sides.refl x
   obtain ⟨_, _, p, z⟩ := RegularEnds.exists_evaluation x
   cases t.boundaryReadings.west.boundary_eq z.tiledMap.boundaryReadings.west t.lt.le
   cases t.boundaryReadings.east.boundary_eq z.tiledMap.boundaryReadings.east t.lt.le
   exact ⟨_, z, MovieMap.equivalent_iff_ordinary.mpr (RegularEnds.TiledMap.unique
         (σ := fun _ : ℝ => W) z.tiledMap t h.sides.movie.regularSlab)⟩

regular_end_substitution Equivariant.DirectEvaluation.exists_equivalent =>
  RegularEnds.DirectEvaluation.exists_equivalent

transfer_to_regular_ends Equivariant.Represents.ordinary => Represents.ordinary

transfer_to_regular_ends Equivariant.Represents.sides => Represents.sides

transfer_to_regular_ends Equivariant.represents_iff_ordinary => represents_iff_ordinary

theorem exists_representation (h : RegularEnds.RegularSides W a b l r) :
   ∃ A B, ∃ f : Equivariant.MovieMap A B, RegularEnds.Represents W a b l r f :=
   let ⟨_, ui, x, _⟩ := h.exists_generic_isotopy
   let ⟨_, _, _, z⟩ := RegularEnds.exists_evaluation x
   ⟨_, _, _, _, h.deforms ui, RegularEnds.DirectEvaluation.of_evaluation z⟩

regular_end_substitution Equivariant.exists_representation => RegularEnds.exists_representation
transfer_to_regular_ends Equivariant.RegularSides.vertical => RegularSides.vertical
transfer_to_regular_ends Equivariant.RegularSides.preserved_timeSplit =>
  RegularSides.preserved_timeSplit
transfer_to_regular_ends Equivariant.RegularSides.exists_subdivision =>
  RegularSides.exists_subdivision
transfer_to_regular_ends Equivariant.RepresentsOrdinary.vertical => RepresentsOrdinary.vertical

transfer_to_regular_ends Equivariant.RegularSides.horizontal => RegularSides.horizontal
transfer_to_regular_ends Equivariant.RegularSides.preserved_spaceSplit =>
  RegularSides.preserved_spaceSplit
transfer_to_regular_ends Equivariant.RepresentsOrdinary.horizontal => RepresentsOrdinary.horizontal

transfer_to_regular_ends Equivariant.RepresentsOrdinary.eulerCount => RepresentsOrdinary.eulerCount
transfer_to_regular_ends Equivariant.boundaryStrands_of_pullback => boundaryStrands_of_pullback
transfer_to_regular_ends Equivariant.RepresentsOrdinary.realizesMap =>
  RepresentsOrdinary.realizesMap

theorem AgreeOnBox.represents
    (h : Equivariant.AgreeOnBox W Z a b l r)
    {f : Equivariant.MovieMap A B}
    (p : RegularEnds.Represents W a b l r f)
    (k : RegularEnds.RegularSides Z a b l r) : RegularEnds.Represents Z a b l r f :=
   let ⟨_, ui, g, _⟩ := p.sides.exists_generic_isotopy
   RegularEnds.represents_iff_ordinary.mpr ⟨_, k.deforms ui, (h.pullback ui 1).tiledMap
      (p.ordinary.tiledMap_of_subdivision (p.sides.deforms ui) g)⟩
regular_end_substitution Equivariant.AgreeOnBox.represents => RegularEnds.AgreeOnBox.represents

lemma RegularSides.of_compact (p : Equivariant.RegularSides W a b l r) :
    RegularEnds.RegularSides W a b l r :=
   ⟨RegularMovie.of_compact p.movie, p.width_pos, p.left, p.right⟩

lemma Deforms.of_compact (p : Equivariant.Deforms W Z a b l r) :
    RegularEnds.Deforms W Z a b l r := by
  obtain ⟨σ, m, rfl, rfl⟩ := p
  exact ⟨σ, fun t i => ⟨RegularMovie.of_compact (m t i).1, (m t i).2⟩, rfl, rfl⟩

lemma RepresentsOrdinary.of_compact {i : Lee.Diagram.MovieMap A B}
    (p : Equivariant.RepresentsOrdinary W a b l r i) :
    RegularEnds.RepresentsOrdinary W a b l r i := by
  obtain ⟨Z, q, u⟩ := p
  exact ⟨Z, Deforms.of_compact q, u⟩

theorem RepresentsOrdinary.iff_compact {i : Lee.Diagram.MovieMap A B}
    (p : Equivariant.RegularSides W a b l r) :
   RegularEnds.RepresentsOrdinary W a b l r i ↔ Equivariant.RepresentsOrdinary W a b l r i := by
  refine ⟨?_, RepresentsOrdinary.of_compact⟩
  obtain ⟨_, _, _, z⟩ := Equivariant.exists_representation p
  intro u
  have k := u.realizesMap.boundaryReadings
  cases k.west.boundary_eq z.boundary.west k.time_lt.le
  cases k.east.boundary_eq z.boundary.east k.time_lt.le
  let t := u.unique (RepresentsOrdinary.of_compact z.ordinary)
  exact ⟨_, z.ordinary.choose_spec.1, z.ordinary.choose_spec.2.eqv t.symm⟩

theorem Represents.iff_compact (p : Equivariant.RegularSides W a b l r) :
    RegularEnds.Represents W a b l r f ↔ Equivariant.Represents W a b l r f :=
  RegularEnds.represents_iff_ordinary.trans ((RepresentsOrdinary.iff_compact p).trans
      Equivariant.represents_iff_ordinary.symm)

end OAI.Geometry.Skein.TangleMovie.RegularEnds
