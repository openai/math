import OAI.Geometry.Skein.Projection.RectangleMap
import OAI.Geometry.Skein.SignedDisk.MovieMap.RelativeIsotopy
import OAI.Geometry.Skein.SignedDisk.MovieMap.Rescaling

/-!
The map of a movie with regular end diagrams is unchanged by padding the movie with stationary
collars.
-/

/-! All-times-sharp identity, by contracting time. Padding rules. -/

namespace OAI.Geometry.Skein.SignedDisk.MovieMap

noncomputable section

set_option maxRecDepth 2000
set_option maxHeartbeats 800000

open Function
open Projection
open Lee.Diagram (OrientedBoundary)
open Set Filter
open scoped Classical _root_.Topology ContDiff

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Lee Lee.Diagram
open OAI.Topology.AlexanderSpanier (χ b0)
open SignedDisk TangleMovie TangleMovie.RegularEnds
open ResolutionCube
variable {F : Sectors} (D : WordModel F)
variable {s : Box} {W Z : FramedSurface} {a b l r t u : ℝ}
variable {A B C : OrientedBoundary} {x y z : Word A B}

def AllSharp (W : FramedSurface) (s : Box) := ∀ t ∈ times s, W.genericOn t s.l s.r

lemma constantMovie_represents_id {X : FramedCurve} (p : ValidDiagram (constantMovie X) s)
    (e : ReadsMovie X.curve s.l s.r x) :
    RepresentsOnBox (constantMovie X) s.a s.b s.l s.r (Equivariant.MovieMap.id x) := by
  have n := p.regularFamily
  have v : RegularRectangle (fun _ : ℝ => constantMovie X) 0 s.a s.b s.l s.r :=
    ⟨fun _ i _ j => (n.regularAt _ i _ j).locally_bounded,
      fun _ k => (n.regularAt _ k.1.1 _ k.2).rank _ k.1.2,
      fun _ k => (n.regularAt _ k.1.1 _ k.2).implicitSurface _ k.1.2⟩
  have h := IdentityMovie.admits_subdivision v n.time_lt n.width_pos n.left n.right (fun _ _ => by
    have w := n.bottom
    change (constantMovie X).genericOn _ _ _ at *
    simp only [FramedSurface.genericOn, slice_constantMovie] at *
    exact w)
  apply representsOnBox_iff_ordinary.mpr
  rw [Equivariant.MovieMap.ordinary_id]
  exact OrdinaryOnBox.of_tiledMap p (IdentityMovie.identity_tiledMap v h e)

namespace Stop

private def d (u : ℝ) : SpaceTime →L[ℝ] SpaceTime :=
  (u • ContinuousLinearMap.fst ℝ ℝ Space).prod (ContinuousLinearMap.snd _ _ _)

private def view (a u : ℝ) (p : SpaceTime) : SpaceTime := ((1-u)*a+u*p.1, p.2)

private lemma view_has (a u : ℝ) (p : SpaceTime) :
    HasFDerivAt (view a u) (d u) p :=
  ((hasFDerivAt_fst.const_smul u).const_add ((1-u)*a)).prodMk hasFDerivAt_snd

private def move (W : FramedSurface) (a u : ℝ) : FramedSurface :=
  ⟨view a u ⁻¹' W.support, fun p => W.conormal (view a u p) ∘L d u⟩

private lemma leaf (W : FramedSurface) (a u t) :
    (move W a u).slice t = W.slice ((1-u)*a+u*t) :=
  congrArg (FramedCurve.mk _) (funext fun _ => ContinuousLinearMap.ext fun v => by
    change W.conormal _ (u*0, v) = W.conormal _ (0, v)
    rw [mul_zero]; rfl)

private lemma panel (p : ValidDiagram W s) (g : AllSharp W s) (u) (hu : u ∈ Icc 0 1) :
    RegularBoxFamily (move W s.a) u s.a s.b s.l s.r := by
  have n := p.regularFamily
  have h {t} (i : t ∈ times s) : (1-u)*s.a+u*t ∈ times s :=
    convex_Icc _ _ (left_mem_Icc.mpr n.time_lt.le) i (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel ..)
  have seam {x} (e : W.regularSide s.a s.b x) : (move W s.a u).regularSide s.a s.b x :=
    fun _ i => by rw [leaf]; exact e _ (h i)
  have good {t} (i : t ∈ times s) : (move W s.a u).genericOn t s.l s.r := by
    rw [FramedSurface.genericOn, leaf]
    exact g _ (h i)
  refine ⟨n.time_lt, n.width_pos, ?_, seam n.left, seam n.right,
    good (left_mem_Icc.mpr n.time_lt.le), good (right_mem_Icc.mpr n.time_lt.le)⟩
  intro t i x j
  have c := n.regularAt _ (h i) _ j

  constructor
  · exact c.locally_bounded.back
      (fun z : (ℝ × ℝ) × ℝ => ((0, (1-z.1.1)*s.a+z.1.1*z.1.2), z.2))
      (d := ((u, t), x)) (by fun_prop)
  · intro v hv y
    have l :=
      IdentityMovie.surjective_conormal (σ := fun _ : ℝ => W) (o := 0) j (v := v) hv (g _ (h i))
    rw [← leaf] at l
    obtain ⟨z, k⟩ := l y
    exact ⟨(0, z), k⟩
  · intro v hv
    obtain ⟨f, k, m, w⟩ := c.implicitSurface v hv
    let b (z : ℝ × SpaceTime) := ((0 : ℝ), view s.a z.1 z.2)
    have cb : ContDiff ℝ ∞ b := by unfold b view; fun_prop
    have lb : ContinuousAt b (u, t, x, v) := cb.continuous.continuousAt
    refine ⟨f ∘ b, (lb.eventually k).mono (fun _ g => g.comp _ cb.contDiffAt), lb.eventually m, ?_⟩
    filter_upwards [lb.eventually k, lb.eventually w] with z g e a
    have dv := hasFiberDeriv (g.differentiableAt (by simp))
    rw [e a] at dv
    exact (dv.comp z.2 (view_has s.a z.1 _)).fderiv

lemma moves (p : ValidDiagram W s) (g : AllSharp W s) :
    BoxDeformation (constantMovie (W.slice s.a)) W s.a s.b s.l s.r := by
  refine ⟨_, panel p g, ?_, ?_⟩
  · have h : view s.a 0 = fun p => (s.a,p.2) := funext fun _ => by simp [view]
    unfold move constantMovie pullbackMovie
    rw [h]
    refine congrArg (FramedSurface.mk _) (funext fun _ => ContinuousLinearMap.ext fun v => ?_)
    rw [fderiv_snd]
    change W.conormal _ (0*v.1, v.2) = W.conormal _ (0, v.2)
    rw [zero_mul]
  · have h : view s.a 1 = id := funext fun _ => by simp [view]
    unfold move; rw [h]
    refine congrArg (FramedSurface.mk W.support) (funext fun _ => ContinuousLinearMap.ext
        fun v => ?_)
    change W.conormal _ (1*v.1, v.2) = W.conormal _ v
    rw [one_mul]; rfl

end Stop

/-- Sliding window. Supplies the identity `RepresentsLocalMap`, hence also the words. One can
start with either t endpoint. -/
lemma sharp_id (p : ValidDiagram W s) (g : AllSharp W s)
    (w : HorizontalReading W s.a s.l s.r x) :
    RepresentsOnBox W s.a s.b s.l s.r (Equivariant.MovieMap.id x) :=
  let m := Stop.moves p g
  (constantMovie_represents_id m.first w).of_deforms m.symm

lemma sharp_id' (p : ValidDiagram W s) (g : AllSharp W s)
    (w : HorizontalReading W s.b s.l s.r x) :
    RepresentsOnBox W s.a s.b s.l s.r (Equivariant.MovieMap.id x) := by
  obtain ⟨_, _, _, h⟩ := RepresentsOnBox.exists_representation p
  have v := sharp_id p g h.boundary.south
  obtain ⟨rfl, rfl⟩ := boundaries_eq w v.boundary.north
  cases w.word_eq v.boundary.north
  exact v

variable {D} {j : CubeHom D x y}

lemma RepresentsLocalMap.extend_forward (p : RepresentsLocalMap D W ⟨a, t, l, r⟩ j)
    (k : ValidDiagram W ⟨t, b, l, r⟩) (g : AllSharp W ⟨t, b, l, r⟩) :
    RepresentsLocalMap D W ⟨a, b, l, r⟩ j := by
  have v := p.vert (RepresentsLocalMap.identity (sharp_id k g p.shape.north))
  rwa [Morita.id_cohomComp] at v

lemma RepresentsLocalMap.extend_backward (p : RepresentsLocalMap D W ⟨t, b, l, r⟩ j)
    (k : ValidDiagram W ⟨a, t, l, r⟩) (g : AllSharp W ⟨a, t, l, r⟩) :
    RepresentsLocalMap D W ⟨a, b, l, r⟩ j := by
  have v := RepresentsLocalMap.vert (RepresentsLocalMap.identity (sharp_id' k g p.shape.south)) p
  rwa [Morita.cohomComp_id] at v

def ProductRegion (W : FramedSurface) (s : Box) : Prop :=
  ValidDiagram W s ∧ ∀ t ∈ times s, ∀ u ∈ width s, RegularFiber (W.slice t).curve u

inductive Blank : {A B : OrientedBoundary} → Word A B → Prop
| nil (A : OrientedBoundary) : Blank (.nil A)

lemma blank_clear {S : OrientedCurve} {f w} (h : ReadsStates S f l r x w)
    (g : ∀ u ∈ Icc l r, RegularFiber S u) : Blank x := by
  induction h with
  | box h =>
    cases h with
    | regularStrip => exact .nil _
    | box c => exact (c.singular (g _ ⟨c.lower.le,c.upper.le⟩)).elim
  | chain p q i k =>
    cases i (fun _ v => g _ (Icc_subset_Icc le_rfl q.ends.1.le v))
    cases k (fun _ v => g _ (Icc_subset_Icc p.ends.1.le le_rfl v))
    exact .nil _

lemma ProductRegion.basedMovie (k : ProductRegion W s) :
    ∃ A, RepresentsOnBox W s.a s.b s.l s.r (Equivariant.MovieMap.id (.nil A)) := by
  have g : AllSharp W s := fun _ i _ j =>
    let ⟨p, q⟩ := regularFiber_params (k.2 _ i _ j)
    FramedCurve.generic_of_regular _ _ p q
  obtain ⟨_, _, ⟨_, _, _, _, _⟩, z⟩ := RepresentsOnBox.exists_representation k.1
  cases blank_clear z.boundary.south (k.2 _ (left_mem_Icc.mpr z.boundary.time_lt.le))
  exact ⟨_, sharp_id k.1 g z.boundary.south⟩

lemma RepresentsLocalMap.extend_left (p : RepresentsLocalMap D W ⟨a, b, u, r⟩ j)
    (k : ProductRegion W ⟨a, b, l, u⟩) :
    RepresentsLocalMap D W ⟨a, b, l, r⟩ j := by
  obtain ⟨_, g, h⟩ := p
  obtain ⟨_, w⟩ := k.basedMovie
  cases w.boundary.east.boundary_eq h.boundary.west h.boundary.time_lt.le
  have t := w.ordinary.horizontal h.ordinary
  rw [Equivariant.MovieMap.ordinary_id, Lee.Diagram.MovieMap.left] at t
  exact ⟨_, g, representsOnBox_iff_ordinary.mpr t⟩

lemma RepresentsLocalMap.extend_right (p : RepresentsLocalMap D W ⟨a, b, l, u⟩ j)
    (k : ProductRegion W ⟨a, b, u, r⟩) :
    RepresentsLocalMap D W ⟨a, b, l, r⟩ j := by
  obtain ⟨_, g, h⟩ := p
  obtain ⟨_, w⟩ := k.basedMovie
  cases h.boundary.east.boundary_eq w.boundary.west h.boundary.time_lt.le
  have t := h.ordinary.horizontal w.ordinary
  rw [Equivariant.MovieMap.ordinary_id, Lee.Diagram.MovieMap.right] at t
  exact ⟨_, g, representsOnBox_iff_ordinary.mpr t⟩

end

end OAI.Geometry.Skein.SignedDisk.MovieMap

namespace OAI.Geometry.Skein.SignedDisk.MovieMap

noncomputable section

set_option maxRecDepth 2000
set_option maxHeartbeats 800000

open Function
open Projection
open Lee.Diagram (OrientedBoundary)
open Set Filter
open scoped Classical _root_.Topology ContDiff

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Lee Lee.Diagram
open OAI.Topology.AlexanderSpanier (χ b0)
open SignedDisk TangleMovie TangleMovie.RegularEnds
open ResolutionCube
variable {F : Sectors} (D : WordModel F)
variable {s : Box} {W Z : FramedSurface} {a b l r t u : ℝ}
variable {A B C : OrientedBoundary} {x y z : Word A B}

structure RegularOutside (W : FramedSurface) (s : Box) : Prop where
  span : s.a < s.b
  wide : s.l < s.r
  good : ∀ t, t ∉ Ioo s.a s.b → ∀ u, (W.slice t).GenericAt u
  pure : ∀ u, u ∉ Ioo s.l s.r → ∀ t, RegularFiber (W.slice t).curve u

structure RegularWithEnds (W : FramedSurface) (s : Box) :
    Prop extends MovieMap.RegularOutside W s where
  regular : ∀ t u, MovieMap.RegularSlice W t u

lemma RegularOutside.panel {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]
    {σ : J → FramedSurface} {p : J} (h : MovieMap.RegularOutside (σ p) s)
    (g : ∀ t u, RegularEnds.RegularAt σ p t u) : RegularBoxFamily σ p s.a s.b s.l s.r :=
  ⟨h.span, h.wide, fun _ _ _ _ => g ..,
    fun _ _ => h.pure _ left_notMem_Ioo _,
    fun _ _ => h.pure _ right_notMem_Ioo _,
    fun _ _ => h.good _ left_notMem_Ioo _,
    fun _ _ => h.good _ right_notMem_Ioo _⟩

lemma RegularWithEnds.validDiagram (h : RegularWithEnds W s) : ValidDiagram W s :=
  RegularOutside.panel (σ := fun _ : ℝ => W) (p := 0) h.toRegularOutside h.regular

lemma Inside.mk' {s' : Box}
    (i : s'.a ≤ s.a) (j : s.b ≤ s'.b) (p : s'.l ≤ s.l) (q : s.r ≤ s'.r) :
    Inside s s' := ⟨Icc_subset_Icc i j, Icc_subset_Icc p q⟩

lemma Inside.bounds {s' : Box} (e : Inside s s') (t : s.a < s.b) (w : s.l < s.r) :
    s'.a ≤ s.a ∧ s.b ≤ s'.b ∧ s'.l ≤ s.l ∧ s.r ≤ s'.r :=
  ⟨(e.1 (left_mem_Icc.mpr t.le)).1, (e.1 (right_mem_Icc.mpr t.le)).2,
   (e.2 (left_mem_Icc.mpr w.le)).1, (e.2 (right_mem_Icc.mpr w.le)).2⟩

private lemma RegularWithEnds.side (h : RegularWithEnds W s) (span : a < b) (wide : l < r)
    (g : ∀ u ∈ Icc l r, u ∉ Ioo s.l s.r) : ProductRegion W ⟨a, b, l, r⟩ :=
  let n u i := h.pure u (g u i)
  let m t u i : (W.slice t).GenericAt u := let ⟨c, d⟩ := regularFiber_params (n u i t); FramedCurve.generic_of_regular _ _ c d
  ⟨⟨span, wide, fun _ _ _ _ => h.regular ..,
    fun _ _ => n _ (left_mem_Icc.mpr wide.le) _,
    fun _ _ => n _ (right_mem_Icc.mpr wide.le) _, m _, m _⟩,
   fun _ _ _ i => n _ i _⟩

private lemma RegularWithEnds.end (h : RegularWithEnds W s) (span : a < b)
    (g : ∀ t ∈ Icc a b, t ∉ Ioo s.a s.b) :
    ValidDiagram W ⟨a, b, s.l, s.r⟩ ∧ AllSharp W ⟨a, b, s.l, s.r⟩ :=
  let n t i := h.good t (g t i)
  ⟨⟨span, h.wide, fun _ _ _ _ => h.regular ..,
    fun _ _ => h.pure _ left_notMem_Ioo _,
    fun _ _ => h.pure _ right_notMem_Ioo _,
    fun _ _ => n _ (left_mem_Icc.mpr span.le) _,
    fun _ _ => n _ (right_mem_Icc.mpr span.le) _⟩,
   fun _ i _ _ => n _ i _⟩

variable {D} {j : CubeHom D x y}

lemma RepresentsLocalMap.expand (p : RepresentsLocalMap D W s j) (h : RegularWithEnds W s) {s'}
    (e : Inside s s') :
    RepresentsLocalMap D W s' j := by
  obtain ⟨a, b, l, r⟩ := s'
  obtain ⟨i, k, m, n⟩ := e.bounds h.span h.wide
  dsimp only at i k m n
  have p₁ : RepresentsLocalMap D W ⟨a, s.b, s.l, s.r⟩ j := by
    rcases i.eq_or_lt with rfl|d
    · exact p
    obtain ⟨u, v⟩ := h.end d fun _ x y => y.1.not_ge x.2
    exact RepresentsLocalMap.extend_backward (y := y) (t := s.a) p u v
  have p₂ : RepresentsLocalMap D W ⟨a, b, s.l, s.r⟩ j := by
    rcases k.eq_or_lt with rfl|d
    · exact p₁
    obtain ⟨u, v⟩ := h.end d fun _ x y => y.2.not_ge x.1
    exact p₁.extend_forward u v

  have span : a < b := i.trans_lt (h.span.trans_le k)
  have p₃ : RepresentsLocalMap D W ⟨a, b, l, s.r⟩ j := by
    rcases m.eq_or_lt with rfl|d
    · exact p₂
    exact p₂.extend_left (h.side span d fun _ x y => y.1.not_ge x.2)
  rcases n.eq_or_lt with rfl|d
  · exact p₃
  exact p₃.extend_right (h.side span d fun _ x y => y.2.not_ge x.1)

lemma RepresentsLocalMap.shrink (h : RegularWithEnds W s) {s'} (e : Inside s s')
    (p : RepresentsLocalMap D W s' j) :
    RepresentsLocalMap D W s j := by
  obtain ⟨_, _, _, _, _, q⟩ := RepresentsLocalMap.some D h.validDiagram
  have g := q.expand h e
  obtain ⟨rfl, rfl⟩ := boundaries_eq p.shape.south g.shape.south
  cases p.shape.south.word_eq g.shape.south
  cases p.shape.north.word_eq g.shape.north
  exact p.unique g ▸ q

end

end OAI.Geometry.Skein.SignedDisk.MovieMap

namespace OAI.Geometry.Skein.SignedDisk.MovieMap

noncomputable section

set_option maxRecDepth 2000
set_option maxHeartbeats 800000

open Function
open Projection
open Lee.Diagram (OrientedBoundary)
open Set Filter
open scoped Classical _root_.Topology ContDiff

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Lee Lee.Diagram
open OAI.Topology.AlexanderSpanier (χ b0)
open SignedDisk TangleMovie TangleMovie.RegularEnds
open ResolutionCube
variable {F : Sectors} (D : WordModel F)
variable {s : Box}  {a b l r t u : ℝ}
variable {A B C : OrientedBoundary} {x y z : Word A B}
variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]
variable {X Y Z : MovieMap.Tangle A B}

abbrev curveData (v : ConormalField Space) : FramedCurve := ⟨support v, v⟩

abbrev surfaceData (w : ConormalField SpaceTime) : FramedSurface := ⟨support w, w⟩

abbrev Tangle.leaf (X : MovieMap.Tangle A B) := curveData X.field

abbrev Movie.wall (m : MovieMap.Movie X Y) := surfaceData m.field

lemma BoundedFamily.regularBoxLocal {w : J → ConormalField SpaceTime}
    (h : BoundedFamily (fun p => p.2.2) w) (i : J) (t x : ℝ) :
    RegularEnds.RegularAt (fun i => surfaceData (w i)) i t x := by
  refine ⟨?_, fun _ => (h.regularFamily ..).rank, fun _ => (h.regularFamily ..).form⟩
  let v (z : ((J × ℝ) × ℝ) × TransversePlane) := (z.1.1.1, z.1.1.2, z.1.2, z.2)
  obtain ⟨K, k, m⟩ := h.uniformlyBounded
  have b : UpperCompactAt (fun _ => K) ((i, t), x) := ⟨k, fun _ s => .of_forall fun _ => s⟩
  have c := b.inter _ (h.regularFamily.closed.preimage (show Continuous v by unfold v; fun_prop))
  exact Eq.mp (congrArg (fun f => UpperCompactAt f ((i, t), x))
    (funext fun _ => inter_eq_self_of_subset_right fun _ p => m _ p)) c

lemma HasBoundary.sorted {s : ConormalField TransversePlane} {L : FramedCurve} (h : HasBoundary s A)
    (p : L.fiber u = support s)
    (d : ∀ v w, L.conormal (u, v) (0, w) = s v w) :
    ∃ pts, OrderedFiber L.curve u A pts := by
  obtain ⟨pts, m, e, g⟩ := h
  refine ⟨pts, p.trans m, e, ?_⟩
  intro i
  change signOption (vx (L.conormal (u, pts i))) = _
  have f : vx (L.conormal (u, pts i)) = (s (pts i)).toLinearMap.det := by
    change det (L.conormal _ (0, 1, 0)) (L.conormal _ (0, 0, 1)) = _
    rw [d, d, det_plane]; rfl
  rw [f]
  specialize g i
  cases b : A.directions i
  · simp [b] at g
    simp [signOption, g.ne, g.not_gt]
  · simp [b] at g
    simp [signOption, g.ne', g]

lemma HasBoundary.cutSorted {v : ConormalField Space} (h : HasBoundary (MovieMap.restrict v u) A)
    (p : TransverseSlice v u) :
    ∃ pts, OrderedFiber (curveData v).curve u A pts :=
  h.sorted (Set.ext fun _ => p.mem) (fun _ _ => rfl)

lemma Tangle.sortedWest (X : MovieMap.Tangle A B) :
    ∃ pts, OrderedFiber X.leaf.curve (-1) A pts :=
  X.west.cutSorted ((X.tangleFamily.productEnds.end_hold false 0).transverseSlice X.regularFamily)

lemma Tangle.sortedEast (X : MovieMap.Tangle A B) :
    ∃ pts, OrderedFiber X.leaf.curve 1 B pts :=
  X.east.cutSorted ((X.tangleFamily.productEnds.end_hold true 0).transverseSlice X.regularFamily)

lemma PreservesOrder.sorted {w : ConormalField SpaceTime} {v : ConormalField Space}
    (h : PreservesOrder v A) (p : IsProductAt (transpose w) u v) (t : ℝ) :
    ∃ pts, OrderedFiber ((surfaceData w).slice t).curve u A pts :=
  (h t).1.sorted
    (Set.ext fun q => (support_transpose (p := (u, t, q))).symm.trans
      (p.mem.trans (h.transverseSlice t).mem)) (fun q a => p.apply (t, q) (0, 0, a))

lemma IsProductAt.leaf {w : ConormalField SpaceTime} {v : ConormalField Space}
    (h : IsProductAt w t v) :
    (surfaceData w).slice t = curveData v :=
  congrArg₂ FramedCurve.mk (Set.ext fun _ => h.mem) h.eq

lemma TransverseSlice.leaf {w : ConormalField SpaceTime} (h : TransverseSlice w t) :
    (surfaceData w).slice t = curveData (MovieMap.restrict w t) :=
  congrArg₂ FramedCurve.mk (Set.ext fun _ => h.mem) rfl

def Tangle.Sharp (X : MovieMap.Tangle A B) : Prop := ∀ u, X.leaf.GenericAt u

structure ReadsWord (X : MovieMap.Tangle A B) (x : Word A B) : Prop where
  sharp : X.Sharp
  reads : ReadsMovie X.leaf.curve (-1) 1 x

abbrev full : Box := ⟨-1, 1, -1, 1⟩

/-- Tail data for framed sheets. -/
structure CollaredAt (m : MovieMap.Movie X Y) (s : Box) : Prop where
  span : s.a < s.b
  wide : s.l < s.r
  bot : ∀ t ≤ s.a, IsProductAt m.field t X.field
  top : ∀ t ≥ s.b, IsProductAt m.field t Y.field
  west : ∀ u ≤ s.l, IsProductAt (transpose m.field) u m.leftEdge
  east : ∀ u ≥ s.r, IsProductAt (transpose m.field) u m.rightEdge

lemma Movie.collaredAt (m : MovieMap.Movie X Y) : CollaredAt m full := by
  obtain ⟨d, l, p, q⟩ := m.movieFamily.productEnds
  obtain ⟨e, k, r, s⟩ := m.movieFamily.side
  refine ⟨by norm_num [full],by norm_num [full],?_,?_,
          fun _ h => r 0 _ (h.trans_lt (neg_lt_neg k)),
          fun _ h => s 0 _ (k.trans_le h)⟩
  · rw [← m.bottom]
    exact fun _ h => p 0 _ (h.trans_lt (neg_lt_neg l))
  · rw [← m.top_eq]
    exact fun _ h => q 0 _ (l.trans_le h)

variable {m : MovieMap.Movie X Y}

lemma CollaredAt.regularWithEnds (g : CollaredAt m s) (sx : X.Sharp) (sy : Y.Sharp) :
    RegularWithEnds m.wall s := by
  refine ⟨⟨g.span, g.wide, ?_, ?_⟩, m.movieFamily.toBoundedFamily.regularBoxLocal 0⟩
  · intro t n
    rcases not_and_or.mp n with h|h
    · rw [(g.bot _ (not_lt.mp h)).leaf]; exact sx
    · rw [(g.top _ (not_lt.mp h)).leaf]; exact sy
  · intro u n t
    rcases not_and_or.mp n with h|h
    · exact ⟨_, m.west.sorted (g.west _ (not_lt.mp h)) t⟩
    · exact ⟨_, m.east.sorted (g.east _ (not_lt.mp h)) t⟩

lemma Tangle.sharp_of_range (X : MovieMap.Tangle A B)
    (sx : ∀ u ∈ Icc (-1) 1, X.leaf.GenericAt u) : X.Sharp := by
  intro u
  by_cases h : u ∈ Icc (-1 : ℝ) 1
  · exact sx u h
  have c : RegularFiber (X.still.wall.slice (-1)).curve u := by
    rcases not_and_or.mp h with h|h
    · exact ⟨_, X.still.west.sorted (X.still.collaredAt.west _ (not_le.mp h).le) _⟩
    · exact ⟨_, X.still.east.sorted (X.still.collaredAt.east _ (not_le.mp h).le) _⟩
  rw [(X.still.collaredAt.bot _ le_rfl).leaf] at c
  exact FramedCurve.generic_of_regular _ _ (regularFiber_params c).1 (regularFiber_params c).2

lemma ReadsWord.unique (p : ReadsWord X x) (q : ReadsWord X y) : x = y :=
  p.reads.word_eq q.reads

lemma Tangle.Sharp.readsWord (p : X.Sharp) : ∃ x, ReadsWord X x := by
  obtain ⟨_, _, _, _, f, e⟩ :=
    exists_moviePresentation _ _ (X.still.collaredAt.regularWithEnds p p).validDiagram
  have g := f.shape.south
  rw [e] at g
  unfold HorizontalReading at g
  rw [(X.still.collaredAt.bot _ le_rfl).leaf] at g
  cases X.sortedWest.choose_spec.boundary_eq g.ends.2.1.choose_spec
  cases X.sortedEast.choose_spec.boundary_eq g.ends.2.2.choose_spec
  exact ⟨_, p, g⟩

lemma ReadsWord.bottom (p : ReadsWord X x) (m : MovieMap.Movie X Y) :
    HorizontalReading m.wall (-1) (-1) 1 x := by
  unfold HorizontalReading
  rw [(m.collaredAt.bot _ le_rfl).leaf]
  exact p.reads

lemma ReadsWord.top (p : ReadsWord Y y) (m : MovieMap.Movie X Y) :
    HorizontalReading m.wall 1 (-1) 1 y := by
  unfold HorizontalReading
  rw [(m.collaredAt.top _ le_rfl).leaf]
  exact p.reads

def RepresentsMap (m : MovieMap.Movie X Y) (j : CubeHom D x y) : Prop :=
  RepresentsLocalMap D m.wall full j

namespace RepresentsMap

lemma some (sx : ReadsWord X x) (sy : ReadsWord Y y) (m : MovieMap.Movie X Y) :
    ∃ j : CubeHom D x y, RepresentsMap D m j :=
  RepresentsLocalMap.between D (m.collaredAt.regularWithEnds sx.sharp sy.sharp).validDiagram
    (sx.bottom m) (sy.top m)

variable {D} {j : CubeHom D x y}

lemma representsLocalMap (p : RepresentsMap D m j) : RepresentsLocalMap D m.wall full j := p

lemma unique (p : RepresentsMap D m j) {k} (q : RepresentsMap D m k) : j = k :=
  p.representsLocalMap.unique q

lemma bot (p : RepresentsMap D m j) : ReadsWord X x := by
  have s := p.representsLocalMap.picture.regularFamily.bottom
  have h := p.representsLocalMap.shape.south
  unfold FramedSurface.genericOn at s
  unfold HorizontalReading at h
  rw [(m.collaredAt.bot _ le_rfl).leaf] at s h
  exact ⟨X.sharp_of_range s, h⟩

lemma top (p : RepresentsMap D m j) : ReadsWord Y y := by
  have s := p.representsLocalMap.picture.regularFamily.top
  have h := p.representsLocalMap.shape.north
  unfold FramedSurface.genericOn at s
  unfold HorizontalReading at h
  rw [(m.collaredAt.top _ le_rfl).leaf] at s h
  exact ⟨Y.sharp_of_range s, h⟩

lemma regularWithEnds (p : RepresentsMap D m j) : RegularWithEnds m.wall full :=
  m.collaredAt.regularWithEnds p.bot.sharp p.top.sharp

lemma id (m : MovieMap.Movie X Y) (h : ∀ t u, (m.wall.slice t).GenericAt u) (p : ReadsWord X x) :
    RepresentsMap D m ((F.formal.port A B).one (D.cube x)) := by
  have q := h full.b
  rw [(m.collaredAt.top _ le_rfl).leaf] at q
  exact RepresentsLocalMap.identity (sharp_id (m.collaredAt.regularWithEnds p.sharp q).validDiagram
    (fun t _ u _ => h t u) (p.bottom m))

lemma isotopy (a : MovieMap.Isotopy X Y) (h : ∀ t, (a.step t).Sharp) (p : ReadsWord X x) :
    RepresentsMap D a.toMovie ((F.formal.port A B).one (D.cube x)) :=
  id a.toMovie (fun t => (a.transverseSlices t).leaf.symm ▸ h t) p

lemma still (p : ReadsWord X x) : RepresentsMap D X.still ((F.formal.port A B).one (D.cube x)) :=
  id X.still (fun t => (productRegion_holds X.field t).leaf.symm ▸ p.sharp) p

lemma moves {X Y : J → MovieMap.Tangle A B} {f : ∀ i, MovieMap.Movie (X i) (Y i)}
    (h : Movie.IsFamily f) (u : ∀ i, (X i).Sharp) (v : ∀ i, (Y i).Sharp)
    {a} (p : RepresentsMap D (f a) j) (b) : RepresentsMap D (f b) j := by
  apply p.representsLocalMap.moves
  let line := fun t : ℝ => a + t • (b-a)
  refine ⟨fun t => (f (line t)).wall,fun t _ => ?_,by dsimp only; rw [show line 0 = a by simp [line]],
    by dsimp only; rw [show line 1 = b by simp [line]]⟩
  have g := (h.comp (f := line) (by unfold line; fun_prop)).movieFamily.toBoundedFamily
  exact RegularOutside.panel ((f (line t)).collaredAt.regularWithEnds (u _) (v _)).toRegularOutside
    (g.regularBoxLocal t)

lemma deform (p : RepresentsMap D m j) {n} (e : Deform m n) : RepresentsMap D n j := by
  induction e with
  | path h _ _ => exact moves h (fun _ => p.bot.sharp) (fun _ => p.top.sharp) p _
  | trans _ _ ih ig => exact ig (ih p)

end RepresentsMap

end

end OAI.Geometry.Skein.SignedDisk.MovieMap
