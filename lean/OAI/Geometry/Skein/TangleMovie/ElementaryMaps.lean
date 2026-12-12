import OAI.Geometry.Skein.Projection.BoundaryDegrees
import OAI.Geometry.Skein.Projection.ClosedMovieMap
import OAI.Geometry.Skein.TangleMovie.ElementaryTiles
import OAI.Geometry.Skein.TangleMovie.Equivariant

/-!
Normalize the chain map of each elementary tile on its positive state and compose the maps along a
subdivision.
-/

/-! ## Elementary tangle-movie maps -/

namespace OAI.Geometry.Skein.TangleMovie.Equivariant

noncomputable section
open scoped Matrix
open Lee Lee.Complexes Lee.Complexes.Matching Lee.Tangle Lee.Tangle.Boundary Lee.BasedTangle
  Lee.Diagram
open Classical

attribute [-simp] sign_of_ne

variable {A B C D : OrientedBoundary}
open Foam

open Projection Projection.RectangleMap
open GenericProjection

variable {u v : Word A B} {e : RegularTile A B u v}

structure ElementaryMap (e : RegularTile A B u v) (_ : ElementaryTile e) where
  matrix : WordMaps u v
  isCycle : Cycle 0 e.quantumDegree matrix
  normalized : Normalized matrix

namespace ElementaryMap
variable {s : ElementaryTile e} (x : ElementaryMap e s)

def movieMap : Equivariant.MovieMap A B := ⟨u, v, e.quantumDegree, x.matrix, x.isCycle⟩

def ordinary : e.Map := ⟨toOrdinary x.matrix, x.isCycle.toOrdinary_mem⟩

lemma matchesTile :
    e.Normalized x.ordinary :=
  ⟨(normalized_iff_ordinary _).mp x.normalized, e.constantOnComponents s.disks⟩

theorem tiledMap : TiledMap true e.box.W e.box.a e.box.b e.box.l e.box.r x.movieMap.ordinary :=
  .single x.matchesTile.works e.thin (fun _ => s.regular_ends)

open Lee.ModFour Lee.ModFour.GradedSum

theorem nonempty_map (s : ElementaryTile e) : Nonempty (ElementaryMap e s) := by
   let p := Lee.Diagram.MovieMap.mk _ _ _ _ e.chainMap.prop
   have t : RealizesMap _ _ _ _ _ p := e.normalized_chainMap.works
   have w := t.fits e.measure e.thin
   let i : e.Map := ⟨_, p.project.isChainMap⟩
   have h : e.Normalized i := e.project w
   refine ⟨⟨fromOrdinary i.val, cycle_iff.mpr ?_, (normalized_iff_ordinary _).mpr ?_⟩⟩
   · rw [toOrdinary_fromOrdinary]
     exact ⟨i.prop, p.homogeneous_project⟩
   rw [toOrdinary_fromOrdinary]
   exact h.base_coeff

theorem homotopic (y : ElementaryMap e s) : Homotopic 0 e.quantumDegree x.matrix y.matrix :=
   (homotopic_iff_ordinary x.isCycle.degree y.isCycle.degree).mpr
     ((e.canonical x.matchesTile).symm.trans (e.canonical y.matchesTile))

end ElementaryMap

end

end OAI.Geometry.Skein.TangleMovie.Equivariant

/-!
## Chain-level tangle-movie calculations

For now fix even the **representative** of the smooth movie.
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

open Projection Projection.RectangleMap GenericProjection

inductive Evaluates :
   {W : FramedSurface} → {a b l r : ℝ} → Subdivision W a b l r →
      {A B : OrientedBoundary} → Equivariant.MovieMap A B → Prop where
  | move {A B:OrientedBoundary} {u v:Word A B} {e:RegularTile A B u v} {s:ElementaryTile e}
      (z : ElementaryMap e s) :
     Evaluates (Subdivision.tile e s) z.movieMap
  | vertical {W:FramedSurface} {a b c l r}
      {x : Subdivision W a b l r} {y : Subdivision W b c l r}
      {A B : OrientedBoundary} {f g : Equivariant.MovieMap A B} (u : Evaluates x f) (v : Evaluates y g)
      (t : f.target = g.source) :
     Evaluates (x.vertical y) (f.vertical g t)
  | horizontal {W:FramedSurface} {a b l r t}
      {x : Subdivision W a b l t} {y : Subdivision W a b t r}
      {A B C : OrientedBoundary} {f : Equivariant.MovieMap A B}{g : Equivariant.MovieMap B C}
      (u : Evaluates x f)(v : Evaluates y g) :
     Evaluates (x.horizontal y) (f.horizontal g)

variable {W : FramedSurface} {a b l r : ℝ}

theorem Evaluates.tiledMap {x : Subdivision W a b l r} {p : Equivariant.MovieMap A B}
    (h : Evaluates x p) :
   TiledMap true W a b l r p.ordinary := by
  induction h with
  | move z => exact z.tiledMap
  | vertical _ _ _ i j => rw [MovieMap.ordinary_vertical];exact i.v j
  | horizontal _ _ i j => rw [MovieMap.ordinary_horizontal];exact i.row j

inductive ChosenMaps : {W : FramedSurface} → {a b l r : ℝ} → Subdivision W a b l r →Type 1 where
  | move {A B:OrientedBoundary} {u v:Word A B} {e:RegularTile A B u v} {s:ElementaryTile e}
      (z : ElementaryMap e s) :
     ChosenMaps (Subdivision.tile e s)
  | vertical {W:FramedSurface} {a b c l r}
      {x : Subdivision W a b l r} {y : Subdivision W b c l r}
       (u : ChosenMaps x) (v : ChosenMaps y) :
     ChosenMaps (x.vertical y)
  | horizontal {W:FramedSurface} {a b l r t}
      {x : Subdivision W a b l t} {y : Subdivision W a b t r}
       (u : ChosenMaps x) (v : ChosenMaps y) :
     ChosenMaps (x.horizontal y)

theorem nonempty_chosenMaps (x : Subdivision W a b l r) : Nonempty (ChosenMaps x) := by
   induction x with
   | tile e s=>exact ⟨.move (Classical.choice (ElementaryMap.nonempty_map s))⟩
   | vertical x y i j => exact ⟨.vertical (Classical.choice i) (Classical.choice j)⟩
   | horizontal x y i j => exact ⟨.horizontal (Classical.choice i) (Classical.choice j)⟩

inductive EvaluatesWith :
    {W : FramedSurface}→{a b l r : ℝ}→{x : Subdivision W a b l r}→ChosenMaps x→
     {A B : OrientedBoundary}→Equivariant.MovieMap A B→Prop where
  | move {A B:OrientedBoundary} {u v:Word A B} {e:RegularTile A B u v} {s:ElementaryTile e}
      (z : ElementaryMap e s) :
     EvaluatesWith (.move z) z.movieMap
  | vertical {W:FramedSurface} {a b c l r}
      {x : Subdivision W a b l r} {y : Subdivision W b c l r}
      {A B : OrientedBoundary} {f g : Equivariant.MovieMap A B} {j : ChosenMaps x} {k : ChosenMaps y}
      (u : EvaluatesWith j f) (v : EvaluatesWith k g)
      (t : f.target = g.source) :
     EvaluatesWith (.vertical j k) (f.vertical g t)
  | horizontal {W:FramedSurface} {a b l r t}
      {x : Subdivision W a b l t} {y : Subdivision W a b t r} {j : ChosenMaps x} {k : ChosenMaps y}
      {A B C : OrientedBoundary} {f : Equivariant.MovieMap A B}{g : Equivariant.MovieMap B C}
      (u : EvaluatesWith j f)(v : EvaluatesWith k g) :
     EvaluatesWith (.horizontal j k) (f.horizontal g)

theorem EvaluatesWith.evaluates {x : Subdivision W a b l r} {s : ChosenMaps x}
    {f : Equivariant.MovieMap A B} (i : EvaluatesWith s f) : Evaluates x f := by
   induction i with
   | move z => exact .move _
   | vertical _ _ t a b => exact .vertical a b t
   | horizontal _ _ a b => exact .horizontal a b

theorem exists_evaluationWith {x : Subdivision W a b l r} (s : ChosenMaps x) :
    ∃ A B, ∃ f : Equivariant.MovieMap A B, EvaluatesWith s f := by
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

theorem exists_evaluation (x : Subdivision W a b l r) :
    ∃ A B, ∃ f : Equivariant.MovieMap A B, Evaluates x f :=
   let ⟨_, _, _, k⟩ := exists_evaluationWith (Classical.choice (nonempty_chosenMaps x)); ⟨_, _, _, k.evaluates⟩

end

end OAI.Geometry.Skein.TangleMovie.Equivariant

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
open Set Filter Function
open scoped ContDiff _root_.Topology
variable {a b t l r x : ℝ} {W Z : FramedSurface}

structure RegularSides (W : FramedSurface) (a b l r : ℝ) : Prop where
    regular : AdmissibleMovie W a b
    width_pos : l < r
    left : W.regularSide a b l
    right : W.regularSide a b r

def deformationFamily (a b l r : ℝ) : PathCondition FramedSurface where
    valid σ p := RegularMovie σ p a b ∧ l < r ∧ (σ p).regularSide a b l ∧ (σ p).regularSide a b r

    germ e h := ⟨(movieCondition ..).germ e h.1, e.self_of_nhds ▸ h.2⟩
    reparam c v := ⟨v.1.pull c, v.2⟩

abbrev Deforms (W Z : FramedSurface) (a b l r : ℝ) : Prop :=
  (deformationFamily a b l r).ConnectedBy W Z

variable {d : Bool} {i j : Diagram.MovieMap A B}

namespace RegularSides

lemma movie (h : RegularSides W a b l r) : RegularMovie (fun _ : ℝ => W) 0 a b := h.regular

lemma time_lt (h : RegularSides W a b l r) : a < b := h.movie.span

lemma constantFamily (h : RegularSides W a b l r) : (deformationFamily a b l r).Admissible W :=
  ⟨h.regular, h.width_pos, h.left, h.right⟩

lemma refl (h : RegularSides W a b l r) : Deforms W W a b l r :=
  PathCondition.ConnectedBy.refl h.constantFamily

lemma of_deformation (v : Deforms W Z a b l r) : RegularSides W a b l r :=
   ⟨v.first.1,v.first.2.1,v.first.2.2.1,v.first.2.2.2⟩

end RegularSides

variable {σ : ℝ→FramedSurface}

lemma deforms_of_preconnected {D : Set ℝ} (k : IsPreconnected D)
    (h : ∀p ∈ D, RegularSlab σ p a b)
    (t : ∀p ∈ D, HasTiling (σ p) a b l r)

    {p q : ℝ} (x : p ∈ D) (y : q ∈ D) (u : TiledMap true (σ p) a b l r i) :
    TiledMap true (σ q) a b l r i := by
  have m : IsPreconnected (univ : Set D) := by
    rwa [←preconnectedSpace_iff_univ, ←isPreconnected_iff_preconnectedSpace]
  let f := fun z : D => TiledMap true (σ z.val) a b l r i
  apply (show f ⟨p, x⟩ ↔ f ⟨q, y⟩ from ?_).mp u
  rw [locally_constant f (I := univ) _ m (mem_univ (⟨p, x⟩ : D)) (mem_univ ⟨q, y⟩)]
  intro z _
  obtain ⟨_, _, j, tz⟩ := t _ z.prop
  filter_upwards [continuousAt_subtype_val.eventually (tz.locally_constant (h _ z.prop))] with w jn
  obtain ⟨_, _, _, e⟩ := t _ w.prop
  have b := h _ w.prop
  have g := jn b
  apply propext
  change TiledMap .. ↔ TiledMap ..
  constructor
  · intro v
    cases v.boundaryReadings.west.boundary_eq g.boundaryReadings.west v.lt.le
    cases v.boundaryReadings.east.boundary_eq g.boundaryReadings.east v.lt.le
    exact tz.eqv ((g.unique v b))
  intro v
  cases v.boundaryReadings.west.boundary_eq tz.boundaryReadings.west v.lt.le
  cases v.boundaryReadings.east.boundary_eq tz.boundaryReadings.east v.lt.le
  cases g.boundaryReadings.west.boundary_eq e.boundaryReadings.west v.lt.le
  cases g.boundaryReadings.east.boundary_eq e.boundaryReadings.east v.lt.le
  exact e.eqv ((e.unique g b).trans (tz.unique v (h _ z.prop)))

lemma tiledMap_of_deforms
    (x : TiledMap true W a b l r i)
    (y : HasTiling Z a b l r)
    (p : Deforms W Z a b l r) :
    TiledMap true Z a b l r i := by
 obtain ⟨σ, v, rfl, rfl⟩ := p
 let U := Ioo (0 : ℝ) 1 ×ˢ Ioo a b
 obtain ⟨Θ, _, _, _, f, fc, zero, ⟨H, hc, k⟩, _, g⟩ := exists_genericPerturbation
    (B := unitSegment) isCompact_Icc (σ := σ) (fun p i => (v _ i).1)
    (U := U) (isOpen_Ioo.prod isOpen_Ioo) (subset_trans subset_rfl fun _ k => k.2)
 have peg (d : ℝ) (w : ∀p ∈ unitSegment, (σ p).regularSide a b d) :
    ∀ᶠ θ : Θ in 𝓝 0, ∀p ∈ unitSegment, ((σ p).pullback (f θ p)).regularSide a b d := by
   refine UpperCompactAt.near_uniform isCompact_Icc ?_
   intro p inP
   let F : Θ×ℝ→SpaceTime→SpaceTime := fun z => f z.1 z.2

   have n := ((v _ inP).1.pull (r := Prod.snd) (p := ((0 : Θ), p))
     (Eventually.of_forall fun _ => contDiffAt_snd)).pullback_spatial (f := F) fc
     (show SmoothInvertible (F (0, p)) from by
       simp only [F, zero]
       exact ⟨contDiff_id,Function.bijective_id,by intro y; rw [fderiv_fun_id]; exact surjective_id⟩)
     (by intro y _;exact congrFun (congrFun zero _) _)
     ⟨H, hc, Eventually.of_forall fun z => k z.1 z.2⟩
   obtain ⟨_, e⟩ := n.regularSlab.exists_boundaryStrands n.span.le (x := d) (by
     dsimp only [comp_apply, F];rw [zero, FramedSurface.pullback_id]; exact w p inP)
   exact e.mono fun _ q => q.regularSide
 obtain ⟨θ, u, left, right⟩ := (g.and_eventually
    ((peg l fun _ h => (v _ h).2.2.1).and (peg r fun _ h => (v _ h).2.2.2))).exists
 let τ (s : ℝ) := (σ s).pullback (f θ s)
 have atZ : τ 0 = σ 0 := by
   unfold τ
   rw [show f θ 0 = (fun x => x) from funext fun t => u.fixedOutside _ _
       (fun q => lt_irrefl _ q.1.1), FramedSurface.pullback_id]
 have atO : τ 1 = σ 1 := by
    unfold τ
    rw [show f θ 1 = (fun x => x) from funext fun t => u.fixedOutside _ _
        (fun q => lt_irrefl _ q.1.2), FramedSurface.pullback_id]
 rw [←atO];rw [←atZ] at x

 apply deforms_of_preconnected (σ := τ) isPreconnected_Icc
    (fun p h => (u.regularMovie p h).regularSlab)
    _ zero_mem_unitSegment one_mem_unitSegment x
 intro p d
 rcases lt_or_eq_of_le d.1 with n|rfl
 · rcases lt_or_eq_of_le d.2 with m|w'
   · let h := u.regularMovie p d
     let nice := FramedSurface.genericMovie (W := τ p) x.lt
           (fun t e => u.projectableTime p d _ ⟨⟨n, m⟩, e⟩) h rfl
     have i:(τ p).genericOn a l r:=fun _ _=>nice.first _
     have j : (τ p).genericOn b l r := fun _ _ => nice.last _
     exact exists_tiling h.regularSlab (AdmitsSubdivision.mk
         ⟨x.lt, x.wide, left p d, right p d, i.ten, j.ten⟩ i j
         (fun _ k => (nice.often _ k).mono fun _ a _ _ => a _) (fun s k => nice.all s k _ _))
   rw [w', atO];exact y
 exact ⟨_, _, _, x⟩

theorem equivalent_of_deforms (x : TiledMap true W a b l r i)
    (y : TiledMap true Z a b l r j)
    (p : Deforms W Z a b l r) :
    i.Homotopic j :=
   (tiledMap_of_deforms x ⟨_, _, _, y⟩ p).unique (σ := fun _ : ℝ => Z) (t₀ := 0) y
      (RegularSides.of_deformation p.symm).movie.regularSlab

end

end OAI.Geometry.Skein.TangleMovie.Equivariant
