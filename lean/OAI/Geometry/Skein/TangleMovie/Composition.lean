import OAI.Geometry.Skein.TangleMovie.ElementaryMaps
import OAI.Geometry.Skein.TangleMovie.Subdivision

/-!
Equivariant movie maps compose across regular seams and time slices. For a closed movie the quantum
degree is the negative Euler characteristic.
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
variable {a b t l r x : ℝ} {W Z : FramedSurface} {H : GenericProjection.PerturbationRegion}

namespace RegularSides

/-- One appropriate perturbation field. -/
def constraints (a b l r : ℝ) : GenericProjection.PerturbationRegion :=
   { GenericProjection.PerturbationRegion.unrestricted a b with
      positions := ({l, r} : Set ℝ)ᶜ
      isOpen_positions := isOpen_compl_iff.mpr (isClosed_singleton.union isClosed_singleton)
   }

lemma preserved (h : RegularSides W a b l r) : RegularOutside W (constraints a b l r) :=
   { RegularOutside.unrestricted h.regular with
     regular_seam := by
       intro x i
       have u : x = l ∨ x = r := not_not.mp i
       exact u.elim (fun p => p.symm ▸ h.left) fun p => p.symm ▸ h.right }

end RegularSides

namespace Isotopy
variable {f : ℝ→SpaceTime→SpaceTime}

lemma deforms_restrict (u : SupportedIsotopy H f) (h : RegularOutside W H) {c d : ℝ}
    (e : c < d) (p : l < r)
    (i : H.a ≤ c) (j : d ≤ H.b) (g : c ∉ H.times) (v : d ∉ H.times)
    (m : l ∉ H.positions) (n : r ∉ H.positions) :
    Deforms W (W.pullback (f 1)) c d l r := by

   refine ⟨fun t => W.pullback (f t), fun t _ =>
      ⟨⟨(u.regularMovie h _).regularSlab.part i j, e,
         u.regular_slice h _ _ ⟨i, e.le.trans j⟩ g, u.regular_slice h _ _ ⟨i.trans e.le, j⟩ v⟩, p,
         fun z k => u.regular_seam h t _ m z (Icc_subset_Icc i j k),
         fun z k => u.regular_seam h t _ n z (Icc_subset_Icc i j k)⟩, ?_, rfl⟩
   dsimp;rw [u.at_zero]; exact FramedSurface.pullback_id W

lemma deforms (u : SupportedIsotopy H f) (h : RegularOutside W H) (e : l < r)
   (m : l ∉ H.positions)(n : r ∉ H.positions) :
   Deforms W (W.pullback (f 1)) H.a H.b l r :=
   deforms_restrict u h (RegularMovie.span h.movie) e le_rfl le_rfl
     (fun p => left_notMem_Ioo (H.times_subset p))
     (fun p => right_notMem_Ioo (H.times_subset p))
     m n

end Isotopy

lemma RegularSides.deforms {f : ℝ→SpaceTime→SpaceTime} (h : RegularSides W a b l r)
    (u : SupportedIsotopy (constraints a b l r) f) :
    Deforms W (W.pullback (f 1)) a b l r :=
  Isotopy.deforms u h.preserved h.width_pos (by simp[constraints]) (by simp[constraints])

lemma RegularSides.exists_generic_isotopy (h : RegularSides W a b l r) :
   ∃ f, SupportedIsotopy (constraints a b l r) f ∧ HasTightSubdivision (W.pullback (f 1)) a b l r :=
   exists_subdivided_isotopy h.preserved h.width_pos (by simp[constraints]) (by simp[constraints])

def DirectEvaluation (W : FramedSurface) (a b l r : ℝ) {A B : OrientedBoundary}
    (f : Equivariant.MovieMap A B) :
    Prop :=
    ∃ x : Subdivision W a b l r, ∃ g, Evaluates x g ∧ g.Equivalent f

def Represents (W : FramedSurface) (a b l r : ℝ) {A B : OrientedBoundary}
    (f : Equivariant.MovieMap A B) :
    Prop :=
   ∃Z, Deforms W Z a b l r ∧ DirectEvaluation Z a b l r f

def RepresentsOrdinary (W : FramedSurface) (a b l r : ℝ) {A B : OrientedBoundary}
    (i : Diagram.MovieMap A B) :
    Prop :=
   ∃Z, Deforms W Z a b l r ∧ TiledMap true Z a b l r i

namespace MovieMap.Equivalent
variable {f g k : Equivariant.MovieMap A B}

lemma refl (f : Equivariant.MovieMap A B) : f.Equivalent f :=
  MovieMap.equivalent_iff_ordinary.mpr (MovieMap.Homotopic.refl _)

end MovieMap.Equivalent

namespace RepresentsOrdinary

variable {i j : Diagram.MovieMap A B}

lemma sides (h : RepresentsOrdinary W a b l r i) : RegularSides W a b l r :=
   RegularSides.of_deformation h.choose_spec.1

lemma unique (h : RepresentsOrdinary W a b l r i) (k : RepresentsOrdinary W a b l r j) :
    i.Homotopic j :=
    equivalent_of_deforms h.choose_spec.2 k.choose_spec.2
      (h.choose_spec.1.symm.trans k.choose_spec.1)

lemma of_deforms (h : RepresentsOrdinary W a b l r i) (u : Deforms Z W a b l r) :
    RepresentsOrdinary Z a b l r i :=
   ⟨_, u.trans h.choose_spec.1, h.choose_spec.2⟩

lemma tiledMap (h : RepresentsOrdinary W a b l r i) (w : HasTiling W a b l r) :
    TiledMap true W a b l r i := tiledMap_of_deforms h.choose_spec.2 w h.choose_spec.1.symm

theorem tiledMap_of_subdivision (h : RepresentsOrdinary W a b l r i) {Z : FramedSurface}
    (p : Deforms W Z a b l r) (x : Subdivision Z a b l r) :
   TiledMap true Z a b l r i :=
   let ⟨_, _, _, z⟩ := exists_evaluation x
   (h.of_deforms p.symm).tiledMap ⟨_, _, _, z.tiledMap⟩

end RepresentsOrdinary

namespace DirectEvaluation
variable {f : Equivariant.MovieMap A B}

lemma tiledMap (h : DirectEvaluation W a b l r f) : TiledMap true W a b l r f.ordinary :=
   let ⟨_, _, z, w⟩ := h
   z.tiledMap.eqv (MovieMap.equivalent_iff_ordinary.mp w)

lemma of_evaluation {x : Subdivision W a b l r} (z : Evaluates x f) :
    DirectEvaluation W a b l r f :=
  ⟨_, _, z, MovieMap.Equivalent.refl _⟩

lemma exists_equivalent (h : RepresentsOrdinary W a b l r f.ordinary) (x : Subdivision W a b l r) :
    ∃ g, Evaluates x g ∧ g.Equivalent f := by
   have t := h.tiledMap_of_subdivision h.sides.refl x
   obtain ⟨_, _, p, z⟩ := exists_evaluation x
   cases t.boundaryReadings.west.boundary_eq z.tiledMap.boundaryReadings.west t.lt.le
   cases t.boundaryReadings.east.boundary_eq z.tiledMap.boundaryReadings.east t.lt.le
   exact ⟨_, z, MovieMap.equivalent_iff_ordinary.mpr (TiledMap.unique (σ := fun _ :
           ℝ => W) z.tiledMap t h.sides.movie.regularSlab)⟩

end DirectEvaluation

variable {f g : Equivariant.MovieMap A B}

lemma Represents.ordinary (h : Represents W a b l r f) : RepresentsOrdinary W a b l r f.ordinary :=
   ⟨_, h.choose_spec.1, h.choose_spec.2.tiledMap⟩

lemma Represents.sides (h : Represents W a b l r f) : RegularSides W a b l r := h.ordinary.sides

theorem represents_iff_ordinary :
    Represents W a b l r f ↔ RepresentsOrdinary W a b l r f.ordinary := by
   refine ⟨Represents.ordinary, fun h => ?_⟩
   obtain ⟨_, u, x, _⟩ := h.sides.exists_generic_isotopy

   exact ⟨_, h.sides.deforms u, x, DirectEvaluation.exists_equivalent
       (h.of_deforms (h.sides.deforms u).symm) x⟩

theorem exists_representation (h : RegularSides W a b l r) :
   ∃ A B, ∃ f : Equivariant.MovieMap A B, Represents W a b l r f :=
   let ⟨_, ui, x, _⟩ := h.exists_generic_isotopy
   let ⟨_, _, _, z⟩ := exists_evaluation x
   ⟨_, _, _, _, h.deforms ui, DirectEvaluation.of_evaluation z⟩

end

end OAI.Geometry.Skein.TangleMovie.Equivariant

/-! ## Gluing open tangle movies through any admissible cuts in x and t -/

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

section vertical
namespace RegularSides

def timeSplit (a c b l r : ℝ) : GenericProjection.PerturbationRegion :=
    { constraints a b l r with
      times := Ioo a b \ {c}
      isOpen_times := isOpen_Ioo.sdiff isClosed_singleton
      times_subset := sdiff_subset }

lemma vertical (p : RegularSides W a t l r) (q : RegularSides W t b l r) : RegularSides W a b l r :=
   ⟨p.movie.glue q.movie, p.width_pos,
    fun z i => (le_total z t).elim (fun j => p.left z ⟨i.1, j⟩) (fun j => q.left z ⟨j, i.2⟩),
    fun z i => (le_total z t).elim (fun j => p.right z ⟨i.1, j⟩) (fun j => q.right z ⟨j, i.2⟩)⟩

lemma preserved_timeSplit (p : RegularSides W a t l r) (q : RegularSides W t b l r) :
    RegularOutside W (timeSplit a t b l r) :=
  { (p.vertical q).preserved with
    regular_slice := fun z i h => if e : z = t then e.symm ▸ q.movie.begin else
      ((p.vertical q).preserved.regular_slice z i fun k => h ⟨k, e⟩) }

end RegularSides

lemma RegularSides.exists_subdivision {c d} (h : RegularSides W c d l r)
    (p : SeparatedEvents W a b) (e : a ≤ c) (i : d ≤ b) : HasTightSubdivision W c d l r :=
   let pc : SeparatedEvents W c d :=
     ⟨⟨h.time_lt, h.movie.begin, h.movie.end_,
        fun _ m => p.often _ (Ico_subset_Ico e i m),
        fun _ m => p.all _ (Icc_subset_Icc e i m)⟩,
      fun _ m => p.genericEvents _ (Icc_subset_Icc e i m),
      fun _ m => p.unique_event _ (Icc_subset_Icc e i m),
      fun _ m => p.separated_morse _ (Icc_subset_Icc e i m)⟩
   pc.hasTightSubdivision h.movie.regularSlab h.width_pos h.left h.right

lemma RepresentsOrdinary.vertical {i j : Diagram.MovieMap A B} (p : RepresentsOrdinary W a t l r i)
    (q : RepresentsOrdinary W t b l r j) :
    i.target = j.source ∧ RepresentsOrdinary W a b l r (i.vcomp j) := by
   let v := p.sides;let w := q.sides
   let H := RegularSides.timeSplit a t b l r
   have m := v.preserved_timeSplit w
   obtain ⟨_, z, k⟩ := GenericProjection.exists_generic_movie m
   have n:l∉H.positions:=by simp[H,RegularSides.timeSplit,RegularSides.constraints]
   have o:r∉H.positions:=by simp[H,RegularSides.timeSplit,RegularSides.constraints]
   have e := Isotopy.deforms_restrict z m v.time_lt v.width_pos le_rfl w.time_lt.le
     (fun y => left_notMem_Ioo (H.times_subset y))
     (fun y => y.2 rfl) n o

   have e' := Isotopy.deforms_restrict z m w.time_lt w.width_pos v.time_lt.le le_rfl
     (fun y => y.2 rfl)
     (fun y => right_notMem_Ioo (H.times_subset y)) n o
   have d1 :=
     p.tiledMap_of_subdivision e ((RegularSides.of_deformation e.symm).exists_subdivision k le_rfl
         w.time_lt.le).choose
   have d2 :=
     q.tiledMap_of_subdivision e' ((RegularSides.of_deformation e'.symm).exists_subdivision k
         v.time_lt.le le_rfl).choose
   exact ⟨d1.boundaries_match d2, _, Isotopy.deforms z m v.width_pos n o, d1.v d2⟩

end vertical

section horizontal
namespace RegularSides

def spaceSplit (a b l x r : ℝ) : GenericProjection.PerturbationRegion :=
   { constraints a b l r with
     positions := ({l, x, r} : Set ℝ)ᶜ
     isOpen_positions:= isOpen_compl_iff.mpr <| isClosed_singleton.union <|
            isClosed_singleton.union isClosed_singleton }

lemma horizontal (v : RegularSides W a b l x) (w : RegularSides W a b x r) :
    RegularSides W a b l r :=
   ⟨v.regular, v.width_pos.trans w.width_pos, v.left, w.right⟩

lemma preserved_spaceSplit (v : RegularSides W a b l x) (w : RegularSides W a b x r) :
    RegularOutside W (spaceSplit a b l x r) :=
   { (v.horizontal w).preserved with
     regular_seam := by
       intro z k
       have e : z = l ∨ z = x ∨ z = r := not_not.mp k
       rcases e with h|h|h
       · exact h.symm ▸ v.left
       · exact h.symm ▸ v.right
       exact h.symm ▸ w.right }

end RegularSides

lemma RepresentsOrdinary.horizontal {i : Diagram.MovieMap A B} {j : Diagram.MovieMap B C}
    (p : RepresentsOrdinary W a b l x i)
    (q : RepresentsOrdinary W a b x r j) :
    RepresentsOrdinary W a b l r (i.horizontalComp j) := by
   let v := p.sides;let w := q.sides
   let H := RegularSides.spaceSplit a b l x r
   have m := v.preserved_spaceSplit w
   obtain ⟨_, z, k⟩ := GenericProjection.exists_generic_movie m
   have n:l∉H.positions:=by simp[H,RegularSides.spaceSplit]
   have o:x∉H.positions:=by simp[H,RegularSides.spaceSplit]
   have a:r∉H.positions:=by simp[H,RegularSides.spaceSplit]
   have e := Isotopy.deforms z m v.width_pos n o
   have e' := Isotopy.deforms z m w.width_pos o a

   have d1 :=
     p.tiledMap_of_subdivision e ((RegularSides.of_deformation e.symm).exists_subdivision k le_rfl
         le_rfl).choose
   have d2 :=
     q.tiledMap_of_subdivision e' ((RegularSides.of_deformation e'.symm).exists_subdivision k le_rfl
         le_rfl).choose
   exact ⟨_, Isotopy.deforms z m (v.width_pos.trans w.width_pos) n a, d1.row d2⟩

end horizontal

section decoration

variable {F : ℝ→SpaceTime→SpaceTime} (u : SupportedIsotopy (RegularSides.constraints a b l r) F)
include u

open Real

lemma isotopy_mem_strip {s : ℝ} (v : SpaceTime) (m : dx v ∈ Icc l r) :
    dx (F s v) ∈ Icc l r := by
  have c:Continuous (fun x=>dx (F x v)):= dx.continuous.comp <| u.smooth.continuous.comp <|
    continuous_id.prodMk continuous_const
  have point (x : ℝ) (y : dx (F x v) = l ∨ dx (F x v) = r) (z : ℝ) :
      F z v = F x v := by
    have d : F x v ∉ (RegularSides.constraints a b l r).region := fun b => b.2 y
    have i : F x v = v := (u.diffeomorphism x).bijective.1 (u.fixes_outside _ _ d).1
    rw [←i]
    rw [(u.fixes_outside _ _ d).1, (u.fixes_outside x _ d).1]
  have left : l ≤ dx (F s v) := by
    by_contra! w

    obtain ⟨x, e⟩ :=
      intermediate_value_univ s 0 c (mem_Icc.mpr ⟨w.le, show _ ≤
            dx (F 0 v) from u.at_zero.symm ▸ m.1⟩)
    dsimp only at e
    rw [point x (.inl e) s, e] at w
    exact lt_irrefl _ w
  refine ⟨left, ?_⟩
  by_contra! w
  obtain ⟨x, e⟩ :=
    intermediate_value_univ 0 s c (mem_Icc.mpr ⟨show dx (F 0 v) ≤ _ from u.at_zero.symm ▸ m.2,
          w.le⟩)
  dsimp only at e
  rw [point x (.inr e) s, e] at w
  exact lt_irrefl _ w

lemma isotopy_mem_strip_iff (s) (v) : dx (F s v) ∈ Icc l r ↔ dx v ∈ Icc l r :=
  ⟨fun m => (SmoothInvertible.left_inv _ v) ▸ isotopy_mem_strip u.inverse (s := s) _ m,
      isotopy_mem_strip u v⟩

lemma isotopy_mem_box_iff (s v) : F s v ∈ cube a b l r ↔ v ∈ cube a b l r :=
  if h : v ∈ (RegularSides.constraints a b l r).region then
     and_congr (iff_of_true
        (show (F s v).1 ∈ Icc a b from Ioo_subset_Icc_self ((u.mem_region_iff s v).mpr h).1)
        (show v.1 ∈ Icc a b from Ioo_subset_Icc_self h.1))
        (isotopy_mem_strip_iff u s v)
  else by rw [(u.fixes_outside _ _ h).1]

lemma image_pullback (s) : F s '' (W.pullback (F s)).rectangle a b l r = W.rectangle a b l r := by
  have i : F s ⁻¹' W.rectangle a b l r = (W.pullback (F s)).rectangle a b l r := Set.ext fun x => by
     unfold FramedSurface.rectangle FramedSurface.slab
     simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq]
     have h : ( (F s x).1 ∈ Icc a b ∧ (F s x).2.1 ∈ Icc l r) ↔
        x.1 ∈ Icc a b ∧ x.2.1 ∈ Icc l r := isotopy_mem_box_iff u s x
     change _ ↔ (_ ∧ F s x ∈ W.support) ∧ _
     tauto
  rw [←i]
  exact (u.diffeomorphism s).bijective.2.image_preimage _

open OAI.Topology.AlexanderSpanier

omit u in
lemma RepresentsOrdinary.eulerCount {i : Diagram.MovieMap A B}
    (k : RepresentsOrdinary W a b l r i) :
    EulerBound (W.rectangle a b l r) 3 (boundaryCard A B - i.q) := by
   obtain ⟨_, z, g, _⟩ := k.sides.exists_generic_isotopy
   rw [←image_pullback z 1]
   exact (k.tiledMap_of_subdivision (k.sides.deforms z) g).realizesMap.eulerCount.image
     (z.diffeomorphism _).smooth.continuous.continuousOn (z.diffeomorphism _).bijective.1.injOn

lemma pullback_slice {e : ℝ} (w : e ∉ Ioo a b) (s) :
    (W.pullback (F s)).slice e = W.slice e :=
   slice_pullback_eq _ u.smooth fun _ => (u.fixes_outside _ _ fun h => w h.1).1

lemma fixed_of_outside {e : ℝ} (w : e ∉ Ioo a b) (s z) :
    F s (e, z) = (e, z) := (u.fixes_outside _ _ fun h => w h.1).1

lemma extendsColors_pullback {y z : Word A B} {i j g} (s) :
   ExtendsColors (W.pullback (F s)) a b l r y z (g ∘ F s) i j ↔
   ExtendsColors W a b l r y z g i j := by
  have m(t) (k : t ∉ Ioo a b) (y : Word A B) (p) :
      ColoredSlice (W.pullback (F s)) t l r y (g ∘ F s) p ↔
         ColoredSlice W t l r y g p := by
     unfold ColoredSlice
     rw [pullback_slice u k]
     simp only [comp_apply, fixed_of_outside u k]
  have f := u.diffeomorphism s
  constructor
  · intro h
    refine ⟨?_, (m a left_notMem_Ioo _ _).mp h.bottom, (m b right_notMem_Ioo _ _).mp h.top⟩

    have q := h.cont.comp f.smooth_inverse.continuous.continuousOn
      (show MapsTo f.inverse (W.rectangle a b l r) _ from by
         rw[←image_pullback u s];rintro _ ⟨_, i, rfl⟩; rw[f.left_inv];exact i)
    exact q.congr fun x _ => congrArg _ (f.right_inv x).symm
  intro h
  exact ⟨h.cont.comp f.smooth.continuous.continuousOn
           (by rw[←image_pullback u (W := W) s]; exact mapsTo_image ..),
     (m a left_notMem_Ioo _ _).mpr h.bottom, (m b right_notMem_Ioo _ _).mpr h.top⟩

lemma boundaryStrands_of_pullback {x : ℝ} (v : RegularSides W a b l r)
    (q : W.regularSide a b x)
    {s} (p : BoundaryStrands (W.pullback (F s)) a b x A) :
    BoundaryStrands W a b x A := by
   obtain ⟨_, n⟩ := v.movie.regularSlab.exists_boundaryStrands v.time_lt.le q
   have e := p.all _ (left_mem_Icc.mpr v.time_lt.le)
   have i := n.self_of_nhds
   change BoundaryStrands W _ _ _ _ at i
   rw [pullback_slice u left_notMem_Ioo] at e
   exact (e.boundary_eq (i.all _ (left_mem_Icc.mpr v.time_lt.le))).symm ▸ i

omit u in
theorem RepresentsOrdinary.realizesMap {i : Diagram.MovieMap A B}
    (k : RepresentsOrdinary W a b l r i) :
    RealizesMap W a b l r i := by
   have h := k.sides
   obtain ⟨f, z, g, _⟩ := h.exists_generic_isotopy
   let e := (k.tiledMap_of_subdivision (h.deforms z) g).realizesMap
   let q := z.diffeomorphism 1

   have s := e.boundaryReadings.south;have t := e.boundaryReadings.north
   unfold HorizontalReading at s t
   rw [pullback_slice z left_notMem_Ioo] at s
   rw [pullback_slice z right_notMem_Ioo] at t
   have pull {g} {y w : Word A B} {i j} (pr : ExtendsColors (W.pullback (f 1)) a b l r
         (y : Word A B) w g i j) :
        ExtendsColors W a b l r y w (g ∘ q.inverse) i j := by
     apply (extendsColors_pullback z 1).mp
     rw [comp_assoc, show q.inverse ∘ f 1 = id from funext q.left_inv, comp_id]
     exact pr
   refine ⟨⟨h.time_lt, boundaryStrands_of_pullback z h h.left e.west,
         boundaryStrands_of_pullback z h h.right e.east, s, t,
      FramedSurface.genericOn.ten (fun _ _ => h.movie.begin _), FramedSurface.genericOn.ten (fun _ _ => h.movie.end_ _)⟩,
      k.eulerCount, ?_, ?_, fun hh => e.degree_eq ((extendsColors_pullback z 1).mpr hh)⟩
   · intro a b i
     obtain ⟨_, r⟩ := e.support i
     exact ⟨_, pull r⟩
   intro _ _ p m n
   refine e.unique_coeff ((extendsColors_pullback z 1).mpr m) ?_
   intro d u x y

   exact (congrArg _ (q.left_inv x)).symm.trans
      (n _ (pull u) <| (image_pullback (W:=W) z 1) ▸ mem_image_of_mem (f 1) y)

end decoration

open OAI.Topology.AlexanderSpanier

variable {f : Equivariant.MovieMap A B}

lemma Represents.boundary (k : Represents W a b l r f) :
    BoundaryReadings W a b l r f.source f.target := k.ordinary.realizesMap.boundaryReadings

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
open Set Filter Function GenericProjection
open scoped ContDiff _root_.Topology
variable {a b t l r x : ℝ} {W Z : FramedSurface}

abbrev ClosedMap := Equivariant.MovieMap emptyBoundary emptyBoundary

def EvaluatesClosed (W : FramedSurface) (a b : ℝ) (f : Equivariant.ClosedMap) : Prop :=
   ∃ Z, (movieCondition a b).ConnectedBy W Z ∧
      ∃l r, Encloses Z a b l r ∧ DirectEvaluation Z a b l r f

namespace EvaluatesClosed
variable {f g : Equivariant.ClosedMap}

lemma ordinary (h : EvaluatesClosed W a b f) : ClosedMovieMap W a b f.ordinary :=
    let ⟨_, p, _, _, ui, v⟩ := h; ⟨_, p, _, _, ui, v.tiledMap⟩

lemma of_box (h : Represents W a b l r f)
    (m : Encloses W a b l r) : EvaluatesClosed W a b f := by
   obtain ⟨j, k, y, _⟩ := h.sides.exists_generic_isotopy
   let Z := W.pullback (j 1)
   have p := h.sides.deforms k
   have i : Encloses Z a b l r := by

     have span (z : SpaceTime) : z.1 ∈ Icc a b→ (j 1 z).1 ∈ Icc a b := by
        intro e
        by_cases v : z ∈ (RegularSides.constraints a b l r).region
        · exact Ioo_subset_Icc_self ((k.mem_region_iff 1 z).mpr v).1
        rw[(k.fixes_outside 1 z v).1];exact e

     have x (z : SpaceTime) (e : z ∈ Z.slab a b) : dx z ∈ Ioo l r := by
        have h : (j 1 z) ∈ W.slab a b := ⟨span z e.1, e.2⟩
        have v : dx (j 1 z) ∈ Ioo l r := ⟨m.1 _ h, m.2 _ h⟩
        have e := (isotopy_mem_strip_iff k _ z).mp (Ioo_subset_Icc_self v)
        have n : dx z ≠ l ∧ dx z ≠ r := by
           by_contra! a
           have t : dx z = l ∨ dx z = r := or_iff_not_imp_left.mpr a
           rw[(k.fixes_outside 1 z fun m => m.2 t).1] at v
           exact t.elim (ne_of_gt v.1) (ne_of_lt v.2)
        exact ⟨e.1.lt_of_ne n.1.symm, e.2.lt_of_ne n.2⟩
     exact ⟨fun z e => (x z e).1, fun z e => (x z e).2⟩
   let ⟨σ, v, m, n⟩ := p
   exact ⟨Z, ⟨σ, fun p d => (v _ d).1, m, n⟩, _, _, i, y, DirectEvaluation.exists_equivalent
       (h.ordinary.of_deforms p.symm) y⟩

end EvaluatesClosed

end

end OAI.Geometry.Skein.TangleMovie.Equivariant
