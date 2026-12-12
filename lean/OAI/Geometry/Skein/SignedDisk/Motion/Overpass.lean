import OAI.Geometry.Skein.SignedDisk.MovieMap.BasedTangles
import OAI.Geometry.Skein.SignedDisk.MovieMap.Interchange

/-!
Moving a closed tangle above a second tangle induces a map independent of the path of placements.
-/

namespace OAI.Geometry.Skein.SignedDisk.Motion

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 60000

open Function Set Filter
open scoped Classical _root_.Topology ContDiff
open Projection
open Lee.Diagram (OrientedBoundary Word)

open MovieMap SignedDisk OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG ResolutionCube
  OAI.CategoryTheory.BigradedDG.Morita.CohomologyIso

variable {A B C D E F L R : OrientedBoundary}
variable {J K : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]
  [NormedAddCommGroup K] [NormedSpace ℝ K]

lemma placed_range (u : Tangle A B) (a : PlanarRescaling) :
    (u.place a).range = a.atQ '' u.range := by
  ext p
  constructor
  · rintro ⟨⟨x, q⟩, m, rfl⟩
    exact ⟨a.read q, ⟨_, a.support_strand.mp m, rfl⟩, a.at_read _⟩
  · rintro ⟨_, ⟨⟨x, q⟩, m, rfl⟩, rfl⟩
    exact ⟨⟨x, a.atQ q⟩, a.support_strand.mpr (by rw [a.read_at]; exact m), rfl⟩

lemma lower (u : Tangle A B) (v : Tangle C D) :
    u.lower v ↔ ∀ ⦃p⦄, p ∈ u.range → ∀ ⦃q⦄, q ∈ v.range → p.1 < q.1 :=
  ⟨by rintro h _ ⟨_,m,rfl⟩ _ ⟨_,n,rfl⟩; exact h m n,
   fun h _ m _ n => h ⟨_, m, rfl⟩ ⟨_, n, rfl⟩⟩

def Over (u : Tangle A B) (v : Tangle C D) : Prop :=
  ∀ ⦃p⦄, p ∈ u.range → ∀ ⦃q⦄, q ∈ v.range → q.2 < p.2

lemma Over.apart {u : Tangle A B} {v : Tangle C D} (h : Over u v) :
    Apart u.field v.field :=
  fun _ m n => lt_irrefl _ (h ⟨_, m, rfl⟩ ⟨_, n, rfl⟩)

lemma sole (p : Ends SignedDisk.emptyBoundary) : p.field = 0 := by
  funext v
  by_contra h
  change v ∈ MovieMap.support p.field at h
  rw [p.marked] at h
  exact Fin.elim0 h.choose

lemma west (u : Tangle SignedDisk.emptyBoundary B) : u.leftEnd = 0 := sole u.source

lemma east (u : Tangle A SignedDisk.emptyBoundary) : u.rightEnd = 0 := sole u.target

abbrev Loop := Tangle SignedDisk.emptyBoundary SignedDisk.emptyBoundary

variable {u : Loop} {v : Tangle A B}

namespace Over

def union (h : Over u v) : Tangle A B where
  field := u.field + v.field
  tangleFamily := u.tangleFamily.add v.tangleFamily (fun _ => h.apart)
  west := by change HasBoundary (u.leftEnd + v.leftEnd) A; rw [west,zero_add]; exact v.west
  east := by change HasBoundary (u.rightEnd + v.rightEnd) B; rw [east u,zero_add]; exact v.east

lemma west_eq (h : Over u v) : h.union.leftEnd = v.leftEnd := by
  change u.leftEnd + v.leftEnd = _
  rw [west, zero_add]

lemma east_eq (h : Over u v) : h.union.rightEnd = v.rightEnd := by
  change u.rightEnd + v.rightEnd = _
  rw [east, zero_add]

lemma plot {u : J → Loop} {v : J → Tangle A B}
    (f : Tangle.IsFamily u) (g : Tangle.IsFamily v) (h : ∀ t, Over (u t) (v t)) :
    Tangle.IsFamily (fun t => (h t).union) :=
  f.tangleFamily.add g (fun t => (h t).apart)

end Over

/-- An axial path for the closed input, staying high, passing from low y to high y. Read from
parameter -1 to 1. -/
@[ext] structure Overpass (u : Loop) (v : Tangle A B) where
  path : ℝ → PlanarRescaling
  plot : PlanarRescaling.plot path
  «over» (t) : Over (u.place (path t)) v
  start : (u.place (path (-1))).lower v
  finish : v.lower (u.place (path 1))

open OAI.Geometry.Skein.SignedDisk.WebSector (BoundaryDegree Base)
variable (τ : Base) {a b : WebSector.BoundaryDegree}

lemma gl (a : WebSector.BoundaryDegree) : a = MovieMap.boundaryDegree SignedDisk.emptyBoundary + a :=
  WebSector.zeroAddSymm _

lemma gr (a : WebSector.BoundaryDegree) : a = a + MovieMap.boundaryDegree emptyBoundary := WebSector.addZeroSymm _

abbrev closedBelow {τ} (x : WebComplexes τ (MovieMap.boundaryDegree SignedDisk.emptyBoundary)
      (MovieMap.boundaryDegree SignedDisk.emptyBoundary)) (y : WebComplexes τ a b) :=
  juxtapose (gl a) (gl b) x y

abbrev closedAbove {τ} (x : WebComplexes τ (MovieMap.boundaryDegree SignedDisk.emptyBoundary)
      (MovieMap.boundaryDegree SignedDisk.emptyBoundary)) (y : WebComplexes τ a b) :=
  juxtapose (gr a) (gr b) y x

namespace Overpass
variable (h : Overpass u v)

abbrev atTime (t : ℝ) : Tangle A B := (h.over t).union

lemma family : Tangle.IsFamily h.atTime :=
  Over.plot (u.plot_const.place h.plot) v.plot_const h.over

lemma low : Juxtaposed (u.place (h.path (-1))) v (h.atTime (-1)) :=
  ⟨h.start, rfl⟩

lemma high : Juxtaposed v (u.place (h.path 1)) (h.atTime 1) :=
  ⟨h.finish, add_comm _ _⟩

def enter : HomologyIso (closedBelow (u.value τ) (v.value τ)) ((h.atTime (-1)).value τ) :=
  (sideIsos h.low.left h.low.right (BaseChange.place τ u (h.path (-1)))
      (identityIso (v.value τ))).trans (h.low.baseChange τ)

def leave : HomologyIso (closedAbove (u.value τ) (v.value τ)) ((h.atTime 1).value τ) :=
  (sideIsos h.high.left h.high.right (identityIso (v.value τ)) (BaseChange.place τ u
        (h.path 1))).trans (h.high.baseChange τ)

def transportIso :
    HomologyIso (closedBelow (u.value τ) (v.value τ)) (closedAbove (u.value τ) (v.value τ)) :=
  ((h.enter τ).trans (h.family.familyTransport τ (-1) 1)).trans (h.leave τ).symm

end Overpass

structure ClosedSlide where
  slideIso : ∀ {a b} (x : WebComplexes .special (MovieMap.boundaryDegree SignedDisk.emptyBoundary) (MovieMap.boundaryDegree SignedDisk.emptyBoundary)) (y : WebComplexes .special a b),
    HomologyIso (closedBelow x y) (closedAbove x y)
  natural : ∀ {a b} {x x' : WebComplexes .special (MovieMap.boundaryDegree SignedDisk.emptyBoundary) (MovieMap.boundaryDegree SignedDisk.emptyBoundary)} {y y' : WebComplexes .special a b}
    (f : HomologyMap x x') (g : HomologyMap y y'), HomogeneousInDegreeZero f ∨ HomogeneousInDegreeZero g →
    Square (slideIso x y) (slideIso x' y') (sideMaps (gl _) (gl _) f g) (sideMaps (gr _) (gr _) g f)
  agrees : ∀ {A B} {u : Loop} {v : Tangle A B} (h : Overpass u v),
    h.transportIso .special = slideIso _ _

end

end OAI.Geometry.Skein.SignedDisk.Motion

namespace OAI.Geometry.Skein.SignedDisk.Motion

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 60000

open Function Set Filter
open scoped Classical _root_.Topology ContDiff
open Projection
open Lee.Diagram (OrientedBoundary Word)

open MovieMap SignedDisk OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG ResolutionCube
  OAI.CategoryTheory.BigradedDG.Morita.CohomologyIso

variable {A B C D E F L R : OrientedBoundary}
variable {J K : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]
  [NormedAddCommGroup K] [NormedSpace ℝ K]

open OAI.Geometry.Skein.SignedDisk.WebSector (Base)
variable {u : Loop} {v : Tangle A B}

lemma blend_plot {a b : J → PlanarRescaling} (h : PlanarRescaling.plot a)
    (k : PlanarRescaling.plot b)
    {w : J → ℝ} (d : ContDiff ℝ ∞ w) :
    PlanarRescaling.plot (fun j => (a j).blend (b j) (w j)) := by
  refine ⟨⟨smooth_mix h.1.1 k.1.1 d, smooth_mix h.1.2 k.1.2 d⟩,
    ⟨smooth_mix h.2.1 k.2.1 d, smooth_mix h.2.2 k.2.2 d⟩, ?_⟩
  intro S c
  obtain ⟨T, t, p⟩ := h.tight S c
  obtain ⟨U, r, q⟩ := k.tight S c
  let f : (TransversePlane × TransversePlane) × ℝ → TransversePlane :=
    fun z => (1-z.2) • z.1.1 + z.2 • z.1.2
  exact ⟨_, ((t.prod r).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).image
    (show Continuous f by unfold f; fun_prop),
    fun i x m => ⟨(((a i).atQ x, (b i).atQ x), weight (w i)), ⟨⟨p i m, q i m⟩, weight_mem (w i)⟩, (PlanarRescaling.blend_at ..).symm⟩⟩

namespace Overpass

def blend (h k : Overpass u v) (t : ℝ) : Overpass u v where
  path x := (h.path x).blend (k.path x) t
  plot := blend_plot h.plot k.plot contDiff_const
  «over» x := by
    have p := h.over x; have q := k.over x
    unfold Over at *
    rw [placed_range] at p q ⊢
    rintro _ ⟨_, m, rfl⟩ z n
    rw [PlanarRescaling.blend_at]
    exact lt_of_eq_of_lt (mix_self z.2 t).symm
      (mix_lt (p (mem_image_of_mem _ m) n) (q (mem_image_of_mem _ m) n) t)
  start := by
    have p := h.start; have q := k.start
    rw [lower, placed_range] at p q ⊢
    rintro _ ⟨_, m, rfl⟩ z n
    rw [PlanarRescaling.blend_at]
    exact LT.lt.trans_eq
      (mix_lt (p (mem_image_of_mem _ m) n) (q (mem_image_of_mem _ m) n) t) (mix_self _ _)
  finish := by
    have p := h.finish; have q := k.finish
    rw [lower, placed_range] at p q ⊢
    rintro z n _ ⟨_, m, rfl⟩
    rw [PlanarRescaling.blend_at]
    exact lt_of_eq_of_lt (mix_self z.1 t).symm
      (mix_lt (p n (mem_image_of_mem _ m)) (q n (mem_image_of_mem _ m)) t)

lemma blend_left (h k : Overpass u v) : h.blend k (-1) = h :=
  Overpass.ext (funext fun _ => PlanarRescaling.blend_left ..)

lemma blend_right (h k : Overpass u v) : h.blend k 1 = k :=
  Overpass.ext (funext fun _ => PlanarRescaling.blend_right ..)

end Overpass

variable (τ : Base)

lemma familyTransport_grid {p : J × K → Tangle A B} (h : Tangle.IsFamily p) (r s : J) (a b : K) :
    Commutes
      ((h.comp (contDiff_id.prodMk (contDiff_const (c := a)))).familyTransport τ r s)
      ((h.comp (contDiff_id.prodMk (contDiff_const (c := b)))).familyTransport τ r s)
      ((h.comp ((contDiff_const (c := r)).prodMk contDiff_id)).familyTransport τ a b)
      ((h.comp ((contDiff_const (c := s)).prodMk contDiff_id)).familyTransport τ a b) := by
  unfold Commutes
  rw [h.familyTransport_comp τ _ a b, h.familyTransport_comp τ _ a b,
      h.familyTransport_comp τ _ r s, h.familyTransport_comp τ _ r s]
  exact (h.familyTransport_trans τ _ _ _).trans (h.familyTransport_trans τ _ _ _).symm
  all_goals fun_prop

namespace Overpass

attribute [local irreducible] Tangle.place

lemma transportIso_familyTransport {u : J → Loop} {v : J → Tangle A B} (f : Tangle.IsFamily u)
    (g : Tangle.IsFamily v)
    (h : ∀ t, Overpass (u t) (v t)) (d : PlanarRescaling.plot (fun z : J × ℝ => (h z.1).path z.2))
    (r s : J) :
    Commutes
      (sideIsos (gl _) (gl _) (f.familyTransport τ r s) (g.familyTransport τ r s))
      (sideIsos (gr _) (gr _) (g.familyTransport τ r s) (f.familyTransport τ r s))
      ((h r).transportIso τ)
      ((h s).transportIso τ) := by
  have l : PlanarRescaling.plot (fun t => (h t).path (-1)) :=
    d.comp (contDiff_id.prodMk contDiff_const)
  have k : PlanarRescaling.plot (fun t => (h t).path 1) :=
    d.comp (contDiff_id.prodMk contDiff_const)
  have w : Tangle.IsFamily (fun z : J × ℝ => (h z.1).atTime z.2) :=
    Over.plot ((f.comp contDiff_fst).place d) (g.comp contDiff_fst)
      (fun z => (h z.1).over z.2)

  have x : Tangle.IsFamily (fun t => (h t).atTime (-1)) :=
    w.comp (contDiff_id.prodMk contDiff_const)
  have y : Tangle.IsFamily (fun t => (h t).atTime 1) :=
    w.comp (contDiff_id.prodMk contDiff_const)
  have e :=
    ((f.familyTransport_place τ l r s).byY (gl _) (gl _) (.refl (g.familyTransport τ r s))).trans
      (Juxtaposed.familyTransport τ (f.place l) g x (fun t => (h t).low) r s)
  have z :=
    (Commutes.byY (gr _) (gr _) (.refl (g.familyTransport τ r s))
      (f.familyTransport_place τ k r s)).trans
      (Juxtaposed.familyTransport τ g (f.place k) y (fun t => (h t).high) r s)
  exact (e.flip.cat (familyTransport_grid τ w r s (-1) 1)).cat z.reverse.flip

lemma transportIso_eq (h k : Overpass u v) : h.transportIso τ = k.transportIso τ := by
  have q := transportIso_familyTransport τ u.plot_const v.plot_const (h.blend k)
    (blend_plot (h.plot.comp contDiff_snd) (k.plot.comp contDiff_snd) contDiff_fst) (-1) 1
  rw [blend_left, blend_right, Tangle.IsFamily.familyTransport_const,
      Tangle.IsFamily.familyTransport_const, sideIsos_identityIso, sideIsos_identityIso] at q
  exact q.unique (.refl _)

end Overpass

end

end OAI.Geometry.Skein.SignedDisk.Motion

namespace OAI.Geometry.Skein.SignedDisk.Motion

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 60000

open Function Set Filter
open scoped Classical _root_.Topology ContDiff
open Projection
open Lee.Diagram (OrientedBoundary Word)

open MovieMap SignedDisk OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG ResolutionCube
  OAI.CategoryTheory.BigradedDG.Morita.CohomologyIso

variable {A B C D E F L R : OrientedBoundary}
variable {J K : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]
  [NormedAddCommGroup K] [NormedSpace ℝ K]

structure OverpassPath (S T : Set TransversePlane) where
  path : ℝ → PlanarRescaling
  plot : PlanarRescaling.plot path
  «over» : ∀ t, ∀ p ∈ S, ∀ q ∈ T, q.2 < ((path t).atQ p).2
  start : ∀ p ∈ S, ∀ q ∈ T, ((path (-1)).atQ p).1 < q.1
  finish : ∀ p ∈ S, ∀ q ∈ T, q.1 < ((path 1).atQ p).1

namespace OverpassPath
variable {S T : Set TransversePlane} (h : OverpassPath S T)

def overpass {u : Loop} {v : Tangle A B}
    (a : u.range ⊆ S) (b : v.range ⊆ T) : Overpass u v where
  path := h.path
  plot := h.plot
  «over» t := by
    rw [Over, placed_range]
    rintro _ ⟨_, m, rfl⟩ _ n
    exact h.over t _ (a m) _ (b n)
  start := by
    rw [lower, placed_range]
    rintro _ ⟨_, m, rfl⟩ _ n
    exact h.start _ (a m) _ (b n)
  finish := by
    rw [lower, placed_range]
    rintro _ n _ ⟨_, m, rfl⟩
    exact h.finish _ (a m) _ (b n)

lemma nonempty (s : Bornology.IsBounded S) (t : Bornology.IsBounded T) :
    Nonempty (OverpassPath S T) := by
  obtain ⟨r, v⟩ := (s.union t).subset_closedBall 0
  have b {p : TransversePlane} (h : p ∈ S ∪ T) :=
    mem_closedBall_zero_iff.mp (v h)
  simp only [Prod.norm_def, max_le_iff, Real.norm_eq_abs, abs_le] at b
  let a (x : ℝ) : PlanarRescaling := ⟨⟨1, x, one_pos⟩, ⟨1, 2*r+1, one_pos⟩⟩
  refine ⟨⟨_, PlanarRescaling.blend_plot (a (-(2*r+1))) (a (2*r+1)), ?_, ?_, ?_⟩⟩
  · intro _ p m q n
    rw [PlanarRescaling.blend_at]
    change _ < mix (2*r+1+1*p.2) (2*r+1+1*p.2) _
    rw [mix_self]
    linarith [(b (.inl m)).2.1, (b (.inr n)).2.2]
  · intro p m q n
    rw [PlanarRescaling.blend_left]
    change -(2*r+1)+1*p.1 < _
    linarith [(b (.inl m)).1.2, (b (.inr n)).1.1]
  · intro p m q n
    rw [PlanarRescaling.blend_right]
    change _ < 2*r+1+1*p.1
    linarith [(b (.inl m)).1.1, (b (.inr n)).1.2]

end OverpassPath

lemma overpass_nonempty (u : Loop) (v : Tangle A B) : Nonempty (Overpass u v) :=
  ⟨(OverpassPath.nonempty u.compact_range.isBounded v.compact_range.isBounded).some.overpass
    Subset.rfl Subset.rfl⟩

open OAI.Geometry.Skein.SignedDisk.WebSector (Base)
variable (τ : Base)

def overpassIso (u : Loop) (v : Tangle A B) :
    HomologyIso (closedBelow (u.value τ) (v.value τ)) (closedAbove (u.value τ) (v.value τ)) :=
  (overpass_nonempty u v).some.transportIso τ

lemma Overpass.transportIso_overpassIso {u : Loop} {v : Tangle A B} (h : Overpass u v) :
    h.transportIso τ = overpassIso τ u v := Overpass.transportIso_eq ..

lemma overpassIso_familyTransport {u : J → Loop} {v : J → Tangle A B} (f : Tangle.IsFamily u)
    (g : Tangle.IsFamily v)
    (r s : J) :
    Commutes
      (sideIsos (gl _) (gl _) (f.familyTransport τ r s) (g.familyTransport τ r s))
      (sideIsos (gr _) (gr _) (g.familyTransport τ r s) (f.familyTransport τ r s))
      (overpassIso τ (u r) (v r))
      (overpassIso τ (u s) (v s)) := by
  obtain ⟨_, a, c⟩ := f.tangleFamily.uniformlyBounded
  obtain ⟨_, b, d⟩ := g.tangleFamily.uniformlyBounded
  obtain ⟨l⟩ := OverpassPath.nonempty a.isBounded b.isBounded
  simpa only [Overpass.transportIso_overpassIso] using Overpass.transportIso_familyTransport τ f g
    (fun j => l.overpass ((c j).image_subset) ((d j).image_subset))
    (l.plot.comp contDiff_snd) r s

end

end OAI.Geometry.Skein.SignedDisk.Motion

namespace OAI.Geometry.Skein.SignedDisk.Motion

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 60000

open Function Set Filter
open scoped Classical _root_.Topology ContDiff
open Projection
open Lee.Diagram (OrientedBoundary Word)

open MovieMap SignedDisk OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG ResolutionCube
  OAI.CategoryTheory.BigradedDG.Morita.CohomologyIso

variable {A B C D E F L R : OrientedBoundary}
variable {J K : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]
  [NormedAddCommGroup K] [NormedSpace ℝ K]

structure AxialExchange where
  movingDisk : ℝ → DiskPlacement
  fixedDisk : DiskPlacement
  plot : DiskPlacement.plot movingDisk
  still : Still movingDisk
  above : ∀ t, ∀ p ∈ openDisk, ∀ q ∈ openDisk,
    (fixedDisk.atQ q).2 < ((movingDisk t).atQ p).2
  low : ∀ p ∈ openDisk, ∀ q ∈ openDisk,
    ((movingDisk (-1)).atQ p).1 < (fixedDisk.atQ q).1
  high : ∀ q ∈ openDisk, ∀ p ∈ openDisk,
    (fixedDisk.atQ q).1 < ((movingDisk 1).atQ p).1

namespace AxialExchange

private lemma footprint_z {p} (h : p ∈ openDisk) : -1 < p.2 ∧ p.2 < 1 := by
  change p.1^2+p.2^2 < 1 at h
  constructor <;> nlinarith [sq_nonneg p.1]

private lemma fits {x r : ℝ} (h : |x| ≤ 1 / 2) (g : -1 < r ∧ r < 1) :
    (x + 1 / 8 * r)^2 ≤ (5 / 8 : ℝ)^2 :=
  sq_le_sq.mpr (by rw [abs_le] at h ⊢; constructor <;> linarith [le_abs_self ((5 : ℝ)/8)])

private def mini (y z : ℝ) (hy : |y| ≤ 1 / 2) (hz : |z| ≤ 1 / 2) : DiskPlacement where
  y := ⟨1 / 8, y, by norm_num⟩
  z := ⟨1 / 8, z, by norm_num⟩
  scales := rfl
  inDisk := fun p h =>
    lt_of_le_of_lt (add_le_add (fits hy (openDisk_y h)) (fits hz (footprint_z h))) (by norm_num)

def standard : AxialExchange where
  movingDisk := (mini (-1/2) (1/2) (by norm_num) (by norm_num)).blend
    (mini (1/2) (1/2) (by norm_num) (by norm_num))
  fixedDisk := mini 0 (-1/2) (by norm_num) (by norm_num)
  plot := DiskPlacement.blend_plot ..
  still d := (mix_orderedSlices d (E := ℝ)).mono fun _ h => DiskPlacement.via (PlanarRescaling.ext
    (Scale.ext (h _ _) (h _ _)) (Scale.ext (h _ _) (h _ _)))
  above t p hp q hq := by
    dsimp only [DiskPlacement.blend]
    rw [PlanarRescaling.blend_at]
    change -1/2 + 1/8 * q.2 < mix (1/2 + 1/8 * p.2) (1/2 + 1/8 * p.2) t
    rw [mix_self]; linarith [(footprint_z hp).1, (footprint_z hq).2]
  low p hp q hq := by
    rw [DiskPlacement.blend_left]
    change -1/2 + 1/8 * p.1 < 0 + 1/8 * q.1
    linarith [(openDisk_y hp).2, (openDisk_y hq).1]
  high q hq p hp := by
    rw [DiskPlacement.blend_right]
    change 0 + 1/8 * q.1 < 1/2 + 1/8 * p.1
    linarith [(openDisk_y hp).1, (openDisk_y hq).2]

variable (s : AxialExchange)

def start : OrderedPlacements := ⟨s.movingDisk (-1), s.fixedDisk, s.low⟩

def finish : OrderedPlacements := ⟨s.fixedDisk, s.movingDisk 1, s.high⟩

variable {p q : Boundary} (u : BasedTangle .empty .empty) (v : BasedTangle p q)

def overpass : Overpass u.toTangle (v.toTangle.place s.fixedDisk.toPlanarRescaling) where
  path t := (s.movingDisk t).toPlanarRescaling
  plot := s.plot
  «over» t := by
    rw [Over, placed_range, placed_range]
    rintro _ ⟨_, ⟨_, m, rfl⟩, rfl⟩ _ ⟨_, ⟨_, n, rfl⟩, rfl⟩
    exact s.above t _ (u.inDisk m) _ (v.inDisk n)
  start := by
    rw [lower, placed_range, placed_range]
    rintro _ ⟨_, ⟨_, m, rfl⟩, rfl⟩ _ ⟨_, ⟨_, n, rfl⟩, rfl⟩
    exact s.low _ (u.inDisk m) _ (v.inDisk n)
  finish := by
    rw [lower, placed_range, placed_range]
    rintro _ ⟨_, ⟨_, n, rfl⟩, rfl⟩ _ ⟨_, ⟨_, m, rfl⟩, rfl⟩
    exact s.high _ (v.inDisk n) _ (u.inDisk m)

def tanglePath (t : ℝ) : BasedTangle (p.place s.fixedDisk) (q.place s.fixedDisk) where
  toTangle := (s.overpass u v).atTime t
  lhs := ((s.overpass u v).over t |>.west_eq).trans (v.place s.fixedDisk).lhs
  rhs := ((s.overpass u v).over t |>.east_eq).trans (v.place s.fixedDisk).rhs
  inDisk := fun _ m => by
    rcases ((s.overpass u v).over t).apart.union ▸ m with a | b
    · exact (u.place (s.movingDisk t)).inDisk a
    · exact (v.place s.fixedDisk).inDisk b

lemma family : BasedTangle.curve (fun t => s.tanglePath u v t) :=
  (s.overpass u v).family

end AxialExchange

namespace ClosedSlide

local notation "σ" => WebSector.Base.special

variable (S : ClosedSlide)

lemma slide_square {u : Loop} {v : Tangle A B} (h : Overpass u v) :
    Commutes (h.enter σ) (h.leave σ)
      (S.slideIso _ _) (h.family.familyTransport σ (-1) 1) := by
  rw [← S.agrees h]
  unfold Commutes Overpass.transportIso
  rw [assoc, symm_trans, trans_refl]

open OAI.Geometry.Skein.SignedDisk.WebSector (BoundaryDegree)

lemma turn {a b : WebSector.BoundaryDegree} {x x' : WebComplexes σ
      (MovieMap.boundaryDegree SignedDisk.emptyBoundary)
      (MovieMap.boundaryDegree SignedDisk.emptyBoundary)}
    {y y' : WebComplexes σ a b}
    (f : HomologyIso x x') (g : HomologyIso y y') :
    Commutes
      (sideIsos (gl _) (gl _) f g)
      (sideIsos (gr _) (gr _) g f)
      (S.slideIso x y)
      (S.slideIso x' y') :=
  (Commutes.via (S.natural f.val g.val (.inl ⟨0, f.degree⟩))).flip

end ClosedSlide

end

end OAI.Geometry.Skein.SignedDisk.Motion
