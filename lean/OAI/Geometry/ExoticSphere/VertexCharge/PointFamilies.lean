import OAI.Geometry.Manifold.Puncture
import OAI.Geometry.Skein.SolidTorus.PolarCoordinates

/-!
Finite configurations of directed points describe axial ribbons and their allowed isotopies.
-/

/-! ## Regulars -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace VertexCharge
open Decomposition Skein.FramedFamily Skein.FramedCurve Skein.TorusSlopes
open Manifold.Gluing Manifold.Cutting Manifold.Surface Manifold.TorusGluing
open Set Function Filter _root_.Topology

structure DirectedPoint (P : Manifold.Collars.OrientedManifold 2) where
  center : P.X
  v : ModelSpace P.toOpenManifold
  nonzero : v ≠ 0

variable {P : Manifold.Collars.OrientedManifold 2}

structure DirectedPoints (P : Manifold.Collars.OrientedManifold 2) where
  list : Finset (DirectedPoint P)
  sep : InjOn DirectedPoint.center (list : Set (DirectedPoint P))

private local instance : T2Space (body P).X := (body P).hausdorff

namespace DirectedPoint
variable (r : DirectedPoint P)

def ribbon : Ribbon (body P).toOpenManifold :=
  Ribbon.axial P.toOpenManifold r.center r.v r.nonzero

lemma ribbon_s : r.ribbon.s = {x | x.2 = r.center} := Ribbon.axial_s

lemma ribbon_v {x} (hx : x ∈ r.ribbon.s) : r.ribbon.v x = (0, r.v) := Ribbon.axial_v hx

lemma disjointSupports {r s : DirectedPoint P} (h : r.center ≠ s.center) :
    Disjoint r.ribbon.s s.ribbon.s := by
  rw [ribbon_s, ribbon_s]
  exact Set.disjoint_left.mpr fun _ hx hy => h ((Eq.symm hx).trans hy)

end DirectedPoint

namespace DirectedPoints
variable {R S : DirectedPoints P}

lemma ext (e : R.list = S.list) : R = S := by cases R; cases S; cases e; rfl

def empty : DirectedPoints P := ⟨∅, by simp⟩

def one (r : DirectedPoint P) : DirectedPoints P := ⟨{r}, by simp⟩

variable (R S) in
def points := DirectedPoint.center '' (R.list : Set (DirectedPoint P))

lemma point {r} (hr : r ∈ R.list) : r.center ∈ R.points :=
  mem_image_of_mem _ hr

lemma points_one {r : DirectedPoint P} : (one r).points = {r.center} := by simp [points, one]

open Classical in
def join (R S : DirectedPoints P) (d : Disjoint R.points S.points) : DirectedPoints P where
  list := R.list ∪ S.list
  sep := by
    rw [Finset.coe_union]
    rintro _ (h|h) _ (k|k) e
    · exact R.sep h k e
    · exact (Set.disjoint_left.mp d (point h) (e.symm ▸ point k)).elim
    · exact (Set.disjoint_left.mp d.symm (point h) (e.symm ▸ point k)).elim
    · exact S.sep h k e

lemma points_join {d} : (R.join S d).points = R.points ∪ S.points := by
  simp only [points, join, Finset.coe_union, image_union]

variable (R)

lemma finite : R.points.Finite := R.list.finite_toSet.image _

def card := R.list.card

lemma disjointSupports : Ribbon.PairwiseDisjoint (fun r : R.list => r.val.ribbon) :=
  fun r s h => DirectedPoint.disjointSupports (fun e => h
      (Subtype.ext (R.sep r.property s.property e)))

def ribbon : Ribbon (body P).toOpenManifold := Ribbon.many _ R.disjointSupports

lemma ribbon_s : R.ribbon.s = Prod.snd ⁻¹' R.points := by
  ext x
  simp only [ribbon, Ribbon.many_s, DirectedPoint.ribbon_s, mem_iUnion, mem_ofPred_eq,
      Subtype.exists,
    points, mem_preimage, mem_image, Finset.mem_coe]
  simp [eq_comm]

lemma ribbon_v {r} (hr : r ∈ R.list) {x} (hx : x.2 = r.center)
    : R.ribbon.v x = (0, r.v) := by
  have h : x ∈ r.ribbon.s := by rw [DirectedPoint.ribbon_s]; exact hx
  exact (Ribbon.many_v R.disjointSupports (i := ⟨r, hr⟩) h).trans (r.ribbon_v h)

lemma graph : R.ribbon.penGraph = ⋃ r ∈ R.list, r.ribbon.penGraph := by
  rw [ribbon, Ribbon.graph_many, iUnion_subtype]

variable {R}

lemma ribbon_empty : (empty (P := P)).ribbon = Ribbon.empty _ :=
  Ribbon.graph_inj (by simp [graph, Ribbon.graph_empty, empty])

lemma ribbon_one (r : DirectedPoint P) : (one r).ribbon = r.ribbon :=
  Ribbon.graph_inj (by simp [graph, one])

lemma disjoint : Disjoint R.ribbon.s S.ribbon.s ↔ Disjoint R.points S.points := by
  rw [ribbon_s, ribbon_s, Set.disjoint_left, Set.disjoint_left]
  exact ⟨fun h p => @h (1, p), fun h p => @h p.2⟩

lemma ribbon_join (d : Disjoint R.points S.points) :
    (R.join S d).ribbon = R.ribbon.union S.ribbon (disjoint.mpr d) := by
  apply Ribbon.graph_inj
  rw [Ribbon.graph_union, graph, graph, graph]
  ext; simp [join, or_and_right, exists_or]

lemma card_empty : (empty (P := P)).card = 0 := rfl

lemma card_one (r : DirectedPoint P) : (one r).card = 1 := rfl

lemma card_join (d : Disjoint R.points S.points) :
    (R.join S d).card = R.card + S.card := by
  classical
  exact Finset.card_union_of_disjoint
    (Finset.disjoint_left.mpr fun _ h k => Set.disjoint_left.mp d (point h) (point k))

lemma card_eq_zero : R.card = 0 ↔ R = empty :=
  ⟨fun h => ext (Finset.card_eq_zero.mp h), by rintro rfl; exact card_empty⟩

lemma pop {r} (h : r ∈ R.list) : ∃ T d, R = (one r).join T d := by
  classical
  let T : DirectedPoints P := ⟨R.list.erase r, R.sep.mono (Finset.erase_subset ..)⟩
  have g : r.center ∉ T.points := by
    rintro ⟨s, hs, e⟩
    obtain ⟨ne, hs⟩ := Finset.mem_erase.mp hs
    exact ne (R.sep hs h e)
  refine ⟨T, by simpa only [points_one, disjoint_singleton_left] using g,
    ext (Finset.ext fun s => ?_)⟩
  simp only [join, T, one, Finset.mem_union, Finset.mem_singleton, Finset.mem_erase]
  by_cases e : s = r
  · exact ⟨fun _ => Or.inl e, fun _ => e.symm ▸ h⟩
  · simp [e]

lemma cases (R : DirectedPoints P) : R = empty ∨ ∃ r T d, R = (one r).join T d := by
  rcases R.list.eq_empty_or_nonempty with e | ⟨_,h⟩
  · exact Or.inl (ext e)
  · exact Or.inr ⟨_, pop h⟩

lemma induction {motive : DirectedPoints P → Prop}
    (base : motive empty)
    (step : ∀ r R d, motive R → motive ((one r).join R d))
    (R : DirectedPoints P) : motive R := by
  induction n : R.card using Nat.strong_induction_on generalizing R with
  | h _ ih =>
    rcases cases R with rfl | ⟨r,T,d,rfl⟩
    · exact base
    rw [card_join, card_one] at n
    exact step r T d (ih T.card (by omega) T rfl)

end DirectedPoints

open Manifold.Puncture Skein

private abbrev surfaceCharts : ChartedSpace (Skein.Euclidean 2) P.X where
  atlas := univ
  chartAt x := (P.atlas.exists_euclidean_chart x).choose.toOpenPartialHomeomorph
  mem_chart_source x := (P.atlas.exists_euclidean_chart x).choose_spec
  chart_mem_atlas _ := mem_univ _

lemma remove_finite {U : Set P.X} (o : IsOpen U) (c : IsPreconnected U)
    {K} (h : K.Finite) : IsPreconnected (U \ K) := by
  let := surfaceCharts (P := P)
  exact FiniteSet.isPreconnected_diff (show 1 < 2 by decide) o c h

abbrev SupportedOver (U : Set P.X) (x : Ribbon (body P).toOpenManifold) := x.s ⊆ Prod.snd ⁻¹' U

namespace DirectedPoints

variable {R S : DirectedPoints P} {U : Set P.X}

lemma supportedOver_ribbon (h : R.points ⊆ U) : SupportedOver U R.ribbon := by
  rw [SupportedOver, ribbon_s]
  exact preimage_mono h

/-- Combine while moving one family over the complement of the other. -/
lemma spectator {x y} (m : Ribbon.IsotopicIn (SupportedOver (U \ S.points)) x y) (hs : S.points ⊆ U)
    {d e} :
    Ribbon.IsotopicIn (SupportedOver U) (S.ribbon.union x d) (S.ribbon.union y e) :=
  m.fan S.ribbon
    (fun _ hz => Set.disjoint_left.mpr fun p hp h => (hz h).2 (by rw [ribbon_s] at hp; exact hp))
    (fun _ hz => union_subset (supportedOver_ribbon hs) (hz.trans (by intro _ h; exact h.1)))

private lemma move_tail {r s : DirectedPoint P} {d e}
    (o : IsOpen U) (c : IsPreconnected U)
    (hr : r.center ∈ U) (hs : s.center ∈ U) (hR : R.points ⊆ U) :
    Ribbon.IsotopicIn (SupportedOver U) ((one r).join R d).ribbon ((one s).join R e).ribbon := by
  have m : Ribbon.IsotopicIn (SupportedOver (U \ R.points)) (one r).ribbon (one s).ribbon := by
    rw [ribbon_one, ribbon_one]
    apply Ribbon.axial_isotopicIn (Y := P.toOpenManifold) (by decide)
      (o.sdiff R.finite.isClosed) (remove_finite o c R.finite)
    · exact ⟨hr, by simpa only [points_one, disjoint_singleton_left] using d⟩
    · exact ⟨hs, by simpa only [points_one, disjoint_singleton_left] using e⟩
  rw [ribbon_join, ribbon_join, Ribbon.union_swap,
    Ribbon.union_swap (a := (one s).ribbon)]
  exact spectator m hR

lemma moveIn (o : IsOpen U) (c : IsPreconnected U)
    (h : R.card = S.card) (hr : R.points ⊆ U) (hs : S.points ⊆ U) :
    Ribbon.IsotopicIn (SupportedOver U) R.ribbon S.ribbon := by
  induction R using induction generalizing U S with
  | base =>
    obtain rfl := card_eq_zero.mp h.symm
    exact .self (supportedOver_ribbon hr)
  | step r R d ih =>

    rw [card_join, card_one] at h
    obtain ⟨s, S, e, rfl, f⟩ :
        ∃ s T e, S = (one s).join T e ∧ Disjoint (one r).points T.points := by
      by_cases k : r.center ∈ S.points
      · obtain ⟨s, q, a⟩ := k
        obtain ⟨T, e, rfl⟩ := pop q
        exact ⟨_, _, _, rfl, by simpa only [points_one, a] using e⟩
      rcases cases S with rfl | ⟨s,T,e,rfl⟩
      · rw [card_empty] at h; omega
      · refine ⟨_, _, _, rfl, ?_⟩
        rw [points_join] at k
        rw [points_one, disjoint_singleton_left]
        exact fun g => k (Or.inr g)
    rw [card_join, card_one] at h
    rw [points_join, union_subset_iff] at hr hs
    apply Ribbon.IsotopicIn.trans (b := ((one r).join S f).ribbon)
    · rw [ribbon_join, ribbon_join]
      refine spectator (ih
        (o.sdiff (one r).finite.isClosed) (remove_finite o c (one r).finite) (by omega)
        (fun _ g => ⟨hr.2 g, Set.disjoint_right.mp d g⟩)
        (fun _ g => ⟨hs.2 g, Set.disjoint_right.mp f g⟩)) hr.1
    · exact move_tail o c (by simpa [points_one] using hr.1)
        (by simpa [points_one] using hs.1) hs.2

lemma move (c : IsPreconnected (univ : Set P.X)) (h : R.card = S.card) :
    Ribbon.Isotopic R.ribbon S.ribbon :=
  (moveIn isOpen_univ c h (subset_univ _) (subset_univ _)).isotopic

end DirectedPoints

end VertexCharge

end

end OAI.Geometry.ExoticSphere
