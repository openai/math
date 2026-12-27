module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.System
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Halo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rational
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Bridge
import Mathlib.Analysis.Real.Cardinality
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Rank

/-!
# Stock: axis and coefficient support systems
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD

open SharedCat P3 P3.Global P3.Vol

namespace P2.Realization

variable (R : Realization)

instance : Nontrivial R.AQ := by
  refine ⟨1, 0, fun h => ?_⟩
  replace h := congrArg R.W.actAQ h
  rw [map_one, map_zero] at h
  have h' : Lat.Hom.rank (𝟙 R.W) = Lat.Hom.rank (0 : R.W ⟶ R.W) :=
    congrArg Lat.Hom.rank (show 𝟙 R.W = 0 from h)
  simp at h'

abbrev stockLat : RObj R.AQ (Lat R.sat) :=
  ⟨R.W, R.W.actAQ⟩

/-- The distinguished reference wire regarded as an AQ-object of QForm. -/
abbrev stock : RObj R.AQ (QForm R.sat) :=
  (RObj.map (Lat.toQFunctor _)).obj R.stockLat

end P2.Realization

namespace P4.Context

variable (C : Context)

/-- Infinite set of axes. -/
structure AxisRegion where
  axes : Set ℝ
  incl : axes ⊆ C.model.axes
  inf : axes.Infinite

namespace AxisRegion

variable {C} (A : C.AxisRegion)

/-- Ring supported on the model spreads of halos of axes. -/
abbrev ring : Subring C.R.AQ := C.inBlockQ (C.halo A.axes)

lemma ring_mono {A B : C.AxisRegion} (e : A.axes ⊆ B.axes) :
    A.ring ≤ B.ring :=
  C.inBlockQ_mono (C.halo_mono e)

/-- Disjointness within the region implies disjointness of halos. -/
def Separate : Prop :=
  ∀ {s t : Set ℝ}, s ⊆ A.axes → t ⊆ A.axes → Disjoint s t →
    Disjoint (C.halo s) (C.halo t)

lemma separate_of_inj (h : Set.InjOn C.cluster (Subtype.val ⁻¹' A.axes)) :
    A.Separate := by
  intro s t a b d
  rw [C.halo_eq_campus (a.trans A.incl), C.halo_eq_campus (b.trans A.incl)]
  apply campus_disjoint
  rw [Set.disjoint_left]
  rintro _ ⟨i, hi, rfl⟩ ⟨j, hj, e⟩
  obtain rfl := h (b hj) (a hi) e
  exact Set.disjoint_left.mp d hi hj

end AxisRegion

/-! ## Increasing strips with full capacity -/

section
open Cardinal
variable {L : Type}

/-- A rational cut leaving continuum many on each side:
the smaller sides capture all but at most one point in countably
many cuts; apply König. -/
private lemma stripCapacity (c : #L = 𝔠) (f : L ↪ ℝ) :
    ∃ q : ℚ, #L ≤ #↥{x | f x < q} ∧ #L ≤ #↥{x | ↑q < f x} := by
  by_contra! h
  have small (q : ℚ) :
      ∃ v : Set L, #v < 𝔠 ∧ ∀ x y, f x < q → ↑q < f y → x ∈ v ∨ y ∈ v := by
    rw [← c]
    by_cases s : #L ≤ #↥{x | f x < q}
    · exact ⟨_, h q s, fun _ _ _ hy => .inr hy⟩
    · exact ⟨_, lt_of_not_ge s, fun _ _ hx _ => .inl hx⟩
  choose v sm mem using small
  let u := ⋃ q, v q
  have net : #u < 𝔠 := by
    refine mk_iUnion_le_sum_mk.trans_lt ((sum_lt_prod _ _ sm).trans_eq ?_)
    simp [prod_const]
  have odd (x) (hx : x ∉ u) (y) (hy : y ∉ u) : f y ≤ f x := by
    by_contra! lt
    obtain ⟨q, a, b⟩ := exists_rat_btwn lt
    rcases mem q x y a b with xm | ym
    · exact hx (Set.mem_iUnion.mpr ⟨_, xm⟩)
    · exact hy (Set.mem_iUnion.mpr ⟨_, ym⟩)
  have lone : uᶜ.Subsingleton :=
    fun _ a _ b => f.injective (le_antisymm (odd _ b _ a) (odd _ a _ b))
  have z := (mk_union_le u uᶜ).trans_lt (add_lt_of_lt aleph0_le_continuum net
    ((mk_le_aleph0_iff.mpr lone.countable).trans_lt aleph0_lt_continuum))
  rw [Set.union_compl_self, mk_univ, c] at z
  exact lt_irrefl _ z

lemma stripSequence (full : Nonempty (ℝ ↪ L)) (f : L ↪ ℝ) :
    ∃ seq : ℕ → L ↪ L, ∀ i j, i < j → ∀ x y, f (seq i x) < f (seq j y) := by
  have cap : #L = 𝔠 := mk_real ▸ le_antisymm (mk_le_of_injective f.injective) full
  have cut (v : L ↪ L) : ∃ a b : L ↪ L, ∀ x y, f (v (a x)) < f (v (b y)) := by
    obtain ⟨q, ⟨a⟩, ⟨b⟩⟩ := stripCapacity cap (v.trans f)
    exact ⟨a.trans (.subtype _), b.trans (.subtype _),
      fun x y => lt_trans (b := (q : ℝ)) (a x).property (b y).property⟩
  choose a b lt using cut
  let tail := @Nat.rec (fun _ => L ↪ L) (.refl _) (fun _ v => (b v).trans v)
  let seq i := (a (tail i)).trans (tail i)
  have sep (i x) (j) (le : i + 1 ≤ j) : ∀ y, f (seq i x) < f (tail j y) := by
    induction j, le using Nat.le_induction with
    | base => exact fun y => lt _ _ _
    | succ j _ ih => exact fun y => ih _
  exact ⟨seq, fun i j h x y => sep i x j h _⟩
end

/-! ## Supply

Bundle countably many representative axes behind each supply label,
one in each of a sequence of strips with increasing coordinate.
Paths on supply blocks thus always have layout room. We use at most one
representative per cluster (not trying to use up the supply of clusters),
so halos stay disjoint.
-/

/-- Label type for bundles; used only via its continuum size. -/
abbrev Supply : Type := C.model.axes

abbrev District := P3.Global.Block C.Supply

abbrev stripRep : C.model.axes ↪ ℝ := ⟨fun i => (C.kiosks.symm (i,0)).val,
  fun _ _ h => (Prod.mk.inj (C.kiosks.symm.injective (Subtype.ext h))).1⟩

abbrev stripReps : C.AxisRegion where
  axes := Set.range C.stripRep
  incl := by
    rintro _ ⟨i, rfl⟩
    exact (C.kiosks.symm (i,0)).property
  inf := Set.infinite_range_of_injective C.stripRep.injective

theorem stripReps_separate : C.stripReps.Separate := by
  apply AxisRegion.separate_of_inj
  rintro x ⟨i, hi⟩ y ⟨j, hj⟩ e
  obtain rfl : C.kiosks.symm (i,0) = x := Subtype.ext hi
  obtain rfl : C.kiosks.symm (j,0) = y := Subtype.ext hj
  simp only [cluster_kiosks_symm] at e
  rw [e]

def stripAxis (i : ℕ) : C.Supply ↪ ℝ :=
  ((stripSequence C.model.continuum C.stripRep).choose i).trans C.stripRep

lemma stripAxis_lt {i j : ℕ} (h : i < j) (x y : C.Supply) :
    C.stripAxis i x < C.stripAxis j y :=
  (stripSequence C.model.continuum C.stripRep).choose_spec _ _ h x y

def piste (s : Set C.Supply) : Set ℝ :=
  ⋃ i, C.stripAxis i '' s

lemma piste_reps (s : Set C.Supply) : C.piste s ⊆ C.stripReps.axes := by
  apply Set.iUnion_subset
  rintro i _ ⟨x, _, rfl⟩
  exact ⟨_, rfl⟩

lemma piste_subset (s : Set C.Supply) : C.piste s ⊆ C.model.axes :=
  (C.piste_reps s).trans C.stripReps.incl

lemma piste_mono {s t : Set C.Supply} (h : s ⊆ t) :
    C.piste s ⊆ C.piste t :=
  Set.iUnion_mono fun _ => Set.image_mono h

theorem piste_disjoint {s t : Set C.Supply} (h : Disjoint s t) :
    Disjoint (C.halo (C.piste s)) (C.halo (C.piste t)) := by
  apply C.stripReps_separate (C.piste_reps _) (C.piste_reps _)
  rw [Set.disjoint_left]
  intro z hi hj
  obtain ⟨i, x, hx, rfl⟩ := Set.mem_iUnion.mp hi
  obtain ⟨j, y, hy, e⟩ := Set.mem_iUnion.mp hj
  rcases lt_trichotomy i j with ij | rfl | ji
  · exact (C.stripAxis_lt ij _ _).ne e.symm
  · obtain rfl := (C.stripAxis i).injective e
    exact Set.disjoint_left.mp h hx hy
  · exact (C.stripAxis_lt ji _ _).ne e

abbrev areaRegion (A : C.District) : C.AxisRegion where
  axes := C.piste A.s
  incl := C.piste_subset _
  inf := (A.infinite.image (C.stripAxis 0).injective.injOn).mono (Set.subset_iUnion _ 0)

theorem areaRegion_separate (A : C.District) : (C.areaRegion A).Separate :=
  fun u v =>
    C.stripReps_separate (u.trans (C.piste_reps _)) (v.trans (C.piste_reps _))

abbrev area (A : C.District) : Set ℝ := (C.areaRegion A).axes

lemma stripArea (A : C.District) (i : ℕ) :
    C.stripAxis i '' A.s ⊆ C.area A :=
  Set.subset_iUnion (fun j => C.stripAxis j '' A.s) i

theorem area_axes (A : C.District) : C.area A ⊆ C.model.axes :=
  (C.areaRegion A).incl

lemma area_infinite (A : C.District) : (C.area A).Infinite :=
  (C.areaRegion A).inf

lemma area_mono {A B : C.District} (e : A.s ⊆ B.s) : C.area A ⊆ C.area B :=
  C.piste_mono e

/-- Rings supported on the model spreads of halos of sets of axes. -/
@[instance_reducible]
def supply : Supports C.Supply C.R.AQ where
  R s := C.inBlockQ (C.halo (C.piste s))
  mono _ _ h := C.inBlockQ_mono (C.halo_mono (C.piste_mono h))
  commute {s t} h _ _ hx hy :=
    C.R.paletteAQ.live.commute (C.model.spread_disjoint
      (C.halo_axes_of (C.piste_subset s)) (C.halo_axes_of (C.piste_subset t)) (C.piste_disjoint h))
      _ hx _ hy

end P4.Context
end BSD

end OAI.NumberTheory.BirchSwinnertonDyer
