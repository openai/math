module

public import OAI.DifferentialTopology.Handles.ChordDomains
public import Mathlib.Order.Interval.Set.Infinite

namespace OAI

@[expose] public section

/-! Finite incidences in the planar circuit law. -/

open Set Function Filter Topology TopologicalSpace Metric Module
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {x y p q : Interval}
variable {U : Set coordinatePlane} {G : Type} [Group G] {H : (timeParameter → coordinatePlane) → G}

variable {K : Finset coordinatePlane}
structure PuncturedRectangle (U : Set coordinatePlane) (K : Finset coordinatePlane)
    (x y : Interval) : Prop where
   puncturesInterior : ↑K ⊆ openRectangle x y
   complementSubset : rectangle x y \ ↑K ⊆ U

lemma PuncturedRectangle.admissibleBoundary (s : PuncturedRectangle U K x y) :
   AdmissibleBoundary U x y := by
 constructor
 · exact ⟨by unfold horizontalPath; fun_prop,
     fun t => s.complementSubset ⟨⟨x.closed_parametrize _, y.left_mem⟩, fun w => lt_irrefl _ (s.puncturesInterior w).2.1⟩⟩
 · exact ⟨by unfold verticalPath; fun_prop,
     fun t => s.complementSubset ⟨⟨x.right_mem, y.closed_parametrize _⟩, fun w => lt_irrefl _ (s.puncturesInterior w).1.2⟩⟩
 · exact ⟨by unfold horizontalPath; fun_prop,
     fun t => s.complementSubset ⟨⟨x.closed_parametrize _, y.right_mem⟩, fun w => lt_irrefl _ (s.puncturesInterior w).2.2⟩⟩
 · exact ⟨by unfold verticalPath; fun_prop,
     fun t => s.complementSubset ⟨⟨x.left_mem, y.closed_parametrize _⟩, fun w => lt_irrefl _ (s.puncturesInterior w).1.1⟩⟩

lemma PuncturedRectangle.trim (s : PuncturedRectangle U K x y)
    {P : coordinatePlane → Prop}[DecidablePred P]
    (j : rectangle p q ⊆ rectangle x y)
    (t :∀ z ∈ K, P z → z ∈ openRectangle p q)
    (v :∀ z ∈ K, z ∈ rectangle p q → P z) :
    PuncturedRectangle U (K.filter P) p q :=
  ⟨fun _ z => t _ (Finset.mem_filter.1 z).1 (Finset.mem_filter.1 z).2, fun _ l =>
     s.complementSubset ⟨j l.1, fun i => l.2 (Finset.mem_filter.2 ⟨i, v _ i l.1⟩)⟩⟩

lemma PuncturedRectangle.split_vertical (s : PuncturedRectangle U K x y) {r}
    (t : r ∈ x.interior) (a :∀ z ∈ K, z.1 ≠ r) :
  PuncturedRectangle U (K.filter fun z => z.1<r) (x.lower t) y ∧
  PuncturedRectangle U (K.filter fun z =>¬z.1<r) (x.upper t) y := by
 refine ⟨s.trim (prod_mono (Interval.span t).left_subset Subset.rfl)
        (fun z i v => ⟨⟨(s.puncturesInterior i).1.1, v⟩, (s.puncturesInterior i).2⟩)
        (fun z i v => lt_of_le_of_ne v.1.2 (a z i)),
        s.trim (prod_mono (Interval.span t).right_subset Subset.rfl)
        (fun z i v => ⟨⟨lt_of_le_of_ne (le_of_not_gt v) (a z i).symm, (s.puncturesInterior i).1.2⟩, (s.puncturesInterior i).2⟩)
        (fun _ _ v => not_lt.2 v.1.1)⟩

lemma PuncturedRectangle.split_horizontal (s : PuncturedRectangle U K x y) {r}
    (t : r ∈ y.interior) (a :∀ z ∈ K, z.2 ≠ r) :
  PuncturedRectangle U (K.filter fun z => z.2<r) x (y.lower t) ∧
  PuncturedRectangle U (K.filter fun z =>¬z.2<r) x (y.upper t) := by
 refine ⟨s.trim (prod_mono Subset.rfl (Interval.span t).left_subset)
        (fun z i v => ⟨(s.puncturesInterior i).1, ⟨(s.puncturesInterior i).2.1, v⟩⟩)
        (fun z i v => lt_of_le_of_ne v.2.2 (a z i)),
        s.trim (prod_mono Subset.rfl (Interval.span t).right_subset)
        (fun z i v => ⟨(s.puncturesInterior i).1, ⟨lt_of_le_of_ne (le_of_not_gt v) (a z i).symm, (s.puncturesInterior i).2.2⟩⟩)
        (fun _ _ v => not_lt.2 v.2.1)⟩

def HasSeparatingCut (x : Interval) (K : Finset coordinatePlane) (f : coordinatePlane → ℝ) :=
 ∃ r ∈ x.interior, (∀ z ∈ K, f z ≠ r) ∧
    (K.filter fun z => f z<r) ⊂ K ∧
    (K.filter fun z =>¬f z<r) ⊂ K

lemma hasSeparatingCut_between {f : coordinatePlane → ℝ} (m :∀ z ∈ K, f z ∈ x.interior)
    {a b : coordinatePlane} (i : a ∈ K) (j : b ∈ K) (h : f a ≠ f b) : HasSeparatingCut x K f := by
 wlog w : f a<f b generalizing a b
 · exact this j i h.symm (lt_of_le_of_ne (le_of_not_gt w) h.symm)
 obtain ⟨r, s, t⟩ := (Ioo_infinite w).exists_notMem_finset (K.image f)
 refine ⟨r, ⟨(m _ i).1.trans s.1, s.2.trans (m _ j).2⟩, fun z n l => t (Finset.mem_image.mpr ⟨_, n, l⟩),
      (Finset.ssubset_iff_of_subset (Finset.filter_subset ..)).2 ⟨b, j,
          fun n => s.2.not_gt (Finset.mem_filter.1 n).2⟩,
      (Finset.ssubset_iff_of_subset (Finset.filter_subset ..)).2
         ⟨a, i, fun n => (Finset.mem_filter.1 n).2 s.1⟩⟩

lemma PuncturedRectangle.choose (s : PuncturedRectangle U K x y) (w : 1<K.card) :
    HasSeparatingCut x K Prod.fst ∨ HasSeparatingCut y K Prod.snd := by
 obtain ⟨a, i, b, j, v⟩ := Finset.one_lt_card.mp w
 by_cases h : a.1 = b.1
 · exact .inr <| hasSeparatingCut_between (fun _ k => (s.puncturesInterior k).2) i j
      (fun k => v (Prod.ext h k))
 exact .inl <| hasSeparatingCut_between (fun _ k => (s.puncturesInterior k).1) i j h

structure DisjointProductRule (K : Finset coordinatePlane)
    (D : Finset coordinatePlane → Set G) : Prop where
  one : 1 ∈ D ∅
  mul : ∀ {l m g h}, l ⊆ K → m ⊆ K → Disjoint l m → g ∈ D l → h ∈ D m → g*h ∈ D (l ∪ m)

variable {D : Finset coordinatePlane → Set G} {b : coordinatePlane}

theorem rectangle_holonomy_mem_of_subdivision
 (h : IsPathTransport U H) (t : DisjointProductRule K D)
 (a : ∀ z ∈ K,∀ x y : Interval, PuncturedRectangle U {z} x y → ∀ g ∈ transportValues U H b (lowerLeft x y),
      (g ◩ boundaryTransport H x y) ∈ D {z})
 (v : PuncturedRectangle U K x y) :
    ∀ g ∈ transportValues U H b (lowerLeft x y), (g ◩ boundaryTransport H x y) ∈ D K := by
 induction K using Finset.strongInductionOn generalizing x y
 rename_i K ih
 intro g i
 have sub (j : Finset coordinatePlane) (m : j ⊂ K)
   {p q : Interval} (v : PuncturedRectangle U j p q) :=
    ih j m ⟨t.one, fun l r d => t.mul (l.trans m.subset) (r.trans m.subset) d⟩
         (fun z k => a z (m.subset k)) v
 rcases lt_trichotomy K.card 1 with w|w|w
 · obtain rfl : K =∅ := Finset.card_eq_zero.mp (by omega)
   rw[h.boundaryTransport_eq_one (by simpa using v.complementSubset), map_one]
   exact t.one
 · obtain ⟨z, rfl⟩ := Finset.card_eq_one.mp w
   exact a z (Finset.mem_singleton_self _) x y v g i
 rcases v.choose w with ⟨r, s, z, d, e⟩ | ⟨r, s, z, d, e⟩
 · obtain ⟨l, o⟩ := v.split_vertical s z
   rw[v.admissibleBoundary.split_vertical h (Interval.span s), map_mul,←conj_mul]
   have j : H (horizontalPath (Interval.lower s) y.lowerEndpoint) ∈ transportValues U H (lowerLeft x y) (lowerLeft (x.upper s) y) :=
          by simpa[horizontalPath, lowerLeft, Interval.lower, Interval.upper] using l.admissibleBoundary.bottom.leads (H := H)
   have HH := t.mul e.subset d.subset
     (Finset.disjoint_filter_filter_not _ _ _).symm (sub _ e o _ (h.chain i j)) (sub _ d l _ i)
   rw [Finset.union_comm, Finset.filter_union_filter_not_eq] at HH
   exact HH
 · obtain ⟨l, o⟩ := v.split_horizontal s z
   rw[v.admissibleBoundary.split_horizontal h (Interval.span s), map_mul,←conj_mul]
   have j : H (verticalPath (Interval.lower s) x.lowerEndpoint) ∈ transportValues U H (lowerLeft x y) (lowerLeft x (y.upper s)) :=
         by simpa[verticalPath, lowerLeft, Interval.lower, Interval.upper] using l.admissibleBoundary.left.leads (H := H)
   simpa only[Finset.filter_union_filter_not_eq] using t.mul d.subset e.subset
      (Finset.disjoint_filter_filter_not _ _ _) (sub _ d l _ i) (sub _ e o _ (h.chain i j))

end DifferentialTopology.Handles

end

end

end OAI
