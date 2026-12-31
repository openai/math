module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch.Patch
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Bunch
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Affix

/-!
# Finite depth at star slots

Interface used for cell Euler analysis.

`hub` indexes an ordinary slot (cut and twist). `jaw` indexes a joint-kernel slot,
using a lower endpoint for each leaf. The upper endpoint is always set by
the window of the fan. Depth is applied at the root.
`Bite` is a package of finite-depth properties.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch

open DC Function Studio

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

/-! ## Star post intervals -/

section

abbrev base (B : Bunch K) (d : Holes) : Post (Paint K) :=
  ⟨B.cut, B.twist d⟩

variable (K)

/-- An ordinary star slot in depth d. -/
abbrev hub (X : Fan) (d : Holes) : Post (Paint K) :=
  ⟨X.cut K, -drip K X.root d⟩

/-- A star with lower endpoint: center shifted and leaf widths reduced. -/
def jaw (X : Fan) (v : ℕ → Win) : Bunch K :=
  ⟨X.root, X.leaves, X.leaves,
   fun i => (X.win i).run K - (v i).run K,
   fun i => (v i).run K⟩

abbrev bite (X : Fan) (v : ℕ → Win) := base (jaw K X v)

def Inside (X : Fan) (v : ℕ → Win) := ∀ i ∈ X.leaves, v i ≤ X.win i

variable {K} {R : Type} [Ring R] (F : Fabric R (Paint K))
    {X Y : Fan} {v : ℕ → Win}

lemma shrink_inc (h : X.Shrink Y) (d) :
    Inc F (hub K Y d) (hub K X d) := by
  change F.To (Y.cut K) (-drip K Y.root d) (X.cut K) (-drip K X.root d)
  unfold Fan.cut
  rw [← h.root, ← h.leaves]
  refine to_den F le_rfl ?_
  rintro _ ⟨i, hi, rfl⟩ -
  exact ⟨_, ⟨i, hi, rfl⟩, seam_nonneg (Win.run_nonneg K _),
    sub_le_sub le_rfl (seam_mono _ _ (Win.run_mono K (h.le_win i hi)))⟩

lemma drop_inc (h : Inside X v) (d) {i} (hi : i ∈ X.leaves) :
    Inc F (hub K X d) (hub K (X.atLeaf i (v i)) d) :=
  shrink_inc F (.atLeaf (h i hi)) d

lemma bite_inc (X : Fan) (v : ℕ → Win) (d) :
    Inc F (bite K X v d) (hub K X d) := by
  let s (i : ℕ) : Paint K := seam i X.root ((v i).run K)
  have nn i (_ : i ∈ X.leaves) : 0 ≤ s i := seam_nonneg (Win.run_nonneg K _)
  refine to_den F (sub_le_self _ (Finset.sum_nonneg nn)) ?_
  rintro _ ⟨i, hi, rfl⟩ -
  refine ⟨_, ⟨i, hi, rfl⟩, seam_nonneg (Win.run_nonneg K _), ?_⟩
  change -drip K X.root d - ∑ j ∈ X.leaves, s j -
    seam i X.root ((X.win i).run K - (v i).run K) ≤ _
  rw [map_sub, sub_right_comm, sub_sub, sub_add_eq_add_sub]
  refine sub_le_sub le_rfl (le_sub_iff_add_le.mpr ?_)
  exact add_le_add le_rfl (Finset.single_le_sum nn hi)

lemma lower_inc (hv : Inside X v) (h : X.Shrink Y) {d e} (l : d ≤ e) :
    Inc F (bite K Y v e) (bite K X v d) := by
  simp only [Inc, jaw, Bunch.cut, Bunch.twist, ← h.leaves, ← h.root]
  have lt := neg_le_neg (drip_mono K X.root l)
  refine to_den F (sub_le_sub lt le_rfl) ?_
  rintro _ ⟨i, hi, rfl⟩ -
  exact ⟨_, ⟨i, hi, rfl⟩, seam_nonneg (sub_nonneg.mpr (Win.run_mono K (hv i hi))),
    sub_le_sub (sub_le_sub lt le_rfl)
      (seam_mono _ _ (sub_le_sub (Win.run_mono K (h.le_win i hi)) le_rfl))⟩

def Regular (F : Fabric R (Paint K)) :=
  ∀ {k}, Forest (shortRoad K) k → F.Reg k

omit [IsTopologicalGroup K] [MeasurableSpace K] [BorelSpace K]
lemma run_bud (w : Win) : Bud (w.run K) := ⟨w.run_nonneg K, w.run_compact K⟩

lemma gap_bud {v w : Win} (h : v ≤ w) : Bud (w.run K - v.run K) :=
  run_bud (Win.diff _ _ h)

end

/-! ## Basic operations on jaws -/

section

variable {X Y : Fan} {v w : ℕ → Win} {b : ℕ → ℝ}

lemma inside_zero (X : Fan) : Inside X 0 :=
  fun i _ => (X.win i).nonneg

lemma Inside.shrink (g : Inside X v) (h : X.Shrink Y) : Inside Y v := by
  intro i hi
  rw [← h.leaves] at hi
  exact (g i hi).trans (h.le_win i hi)

omit [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] in
@[simp] lemma jaw_out : (jaw K X v).out = ∅ := by simp [Bunch.out, jaw]
omit [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] in
@[simp] lemma jaw_axes : (jaw K X v).axes = X.face :=
  Finset.insert_erase X.rooted

lemma jaw_weight :
    (jaw K X v).weight b =
      (∏ i ∈ X.leaves, ((X.win i).mass - (v i).mass)) / ∏ i ∈ X.face, b i := by
  rw [Bunch.weight, jaw_out, jaw_axes]
  simp [jaw]

lemma Inside.closed (g : Inside X v) : (jaw K X v).Closed b :=
  ⟨Finset.notMem_erase _ _, le_rfl, fun i hi => gap_bud (g i hi),
    fun _ _ => run_bud _, by simp⟩

@[simp] lemma bite_zero (X : Fan) (d) : bite K X 0 d = hub K X d := by
  simp [bite, jaw, base, Bunch.cut, Bunch.twist, hub, Fan.cut, pricks, arcs]

lemma bite_eq (r : X.root = Y.root) (l : X.leaves = Y.leaves)
    (h : ∀ j ∈ Y.leaves, X.win j = Y.win j) (d) :
    bite K X v d = bite K Y v d := by
  simp only [bite, jaw, base, Bunch.cut, Bunch.twist, l, r, Post.mk.injEq, and_true]
  exact arcs_congr (by intro j hj; rw [h j hj])

lemma bite_extends {i} (ni : i ∉ X.leaves)
    (r : Y.root = X.root) (l : Y.leaves = insert i X.leaves)
    (h : ∀ j ∈ X.leaves, Y.win j = X.win j) (g : ∀ j ∈ X.leaves, w j = v j)
    (d : Holes) :
    bite K Y w d =
      ⟨insert (seam i X.root ((Y.win i).run K - (w i).run K)) (jaw K X v).cut,
        (jaw K X v).twist d - seam i X.root ((w i).run K)⟩ := by
  simp only [bite, jaw, base, Bunch.cut, Bunch.twist, l, r, Post.mk.injEq,
    arcs_insert, pricks_insert ni]
  constructor
  · congr 1
    exact arcs_congr (by intro j hj; rw [h j hj, g j hj])
  · rw [add_comm, ← sub_sub]
    congr 2
    exact pricks_congr (by intro j hj; rw [g j hj])

lemma Inside.arbor (g : Inside X v) : Arbor (jaw K X v).cut X.leaves X.face := by
  convert (g.closed (b := 0) (K := K)).arbor
  · rfl
  exact (Finset.insert_erase X.rooted).symm

lemma Inside.mono {R : Type} [Ring R] {F : Fabric R (Paint K)} (g : Inside X v)
    (reg : Regular F) {i} (ni : i ∉ X.face) {s} (hs : Bud s) :
    F.Monic (jaw K X v).cut (seam i X.root s) :=
  g.arbor.mono_arc reg X.rooted ni hs

end

/-! ## Finite-depth star bounds interface for compact cell Euler analysis -/

section

/-- A width budget for a simultaneous leaf-kernel calculation. -/
structure Wear (b : ℕ → ℝ) (C : Set (Seam K)) (m : ℝ) (X : Fan) (v : ℕ → Win) : Prop where
  inside : Inside X v
  num : (X.leaves.card : ℝ) ≤ m
  bnd : ∀ i ∈ X.face, b i ≤ m
  zero : 0 ∈ C
  lower : ∀ i ∈ X.leaves, (v i).run K ∈ C
  upper : ∀ i ∈ X.leaves, (X.win i).run K ∈ C
  gap : ∀ i ∈ X.leaves, (X.win i).run K - (v i).run K ∈ C

variable {E : Point} (F : Fabric E.R (Paint K))

/-- The degree-one simultaneous restriction kernel calculation. -/
structure Chew (X : Fan) (v : ℕ → Win) (hv : Inside X v) (d : Holes) : Prop where
  inj : Injective ((bite_inc F X v d).map.H 1)
  range (x) :
    (∃ y, (bite_inc F X v d).map.H 1 y = x) ↔
      ∀ i (hi : i ∈ X.leaves), (drop_inc F hv d hi).map.H 1 x = 0

/-- Add a leaf. Windows are already indexed by all naturals. -/
def grow (X : Fan) (i : ℕ) : Fan :=
  ⟨insert i X.face, X.root, Finset.mem_insert_of_mem X.rooted, X.win⟩

/-- Consequences for any fixed depth and family of windows. -/
structure Teeth (b : ℕ → ℝ) (ν : ℝ) (C : Set (Seam K)) (m T : ℝ)
    (d : Holes) : Prop where
  pure {X v} : Wear b C m X v → ((hub K X d).slot F).Pure 1
  chew {X v} (h : Wear b C m X v) : Chew F X v h.inside d
  length {X v} : Wear b C m X v →
    E.length (((bite K X v d).slot F).H 1) ≤
      ENNReal.ofReal (ν * (jaw K X v).weight b * (charge d + T))
  critical {X : Fan} {i j : ℕ} {v} (ne : i ≠ j) (hi : i ∉ X.face) (hj : j ∉ X.face)
    (wi : (X.win i).mass = b i) (wj : (X.win j).mass = b j)
    (h : Wear b C m (grow (grow X j) i) v)
    (vi : v i = 0) (vj : v j = 0) :
    Patch F (bite K X v d) (bite K (grow X i) v d) (bite K (grow X j) v d)
      (bite K (grow (grow X j) i) v d) 1

structure Bite (b : ℕ → ℝ) (ν : ℝ) : Prop where
  hot {X Y : Fan} (h : X.Shrink Y) :
    ∃ T, ∀ d, charge d ≤ -T → Surjective ((shrink_inc F h d).map.H 0)
  lower {X Y : Fan} {v} (hv : Inside X v) (h : X.Shrink Y) {d e} (l : d ≤ e) :
    Surjective ((lower_inc F hv h l).map.H 1)
  teeth {C : Set (Seam K)} {m T : ℝ} : Room F b C m T → 0 ≤ T →
    ∀ d, T ≤ charge d → Teeth F b ν C m T d

end

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch
