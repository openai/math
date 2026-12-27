module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BranchCore

/-!
# Cube geometries of ribbons

Trimming spoke windows or activating new leaves, on a set of varying
axes. `Sweep`: a cube of ribbons such that going forward amounts to
trimming or activating on the corresponding subset of a fixed varying
set of axes. Shrink cubes (`Squeeze`) vary only axes that are active
from the start; insertion cubes (`Bloom`) vary only inactive axes.
We don't impose the insertion gap hypotheses in these definitions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4


open P3.Stars

namespace Ribbon

/-- Trimming or activating on axes in `s`. No mass gap hypothesis here.
All axes in `s` must be leaves at the output. -/
structure Trim (X Y : Ribbon) (s : Set ℝ) : Prop where
  root : X.star.root = Y.star.root
  coeff : X.coeff = Y.coeff
  base : X.base = Y.base
  scale : X.scale = Y.scale
  mem : ∀ i, i ∈ Y.leaves ↔ i ∈ X.leaves ∨ i ∈ s
  spoke_le : ∀ i ∈ X.leaves, Y.star.spoke i ≤ X.star.spoke i
  spoke : ∀ i ∈ X.leaves, i ∉ s → Y.star.spoke i = X.star.spoke i

namespace Trim
variable {X Y Z : Ribbon} {s t : Set ℝ}

theorem refl (X : Ribbon) : X.Trim X ∅ :=
  ⟨rfl,rfl,rfl,rfl,by simp,fun _ _ => le_rfl,fun _ _ _ => rfl⟩

theorem subset (h : X.Trim Y s) : X.leaves ⊆ Y.leaves :=
  fun i hi => (h.mem i).mpr (Or.inl hi)

theorem leaf (h : X.Trim Y s) {i : ℝ} (hi : i ∈ s) : i ∈ Y.leaves :=
  (h.mem i).mpr (Or.inr hi)


theorem leaf_iff (h : X.Trim Y s) {i : ℝ} (hi : i ∉ s) :
    i ∈ Y.leaves ↔ i ∈ X.leaves := by
  rw [h.mem, or_iff_left hi]

theorem spoke' (h : X.Trim Y s) {i : ℝ} (hi : i ∈ Y.leaves) (hs : i ∉ s) :
    Y.star.spoke i = X.star.spoke i :=
  h.spoke _ ((h.leaf_iff hs).mp hi) hs

theorem le (h : X.Trim Y s) : X.star ≤ Y.star := by
  refine Aster.le_root ?_ h.root (fun i hi => h.spoke_le i (X.mem_leaves.mpr hi))
  rw [← X.insert_leaves, ← Y.insert_leaves, h.root]
  exact Finset.insert_subset_insert _ h.subset

theorem word (h : X.Trim Y s) : X.word = Y.word := by simp [Ribbon.word,h.coeff,h.root]

theorem width (h : X.Trim Y s) : X.width = Y.width := by unfold Ribbon.width; rw [h.base]

theorem live (h : X.Trim Y s) (d) : X.live d ⊆ Y.live d :=
  fun _ => Or.imp (fun e => h.le.1 e) (by rw [h.base]; exact id)

theorem trans (h : X.Trim Y s) (h' : Y.Trim Z t) : X.Trim Z (s ∪ t) where
  root := h.root.trans h'.root
  coeff := h.coeff.trans h'.coeff
  base := h.base.trans h'.base
  scale := h.scale.trans h'.scale
  mem _ := by rw [h'.mem, h.mem, or_assoc]; rfl
  spoke_le i hi := (h'.spoke_le i (h.subset hi)).trans (h.spoke_le i hi)
  spoke i hi hz :=
    (h'.spoke i (h.subset hi) (fun ht => hz (Or.inr ht))).trans
      (h.spoke i hi (fun hs => hz (Or.inl hs)))


theorem direct {i} (h : X.Trim Y {i}) (hi : i ∉ X.leaves)
    (hv : (Y.star.spoke i).Valid) (hw : Y.width i < (Y.star.spoke i).mass) (v) :
    (Branch.direct Y i v).Applies Y X := by
  have e := h.leaf (i := i) (Set.mem_singleton _)
  refine {
    fresh := ?_
    face := ?_
    root := h.root.symm
    spoke := ?_
    hook_mem := show Y.star.root ∈ X.star.face from h.root ▸ X.star.root_mem
    atCenter := fun _ => le_rfl
    atLeaf := fun h' => (h' h.root.symm).elim
    valid := hv
    width := hw
    coeff := h.coeff.symm
    base := h.base.symm }
  · change i ∉ X.star.face
    rw [← X.insert_leaves, Finset.mem_insert, h.root]
    exact not_or.mpr ⟨(Y.mem_leaves.mp e).2,hi⟩
  · change Y.star.face = insert i _
    rw [← Y.insert_leaves, ← X.insert_leaves, h.root, Finset.insert_comm i]
    congr 1
    ext j; rw [Finset.mem_insert, h.mem, Set.mem_singleton_iff, or_comm]
  · intro j hj
    exact h.spoke j (X.mem_leaves.mpr hj)
      (fun hji => hi ((Set.mem_singleton_iff.mp hji) ▸ X.mem_leaves.mpr hj))

end Trim

/-- Cube vertices (same abbreviation as `Subsets`). -/
abbrev Corners {ι : Type} (J : Finset ι) := {s : Finset ι // s ⊆ J}


abbrev start {ι : Type} (J : Finset ι) : Corners J := ⟨∅, Finset.empty_subset _⟩

abbrev finish {ι : Type} (J : Finset ι) : Corners J := ⟨J, le_refl _⟩

variable {ι : Type} {J : Finset ι}

/-- Trimming cube geometry. -/
structure Sweep (X : Corners J → Ribbon) (f : ι → ℝ) : Prop where
  inj : Set.InjOn f J
  trim : ∀ s t : Corners J, s ≤ t →
    (X s).Trim (X t) (f '' ((t.val : Set ι) \ s.val))

/-- Cube shrinking existing leaves. -/
structure Squeeze (X : Corners J → Ribbon) (f : ι → ℝ) : Prop extends Sweep X f where
  active : ∀ i ∈ J, f i ∈ (X (start J)).leaves

/-- Cube activating new leaves. -/
structure Bloom (X : Corners J → Ribbon) (f : ι → ℝ) : Prop extends Sweep X f where
  fresh : ∀ i ∈ J, f i ∉ (X (start J)).leaves

namespace Sweep
variable {X : Corners J → Ribbon} {f : ι → ℝ}

theorem fromStart (h : Sweep X f) (s) :
    (X (start J)).Trim (X s) (f '' s.val) := by
  simpa [start] using h.trim (start J) s (Finset.empty_subset _)

theorem toFinish (h : Sweep X f) (s) :
    (X s).Trim (X (finish J)) (f '' ((J : Set ι) \ s.val)) :=
  h.trim s _ s.property


theorem root (h : Sweep X f) (s t) : (X s).star.root = (X t).star.root :=
  (h.fromStart s).root.symm.trans (h.fromStart t).root

theorem coeff (h : Sweep X f) (s t) : (X s).coeff = (X t).coeff :=
  (h.fromStart s).coeff.symm.trans (h.fromStart t).coeff

theorem base (h : Sweep X f) (s t) : (X s).base = (X t).base :=
  (h.fromStart s).base.symm.trans (h.fromStart t).base

theorem width (h : Sweep X f) (s t) : (X s).width = (X t).width :=
  (h.fromStart s).width.symm.trans (h.fromStart t).width

theorem scale (h : Sweep X f) (s t) : (X s).scale = (X t).scale :=
  (h.fromStart s).scale.symm.trans (h.fromStart t).scale

theorem mem_leaf (h : Sweep X f) {s : Corners J} {i} (hi : i ∈ s.val) :
    f i ∈ (X s).leaves :=
  (h.fromStart s).leaf ⟨i,hi,rfl⟩

theorem leaves (h : Sweep X f) (s : Corners J) {i} (hi : i ∈ J) :
    f i ∈ (X s).leaves ↔ f i ∈ (X (start J)).leaves ∨ i ∈ s.val := by
  rw [(h.fromStart s).mem]; apply or_congr Iff.rfl
  constructor
  · rintro ⟨j,hj,e⟩
    exact (h.inj (s.property hj) hi e) ▸ (show j ∈ s.val from hj)
  · exact fun hi => ⟨_,hi,rfl⟩


theorem spoke_on (h : Sweep X f) {s : Corners J} {i} (hi : i ∈ s.val) :
    (X s).star.spoke (f i) = (X (finish J)).star.spoke (f i) := by
  symm
  apply (h.toFinish s).spoke _ (h.mem_leaf hi)
  rintro ⟨j,⟨hj,hn⟩,e⟩
  have := h.inj hj (s.property hi) e; subst j
  exact hn hi

theorem step [DecidableEq ι] (h : Sweep X f) {s t : Corners J} {i}
    (hi : i ∉ s.val) (e : t.val = insert i s.val) :
    (X s).Trim (X t) {f i} := by
  have hs : s ≤ t := by change s.val ⊆ t.val; rw [e]; exact Finset.subset_insert ..
  have d : (t.val : Set ι) \ s.val = {i} := by
    ext j; by_cases h : j = i <;> simp [e,h,hi]
  simpa only [d, Set.image_singleton] using h.trim s t hs

end Sweep

theorem Bloom.leaves {X : Corners J → Ribbon} {f : ι → ℝ} (h : Bloom X f)
    (s : Corners J) {i} (hi : i ∈ J) :
    f i ∈ (X s).leaves ↔ i ∈ s.val := by
  rw [h.toSweep.leaves _ hi, or_iff_right (h.fresh _ hi)]

end Ribbon
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
