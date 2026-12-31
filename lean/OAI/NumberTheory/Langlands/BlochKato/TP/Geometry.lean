module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gentle
public import OAI.NumberTheory.Langlands.BlochKato.TP.Tests.EdgeBasic

/-!
# Crossing geometry interface

* Test partition laws for compact edges
* Gentle depth bumps
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open scoped NNReal


open TimeGroup Set

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

/-- The anchor can be split into disjoint pieces omitting less than ε of the width. -/
structure Anchor.Segments (X : Anchor K) (ε : ℝ) {n : ℕ} (x : Fin n → Anchor K) : Prop where
  nonneg (i) : 0 ≤ x i
  apart : Pairwise fun i j ↦ x i ⊓ x j = 0
  le : ∑ i, x i ≤ X
  deficit : Anchor.width X < Anchor.width (∑ i, x i) + ε

/-- Split each anchor into disjoint pieces with arbitrarily small losses, satisfying
a condition for each pair of pieces. The number of pieces is allowed to be zero. -/
def Splits (X Y : Anchor K) (H : Anchor K → Anchor K → Prop) : Prop :=
  ∀ ε > 0, ∃ (m n : ℕ) (x : Fin m → Anchor K) (y : Fin n → Anchor K),
    X.Segments ε x ∧ Y.Segments ε y ∧ ∀ i j, H (x i) (y j)

/-- Sum-adjusted rectangle bound. On profiles, this is Profile.Rect for
nonnegative anchors. -/
def SumRect (f : TimeGroup K → ℝ) (X Y : Anchor K) : Prop :=
  ∀ a b, 0 < X a → 0 < Y b →
    X a + Y b / scale (a * b⁻¹) ≤ f (a * b⁻¹)

/-- Max-adjusted bound. On profiles, this is Tests. -/
def TwinRect (f : TimeGroup K → ℝ) (X Y : Anchor K) : Prop :=
  0 ≤ X ∧ 0 ≤ Y ∧ ∀ a b, 0 < X a → 0 < Y b →
    X a ≤ f (a * b⁻¹) ∧ Y b ≤ scale (a * b⁻¹) * f (a * b⁻¹)

lemma twinRect_iff {F : Profile K} {X Y} : TwinRect F X Y ↔ Tests F X Y := by
  have hr (a b : TimeGroup K) :
      F.dual (b * a⁻¹) = scale (a * b⁻¹) * F (a * b⁻¹) := by
    rw [← Profile.dual_apply_inv]; simp
  constructor
  · rintro ⟨hx, hy, h⟩
    exact ⟨hx, hy, fun _ _ ha hb ↦ by rw [hr]; exact h _ _ ha hb⟩
  · rintro ⟨hx, hy, h⟩
    exact ⟨hx, hy, fun _ _ ha hb ↦ by rw [← hr]; exact h _ _ ha hb⟩

lemma Splits.mono {X Y : Anchor K} {H H' : Anchor K → Anchor K → Prop}
    (h : Splits X Y H) (hm : ∀ x y, 0 ≤ x → 0 ≤ y → H x y → H' x y) : Splits X Y H' := by
  intro ε he
  obtain ⟨_, _, _, _, hx, hy, g⟩ := h ε he
  exact ⟨_, _, _, _, hx, hy, fun i j ↦ hm _ _ (hx.nonneg i) (hy.nonneg j) (g i j)⟩

/-- Geometry laws for a single compact group. -/
structure EdgeGeometry (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K] : Prop where
  sumRect {X Y : Anchor K} {f : TimeGroup K → ℝ} :
    0 ≤ X → 0 ≤ Y → SumRect f X Y →
    Splits X Y fun x y ↦ ∃ (X' Y' : Anchor K) (α β : ℝ≥0), TwinRect f X' Y' ∧ α + β < 1 ∧
      x = α • X' ∧ y = β • Y'
  add {X Y : Anchor K} {f g : TimeGroup K → ℝ} :
    Continuous f → Continuous g → TwinRect (f + g) X Y →
    Splits X Y fun x y ↦ ∃ α β : ℝ≥0, α + β = 1 ∧
      TwinRect f (α • x) (α • y) ∧ TwinRect g (β • x) (β • y)
  sup {X Y : Anchor K} {f g : TimeGroup K → ℝ} :
    Continuous f → Continuous g → TwinRect (f ⊔ g) X Y →
    Splits X Y fun x y ↦ TwinRect f x y ∨ TwinRect g x y
  urysohn {s U : Set (TimeGroup K)} :
    IsCompact s → IsOpen U → s ⊆ U →
    ∃ F : Profile K, Gentle F ∧ (∀ x, F x ≤ 1) ∧ (∀ x ∈ s, F x = 1) ∧
      ∀ x, 0 < F x → x ∈ U
  urysohnAt (q : LieQuotient K) {s U : Set (TimeGroup q.G)} :
    IsCompact s → IsOpen U → s ⊆ U →
    ∃ F : Profile K, GentleAt q F ∧ (∀ x, F x ≤ 1) ∧
      (∀ x, TimeGroup.map q.proj x ∈ s → F x = 1) ∧
      ∀ x, 0 < F x → TimeGroup.map q.proj x ∈ U
  symmetric {U : Set (TimeGroup K)} :
    U ∈ nhds 1 → ∃ F : Profile K, Gentle F ∧ F.dual = F ∧ 0 < F.mass ∧
      ∀ x, 0 < F x → x ∈ U
  symmetricAt (q : LieQuotient K) {U : Set (TimeGroup q.G)} :
    U ∈ nhds 1 → ∃ F : Profile K, GentleAt q F ∧ F.dual = F ∧ 0 < F.mass ∧
      ∀ x, 0 < F x → TimeGroup.map q.proj x ∈ U

class HaveEdgeGeometry : Prop where
  geom (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
      [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K] :
    EdgeGeometry K

variable [T2Space K] [HaveEdgeGeometry]

lemma Tests.split_add {F G : Profile K} {X Y} (h : Tests (F+G) X Y)
    (hf : Continuous F) (hg : Continuous G) :
    Splits X Y fun x y ↦ ∃ α β : ℝ≥0, α + β = 1 ∧
      Tests F (α • x) (α • y) ∧ Tests G (β • x) (β • y) := by
  simpa only [twinRect_iff] using
    (HaveEdgeGeometry.geom K).add hf hg (show TwinRect (F+G : Profile K) X Y from twinRect_iff.mpr h)

lemma Tests.split_sup {F G : Profile K} {X Y} (h : Tests (F⊔G) X Y)
    (hf : Continuous F) (hg : Continuous G) :
    Splits X Y fun x y ↦ Tests F x y ∨ Tests G x y := by
  simpa only [twinRect_iff] using (HaveEdgeGeometry.geom K).sup hf hg
    (show TwinRect (F⊔G : Profile K) X Y from twinRect_iff.mpr h)

lemma SumRect.splits {F : Profile K} {X Y} (h : SumRect F X Y) (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    Splits X Y fun x y ↦ ∃ (X' Y' : Anchor K) (α β : ℝ≥0), Tests F X' Y' ∧ α + β < 1 ∧
      x = α • X' ∧ y = β • Y' := by
  simpa only [twinRect_iff] using (HaveEdgeGeometry.geom K).sumRect hx hy h

end OAI.NumberTheory.Langlands.BlochKato.TP
