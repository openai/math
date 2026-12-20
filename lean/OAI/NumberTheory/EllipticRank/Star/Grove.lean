module

public import OAI.NumberTheory.EllipticRank.Star.Hub

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.Star

/-- Finite-support product of stars (countably many axes). -/
abbrev Grove := ℕ →₀ Tripod

/-- A region specified by active axes. -/
def On (U : Set ℕ) (x : Grove) : Prop := ∀ i, i ∉ U → x i = 0

theorem On.mono {U V : Set ℕ} {x : Grove} (h : On U x) (hUV : U ⊆ V) : On V x :=
  fun i hi => h i (mt (@hUV i) hi)

theorem on_support (x : Grove) : On (↑x.support) x :=
  fun _ hi => not_not.mp (mt Finsupp.mem_support_iff.mpr hi)

/-- Squared distance. -/
def sqGap (x y : Grove) : ℝ := ∑ᶠ i, dist (x i) (y i) ^ 2

theorem sqGap_eq {x y : Grove} {s : Finset ℕ} (hx : On ↑s x) (hy : On ↑s y) :
    sqGap x y = ∑ i ∈ s, dist (x i) (y i) ^ 2 := by
  refine finsum_eq_sum_of_support_subset _ ?_
  intro i hi
  by_contra hn
  apply hi
  simp [hx i hn, hy i hn]

/-! ## Reindex -/

theorem On.reindex {U : Set ℕ} {x : Grove} (h : On U x) (e : ℕ ↪ ℕ) :
    On (e '' U) (x.embDomain e) := by
  intro i hi
  by_cases g : i ∈ Set.range e
  · obtain ⟨j,rfl⟩ := g
    have hj : j ∉ U := fun q => hi ⟨_,q,rfl⟩
    simpa using h j hj
  · exact Finsupp.embDomain_of_notMem_range _ _ _ g

theorem sqGap_reindex (e : ℕ ↪ ℕ) (x y : Grove) :
    sqGap (x.embDomain e) (y.embDomain e) = sqGap x y := by
  let s := x.support ∪ y.support
  have hx : On (↑s) x := (on_support x).mono fun i hi => Finset.mem_union_left _ hi
  have hy : On (↑s) y := (on_support y).mono fun i hi => Finset.mem_union_right _ hi
  have hx' : On (↑(s.map e)) (x.embDomain e) := by simpa using hx.reindex e
  have hy' : On (↑(s.map e)) (y.embDomain e) := by simpa using hy.reindex e
  rw [sqGap_eq hx' hy', sqGap_eq hx hy, Finset.sum_map]; simp

theorem reindex_smul (e : ℕ ↪ ℕ) (t : ℝ) (x : Grove) :
    (t • x).embDomain e = t • x.embDomain e := by
  apply Finsupp.ext
  intro i
  by_cases g : i ∈ Set.range e
  · obtain ⟨j,rfl⟩ := g
    simp
  simp [Finsupp.embDomain_of_notMem_range _ _ _ g]

/-! ## Finite charts -/

section
variable {ι : Type} [Fintype ι]

/-- Plant finitely many tripod points on specified axes. -/
def plant (e : ι ↪ ℕ) (f : ι → Tripod) : Grove :=
  (Finsupp.equivFunOnFinite.symm f).embDomain e

@[simp] theorem plant_apply (e : ι ↪ ℕ) (f : ι → Tripod) (i : ι) :
    plant e f (e i) = f i := by simp [plant]

theorem on_plant (e : ι ↪ ℕ) (f : ι → Tripod) :
    On (Set.range e) (plant e f) :=
  fun _ => Finsupp.embDomain_of_notMem_range _ _ _

theorem plant_eq_iff (e : ι ↪ ℕ) (f : ι → Tripod) (x : Grove) :
    plant e f = x ↔ On (Set.range e) x ∧ ∀ i, f i = x (e i) := by
  refine ⟨?_,fun ⟨h,g⟩ => ?_⟩
  · rintro rfl
    exact ⟨on_plant _ _, by simp⟩
  apply Finsupp.ext
  intro i
  by_cases hi : i ∈ Set.range e
  · obtain ⟨j,rfl⟩ := hi
    rw [plant_apply, g]
  rw [h i hi, on_plant _ _ i hi]

theorem sqGap_plant (e : ι ↪ ℕ) (f g : ι → Tripod) :
    sqGap (plant e f) (plant e g) = ∑ i, dist (f i) (g i) ^ 2 := by
  have h (f) : On ↑(Finset.univ.map e) (plant e f) := by simpa using on_plant e f
  rw [sqGap_eq (h _) (h _), Finset.sum_map]
  simp

/-- Product of chosen line charts. -/
def chart (e : ι ↪ ℕ) (r s : ι → Ray) (x : EuclideanSpace ℝ ι) : Grove :=
  plant e fun i => Hub.line (r i) (s i) (x i)

@[simp] theorem chart_apply (e : ι ↪ ℕ) (r s : ι → Ray) (x : EuclideanSpace ℝ ι) (i : ι) :
    chart e r s x (e i) = Hub.line (r i) (s i) (x i) := plant_apply ..

theorem on_chart (e : ι ↪ ℕ) (r s : ι → Ray) (x : EuclideanSpace ℝ ι) :
    On (Set.range e) (chart e r s x) := on_plant _ _

/-- Any pair lies on such a chart, on chosen axes. -/
theorem pair_chart (e : ι ↪ ℕ) {x y : Grove} (hx : On (Set.range e) x)
    (hy : On (Set.range e) y) :
    ∃ r s : ι → Ray, (∀ i, r i ≠ s i) ∧
      (∃ v, chart e r s v = x) ∧ ∃ w, chart e r s w = y := by
  choose r s h g k using fun i => Hub.pair_line (x (e i)) (y (e i))
  choose v hv using g
  choose w hw using k
  exact ⟨r, s, h, ⟨WithLp.toLp _ v, (plant_eq_iff ..).mpr ⟨hx,hv⟩⟩,
    WithLp.toLp _ w, (plant_eq_iff ..).mpr ⟨hy,hw⟩⟩

end

/-! ## Overlay disjoint axes -/

open scoped Classical

/-- Union, first taking priority on overlapping axes. -/
def overlay (x y : Grove) : Grove :=
  Finsupp.zipWith (fun a b => if a = 0 then b else a) (by simp) x y

theorem overlay_left {x y : Grove} {i : ℕ} (h : y i = 0) : overlay x y i = x i := by
  change (if x i = 0 then y i else x i) = _
  split
  · exact h.trans (by symm; assumption)
  · rfl

theorem overlay_right {x y : Grove} {i : ℕ} (h : x i = 0) : overlay x y i = y i := ite_eq_left h

theorem zero_overlay (x : Grove) : overlay 0 x = x := Finsupp.ext fun _ => overlay_right rfl

theorem overlay_zero (x : Grove) : overlay x 0 = x := Finsupp.ext fun _ => overlay_left rfl

theorem on_overlay {x y : Grove} {U V : Set ℕ} (hx : On U x) (hy : On V y) :
    On (U ∪ V) (overlay x y) := by
  intro i hi
  simp only [Set.mem_union, not_or] at hi
  rw [overlay_left (hy i hi.2), hx i hi.1]

theorem smul_overlay {x y : Grove} {U V : Set ℕ}
    (hx : On U x) (hy : On V y) (h : Disjoint U V) (t : ℝ) :
    t • overlay x y = overlay (t • x) (t • y) := by
  apply Finsupp.ext
  intro i
  rw [Finsupp.smul_apply]
  by_cases hi : i ∈ U
  · have g := hy i (Set.disjoint_left.mp h hi)
    rw [overlay_left g, overlay_left (y := t • y) (i := i) (by simp [g]), Finsupp.smul_apply]
  · have g := hx i hi
    rw [overlay_right g, overlay_right (x := t • x) (i := i) (by simp [g]), Finsupp.smul_apply]

theorem sqGap_overlay {x x' y y' : Grove} {U V : Set ℕ}
    (hx : On U x) (hx' : On U x') (hy : On V y) (hy' : On V y') (h : Disjoint U V) :
    sqGap (overlay x y) (overlay x' y') = sqGap x x' + sqGap y y' := by
  let s := x.support ∪ x'.support ∪ (y.support ∪ y'.support)
  have hx₁ : On ↑s x := (on_support x).mono fun _ g =>
    Finset.mem_union_left _ (Finset.mem_union_left _ g)
  have hx₂ : On ↑s x' := (on_support x').mono fun _ g =>
    Finset.mem_union_left _ (Finset.mem_union_right _ g)
  have hy₁ : On ↑s y := (on_support y).mono fun _ g =>
    Finset.mem_union_right _ (Finset.mem_union_left _ g)
  have hy₂ : On ↑s y' := (on_support y').mono fun _ g =>
    Finset.mem_union_right _ (Finset.mem_union_right _ g)
  have h₁ : On ↑s (overlay x y) := by simpa using on_overlay hx₁ hy₁
  have h₂ : On ↑s (overlay x' y') := by simpa using on_overlay hx₂ hy₂
  rw [sqGap_eq h₁ h₂, sqGap_eq hx₁ hx₂, sqGap_eq hy₁ hy₂, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ U
  · have g := Set.disjoint_left.mp h hi
    rw [overlay_left (hy i g), overlay_left (hy' i g), hy i g, hy' i g]; simp
  · rw [overlay_right (hx i hi), overlay_right (hx' i hi), hx i hi, hx' i hi]; simp

end OAI.NumberTheory.EllipticRank.Star
