module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.ChartSup

/-!
# Chart faces and signs

* `Chart.Step i x y`: replace left or right patch at i by overlap.
* `Chart.Step.inc`: the usual sign (-1)^#(earlier overlaps), times
  +1 on the left patch and -1 on the right patch.
* `Chart.Vertex`: no overlap.
* `Chart.vertex_connected`: vertices below any chart can be joined
  by a path changing one coordinate at a time.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

namespace Patch

lemma left_ne_right : left ≠ right :=
  fun h => Bool.false_ne_true (show false ∈ right.1 from h ▸ rfl)

lemma left_ne_both : left ≠ both :=
  fun h => Bool.false_ne_true.symm (show true ∈ left.1 from h.symm ▸ Set.mem_univ _)

lemma right_ne_both : right ≠ both :=
  fun h => Bool.false_ne_true (show false ∈ right.1 from h.symm ▸ Set.mem_univ _)

open Classical in
def weight (p : Patch) : ℤ := if p = right then -1 else 1

@[simp] lemma weight_left : weight left = 1 := by simp [weight, left_ne_right]
@[simp] lemma weight_right : weight right = -1 := by simp [weight]

end Patch

namespace Chart

variable {I : Type*} {x y : Chart I} {i : I}

/-- Replace the patch at one coordinate. -/
def put (x : Chart I) (i : I) (p : Patch) : Chart I := by
  classical
  exact ⟨Function.update x i p⟩

@[simp] lemma put_same (x : Chart I) (i p) : x.put i p i = p := by
  simp [put]

@[simp] lemma put_ne {i j : I} (h : j ≠ i) (x : Chart I) (p) : x.put i p j = x j := by
  simp [put, h]

/-- A step to an overlap. -/
structure Step (i : I) (x y : Chart I) : Prop where
  ne : x i ≠ Patch.both
  eq : y i = Patch.both
  other : ∀ j, j ≠ i → x j = y j

lemma Step.le (h : Step i x y) : x ≤ y := fun j => by
  obtain rfl | hne := eq_or_ne j i
  · rw [h.eq]; exact Patch.le_both _
  · exact (h.other j hne).le

lemma Step.of_put {p : Patch} (hp : p ≠ Patch.both) (hy : y i = Patch.both) :
    Step i (y.put i p) y :=
  ⟨by simpa, hy, fun _ h => put_ne h y p⟩

lemma step_left (hy : y i = Patch.both) : Step i (y.put i Patch.left) y :=
  .of_put Patch.left_ne_both hy
lemma step_right (hy : y i = Patch.both) : Step i (y.put i Patch.right) y :=
  .of_put Patch.right_ne_both hy

lemma Step.cases (h : Step i x y) :
    x = y.put i Patch.left ∨ x = y.put i Patch.right := by
  suffices hs : x = y.put i (x i) by
    obtain h' | h' | h' := Patch.cases (x i)
    · left; rwa [h'] at hs
    · right; rwa [h'] at hs
    · exact (h.ne h').elim
  apply ext'
  intro j
  obtain rfl | hne := eq_or_ne j i
  · simp
  · rw [put_ne hne]; exact h.other j hne

/-- Vertex of chart cube: no overlap. -/
def Vertex (x : Chart I) : Prop := ∀ i, x i ≠ Patch.both

lemma Vertex.eq_of_le (hv : y.Vertex) (h : x ≤ y) : x = y :=
  ext' fun j => Patch.eq_of_le (h j) (hv j)

open Classical in
/-- Vertex below a chart. -/
def vertex (x : Chart I) : Chart I :=
  ⟨fun i => if x i = Patch.both then Patch.left else x i⟩

lemma vertex_vertex (x : Chart I) : x.vertex.Vertex := by
  intro i
  dsimp [vertex]
  split
  · exact Patch.left_ne_both
  · assumption

lemma vertex_le (x : Chart I) : x.vertex ≤ x := by
  intro i
  dsimp [vertex]
  split
  next h => rw [h]; exact Patch.le_both _
  next => rfl

variable [Finite I]

lemma vertex_iff : x.Vertex ↔ x.both = ∅ := by
  simp [Vertex, Finset.ext_iff]

section steps
variable [LinearOrder I]

lemma deg_nonneg (x : Chart I) : 0 ≤ (cech I).deg x := by simp

lemma deg_zero : (cech I).deg x = 0 ↔ x.Vertex := by simp [vertex_iff]

lemma deg_one : (cech I).deg x = 1 ↔ ∃ i, x.both = {i} := by
  simp [Finset.card_eq_one]

private lemma inc_of_le (hxy : x ≤ y) :
    (cech I).inc x y =
      (Int.negOnePow x.rights.card : ℤ) * (cubeLess I).inc x.both y.both *
      ((Int.negOnePow y.rights.card)⁻¹ : ℤˣ) := by
  simp [cech, Cell.localPull, hxy]

lemma Step.insert (h : Step i x y) : insert i x.both = y.both := by
  ext j
  obtain rfl | hne := eq_or_ne j i
  · simp [h.eq]
  · simp [hne, h.other j hne]

lemma Step.earlier (h : Step i x y) :
    x.both.filter (· < i) = y.both.filter (· < i) := by
  rw [← h.insert]
  simp [Finset.filter_insert]

private lemma orientation (h : Step i x y) :
    (Int.negOnePow x.rights.card : ℤ) = Patch.weight (x i) * (Int.negOnePow y.rights.card : ℤ) := by
  have hy : y i ≠ Patch.right := by rw [h.eq]; exact Patch.right_ne_both.symm
  by_cases hr : x i = Patch.right
  · have hs : x.rights = insert i y.rights := by
      ext j
      obtain rfl | hne := eq_or_ne j i
      · simp [hr]
      · simp [hne, h.other j hne]
    rw [hs, Finset.card_insert_of_notMem (by simpa), hr]
    simp [Int.negOnePow_add]
  · have hs : x.rights = y.rights := by
      ext j
      obtain rfl | hne := eq_or_ne j i
      · simp [hr, hy]
      · simp [h.other j hne]
    simp [Patch.weight, hr, hs]

/-- Čech incidence formula. -/
lemma Step.inc (h : Step i x y) :
    (cech I).inc x y = Patch.weight (x i) * (-1) ^ (y.both.filter (· < i)).card := by
  rw [inc_of_le h.le, orientation h, ← h.insert,
    cubeLess_inc_insert (by simpa using h.ne), h.insert, h.earlier]
  rw [mul_assoc, mul_assoc, mul_left_comm (Int.negOnePow _ : ℤ),
    Units.mul_inv, mul_one]

lemma Step.inc_ne_zero (h : Step i x y) : (cech I).inc x y ≠ 0 := by
  rw [h.inc]
  exact mul_ne_zero (by unfold Patch.weight; split <;> decide) (pow_ne_zero _ (by decide))

lemma Step.deg (h : Step i x y) : (cech I).deg x + 1 = (cech I).deg y :=
  (cech I).step h.inc_ne_zero

lemma inc_ne_zero : (cech I).inc x y ≠ 0 ↔ ∃ i, Step i x y := by
  refine ⟨fun h => ?_, fun ⟨_,h⟩ => h.inc_ne_zero⟩
  have hxy := (cech I).le h
  rw [inc_of_le hxy] at h
  obtain ⟨i, hi, hi'⟩ :=
    (cubeLess_inc_ne_zero ..).mp (right_ne_zero_of_mul (left_ne_zero_of_mul h))
  refine ⟨i, by simpa using hi, ?_, fun j hne => ?_⟩
  · rw [← mem_both, ← hi']; simp
  · by_cases hj : y j = Patch.both
    · rw [hj, ← mem_both]
      rwa [← mem_both, ← hi', Finset.mem_insert, or_iff_right hne] at hj
    · exact Patch.eq_of_le (hxy j) hj

lemma Step.both_singleton (h : Step i x y) (hv : x.Vertex) : y.both = {i} := by
  simp [← h.insert, vertex_iff.mp hv]

omit [LinearOrder I] in
lemma eq_both_of_singleton (hy : y.both = {i}) : y i = Patch.both := by
  rw [← mem_both, hy]; simp

lemma faces_one (hy : y.both = {i}) :
    x ∈ (cech I).faces y ↔ x = y.put i Patch.left ∨ x = y.put i Patch.right := by
  rw [Cell.mem_faces, inc_ne_zero]
  have hi := eq_both_of_singleton hy
  refine ⟨fun ⟨j,h⟩ => ?_, ?_⟩
  · have : j = i := by
      have hj := h.eq
      rwa [← mem_both, hy, Finset.mem_singleton] at hj
    subst j
    exact h.cases
  · rintro (rfl | rfl)
    · exact ⟨i, step_left hi⟩
    · exact ⟨i, step_right hi⟩

lemma vertex_of_step (hy : y.both = {i}) (h : Step i x y) : x.Vertex := by
  have h₁ := h.deg
  rw [deg_one.mpr ⟨_, hy⟩] at h₁
  rw [← deg_zero]; omega

end steps

/-- Vertices below any chart can be joined by an edge path. -/
lemma vertex_connected (y : Chart I) {M : Sort*} (f : ∀ x, x ≤ y → M)
    (h : ∀ ⦃i : I⦄ ⦃a b c : Chart I⦄, (ha : Step i a c) → (hb : Step i b c) →
      (hc : c ≤ y) → a.Vertex → f a (ha.le.trans hc) = f b (hb.le.trans hc)) :
    ∀ ⦃a b : Chart I⦄, a.Vertex → b.Vertex → (ha : a ≤ y) → (hb : b ≤ y) → f a ha = f b hb := by
  classical
  suffices ∀ s : Finset I, ∀ a b : Chart I, a.Vertex → b.Vertex →
      (ha : a ≤ y) → (hb : b ≤ y) → (∀ i ∉ s, a i = b i) → f a ha = f b hb by
    let _fin := Fintype.ofFinite I
    exact fun a b ha hb h₁ h₂ => this .univ a b ha hb h₁ h₂ (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro a b _ _ _ _ hab
    have : a = b := ext' fun i => hab i (by simp)
    subst b; rfl
  | @insert i s _ ih =>
    intro a b va vb ha hb hab
    by_cases hy : y i = Patch.both
    · let c := a.put i Patch.both
      have hc : c ≤ y := fun j => by
        obtain rfl | hne := eq_or_ne j i
        · simp [c, hy]
        · rw [put_ne hne]; exact ha j
      have h₁ : Step i a c :=
        ⟨va i, put_same .., fun _ h => (put_ne h ..).symm⟩
      let d := a.put i (b i)
      have vd : d.Vertex := fun j => by
        obtain rfl | hne := eq_or_ne j i
        · rw [put_same]; exact vb _
        · rw [put_ne hne]; exact va _
      have h₂ : Step i d c := ⟨vd i, h₁.eq, fun _ h => by rw [put_ne h, put_ne h]⟩
      refine (h h₁ h₂ hc va).trans (ih d b vd vb _ hb fun j hj => ?_)
      obtain rfl | hne := eq_or_ne j i
      · rw [put_same]
      · rw [put_ne hne]; exact hab _ (by simp [hne, hj])
    · refine ih _ _ va vb ha hb fun j hj => ?_
      obtain rfl | hne := eq_or_ne j i
      · rw [Patch.eq_of_le (ha j) hy, Patch.eq_of_le (hb j) hy]
      · exact hab _ (by simp [hne, hj])

end Chart
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
