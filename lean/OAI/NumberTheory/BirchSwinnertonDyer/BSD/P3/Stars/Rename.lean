module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Geometry

/-!
# Relabeling star axes

Geometry helpers: positive times, edge inequalities and change of
axis labels along an embedding.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars

variable {ι κ σ G : Type}

namespace Aster
variable (A : Aster ι G)

section
variable [Group G]

/-- Positivity in times and colors. -/
def Positive (t : ι → ℝ) (g : ι → G) : Prop :=
  ∀ i, A.Leaf i → 0 < A.wind i (g i * (g A.root)⁻¹) (t i - t A.root)

theorem positive {x : Box ι G} (hx : x ∈ A.mask) : A.Positive x.t x.g := by
  intro i hi
  apply lt_trans _ (hx.2 i hi)
  exact add_pos (hx.1 i hi.1) (mul_pos (Real.exp_pos _) (hx.1 _ A.root_mem))


/-- Outer depth on the leaf axis; zero at the center. -/
def edge (t : ι → ℝ) (g : ι → G) (i : ι) : ℝ := by
  classical
  exact if i = A.root then 0 else A.wind i (g i * (g A.root)⁻¹) (t i - t A.root)

@[simp] theorem edge_root (t : ι → ℝ) (g : ι → G) : A.edge t g A.root = 0 := by simp [edge]

theorem edge_leaf (t : ι → ℝ) (g : ι → G) {i} (hi : A.Leaf i) :
    A.edge t g i = A.wind i (g i * (g A.root)⁻¹) (t i - t A.root) := by simp [edge,hi.2]

open Topology Filter

theorem edge_approach {t : ι → ℝ} {g : ι → G} (h : A.Positive t g) :
    ∃ a : ℝ → ι → ℝ, a 0 = A.edge t g ∧ (∀ i, Continuous fun x => a x i) ∧
      ∀ᶠ x in 𝓝[>] (0 : ℝ), (⟨t,a x,g⟩ : Box ι G) ∈ A.mask := by
  classical
  let a (x : ℝ) (i : ι) :=
    if i = A.root then x else A.edge t g i - Real.exp (t A.root - t i) * x - x
  have ha : a 0 = A.edge t g := by ext i; by_cases hi : i = A.root <;> simp [a, hi]
  have hc : ∀ i, Continuous fun x => a x i := by
    intro i; unfold a; split <;> fun_prop
  refine ⟨a, ha, hc, ?_⟩

  have hp : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
  have hall : ∀ᶠ x in 𝓝[>] (0 : ℝ), ∀ i ∈ A.face, 0 < a x i := by
    rw [eventually_all_finset]
    intro i hi
    by_cases hi' : i = A.root
    · simpa [a, hi']
    · refine Eventually.filter_mono nhdsWithin_le_nhds
        (continuousAt_const.eventually_lt (hc i).continuousAt ?_)
      simp only [ha, edge, _root_.ite_eq_right hi']; exact h i ⟨hi,hi'⟩
  filter_upwards [hp,hall] with x xp xpos
  refine ⟨xpos, fun i hi => ?_⟩
  simp only [a, hi.2, ↓reduceIte, edge]
  linarith

theorem positive_iff {t : ι → ℝ} {g : ι → G} :
    A.Positive t g ↔ ∃ x ∈ A.mask, x.t = t ∧ x.g = g := by
  constructor
  · intro h
    obtain ⟨a, -, -, ha⟩ := A.edge_approach h
    obtain ⟨z,hz⟩ := ha.exists
    exact ⟨_,hz,rfl,rfl⟩
  · rintro ⟨x,hx,rfl,rfl⟩
    exact A.positive hx

theorem Positive.of_le {A B : Aster ι G} {t : ι → ℝ} {g : ι → G}
    (h : B.Positive t g) (le : A ≤ B) : A.Positive t g := by
  obtain ⟨x,hx,rfl,rfl⟩ := B.positive_iff.mp h
  exact A.positive (le.2 hx)


/-- Two different axes use at most the sum of their outer depths,
even when one of them is the center. -/
theorem mask_pair {x : Box ι G} (hx : x ∈ A.mask) {i j}
    (hi : i ∈ A.face) (hj : j ∈ A.face) (ne : i ≠ j) :
    x.a i + Real.exp (x.t j - x.t i) * x.a j <
      A.edge x.t x.g i + Real.exp (x.t j - x.t i) * A.edge x.t x.g j := by
  have h : ∀ k, A.Leaf k → x.a k < A.edge x.t x.g k := by
    intro k hk
    rw [edge_leaf _ _ _ hk]
    exact lt_trans (lt_add_of_pos_right _ (mul_pos (Real.exp_pos _) (hx.1 _ A.root_mem)))
      (hx.2 k hk)
  by_cases hi' : i = A.root
  · subst i
    have H := mul_lt_mul_of_pos_left (hx.2 j ⟨hj, ne.symm⟩)
      (Real.exp_pos (x.t j - x.t A.root))
    rw [mul_add, ← mul_assoc _ _ (x.a A.root), ← Real.exp_add] at H
    rw [edge_root, zero_add, edge_leaf _ _ _ ⟨hj, ne.symm⟩, add_comm]
    simpa using H
  by_cases hj' : j = A.root
  · subst j
    rw [edge_root, mul_zero, add_zero, edge_leaf _ _ _ ⟨hi,hi'⟩]
    exact hx.2 i ⟨hi,hi'⟩
  · exact add_lt_add (h i ⟨hi,hi'⟩)
      (mul_lt_mul_of_pos_left (h j ⟨hj,hj'⟩) (Real.exp_pos _))


theorem le_iff_edge (B : Aster ι G) :
    A ≤ B ↔ A.face ⊆ B.face ∧
      ∀ t g, B.Positive t g → ∀ i, A.Leaf i →
        B.edge t g i + Real.exp (t A.root - t i) * B.edge t g A.root ≤ A.edge t g i := by
  constructor
  · intro h
    refine ⟨h.1, fun t g p i hi => ?_⟩
    rw [A.edge_leaf _ _ hi]
    obtain ⟨a, a0, ac, am⟩ := B.edge_approach p
    rw [← a0]
    refine le_of_tendsto_of_tendsto (b := 𝓝[>] (0 : ℝ))
      ((ac i).continuousAt.continuousWithinAt.tendsto.add (tendsto_const_nhds.mul
        (ac _).continuousAt.continuousWithinAt.tendsto))
      tendsto_const_nhds ?_
    filter_upwards [am] with x hx using ((h.2 hx).2 i hi).le
  · rintro ⟨s,h⟩
    refine ⟨s, fun x hx => ⟨fun i hi => hx.1 i (s hi), fun i hi => ?_⟩⟩
    rw [← A.edge_leaf _ _ hi]
    exact (B.mask_pair hx (s hi.1) (s A.root_mem) hi.2).trans_le
      (h _ _ (B.positive hx) i hi)


theorem vary_leaf (hne : A.mask.Nonempty) {i} (hi : A.Leaf i) {u : ℝ} {k : G}
    (h : 0 < A.wind i k u) :
    ∃ t g, A.Positive t g ∧ t i - t A.root = u ∧ g i * (g A.root)⁻¹ = k := by
  classical
  obtain ⟨x,hx⟩ := hne
  refine ⟨Function.update x.t i (u + x.t A.root),
    Function.update x.g i (k * x.g A.root), ?_, ?_, ?_⟩
  · intro j hj
    by_cases e : j = i
    · simpa [e, hi.2.symm]
    · simpa [e, hi.2.symm] using A.positive hx j hj
  · simp [hi.2.symm]
  · simp [hi.2.symm]

theorem wind_le_of_le {A B : Aster ι G} (h : A ≤ B) (r : A.root = B.root)
    (hne : B.mask.Nonempty) {i} (hi : A.Leaf i) :
    B.wind i ≤ A.wind i := by
  intro k u
  by_cases p : 0 < B.wind i k u
  · have h' : B.Leaf i := ⟨h.1 hi.1, by rw [← r]; exact hi.2⟩
    obtain ⟨t,g,q,rfl,rfl⟩ := B.vary_leaf hne h' p
    have z := ((A.le_iff_edge B).mp h).2 t g q i hi
    rwa [A.edge_leaf _ _ hi, B.edge_leaf _ _ h', r, edge_root, mul_zero, add_zero] at z
  · exact le_trans (le_of_not_gt p) ((A.wind i k).nonneg u)

end
end Aster


namespace Box

def pull (x : Box κ G) (e : ι → κ) : Box ι G where
  t i := x.t (e i)
  g i := x.g (e i)
  a i := x.a (e i)

@[simp] theorem pull_t (x : Box κ G) (e : ι → κ) (i) : (x.pull e).t i = x.t (e i) := rfl
@[simp] theorem pull_g (x : Box κ G) (e : ι → κ) (i) : (x.pull e).g i = x.g (e i) := rfl
@[simp] theorem pull_a (x : Box κ G) (e : ι → κ) (i) : (x.pull e).a i = x.a (e i) := rfl

theorem surjective_pull (e : ι ↪ κ) [One G] :
    Function.Surjective (fun x : Box κ G => x.pull e) := by
  intro x
  refine ⟨⟨Function.extend e x.t 0, Function.extend e x.a 0, Function.extend e x.g (fun _ => 1)⟩,
    ?_⟩
  ext <;> simp [e.injective.extend_apply]

end Box

namespace Aster

variable (A B : Aster ι G) (e : ι ↪ κ)

/-- Relabel along an embedding. Unset windows are zero. -/
def rename : Aster κ G where
  face := A.face.map e
  root := e A.root
  root_mem := Finset.mem_map_of_mem _ A.root_mem
  wind := Function.extend e A.wind (fun _ _ => 0)


@[simp] theorem rename_face : (A.rename e).face = A.face.map e := rfl
@[simp] theorem rename_root : (A.rename e).root = e A.root := rfl

@[simp] theorem rename_wind (i) : (A.rename e).wind (e i) = A.wind i :=
  e.injective.extend_apply A.wind (fun _ _ => 0) i

theorem rename_wind_of_notMem {j} (h : j ∉ Set.range e) :
    (A.rename e).wind j = fun _ => 0 :=
  Function.extend_apply' A.wind (fun _ _ => 0) _ h

@[simp] theorem rename_leaf (i) : (A.rename e).Leaf (e i) ↔ A.Leaf i := by
  simp [Leaf]

theorem exists_of_rename_leaf {j} (h : (A.rename e).Leaf j) :
    ∃ i, A.Leaf i ∧ e i = j := by
  obtain ⟨i,-,rfl⟩ := Finset.mem_map.mp h.1
  exact ⟨i, (A.rename_leaf ..).mp h, rfl⟩

@[simp] theorem rename_refl : A.rename (Function.Embedding.refl _) = A := by
  apply Aster.ext
  · simp
  · rfl
  · ext i : 1
    exact A.rename_wind _ i

theorem rename_rename (f : κ ↪ σ) : (A.rename e).rename f = A.rename (e.trans f) := by
  apply Aster.ext
  · simp [Finset.map_map]
  · rfl
  · ext k : 1
    by_cases hk : k ∈ Set.range (e.trans f)
    · obtain ⟨i,rfl⟩ := hk
      rw [rename_wind]
      change ((A.rename e).rename f).wind (f (e i)) = _
      simp
    · rw [A.rename_wind_of_notMem _ hk]
      by_cases h : k ∈ Set.range f
      · obtain ⟨j,rfl⟩ := h
        rw [rename_wind, A.rename_wind_of_notMem]
        rintro ⟨i,rfl⟩
        exact hk ⟨i,rfl⟩

      · exact rename_wind_of_notMem _ _ h

theorem rename_setWind (i : ι) (w) :
    (A.setWind i w).rename e = (A.rename e).setWind (e i) w := by
  refine Aster.ext rfl rfl ?_
  ext j : 1
  by_cases hj : j = e i
  · simp [hj]
  rw [setWind_wind_of_ne _ hj]
  by_cases h : j ∈ Set.range e
  · obtain ⟨k,rfl⟩ := h
    rw [rename_wind, rename_wind, setWind_wind_of_ne _ (fun he => hj (congrArg e he))]
  · rw [rename_wind_of_notMem _ _ h, rename_wind_of_notMem _ _ h]

section
variable [Group G]

theorem mem_rename_mask (x : Box κ G) : x ∈ (A.rename e).mask ↔ x.pull e ∈ A.mask := by
  constructor
  · intro h
    refine ⟨fun i hi => h.1 _ (Finset.mem_map_of_mem _ hi), fun i hi => ?_⟩
    simpa using h.2 _ ((A.rename_leaf ..).mpr hi)
  · intro h
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj
      exact h.1 i hi
    · obtain ⟨i,hi,rfl⟩ := A.exists_of_rename_leaf _ hj
      simpa using h.2 i hi

@[simp] theorem rename_le_rename : A.rename e ≤ B.rename e ↔ A ≤ B := by
  rw [le_def, le_def, rename_face, rename_face, Finset.map_subset_map]
  refine and_congr_right' ?_
  simp only [Set.subset_def, mem_rename_mask]
  symm
  exact (Box.surjective_pull (G := G) e).forall

@[simp] theorem rename_positive (t : κ → ℝ) (g : κ → G) :
    (A.rename e).Positive t g ↔ A.Positive (t ∘ e) (g ∘ e) := by
  constructor
  · intro h i hi
    simpa using h _ ((A.rename_leaf ..).mpr hi)
  · intro h j hj
    obtain ⟨i,hi,rfl⟩ := A.exists_of_rename_leaf _ hj
    simpa using h i hi

@[simp] theorem delay_rename (d : ℝ) :
    Delay d (A.rename e) (B.rename e) ↔ Delay d A B := by
  simp only [Delay, mem_rename_mask, rename_root]
  symm
  exact (Box.surjective_pull e).forall

end

end Aster

namespace Base

def pull (b : Base κ G) (e : ι → κ) : Base ι G where
  axes := e ⁻¹' b.axes
  palette := b.palette

variable (b : Base κ G) (e : ι ↪ κ) (A : Aster ι G)

@[simp] theorem valid_rename : b.Valid (A.rename e) ↔ (b.pull e).Valid A := by
  constructor
  · rintro ⟨h,k⟩
    refine ⟨fun i hi => h (Finset.mem_map_of_mem _ hi), fun i => ?_⟩
    simpa [pull] using k (e i)
  · rintro ⟨h,k⟩
    refine ⟨fun j hj => ?_, fun j => ?_⟩
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj
      exact h hi
    · by_cases he : j ∈ Set.range e
      · obtain ⟨i,rfl⟩ := he
        rw [A.rename_wind]
        exact k i
      · rw [A.rename_wind_of_notMem _ he]
        exact b.palette.const 0

@[simp] theorem short_rename (ℓ : ℝ) :
    b.Short ℓ (A.rename e) ↔ (b.pull e).Short ℓ A := by
  unfold Short
  rw [valid_rename]
  refine and_congr_right' ⟨fun h i hi => ?_, fun h j hj => ?_⟩
  · simpa using h _ ((A.rename_leaf ..).mpr hi)
  · obtain ⟨i,hi,rfl⟩ := A.exists_of_rename_leaf _ hj
    simpa using h i hi

end Base

namespace Aster

variable (A : Aster κ G) (e : ι ↪ κ) (h : (A.face : Set κ) ⊆ Set.range e)

def pull (h : (A.face : Set κ) ⊆ Set.range e) : Aster ι G where
  face := A.face.preimage e e.injective.injOn
  root := (h A.root_mem).choose
  root_mem := by
    rw [Finset.mem_preimage, (h A.root_mem).choose_spec]
    exact A.root_mem
  wind i := A.wind (e i)

@[simp] theorem pull_wind (i : ι) : (A.pull e h).wind i = A.wind (e i) := rfl

@[simp] theorem mem_pull_face (i : ι) : i ∈ (A.pull e h).face ↔ e i ∈ A.face :=
  Finset.mem_preimage (hf := e.injective.injOn)

@[simp] theorem pull_root : e (A.pull e h).root = A.root := (h A.root_mem).choose_spec

@[simp] theorem map_pull_face : (A.pull e h).face.map e = A.face := by
  ext k
  simp only [Finset.mem_map, mem_pull_face]
  exact ⟨by rintro ⟨i,hi,rfl⟩; exact hi,
    fun hk => by obtain ⟨i,rfl⟩ := h hk; exact ⟨i,hk,rfl⟩⟩

theorem rename_pull_wind {j} (hj : j ∈ A.face) :
    ((A.pull e h).rename e).wind j = A.wind j := by
  obtain ⟨i,rfl⟩ := h hj
  simp

theorem rename_pull_iso [Group G] :
    (A.pull e h).rename e ≤ A ∧ A ≤ (A.pull e h).rename e :=
  ⟨le_root (by simp) (by simp) (fun _ hi =>
      (A.rename_pull_wind e h (by simpa using hi.1)).symm.le),
    le_root (by simp) (by simp) (fun _ hi => (A.rename_pull_wind e h hi.1).le)⟩

end Aster

namespace Base
variable {b : Base κ G} {A : Aster κ G} (e : ι ↪ κ) (h : (A.face : Set κ) ⊆ Set.range e)

theorem Valid.pull (q : b.Valid A) : (b.pull e).Valid (A.pull e h) :=
  ⟨fun _ hi => q.1 ((A.mem_pull_face ..).mp hi), fun i => q.2 (e i)⟩

theorem Short.pull {ℓ} (q : b.Short ℓ A) : (b.pull e).Short ℓ (A.pull e h) :=
  ⟨q.1.pull e h, fun i hi => q.2 (e i) ⟨(A.mem_pull_face ..).mp hi.1, fun r =>
    hi.2 (e.injective (by simpa))⟩⟩

end Base
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
