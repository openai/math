module

public import OAI.NumberTheory.Langlands.AG.Grading

/-!
# Graded and filtered maps
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

variable {M N P : Type*} [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
variable [AddCommGroup P] [Module ℚ P]
variable {G : ℤ → Submodule ℚ M} {H : ℤ → Submodule ℚ N} {K : ℤ → Submodule ℚ P}
variable {f : M →ₗ[ℚ] N} {g : N →ₗ[ℚ] P} {x : M} {i j d e : ℤ}

/-- Increasing filtration of a grading. -/
def gradeLE (G : ℤ → Submodule ℚ M) (i : ℤ) : Submodule ℚ M :=
  Submodule.span ℚ {x | ∃ j ≤ i, x ∈ G j}

lemma grade_le (G : ℤ → Submodule ℚ M) (i : ℤ) : G i ≤ gradeLE G i :=
  fun _ hx => Submodule.subset_span ⟨i,le_rfl,hx⟩

lemma gradeLE_mono (G : ℤ → Submodule ℚ M) : Monotone (gradeLE G) := by
  intro i j h
  apply Submodule.span_mono
  rintro _ ⟨a,h',hx⟩
  exact ⟨a,h'.trans h,hx⟩

@[elab_as_elim]
lemma gradeLE_induction {P : M → Prop} (hx : x ∈ gradeLE G i)
    (homog : ∀ j, j ≤ i → ∀ x, x ∈ G j → P x)
    (add : ∀ x y, P x → P y → P (x+y)) : P x := by
  suffices ∀ a : ℚ, P (a • x) by simpa using this 1
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j,h,hx⟩ := hx
    exact fun a => homog j h _ ((G j).smul_mem a hx)
  | zero => intro a; rw [smul_zero]; exact homog i le_rfl _ (G i).zero_mem
  | add x y _ _ hx hy => intro a; rw [smul_add]; exact add _ _ (hx a) (hy a)
  | smul r _ _ hx => intro a; rw [← mul_smul]; exact hx _

lemma SplitGrading.le_iff (h : SplitGrading G) :
    x ∈ gradeLE G i ↔ ∀ j, i < j → gradeProj G j x = 0 := by
  constructor
  · intro hx j h'
    refine gradeLE_induction hx (fun _ hk _ hy => h.proj_zero (hk.trans_lt h').ne' hy) ?_
    intro a b ha hb
    rw [map_add, ha, hb, add_zero]
  · intro hx
    obtain ⟨s,hs⟩ := h.finite_sum x
    rw [← hs s le_rfl]
    apply Submodule.sum_mem
    intro j _
    rcases le_or_gt j i with l|l
    · exact gradeLE_mono G l (grade_le G j (h.proj_mem _ _))
    · rw [hx j l]; exact Submodule.zero_mem _

lemma SplitGrading.lower (h : SplitGrading G) (hx : x ∈ gradeLE G i) :
    x - gradeProj G i x ∈ gradeLE G (i-1) := by
  rw [h.le_iff]
  intro j hj
  rw [map_sub, h.proj_eq j (h.proj_mem i x)]
  split
  · rename_i e; rw [e, sub_self]
  · rw [h.le_iff.mp hx j (by omega), sub_self]

/-- Homogeneous map, using cohomological convention. -/
def DegMap (G : ℤ → Submodule ℚ M) (H : ℤ → Submodule ℚ N)
    (d : ℤ) (f : M →ₗ[ℚ] N) : Prop :=
  ∀ ⦃i x⦄, x ∈ G i → f x ∈ H (i-d)

/-- Filtered, shifting by at most −d. -/
def FiltMap (G : ℤ → Submodule ℚ M) (H : ℤ → Submodule ℚ N)
    (d : ℤ) (f : M →ₗ[ℚ] N) : Prop :=
  ∀ ⦃i x⦄, x ∈ gradeLE G i → f x ∈ gradeLE H (i-d)

lemma DegMap.comp (hg : DegMap H K e g) (hf : DegMap G H d f) :
    DegMap G K (d+e) (g.comp f) := by
  intro i x hx
  rw [← sub_sub]
  exact hg (hf hx)

lemma FiltMap.comp (hg : FiltMap H K e g) (hf : FiltMap G H d f) :
    FiltMap G K (d+e) (g.comp f) := by
  intro i x hx
  rw [← sub_sub]
  exact hg (hf hx)

lemma filtMap_mk (h : ∀ i x, x ∈ G i → f x ∈ gradeLE H (i-d)) : FiltMap G H d f := by
  intro i x hx
  refine gradeLE_induction hx
    (fun _ hj _ hy => gradeLE_mono H (sub_le_sub_right hj d) (h _ _ hy)) ?_
  intro a b ha hb
  rw [map_add]
  exact Submodule.add_mem _ ha hb

lemma DegMap.filtered (hf : DegMap G H d f) : FiltMap G H d f :=
  filtMap_mk (fun _ _ hx => grade_le _ _ (hf hx))

lemma DegMap.map_proj (hf : DegMap G H d f)
    (s : SplitGrading G) (t : SplitGrading H) (i : ℤ) (x : M) :
    f (gradeProj G i x) = gradeProj H (i-d) (f x) :=
  s.map_proj' t f (· - d) (by intro a b h; dsimp at h; omega) hf i x

/-- Map by specifying values on each grade. -/
def gradeLift (G : ℤ → Submodule ℚ M) (a : ℤ → (M →ₗ[ℚ] N)) : M →ₗ[ℚ] N :=
  Classical.epsilon fun f => ∀ i x, x ∈ G i → f x = a i x

lemma SplitGrading.lift (s : SplitGrading G) (a : ℤ → (M →ₗ[ℚ] N))
    (hx : x ∈ G i) :
    gradeLift G a x = a i x := by
  let v (x : M) (j : ℤ) := a j (gradeProj G j x)
  have ex (x : M) : ∃ y t, ∀ u : Finset ℤ, t ⊆ u → ∑ j ∈ u, v x j = y := by
    induction x using s.inductionOn with
    | homog j x hx =>
      refine ⟨a j x,{j},fun u hu => ?_⟩
      have hj : j ∈ u := hu (Finset.mem_singleton_self j)
      simp [v, fun k => s.proj_eq k hx, apply_ite, hj]
    | add x y hx hy =>
      obtain ⟨b,t,h⟩ := hx
      obtain ⟨c,t',h'⟩ := hy
      refine ⟨b+c,t ∪ t',fun u hu => ?_⟩
      rw [← h u (Finset.subset_union_left.trans hu),
        ← h' u (Finset.subset_union_right.trans hu)]
      simp [v, Finset.sum_add_distrib]
  choose f t hf using ex
  let f' : M →ₗ[ℚ] N :=
    { toFun := f
      map_add' := by
        intro x y
        let u := t (x+y) ∪ (t x ∪ t y)
        rw [← hf _ u Finset.subset_union_left,
          ← hf x u (Finset.subset_union_left.trans Finset.subset_union_right),
          ← hf y u (Finset.subset_union_right.trans Finset.subset_union_right)]
        simp [v, Finset.sum_add_distrib]
      map_smul' := by
        intro r x
        let u := t (r • x) ∪ t x
        rw [← hf _ u Finset.subset_union_left, ← hf x u Finset.subset_union_right]
        simp [v, Finset.smul_sum] }
  suffices ∃ g : M →ₗ[ℚ] N, ∀ i x, x ∈ G i → g x = a i x from
    Classical.epsilon_spec this _ _ hx
  refine ⟨f', fun j y hy => ?_⟩
  change f y = _
  rw [← hf y _ (Finset.subset_insert j (t y))]
  simp [v, fun k => s.proj_eq k hy, apply_ite]

/-- Homogeneous component. -/
def gradePart (G : ℤ → Submodule ℚ M) (H : ℤ → Submodule ℚ N)
    (d : ℤ) (f : M →ₗ[ℚ] N) : M →ₗ[ℚ] N :=
  gradeLift G (fun i => (gradeProj H (i-d)).comp f)

namespace SplitGrading

lemma part (s : SplitGrading G) (H : ℤ → Submodule ℚ N)
    (d : ℤ) (f : M →ₗ[ℚ] N) (hx : x ∈ G i) :
    gradePart G H d f x = gradeProj H (i-d) (f x) := by
  rw [gradePart, s.lift _ hx]; rfl

lemma deg_part (s : SplitGrading G) (t : SplitGrading H)
    (d : ℤ) (f : M →ₗ[ℚ] N) : DegMap G H d (gradePart G H d f) := by
  intro i x hx
  rw [s.part _ _ _ hx]
  exact t.proj_mem _ _

lemma map_ext (s : SplitGrading G) {f g : M →ₗ[ℚ] N}
    (h : ∀ i x, x ∈ G i → f x = g x) : f = g := by
  apply LinearMap.ext
  intro x
  exact s.inductionOn x h (by intro _ _ hx hy; rw [map_add, map_add, hx, hy])

lemma part_ext (s : SplitGrading G) (t : SplitGrading H) {f g : M →ₗ[ℚ] N}
    (h : ∀ d, gradePart G H d f = gradePart G H d g) : f = g := by
  apply s.map_ext
  intro i x hx
  apply t.ext
  intro j
  simpa only [s.part _ _ _ hx, sub_sub_cancel] using
    LinearMap.congr_fun (h (i-j)) x

end SplitGrading

lemma DegMap.part_self (hf : DegMap G H d f) (s : SplitGrading G) (t : SplitGrading H) :
    gradePart G H d f = f := s.map_ext fun _ _ hx =>
  (s.part _ _ _ hx).trans (t.proj_self (hf hx))

lemma DegMap.part_zero (hf : DegMap G H d f) (s : SplitGrading G) (t : SplitGrading H)
    (h : e ≠ d) : gradePart G H e f = 0 := s.map_ext fun _ _ hx =>
  (s.part _ _ _ hx).trans (t.proj_zero (by omega) (hf hx))

lemma DegMap.part_comp (hf : DegMap G H d f)
    (s : SplitGrading G) (t : SplitGrading H)
    (K : ℤ → Submodule ℚ P) (e : ℤ)
    (g : N →ₗ[ℚ] P) :
    (gradePart H K e g).comp f = gradePart G K (d+e) (g.comp f) := by
  apply s.map_ext
  intro i x hx
  rw [LinearMap.comp_apply, t.part _ _ _ (hf hx), s.part _ _ _ hx, sub_sub]
  rfl

lemma DegMap.comp_part (hg : DegMap H K e g)
    (s : SplitGrading G) (t : SplitGrading H) (u : SplitGrading K)
    (d : ℤ) (f : M →ₗ[ℚ] N) :
    g.comp (gradePart G H d f) = gradePart G K (d+e) (g.comp f) := by
  apply s.map_ext
  intro i x hx
  rw [LinearMap.comp_apply, s.part _ _ _ hx, hg.map_proj t u,
    s.part _ _ _ hx, sub_sub]
  rfl

lemma FiltMap.part_zero (hf : FiltMap G H d f)
    (s : SplitGrading G) (t : SplitGrading H) (h : e < d) :
    gradePart G H e f = 0 :=
  s.map_ext fun i _ hx => (s.part _ _ _ hx).trans
    (t.le_iff.mp (hf (grade_le _ _ hx)) (i-e) (by omega))

lemma FiltMap.leading (hf : FiltMap G H d f)
    (s : SplitGrading G) (t : SplitGrading H)
    (hx : x ∈ gradeLE G i) :
    gradePart G H d f (gradeProj G i x) = gradeProj H (i-d) (f x) := by
  have h := t.le_iff.mp (hf (s.lower hx)) (i-d) (by omega)
  rw [map_sub, map_sub, sub_eq_zero] at h
  rw [s.part _ _ _ (s.proj_mem _ _)]
  exact h.symm

lemma FiltMap.leading_comp (hg : FiltMap H K e g) (hf : FiltMap G H d f)
    (s : SplitGrading G) (t : SplitGrading H) (u : SplitGrading K) :
    (gradePart H K e g).comp (gradePart G H d f) =
      gradePart G K (d+e) (g.comp f) := by
  apply s.map_ext
  intro i x hx
  rw [LinearMap.comp_apply, s.part _ _ _ hx, hg.leading t u (hf (grade_le _ _ hx)),
    s.part _ _ _ hx, sub_sub]
  rfl

lemma SplitGrading.finite_sum_part
    (s : SplitGrading G) (t : SplitGrading H) (f : M →ₗ[ℚ] N) (x : M) :
    ∃ a : Finset ℤ, ∀ b : Finset ℤ, a ⊆ b →
      ∑ d ∈ b, gradePart G H d f x = f x := by
  induction x using s.inductionOn with
  | homog i x hx =>
    obtain ⟨a,ha⟩ := t.finite_sum (f x)
    refine ⟨a.image (i - ·), fun b hab => ?_⟩
    have hb : a ⊆ b.image (i - ·) := fun j hj =>
      Finset.mem_image.mpr ⟨_, hab (Finset.mem_image_of_mem _ hj), sub_sub_cancel _ _⟩
    have e := ha _ hb
    rw [Finset.sum_image] at e
    · simpa only [s.part _ _ _ hx] using e
    · intro _ _ _ _ he; dsimp at he; omega
  | add x y hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    refine ⟨a ∪ b,fun c h => ?_⟩
    simp only [map_add, Finset.sum_add_distrib,
      ha c (Finset.subset_union_left.trans h),
      hb c (Finset.subset_union_right.trans h)]

end OAI.NumberTheory.Langlands.AG
