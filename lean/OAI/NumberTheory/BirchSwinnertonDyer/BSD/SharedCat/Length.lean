module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Slices
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Functor.LenPres
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-!
# Grading: weighted length, exactness, linearity
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open scoped NNReal

universe u v w

variable {I : Type w}

namespace Slices

variable {a : SliceWeight I} {C : I → Type u} [∀ i, Category.{v} (C i)]
variable [∀ i, Abelian (C i)] [∀ i, Length (C i)]
variable {X Y : Slices a C}

omit [∀ i, Length (C i)] in
lemma support_of_mono (f : X ⟶ Y) [Mono f] : X.support ⊆ Y.support := by
  have := (mono_iff f).mp inferInstance
  intro i hi
  exact mem_support.mpr fun hy => mem_support.mp hi (hy.of_mono (f.hom i))

omit [∀ i, Length (C i)] in
lemma support_of_epi (f : X ⟶ Y) [Epi f] : Y.support ⊆ X.support := by
  have := (epi_iff f).mp inferInstance
  intro i hi
  exact mem_support.mpr fun hx => mem_support.mp hi (hx.of_epi (f.hom i))

def mass (X : Slices a C) : ℝ :=
  ∑ i ∈ X.support, a.scale i * len (X.pieces i)

lemma mass_eq {s : Finset I} (h : X.support ⊆ s) :
    mass X = ∑ i ∈ s, a.scale i * len (X.pieces i) :=
  Finset.sum_subset h fun _ _ hi => by rw [len_eq_zero.mpr (notMem_support.mp hi), mul_zero]

lemma scale_len_le (X : Slices a C) (i : I) : a.scale i * len (X.pieces i) ≤ mass X := by
  classical
  rw [mass_eq (Finset.subset_insert i _)]
  exact Finset.single_le_sum (f := fun i => a.scale i * len (X.pieces i))
    (fun i _ => mul_nonneg (a.pos i).le (len_nonneg _)) (Finset.mem_insert_self ..)

variable (a C) in
def length : Len (Slices a C) ℝ where
  toFun := mass
  nonneg' X := Finset.sum_nonneg fun i _ => mul_nonneg (a.pos i).le (len_nonneg _)
  zero' h := Finset.sum_eq_zero fun i _ => by rw [len_eq_zero.mpr (isZero_iff.mp h i), mul_zero]
  iso' e := by
    rw [mass_eq (support_of_mono e.hom)]
    exact Finset.sum_congr rfl fun i _ =>
      congrArg _ (len_iso ((eval a C i).mapIso e))
  exact' {S} h := by
    have := h.mono_f
    have := h.epi_g
    rw [mass_eq (support_of_mono S.f), mass_eq (support_of_epi S.g), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      rw [← mul_add]
      exact congrArg _ (len_shortExact (h.map_of_exact (eval a C i)))

instance : Length (Slices a C) :=
  Length.ofLen (length a C) (fun {X} h => isZero_iff.mpr fun i => by
    have k : a.scale i * len (X.pieces i) ≤ 0 := (scale_len_le X i).trans_eq h
    exact len_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right k (a.pos i)) (len_nonneg _)))

lemma len_sum {s : Finset I} (h : X.support ⊆ s) :
    len X = ∑ i ∈ s, a.scale i * len (X.pieces i) := mass_eq h

lemma size_part (s : Subobject X) (i : I) :
    size (part s i) = len ((s : Slices a C).pieces i) := by
  change size (s.fmap (eval a C i)) = _
  rw [Subobject.fmap_eq_mk, size_mk]
  rfl

lemma size_sum (s : Subobject X) {t : Finset I} (h : X.support ⊆ t) :
    size s = ∑ i ∈ t, a.scale i * size (part s i) := by
  simp only [size_part]
  exact len_sum ((support_of_mono s.arrow).trans h)

lemma rk_sum (f : X ⟶ Y) {s : Finset I} (h : Y.support ⊆ s) :
    rk f = ∑ i ∈ s, a.scale i * rk (f.hom i) := by
  simpa only [part_image] using! size_sum (imageSubobject f) h

lemma dist_sum (s t : Subobject X) {u : Finset I} (h : X.support ⊆ u) :
    dist s t = ∑ i ∈ u, a.scale i * dist (part s i) (part t i) := by
  rw [LengthLattice.dist_eq, size_sum _ h, size_sum _ h, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    rw [LengthLattice.dist_eq, mul_sub, part_inf, part_sup]

lemma scale_dist_le (s t : Subobject X) (i : I) :
    a.scale i * dist (part s i) (part t i) ≤ dist s t := by
  classical
  rw [dist_sum _ _ (Finset.subset_insert i _)]
  exact Finset.single_le_sum (f := fun i => a.scale i * dist (part s i) (part t i))
    (fun i _ => mul_nonneg (a.pos i).le dist_nonneg) (Finset.mem_insert_self ..)

open Filter Topology

lemma lipschitz_part (X : Slices a C) (i : I) :
    LipschitzWith (a.val i : ℝ≥0)⁻¹ (fun s : Subobject X => part s i) := by
  refine LipschitzWith.of_dist_le_mul fun s t => ?_
  erw [NNReal.coe_inv, le_inv_mul_iff₀ (a.pos i)]
  exact scale_dist_le s t i

lemma tendsto_iff {K : Type*} {f : K → Subobject X} {l : Filter K} {s : Subobject X} :
    Tendsto f l (𝓝 s) ↔ ∀ i, Tendsto (fun k => part (f k) i) l (𝓝 (part s i)) := by
  refine ⟨fun h i => ((lipschitz_part X i).continuous.tendsto _).comp h, fun h => ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  simp_rw [dist_sum _ _ (show X.support ⊆ X.support from fun _ h => h)]
  simpa using tendsto_finsetSum X.support (fun i _ =>
    (tendsto_iff_dist_tendsto_zero.mp (h i)).const_mul (a.scale i))

instance [∀ i, Length.Complete (C i)] : Length.Complete (Slices a C) := by
  refine Length.Complete.of_completeSpace (fun X => ⟨fun {l} hl => ?_⟩)
  refine ⟨(cuts X).symm (fun i => (l.map (fun s => part s i)).lim), ?_⟩
  apply tendsto_id'.mp
  refine tendsto_iff.mpr fun i => ?_
  rw [part_cuts_symm]
  exact (hl.map (lipschitz_part X i).uniformContinuous).le_nhds_lim

lemma InGrade.len {i : I} (h : InGrade i X) :
    len X = a.scale i * len (X.pieces i) := by
  rw [len_sum (inGrade_iff_support.mp h), Finset.sum_singleton]

variable (a C)

@[simp] lemma len_single (i : I) (x : C i) :
    len ((single a C i).obj x) = a.scale i * len x := by
  rw [(inGrade_single ..).len, len_iso (atSingle ..)]

lemma size_single (i : I) {x : C i} (s : Subobject x) :
    size (s.fmap (single a C i)) = a.scale i * size s := by
  rw [Subobject.fmap_eq_mk, size_mk, len_single]
  rfl

end Slices

/-- Exactness if the identity is a pointwise sum of natural
endomorphisms factoring through exact functors. -/
lemma exact_of_sum {A D : Type*} [Category* A] [Category* D] [Abelian A] [Abelian D]
    (F : A ⥤ D) [F.Additive]
    (G : I → A ⥤ D) (p : ∀ i, F ⟶ G i) (q : ∀ i, G i ⟶ F)
    (hex : ∀ i, PreservesFiniteLimits (G i) ∧ PreservesFiniteColimits (G i))
    (h : ∀ X, ∃ s : Finset I, ∑ i ∈ s, (p i).app X ≫ (q i).app X = 𝟙 _) :
    PreservesFiniteLimits F ∧ PreservesFiniteColimits F := by
  refine ((F.exact_tfae).out 2 4).mp (fun S hS => ?_)
  rw [ShortComplex.exact_iff_kernel_ι_comp_cokernel_π_zero]
  change kernel.ι (F.map S.g) ≫ cokernel.π (F.map S.f) = 0
  obtain ⟨s, hs⟩ := h S.X₂
  rw [← Category.id_comp (cokernel.π _), ← hs, Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  obtain ⟨_, _⟩ := hex i
  rw [Category.assoc ((p i).app _), ← Category.assoc]
  apply (hS.map (G i)).comp_eq_zero
  · change _ ≫ (G i).map S.g = 0
    rw [Category.assoc, ← (p i).naturality, kernel.condition_assoc, zero_comp]
  · change (G i).map S.f ≫ _ = 0
    rw [(q i).naturality_assoc, cokernel.condition, comp_zero]

namespace Slices

variable {a : SliceWeight I} {C : I → Type u} [∀ i, Category.{v} (C i)]
variable [∀ i, Abelian (C i)] {D : Type*} [Category* D] [Abelian D]

lemma exact_of_single (F : Slices a C ⥤ D) [F.Additive]
    (h : ∀ i, PreservesFiniteLimits (single a C i ⋙ F) ∧
      PreservesFiniteColimits (single a C i ⋙ F)) :
    PreservesFiniteLimits F ∧ PreservesFiniteColimits F := by
  refine exact_of_sum F (fun i => eval a C i ⋙ single a C i ⋙ F)
    (fun i => Functor.whiskerRight (outPart a C i) F)
    (fun i => Functor.whiskerRight (inPart a C i) F) (fun i => ?_) (fun X => ?_)
  · obtain ⟨_, _⟩ := h i
    exact ⟨comp_preservesFiniteLimits .., comp_preservesFiniteColimits ..⟩
  · refine ⟨X.support, ?_⟩
    rw [← F.map_id, ← total X (Finset.Subset.refl _), F.map_sum]
    exact Finset.sum_congr rfl fun _ _ => (F.map_comp ..).symm

variable (R : Type*) [Semiring R] [∀ i, Linear R (C i)]

instance : Linear R (Slices a C) where
  homModule X Y :=
    let e : (X ⟶ Y) ≃+ (∀ i, X.pieces i ⟶ Y.pieces i) :=
      { toEquiv := homEquiv, map_add' := fun _ _ => rfl }
    e.module R
  smul_comp _ _ _ r f g := hom_ext fun i => Linear.smul_comp _ _ _ r (f.hom i) (g.hom i)
  comp_smul _ _ _ f r g := hom_ext fun i => Linear.comp_smul _ _ _ (f.hom i) r (g.hom i)

variable {R} in
@[simp] lemma smul_hom {X Y : Slices a C} (f : X ⟶ Y) (r : R) (i : I) :
    (r • f).hom i = r • f.hom i := rfl

instance (i : I) : (eval a C i).Linear R where
  map_smul _ _ := rfl

instance (i : I) : (single a C i).Linear R where
  map_smul f r := (inGrade_single ..).hom_ext (by
    rw [← cancel_mono (atSingle a C i _).hom, atSingle_naturality, smul_hom,
      Linear.comp_smul, Linear.smul_comp, atSingle_naturality])

end Slices

namespace Pieces

variable [AddCommMonoid I] (w : Multiplicative I →* ℝ≥0ˣ) (C : Type u)
variable [Category.{v} C] [Abelian C]

/-- Weight as a real number. -/
def weight (i : I) : ℝ := (w (Multiplicative.ofAdd i) : ℝ≥0)

@[simp] lemma weight_zero : weight w 0 = 1 := by simp [weight]

@[simp] lemma weight_add (i j : I) : weight w (i + j) = weight w i * weight w j := by
  simp [weight]

lemma weight_pos (i : I) : 0 < weight w i := SliceWeight.pos (.char w) i

lemma scale_eq_weight (i : I) : (SliceWeight.char w).scale i = weight w i := rfl

/-- Grade evaluation (alias of `Slices.eval`). -/
abbrev eval (i : I) : Pieces w C ⥤ C :=
  Slices.eval (.char w) (fun _ => C) i

/-- Single-grade inclusion (alias of `Slices.single`). -/
abbrev single (i : I) : C ⥤ Pieces w C :=
  Slices.single (.char w) (fun _ => C) i

/-- Grade-zero inclusion. -/
abbrev embed : C ⥤ Pieces w C :=
  single w C 0

lemma single_eval (i : I) : single w C i ⋙ eval w C i = 𝟭 C :=
  Slices.single_eval ..

variable [Length C]

lemma len_single (i : I) (X : C) :
    len ((single w C i).obj X) = weight w i * len X :=
  Slices.len_single ..

variable {w C}

lemma len_sum (X : Pieces w C) {s : Finset I} (h : X.support ⊆ s) :
    len X = ∑ i ∈ s, weight w i * len ((eval w C i).obj X) :=
  Slices.len_sum h

lemma size_sum {X : Pieces w C} (u : Subobject X) {s : Finset I} (h : X.support ⊆ s) :
    size u = ∑ i ∈ s, weight w i * size (u.fmap (eval w C i)) :=
  Slices.size_sum u h

lemma rk_sum {X Y : Pieces w C} (f : X ⟶ Y) {s : Finset I} (h : Y.support ⊆ s) :
    rk f = ∑ i ∈ s, weight w i * rk ((eval w C i).map f) :=
  Slices.rk_sum f h

variable (w C)

lemma embed_lenPres : (embed w C).LenPres :=
  fun X => by rw [embed, len_single, weight_zero, one_mul]

omit [Length C] in
lemma embed_surjective (X : C) :
    Function.Surjective (Subobject.fmap (embed w C) (X := X)) :=
  Slices.single_surjective (.char w) (fun _ => C) 0 X

end Pieces

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
