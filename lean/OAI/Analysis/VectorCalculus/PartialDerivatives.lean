module

public import OAI.Analysis.VectorCalculus.Basic
public import OAI.Analysis.VectorCalculus.FrechetDerivative
public import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! # Coordinate derivatives

API for spatial derivatives on real Euclidean space (also of complex-valued
functions). First and iterated partials, relation with the Fréchet derivative,
Leibniz rule and calculus with parameters.

Lemmas such as `partialDeriv_add` use lambda notation by default; `_pi` on some
variants means the pointwise (Pi type) notation. Several change-of-variable
rules need no smoothness hypotheses: since `fderiv` defaults to zero,
e.g. translations commute with partials even in the nondifferentiable case.
-/

open OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section

namespace VectorCalculus
open Filter Topology
open scoped FastVector FastNormed ContDiff

section

variable {d : ℕ} {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ∞ω}
variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-! ## Bilinear maps -/

section
variable {k : ℕ∞ω} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] [NormedSpace 𝕜 G] {x : X}

variable {f : X → E} {g : X → F} (B : E →L[𝕜] F →L[𝕜] G)

theorem contDiffAt_bil_apply (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g x) :
    ContDiffAt ℝ k (fun y => B (f y) (g y)) x :=
  ((B.bilinearRestrictScalars ℝ).contDiff.contDiffAt.comp _ hf).clm_apply hg

theorem contDiff_bil_apply (hf : ContDiff ℝ k f) (hg : ContDiff ℝ k g) :
    ContDiff ℝ k (fun y => B (f y) (g y)) :=
  ((B.bilinearRestrictScalars ℝ).contDiff.comp hf).clm_apply hg

theorem differentiableAt_bil_apply (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) : DifferentiableAt ℝ (fun y => B (f y) (g y)) x :=
  ((B.bilinearRestrictScalars ℝ).differentiableAt.comp _ hf).clm_apply hg

end

/-! ## First partials -/

variable {f g : V d → E} {x : V d}

theorem contDiffAt_partialDeriv (hf : ContDiffAt ℝ n f x)
    (i : Fin d) (h : m + 1 ≤ n) : ContDiffAt ℝ m (partialDeriv i f) x :=
  (hf.fderiv_right h).clm_apply contDiffAt_const

theorem contDiff_partialDeriv (hf : ContDiff ℝ n f)
    (i : Fin d) (h : m + 1 ≤ n) : ContDiff ℝ m (partialDeriv i f) :=
  contDiff_iff_contDiffAt.mpr fun _ => contDiffAt_partialDeriv hf.contDiffAt i h

theorem continuous_partialDeriv_of_contDiff (hf : ContDiff ℝ 1 f) (i : Fin d) :
    Continuous (partialDeriv i f) :=
  (contDiff_partialDeriv hf (m := 0) i (by simp)).continuous

theorem contDiffAt_diff_partialDeriv (hf : ContDiffAt ℝ 2 f x) (i : Fin d) :
    DifferentiableAt ℝ (partialDeriv i f) x :=
  (contDiffAt_partialDeriv hf (m := 1) i (by norm_num)).differentiableAt one_ne_zero

theorem partialDeriv_eq_of_eventuallyEq (h : f =ᶠ[𝓝 x] g) (i : Fin d) :
    partialDeriv i f x = partialDeriv i g x := by rw [partialDeriv, partialDeriv, h.fderiv_eq]

theorem eventuallyEq_partialDeriv (h : f =ᶠ[𝓝 x] g) (i : Fin d) :
    partialDeriv i f =ᶠ[𝓝 x] partialDeriv i g :=
  h.eventuallyEq_nhds.mono fun _ h => partialDeriv_eq_of_eventuallyEq h i

theorem tsupport_partialDeriv_subset (i : Fin d) : tsupport (partialDeriv i f) ⊆ tsupport f :=
  (tsupport_comp_subset (g := fun A : V d →L[ℝ] E => A (unitVec i))
    rfl (fderiv ℝ f)).trans (tsupport_fderiv_subset _)

theorem hasCompactSupport_partialDeriv (hf : HasCompactSupport f) (i : Fin d) :
    HasCompactSupport (partialDeriv i f) :=
  hf.of_isClosed_subset (isClosed_tsupport _) (tsupport_partialDeriv_subset i)

theorem partialDeriv_eq_of_hasFDerivAt {L : V d →L[ℝ] E} (h : HasFDerivAt f L x) (i : Fin d) :
    partialDeriv i f x = L (unitVec i) := by rw [VectorCalculus.partialDeriv, h.fderiv]

variable (i : Fin d)

theorem norm_partialDeriv_le : ‖partialDeriv i f x‖ ≤ ‖fderiv ℝ f x‖ :=
  norm_column_le _ _

theorem fderiv_eq_sum_colEmbed (f : V d → E) :
    fderiv ℝ f = fun x => ∑ i, colEmbed ℝ i (partialDeriv i f x) :=
  funext fun x => (sum_colEmbed (fderiv ℝ f x)).symm

theorem fderiv_eq_sum_partialDeriv (f : V d → E) (x v : V d) :
    fderiv ℝ f x v = ∑ i, v i • partialDeriv i f x := by
  rw [fderiv_eq_sum_colEmbed, sum_apply]
  rfl

@[simp] theorem partialDeriv_const (c : E) (x : V d) :
    partialDeriv i (fun _ => c) x = 0 := by simp [partialDeriv]

@[simp] theorem partialDeriv_zero : partialDeriv i
    (0 : V d → E) = 0 := funext (partialDeriv_const i 0)

theorem partialDeriv_neg (f : V d → E) (x : V d) :
    partialDeriv i (fun y => -f y) x = -partialDeriv i f x := by simp [partialDeriv]

theorem partialDeriv_neg_pi (f : V d → E) : partialDeriv i
    (-f) = -(partialDeriv i f) := funext (partialDeriv_neg i f)

theorem partialDeriv_const_smul_pi [NormedSpace 𝕜 E] (c : 𝕜) (f : V d → E) :
    partialDeriv i (c • f) = c • partialDeriv i f := by
  ext
  rw [partialDeriv, fderiv_const_smul_field]
  rfl

theorem partialDeriv_const_smul [NormedSpace 𝕜 E] (c : 𝕜) (f : V d → E) (x : V d) :
    partialDeriv i (fun y => c • f y) x = c • partialDeriv i f x :=
  congrFun (partialDeriv_const_smul_pi i c f) x

theorem partialDeriv_add (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (fun y => f y + g y) x = partialDeriv i f x + partialDeriv i g x := by
  rw [partialDeriv, fderiv_fun_add hf hg]
  rfl

theorem partialDeriv_add_pi (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (f + g) x = partialDeriv i f x + partialDeriv i g x := partialDeriv_add i hf hg

theorem partialDeriv_sub (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (fun y => f y - g y) x = partialDeriv i f x - partialDeriv i g x := by
  rw [partialDeriv, fderiv_fun_sub hf hg]
  rfl

theorem partialDeriv_sub_pi (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (f - g) x = partialDeriv i f x - partialDeriv i g x := partialDeriv_sub i hf hg

theorem partialDeriv_sum {ι : Type*} {s : Finset ι} {u : ι → V d → E}
    (h : ∀ a ∈ s, DifferentiableAt ℝ (u a) x) :
    partialDeriv i (fun y => ∑ a ∈ s, u a y) x = ∑ a ∈ s, partialDeriv i (u a) x := by
  simp only [partialDeriv, fderiv_fun_sum h, sum_apply]

theorem partialDeriv_comp {g : E → F} (hg : DifferentiableAt ℝ g (f x))
    (hf : DifferentiableAt ℝ f x) :
    partialDeriv i (fun y => g (f y)) x = fderiv ℝ g (f x) (partialDeriv i f x) := by
  rw [partialDeriv, fderiv_fun_comp _ hg hf]
  rfl

theorem partialDeriv_comp_sum {m : ℕ} {φ : V d → V m} {f : V m → E}
    (hf : DifferentiableAt ℝ f (φ x)) (hφ : DifferentiableAt ℝ φ x) :
    partialDeriv i (fun y => f (φ y)) x = ∑ j, partialDeriv i φ x j • partialDeriv j f (φ x) := by
  rw [partialDeriv_comp i hf hφ, fderiv_eq_sum_partialDeriv]

theorem partialDeriv_smul [NormedSpace 𝕜 E] {c : V d → 𝕜} (hc : DifferentiableAt ℝ c x)
    (hf : DifferentiableAt ℝ f x) :
    partialDeriv i (fun y => c y • f y) x = partialDeriv i c x • f x + c x • partialDeriv i f x := by
  rw [add_comm, partialDeriv, fderiv_fun_smul hc hf]
  rfl

theorem partialDeriv_mul {f g : V d → 𝕜} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (fun y => f y * g y) x = partialDeriv i f x * g x + f x * partialDeriv i g x :=
  partialDeriv_smul i hf hg

theorem partialDeriv_clm [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] (L : E →L[𝕜] F)
    (hf : DifferentiableAt ℝ f x) :
    partialDeriv i (fun y => L (f y)) x = L (partialDeriv i f x) :=
  partialDeriv_eq_of_hasFDerivAt ((L.restrictScalars ℝ).hasFDerivAt.comp x hf.hasFDerivAt) i

theorem partialDeriv_bil [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] [NormedSpace 𝕜 G]
    (B : E →L[𝕜] F →L[𝕜] G) {g : V d → F}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (fun y => B (f y) (g y)) x = B (partialDeriv i f x)
      (g x) + B (f x) (partialDeriv i g x) := by
  rw [add_comm]
  exact partialDeriv_eq_of_hasFDerivAt
    ((B.bilinearRestrictScalars ℝ).hasFDerivAt_of_bilinear hf.hasFDerivAt hg.hasFDerivAt) i

theorem partialDeriv_id (x : V d) : partialDeriv i
    (fun y => y) x = unitVec i := by simp [partialDeriv]

theorem partialDeriv_linear (L : V d →L[ℝ] E) (x : V d) : partialDeriv i L x = L (unitVec i) :=
  partialDeriv_eq_of_hasFDerivAt L.hasFDerivAt i

theorem partialDeriv_val {K : Type} [RCLike K] {m : ℕ} {f : V d → V m K}
    (hf : DifferentiableAt ℝ f x) (j : Fin m) :
    partialDeriv i (fun y => f y j) x = partialDeriv i f x j :=
  partialDeriv_clm i (EuclideanSpace.proj j) hf

theorem partialDeriv_coord (j : Fin d) (x : V d) :
    partialDeriv i (fun y => y j) x = if j = i then 1 else 0 :=
  (partialDeriv_linear i (EuclideanSpace.proj j) x).trans (unitVec_apply i j)

theorem partialDeriv_comp_add_left (f : V d → E) (b x : V d) :
    partialDeriv i (fun y => f (b + y)) x = partialDeriv i f (b + x) := by
  rw [partialDeriv, fderiv_comp_add_left]; rfl

theorem partialDeriv_comp_add_right (f : V d → E) (b x : V d) :
    partialDeriv i (fun y => f (y + b)) x = partialDeriv i f (x + b) := by
  rw [partialDeriv, fderiv_comp_add_right]; rfl

theorem partialDeriv_comp_smul (f : V d → E) (r : ℝ) (x : V d) :
    partialDeriv i (fun y => f (r • y)) x = r • partialDeriv i f (r • x) := by
  rw [partialDeriv, fderiv_comp_smul]; rfl

theorem partialDeriv_partialDeriv_eq_fderiv (j : Fin d) (hf : ContDiffAt ℝ 2 f x) :
    partialDeriv i (partialDeriv j f) x = fderiv ℝ (fderiv ℝ f) x (unitVec i) (unitVec j) :=
  partialDeriv_clm i (ContinuousLinearMap.apply ℝ E (unitVec j))
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)

theorem partialDeriv_comm (j : Fin d) (hf : ContDiffAt ℝ 2 f x) :
    partialDeriv i (partialDeriv j f) x = partialDeriv j (partialDeriv i f) x := by
  rw [partialDeriv_partialDeriv_eq_fderiv i j hf, partialDeriv_partialDeriv_eq_fderiv j i hf]
  exact hf.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]) _ _

theorem partialDeriv_fderiv_apply (hf : ContDiffAt ℝ 2 f x) :
    partialDeriv i (fderiv ℝ f) x = fderiv ℝ (partialDeriv i f) x := by
  apply ContinuousLinearMap.ext
  intro v
  rw [← sum_unitVec v]
  simp only [map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (v j • ·)
    ((partialDeriv_partialDeriv_eq_fderiv i j hf).symm.trans (partialDeriv_comm i j hf))

theorem partialDeriv_fderiv (hf : ContDiff ℝ 2 f) :
    partialDeriv i (fderiv ℝ f) = fderiv ℝ (partialDeriv i f) :=
  funext fun _ => partialDeriv_fderiv_apply i hf.contDiffAt

/-! ## Iterated partials -/

variable (is : List (Fin d))

private theorem length_cons' (i : Fin d) (is : List (Fin d)) :
    ((i :: is).length : ℕ∞ω) = 1 + is.length := by simp [add_comm]

private theorem length_lt (i : Fin d) (is : List (Fin d)) :
    (is.length : ℕ∞ω) < ↑(i :: is).length :=
  Nat.cast_lt.mpr (Nat.lt_succ_self _)

theorem contDiffAt_iteratedPartialDeriv (hf : ContDiffAt ℝ n f x)
    (is : List (Fin d)) (h : m + is.length ≤ n) : ContDiffAt ℝ m (iteratedPartialDeriv is f) x := by
  induction is generalizing m with
  | nil => exact hf.of_le (by simpa using h)
  | cons i is ih =>
    rw [length_cons', ← add_assoc] at h
    exact contDiffAt_partialDeriv (ih h) i le_rfl

theorem contDiff_iteratedPartialDeriv (hf : ContDiff ℝ n f)
    (is : List (Fin d)) (h : m + is.length ≤ n) : ContDiff ℝ m (iteratedPartialDeriv is f) :=
  contDiff_iff_contDiffAt.mpr fun _ => contDiffAt_iteratedPartialDeriv hf.contDiffAt is h

theorem continuous_iteratedPartialDeriv_of_contDiff
    {is : List (Fin d)} (hf : ContDiff ℝ is.length f) :
    Continuous (iteratedPartialDeriv is f) :=
      (contDiff_iteratedPartialDeriv hf is (m := 0) (by simp)).continuous

theorem contDiffAt_diff_iteratedPartialDeriv {k : ℕ} (hf : ContDiffAt ℝ k f x)
    (is : List (Fin d)) (h : is.length < k) :
    DifferentiableAt ℝ (iteratedPartialDeriv is f) x :=
  (contDiffAt_iteratedPartialDeriv hf is (m := 1)
    (by rw [add_comm]; exact_mod_cast h)).differentiableAt one_ne_zero

theorem eventuallyEq_iteratedPartialDeriv (h : f =ᶠ[𝓝 x] g) (is : List (Fin d)) :
    iteratedPartialDeriv is f =ᶠ[𝓝 x] iteratedPartialDeriv is g := by
  induction is with
  | nil => exact h
  | cons i _ ih => exact eventuallyEq_partialDeriv ih i

theorem tsupport_iteratedPartialDeriv_subset : tsupport (iteratedPartialDeriv is f) ⊆ tsupport f := by
  induction is with
  | nil => exact subset_rfl
  | cons i _ ih => exact (tsupport_partialDeriv_subset i).trans ih

theorem hasCompactSupport_iteratedPartialDeriv (hf : HasCompactSupport f) (is : List (Fin d)) :
    HasCompactSupport (iteratedPartialDeriv is f) :=
  hf.of_isClosed_subset (isClosed_tsupport _) (tsupport_iteratedPartialDeriv_subset is)

theorem iteratedPartialDeriv_append (js : List (Fin d)) (f : V d → E) :
    iteratedPartialDeriv (is ++ js) f = iteratedPartialDeriv is
      (iteratedPartialDeriv js f) := List.foldr_append

/-! ## Relation to Fréchet derivatives -/

private theorem eventual_tail {i : Fin d} {is : List (Fin d)}
    (hf : ContDiffAt ℝ (i :: is).length f x) :
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ is.length f y :=
  (hf.of_le (length_lt i is).le).eventually (by simp)

/-- Evaluation of the Fréchet tensor on unit vectors (outermost derivative first). -/
theorem iteratedPartialDeriv_eq_iteratedFDeriv (hf : ContDiffAt ℝ is.length f x) :
    iteratedPartialDeriv is f x =
      iteratedFDeriv ℝ is.length f x (fun j => unitVec (is.get j)) := by
  induction is generalizing x with
  | nil => simp
  | cons i is ih =>
    have heq : iteratedPartialDeriv is f =ᶠ[𝓝 x]
        (fun y => iteratedFDeriv ℝ is.length f y (fun j => unitVec (is.get j))) :=
      (eventual_tail hf).mono fun _ => ih
    rw [iteratedPartialDeriv_cons, partialDeriv_eq_of_eventuallyEq heq, partialDeriv]
    exact ((hf.differentiableAt_iteratedFDeriv (length_lt i is)).iteratedFDeriv_succ_apply_left'
      (m := fun j => unitVec ((i :: is).get j))).symm

theorem norm_iteratedPartialDeriv_le (hf : ContDiffAt ℝ is.length f x) :
    ‖iteratedPartialDeriv is f x‖ ≤ ‖iteratedFDeriv ℝ is.length f x‖ := by
  rw [iteratedPartialDeriv_eq_iteratedFDeriv is hf]
  exact ((iteratedFDeriv ℝ _ f x).le_opNorm _).trans_eq (by simp)

theorem iteratedPartialDeriv_ofFn {k : ℕ} (idx : Fin k → Fin d) (hf : ContDiffAt ℝ k f x) :
    iteratedPartialDeriv (List.ofFn idx) f x = iteratedFDeriv ℝ k f x (fun j => unitVec (idx j)) := by
  suffices ∀ is : List (Fin d), ∀ h : is.length = k, is = List.ofFn idx →
      iteratedPartialDeriv is f x = iteratedFDeriv ℝ k f x (fun j => unitVec (idx j)) from
    this _ List.length_ofFn rfl
  rintro is rfl his
  have : is.get = idx := List.ofFn_injective ((List.ofFn_get _).trans his)
  rw [iteratedPartialDeriv_eq_iteratedFDeriv is hf, this]

/-- Symmetry via adjacent swaps. -/
theorem iteratedPartialDeriv_perm {is js : List (Fin d)} (h : is.Perm js)
    (hf : ContDiffAt ℝ is.length f x) :
    iteratedPartialDeriv is f x = iteratedPartialDeriv js f x := by
  induction h generalizing x with
  | nil => rfl
  | @cons i is js _ ih =>
    have heq : iteratedPartialDeriv is f =ᶠ[𝓝 x] iteratedPartialDeriv js f :=
      (eventual_tail hf).mono fun _ => ih
    exact partialDeriv_eq_of_eventuallyEq heq i
  | swap i j l =>
    apply partialDeriv_comm
    apply contDiffAt_iteratedPartialDeriv hf
    rw [length_cons', length_cons', ← add_assoc]
    exact le_rfl
  | trans h _ ih jh =>
    exact (ih hf).trans (jh (by rwa [← h.length_eq]))

theorem iteratedPartialDeriv_partialDeriv (i : Fin d) (hf : ContDiffAt ℝ (is.length + 1) f x) :
    iteratedPartialDeriv is (partialDeriv i f) x = partialDeriv i (iteratedPartialDeriv is f) x := by
  have h : (i :: is).Perm (is ++ [i]) := by
    simpa using List.perm_middle (a := i) (l₁ := is) (l₂ := []).symm
  have e := iteratedPartialDeriv_perm h (by simpa using hf)
  rw [iteratedPartialDeriv_append] at e
  exact e.symm

/-! ## Index lists and reverse norm bound -/

/-- All lists of length k in dimension d. -/
def pdLists (d k : ℕ) : Finset (List (Fin d)) :=
  Finset.univ.map ⟨@List.ofFn (Fin d) k, List.ofFn_injective⟩

variable {k : ℕ}

@[simp] theorem mem_pdLists {is : List (Fin d)} :
    is ∈ pdLists d k ↔ is.length = k := by
  rw [pdLists, Finset.mem_map]
  constructor
  · rintro ⟨_, -, rfl⟩
    exact List.length_ofFn
  · rintro rfl
    exact ⟨is.get, Finset.mem_univ _, List.ofFn_get _⟩

@[simp] theorem card_pdLists (d k : ℕ) : (pdLists d k).card = d ^ k := by
  rw [pdLists, Finset.card_map, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin]

@[simp] theorem pdLists_zero (d : ℕ) : pdLists d 0 = {[]} := by ext; simp

theorem sum_pdLists {A : Type*} [AddCommMonoid A] (f : List (Fin d) → A) (k : ℕ) :
    ∑ is ∈ pdLists d k, f is = ∑ idx : Fin k → Fin d, f (List.ofFn idx) :=
  Finset.sum_map ..

section
variable {j : ℕ}

/-- The tensor multiplying a coordinate coefficient. -/
def coordTensor (idx : Fin j → Fin d) : E →L[ℝ] V d [×j]→L[ℝ] E :=
  ContinuousMultilinearMap.smulRightL ℝ _ E
    ((ContinuousMultilinearMap.mkPiAlgebra ℝ _ ℝ).compContinuousLinearMap
      (fun k => EuclideanSpace.proj (idx k)))

theorem coordTensor_apply (idx : Fin j → Fin d) (e : E) (v : Fin j → V d) :
    coordTensor idx e v = (∏ k, v k (idx k)) • e := rfl

theorem sum_coordTensor (B : V d [×j]→L[ℝ] E) :
    ∑ idx, coordTensor idx (B (fun k => unitVec (idx k))) = B := by
  ext v
  have h := B.map_sum (fun k i => v k i • (unitVec i : V d))
  simp_rw [sum_unitVec] at h
  rw [sum_apply, h]
  refine Finset.sum_congr rfl fun idx _ => ?_
  rw [coordTensor_apply, B.map_smul_univ (fun k => v k (idx k)) _]

theorem sum_coordTensor_iteratedPartialDeriv {f : V d → E} {x : V d} (hf : ContDiffAt ℝ j f x) :
    ∑ idx, coordTensor idx (iteratedPartialDeriv (List.ofFn idx) f x) = iteratedFDeriv ℝ j f x := by
  simp_rw [fun idx => iteratedPartialDeriv_ofFn idx hf]
  exact sum_coordTensor _

theorem norm_coordTensor_le (idx : Fin j → Fin d) (e : E) :
    ‖coordTensor idx e‖ ≤ ‖e‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v => ?_
  rw [coordTensor_apply, norm_smul, norm_prod, mul_comm]
  refine mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_) (norm_nonneg _)
  exact fun _ _ => PiLp.norm_apply_le _ _

end

theorem norm_iteratedFDeriv_le_sum_iteratedPartialDeriv (k : ℕ) (hf : ContDiffAt ℝ k f x) :
    ‖iteratedFDeriv ℝ k f x‖ ≤ ∑ l ∈ pdLists d k, ‖iteratedPartialDeriv l f x‖ := by
  rw [sum_pdLists, ← sum_coordTensor_iteratedPartialDeriv hf]
  exact norm_sum_le_of_le _ fun idx _ => norm_coordTensor_le _ _

/-! ## Linearity and elementary pullbacks -/

@[simp] theorem iteratedPartialDeriv_zero : iteratedPartialDeriv is (0 : V d → E) = 0 := by
  induction is with
  | nil => rfl
  | cons i _ ih => rw [iteratedPartialDeriv_cons, ih, partialDeriv_zero]

theorem iteratedPartialDeriv_neg_pi (f : V d → E) :
    iteratedPartialDeriv is (-f) = -(iteratedPartialDeriv is f) := by
  induction is with
  | nil => rfl
  | cons i _ ih => rw [iteratedPartialDeriv_cons, ih, partialDeriv_neg_pi]; rfl

theorem iteratedPartialDeriv_neg (f : V d → E) (x : V d) :
    iteratedPartialDeriv is (fun y => -f y) x = -iteratedPartialDeriv is f x :=
      congrFun (iteratedPartialDeriv_neg_pi is f) x

theorem iteratedPartialDeriv_const_smul_pi [NormedSpace 𝕜 E] (c : 𝕜) (f : V d → E) :
    iteratedPartialDeriv is (c • f) = c • iteratedPartialDeriv is f := by
  induction is with
  | nil => rfl
  | cons i _ ih => rw [iteratedPartialDeriv_cons, ih, partialDeriv_const_smul_pi]; rfl

theorem iteratedPartialDeriv_const_smul [NormedSpace 𝕜 E] (c : 𝕜) (f : V d → E) (x : V d) :
    iteratedPartialDeriv is (fun y => c • f y) x = c • iteratedPartialDeriv is f x :=
  congrFun (iteratedPartialDeriv_const_smul_pi is c f) x

theorem iteratedPartialDeriv_add (hf : ContDiffAt ℝ is.length f x) (hg : ContDiffAt ℝ is.length g x) :
    iteratedPartialDeriv is (fun y => f y + g y) x =
      iteratedPartialDeriv is f x + iteratedPartialDeriv is g x := by
  change iteratedPartialDeriv _ (f + g) _ = _
  rw [iteratedPartialDeriv_eq_iteratedFDeriv is (f := f + g)
    (hf.add hg), iteratedPartialDeriv_eq_iteratedFDeriv is hf,
    iteratedPartialDeriv_eq_iteratedFDeriv is hg, iteratedFDeriv_add_apply hf hg]
  rfl

theorem iteratedPartialDeriv_add_pi (hf : ContDiffAt ℝ is.length f x)
    (hg : ContDiffAt ℝ is.length g x) :
    iteratedPartialDeriv is (f + g) x = iteratedPartialDeriv is f x +
      iteratedPartialDeriv is g x := iteratedPartialDeriv_add is hf hg

theorem iteratedPartialDeriv_sub (hf : ContDiffAt ℝ is.length f x) (hg : ContDiffAt ℝ is.length g x) :
    iteratedPartialDeriv is (fun y => f y - g y) x =
      iteratedPartialDeriv is f x - iteratedPartialDeriv is g x := by
  simp_rw [sub_eq_add_neg, iteratedPartialDeriv_add is hf hg.neg, iteratedPartialDeriv_neg]

theorem iteratedPartialDeriv_sub_pi (hf : ContDiffAt ℝ is.length f x)
    (hg : ContDiffAt ℝ is.length g x) :
    iteratedPartialDeriv is (f - g) x = iteratedPartialDeriv is f x -
      iteratedPartialDeriv is g x := iteratedPartialDeriv_sub is hf hg

theorem iteratedPartialDeriv_sum {ι : Type*} {s : Finset ι} {u : ι → V d → E}
    (h : ∀ a ∈ s, ContDiffAt ℝ is.length (u a) x) :
    iteratedPartialDeriv is (fun y => ∑ a ∈ s, u a y) x =
      ∑ a ∈ s, iteratedPartialDeriv is (u a) x := by
  rw [iteratedPartialDeriv_eq_iteratedFDeriv is
    (ContDiffAt.sum h), iteratedFDeriv_fun_sum_apply h, sum_apply]
  exact Finset.sum_congr rfl fun i hi => (iteratedPartialDeriv_eq_iteratedFDeriv is (h i hi)).symm

theorem iteratedPartialDeriv_clm [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] (L : E →L[𝕜] F)
    (hf : ContDiffAt ℝ is.length f x) :
    iteratedPartialDeriv is (fun y => L (f y)) x = L (iteratedPartialDeriv is f x) := by
  let A := L.restrictScalars ℝ
  change iteratedPartialDeriv _ (A ∘ f) _ = _
  rw [iteratedPartialDeriv_eq_iteratedFDeriv is (A.contDiff.contDiffAt.comp x hf),
    iteratedPartialDeriv_eq_iteratedFDeriv is hf, A.iteratedFDeriv_comp_left hf le_rfl]
  rfl

theorem iteratedPartialDeriv_val {K : Type} [RCLike K] {n : ℕ} {f : V d → V n K}
    (hf : ContDiffAt ℝ is.length f x) (j : Fin n) :
    iteratedPartialDeriv is (fun y => f y j) x = iteratedPartialDeriv is f x j :=
  iteratedPartialDeriv_clm is (EuclideanSpace.proj j) hf

theorem iteratedPartialDeriv_comp_add_left (f : V d → E) (b x : V d) :
    iteratedPartialDeriv is (fun y => f (b + y)) x = iteratedPartialDeriv is f (b + x) := by
  induction is generalizing x with
  | nil => rfl
  | cons i _ ih => rw [iteratedPartialDeriv_cons, funext ih, partialDeriv_comp_add_left]; rfl

theorem iteratedPartialDeriv_comp_add_right (f : V d → E) (b x : V d) :
    iteratedPartialDeriv is (fun y => f (y + b)) x = iteratedPartialDeriv is f (x + b) := by
  simpa only [add_comm b] using iteratedPartialDeriv_comp_add_left is f b x

theorem iteratedPartialDeriv_comp_smul (f : V d → E) (r : ℝ) (x : V d) :
    iteratedPartialDeriv is (fun y => f (r • y)) x =
      r ^ is.length • iteratedPartialDeriv is f (r • x) := by
  induction is generalizing x with
  | nil => simp
  | cons i _ ih =>
    rw [iteratedPartialDeriv_cons, funext ih, partialDeriv_const_smul,
      partialDeriv_comp_smul, smul_smul, ← pow_succ]
    rfl

/-! ## Leibniz -/

variable {α : Type*}

/-- The sublist selected by a mask (true positions on the left). -/
def pdLeft : (is : List α) → (Fin is.length → Bool) → List α
  | [], _ => []
  | i :: is, b => if b 0 then i :: pdLeft is (fun j => b j.succ)
                   else pdLeft is (fun j => b j.succ)

def pdRight (is : List α) (b : Fin is.length → Bool) : List α :=
  pdLeft is fun j => !b j

theorem pdLeft_sublist (is : List α) (b : Fin is.length → Bool) :
    (pdLeft is b).Sublist is := by
  induction is with
  | nil => simp [pdLeft]
  | cons i is ih =>
    rw [pdLeft]; split
    · exact .cons_cons i (ih _)
    · exact .cons i (ih _)

theorem pdRight_sublist (is : List α) (b : Fin is.length → Bool) :
    (pdRight is b).Sublist is := pdLeft_sublist is _

theorem pdLeft_right_perm (is : List α) (b : Fin is.length → Bool) :
    (pdLeft is b ++ pdRight is b).Perm is := by
  unfold pdRight
  induction is with
  | nil => simp [pdLeft]
  | cons i is ih =>
    cases h : b 0 <;> simp [pdLeft, h]
    · exact List.perm_middle.trans ((ih _).cons i)
    · exact ih _

theorem length_pdLeft_add (is : List α) (b : Fin is.length → Bool) :
    (pdLeft is b).length + (pdRight is b).length = is.length := by
  simpa using (pdLeft_right_perm is b).length_eq

theorem sum_pdSplit_cons {A : Type*} [AddCommMonoid A]
    (f : List α → List α → A) (i : α) (is : List α) :
    ∑ b, f (pdLeft (i :: is) b) (pdRight (i :: is) b) =
      ∑ b, (f (i :: pdLeft is b) (pdRight is b) + f (pdLeft is b) (i :: pdRight is b)) := by
  change ∑ b : Fin (is.length + 1) → Bool, f (pdLeft (i :: is) b) (pdRight (i :: is) b) = _
  rw [← (Fin.consEquiv (fun _ : Fin (is.length + 1) => Bool)).sum_comp,
    Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_add_distrib]
  simp [pdRight, pdLeft]

/-- Leibniz rule: split the list into two sublists in all ways. `pdLeft`, `pdRight`
select entries by a mask `b`, thus counting with multiplicity for repeated directions. -/
theorem iteratedPartialDeriv_bil [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] [NormedSpace 𝕜 G]
    (B : E →L[𝕜] F →L[𝕜] G) {g : V d → F}
    (hf : ContDiffAt ℝ is.length f x) (hg : ContDiffAt ℝ is.length g x) :
    iteratedPartialDeriv is (fun y => B (f y) (g y)) x =
      ∑ b, B (iteratedPartialDeriv (pdLeft is b) f x) (iteratedPartialDeriv (pdRight is b) g x) := by
  induction is generalizing x with
  | nil => simp [pdLeft, pdRight]
  | cons i is ih =>
    have heq : iteratedPartialDeriv is (fun y => B (f y) (g y)) =ᶠ[𝓝 x]
        (fun y => ∑ b, B (iteratedPartialDeriv (pdLeft is b) f y)
          (iteratedPartialDeriv (pdRight is b) g y)) :=
      ((eventual_tail hf).and (eventual_tail hg)).mono fun _ h => ih h.1 h.2
    have hd b := contDiffAt_diff_iteratedPartialDeriv hf (pdLeft is b)
      (Nat.lt_succ_of_le (pdLeft_sublist _ _).length_le)
    have he b := contDiffAt_diff_iteratedPartialDeriv hg (pdRight is b)
      (Nat.lt_succ_of_le (pdRight_sublist _ _).length_le)
    rw [iteratedPartialDeriv_cons, partialDeriv_eq_of_eventuallyEq heq, partialDeriv_sum,
      sum_pdSplit_cons (fun l r => B (iteratedPartialDeriv l f x) (iteratedPartialDeriv r g x)) i is]
    · exact Finset.sum_congr rfl fun b _ => partialDeriv_bil i B (hd b) (he b)
    · intro b _
      exact differentiableAt_bil_apply (hf := (hd b)) B (he b)

theorem iteratedPartialDeriv_smul [NormedSpace 𝕜 E] {c : V d → 𝕜}
    (hc : ContDiffAt ℝ is.length c x) (hf : ContDiffAt ℝ is.length f x) :
    iteratedPartialDeriv is (fun y => c y • f y) x =
      ∑ b, iteratedPartialDeriv (pdLeft is b) c x • iteratedPartialDeriv (pdRight is b) f x :=
  iteratedPartialDeriv_bil is (ContinuousLinearMap.lsmul 𝕜 𝕜) hc hf

theorem iteratedPartialDeriv_mul {f g : V d → 𝕜} (hf : ContDiffAt ℝ is.length f x)
    (hg : ContDiffAt ℝ is.length g x) :
    iteratedPartialDeriv is (fun y => f y * g y) x =
      ∑ b, iteratedPartialDeriv (pdLeft is b) f x * iteratedPartialDeriv (pdRight is b) g x :=
  iteratedPartialDeriv_smul is hf hg

end

/-! ## Families with parameters -/

open Function

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {d : ℕ} {x : V d}

section Parameter
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {f : P → V d → E} {p : P} {m n : ℕ∞ω}

theorem contDiffAt_uncurry_partialDeriv (hf : ContDiffAt ℝ n (uncurry f) (p, x))
    (i : Fin d) (h : m + 1 ≤ n) :
    ContDiffAt ℝ m (uncurry (fun q => partialDeriv i (f q))) (p, x) := by
  let g (s : P × V d) := f s.1
  have hg : ContDiffAt ℝ n (uncurry g) ((p, x), x) :=
    hf.comp (f := fun z => (z.1.1, z.2)) ((p, x), x)
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact (hg.fderiv contDiffAt_snd h).clm_apply contDiffAt_const

theorem contDiffAt_uncurry_iteratedPartialDeriv (hf : ContDiffAt ℝ n (uncurry f) (p, x))
    (is : List (Fin d)) (h : m + is.length ≤ n) :
    ContDiffAt ℝ m (uncurry (fun q => iteratedPartialDeriv is (f q))) (p, x) := by
  induction is generalizing m with
  | nil => exact hf.of_le (by simpa using h)
  | cons i is ih =>
    rw [length_cons', ← add_assoc] at h
    exact contDiffAt_uncurry_partialDeriv (ih h) i le_rfl

end Parameter

variable {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E]
  {f : 𝕜 → V d → E} {z : 𝕜} {g : V d → E}

theorem hasDerivAt_partialDeriv (hf : ContDiffAt ℝ 2 (uncurry f) (z, x))
    (h : ∀ᶠ y in 𝓝 x, HasDerivAt (f · y) (g y) z) (i : Fin d) :
    HasDerivAt (fun t => partialDeriv i (f t) x) (partialDeriv i g x) z :=
  hasDerivAt_fderiv_apply hf h (unitVec i)

/-- Commute differentiation in a parameter, even a complex one, with spatial
partials. We assume joint smoothness over the reals; the parameter derivative is supplied
at the one value `z` (locally in space). -/
theorem hasDerivAt_iteratedPartialDeriv (is : List (Fin d))
    (hf : ContDiffAt ℝ (is.length + 1) (uncurry f) (z, x))
    (h : ∀ᶠ y in 𝓝 x, HasDerivAt (f · y) (g y) z) :
    HasDerivAt (fun t => iteratedPartialDeriv is (f t) x) (iteratedPartialDeriv is g x) z := by
  induction is generalizing x with
  | nil => exact h.self_of_nhds
  | cons i is ih =>
    rw [List.length_cons, Nat.cast_add, Nat.cast_one] at hf
    refine hasDerivAt_partialDeriv (contDiffAt_uncurry_iteratedPartialDeriv hf is ?_) ?_ i
    · rw [add_comm 2, add_assoc]; exact le_rfl
    · have hs : ContDiffAt ℝ (is.length + 1) (uncurry f) (z, x) := hf.of_le (by simp)
      have ev := hs.eventually (by simp)
      filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually ev, h.eventually_nhds]
        with y hy hy'
      exact ih hy hy'

end VectorCalculus

end

end OAI.Analysis
