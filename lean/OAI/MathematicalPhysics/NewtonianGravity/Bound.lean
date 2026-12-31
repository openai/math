module

public import OAI.MathematicalPhysics.NewtonianGravity.EstimatesDefs
public import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import OAI.MathematicalPhysics.NewtonianGravity.Polynomial

/-!
# $C^k$ bounds

Exact estimates on functions and all derivatives through order `k` at a point.
`CBound` uses the norm units. `CScaled` uses arbitrary units `|r|` in the domain;
`rescale` converts this to `CBound` on the function with input `x + r • y`.

Both share essentially the same API. Most proofs are either directly for `CScaled`
and then specialized, or for `CBound` first and then put through a rescaling.
The bilinear and chain estimates use mathlib's `ContDiff.Bounds` on open sets.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity

public section
noncomputable section

open Set Filter
open scoped ContDiff Topology

section

variable {E F G H ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

variable {k k' : ℕ} {f g : E → F} {x : E} {M N r : ℝ}

/-! ### Pointwise seminorm -/

theorem jNorm_le_iff :
    jNorm k f x ≤ M ↔ ∀ j ≤ k, ‖iteratedFDeriv ℝ j f x‖ ≤ M := by
  simp only [jNorm, Finset.sup'_le_iff, Finset.mem_range, Nat.lt_succ_iff]

theorem iteratedFDeriv_le_jNorm (j : ℕ) (hj : j ≤ k) :
    ‖iteratedFDeriv ℝ j f x‖ ≤ jNorm k f x :=
  jNorm_le_iff.mp le_rfl j hj

theorem norm_le_jNorm : ‖f x‖ ≤ jNorm k f x := by
  rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ)]
  exact iteratedFDeriv_le_jNorm _ (Nat.zero_le _)

theorem jNorm_nonneg : 0 ≤ jNorm k f x :=
  (norm_nonneg (f x)).trans norm_le_jNorm

theorem cBound_iff : CBound k f x M ↔ ContDiffAt ℝ k f x ∧ jNorm k f x ≤ M :=
  ⟨fun h => ⟨h.contDiffAt, jNorm_le_iff.mpr h.bound⟩,
   fun h => ⟨h.1, jNorm_le_iff.mp h.2⟩⟩

theorem cBound_jNorm (h : ContDiffAt ℝ k f x) : CBound k f x (jNorm k f x) :=
  cBound_iff.mpr ⟨h, le_rfl⟩

theorem cScaled_one : CScaled k 1 f x M ↔ CBound k f x M := by
  constructor
  · intro h
    exact ⟨h.contDiffAt, by simpa only [abs_one, one_pow, mul_one] using h.bound⟩
  · intro h
    exact ⟨h.contDiffAt, by simpa only [abs_one, one_pow, mul_one] using h.bound⟩

private theorem CBound.toOne (h : CBound k f x M) : CScaled k 1 f x M :=
  cScaled_one.mpr h

private theorem CScaled.ofOne (h : CScaled k 1 f x M) : CBound k f x M :=
  cScaled_one.mp h

namespace CScaled

/-! ### Scaled bounds: basic API -/

theorem norm_le (h : CScaled k r f x M) : ‖f x‖ ≤ M := by
  simpa only [norm_iteratedFDeriv_zero, pow_zero, mul_one] using h.bound 0 (Nat.zero_le _)

theorem nonneg (h : CScaled k r f x M) : 0 ≤ M :=
  (norm_nonneg _).trans h.norm_le

theorem mono (h : CScaled k r f x M) (hm : M ≤ N) : CScaled k r f x N :=
  ⟨h.contDiffAt, fun j hj => (h.bound j hj).trans hm⟩

theorem of_le (h : CScaled k r f x M) (hk : k' ≤ k) : CScaled k' r f x M :=
  ⟨h.contDiffAt.of_le (Nat.cast_le.mpr hk), fun j hj => h.bound j (hj.trans hk)⟩

theorem shrink (h : CScaled k r f x M) {s : ℝ} (hs : |s| ≤ |r|) :
    CScaled k s f x M :=
  ⟨h.contDiffAt, fun j hj =>
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hs j)
      (norm_nonneg _)).trans (h.bound j hj)⟩

theorem congr (h : CScaled k r f x M) (he : g =ᶠ[𝓝 x] f) : CScaled k r g x M :=
  ⟨h.contDiffAt.congr_of_eventuallyEq he, fun j hj =>
    (he.iteratedFDeriv ℝ j).self_of_nhds.symm ▸ h.bound j hj⟩

theorem eventually (h : CScaled k r f x M) (hlt : M < N) : ∀ᶠ y in 𝓝 x, CScaled k r f y N := by
  have hb : ∀ᶠ y in 𝓝 x, ∀ j ≤ k, ‖iteratedFDeriv ℝ j f y‖ * |r| ^ j < N :=
    (eventually_all_finite (finite_Iic k)).mpr fun j hj =>
      ((h.of_le hj).contDiffAt.continuousAt_iteratedFDeriv le_rfl).norm.mul_const _
      |>.eventually_lt continuousAt_const ((h.bound j hj).trans_lt hlt)
  exact ((h.contDiffAt.eventually (by simp)).and hb).mono
    fun _ hy => ⟨hy.1, fun j hj => (hy.2 j hj).le⟩

theorem const (c : F) : CScaled k r (fun _ => c) x ‖c‖ := by
  refine ⟨contDiffAt_const, fun j _ => ?_⟩
  rcases eq_or_ne j 0 with rfl | hj
  · rw [norm_iteratedFDeriv_zero, pow_zero, mul_one]
  · rw [iteratedFDeriv_const_of_ne hj, Pi.zero_apply, norm_zero, zero_mul]
    exact norm_nonneg _

theorem zero : CScaled k r (fun _ => (0 : F)) x 0 := by
  simpa only [norm_zero] using (const (k := k) (r := r) (x := x) (0 : F))

theorem add (hf : CScaled k r f x M) (hg : CScaled k r g x N) :
    CScaled k r (fun y => f y + g y) x (M + N) := by
  refine ⟨hf.contDiffAt.add hg.contDiffAt, fun j hj => ?_⟩
  change ‖iteratedFDeriv ℝ j (f + g) x‖ * _ ≤ _
  rw [iteratedFDeriv_add_apply (hf.of_le hj).contDiffAt (hg.of_le hj).contDiffAt]
  refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg (abs_nonneg _) _)).trans ?_
  rw [add_mul]
  exact add_le_add (hf.bound _ hj) (hg.bound _ hj)

theorem neg (hf : CScaled k r f x M) : CScaled k r (fun y => -f y) x M := by
  refine ⟨hf.contDiffAt.neg, fun j hj => ?_⟩
  change ‖iteratedFDeriv ℝ j (-f) x‖ * _ ≤ _
  rw [iteratedFDeriv_neg_apply, norm_neg]
  exact hf.bound _ hj

theorem sub (hf : CScaled k r f x M) (hg : CScaled k r g x N) :
    CScaled k r (fun y => f y - g y) x (M + N) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem sum {S : Finset ι} {f : ι → E → F} {M : ι → ℝ}
    (hf : ∀ i ∈ S, CScaled k r (f i) x (M i)) :
    CScaled k r (fun y => ∑ i ∈ S, f i y) x (∑ i ∈ S, M i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact zero
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self ..)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Subtracting a constant does not increase positive-order derivatives. -/
theorem sub_const_of_le (hf : CScaled k r f x M) (c : F) (hc : ‖f x - c‖ ≤ M) :
    CScaled k r (fun y => f y - c) x M := by
  refine ⟨hf.contDiffAt.sub contDiffAt_const, fun j hj => ?_⟩
  rcases eq_or_ne j 0 with rfl | hj0
  · rw [norm_iteratedFDeriv_zero, pow_zero, mul_one]
    exact hc
  · change ‖iteratedFDeriv ℝ j (f - fun _ => c) x‖ * _ ≤ _
    rw [iteratedFDeriv_sub_apply (hf.of_le hj).contDiffAt contDiffAt_const,
        iteratedFDeriv_const_of_ne hj0, Pi.zero_apply, sub_zero]
    exact hf.bound _ hj

theorem sub_center (hf : CScaled k r f x M) :
    CScaled k r (fun y => f y - f x) x M :=
  hf.sub_const_of_le _ (by rw [sub_self, norm_zero]; exact hf.nonneg)

theorem sub_const (hf : CScaled k r f x M) (c : F) :
    CScaled k r (fun y => f y - c) x (max M ‖f x - c‖) :=
  (hf.mono (le_max_left ..)).sub_const_of_le _ (le_max_right ..)

theorem of_sub_center (hf : CScaled k r (fun y => f y - f x) x M) (hx : ‖f x‖ ≤ M) :
    CScaled k r f x M := by
  simpa only [sub_neg_eq_add, sub_add_cancel] using
    hf.sub_const_of_le (-f x) (by rw [sub_neg_eq_add, sub_add_cancel]; exact hx)

/-! ### Linear substitutions and rescaling -/

theorem clm (A : F →L[ℝ] G) (hf : CScaled k r f x M) :
    CScaled k r (fun y => A (f y)) x (‖A‖ * M) := by
  refine ⟨A.contDiff.contDiffAt.comp x hf.contDiffAt, fun j hj => ?_⟩
  refine (mul_le_mul_of_nonneg_right
    (A.norm_iteratedFDeriv_comp_left (hf.of_le hj).contDiffAt le_rfl)
    (pow_nonneg (abs_nonneg _) _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf.bound j hj) (norm_nonneg _)

private theorem clm_le (A : F →L[ℝ] G) (hA : ∀ y, ‖A y‖ ≤ ‖y‖)
    (hf : CScaled k r f x M) : CScaled k r (fun y => A (f y)) x M :=
  (hf.clm A).mono <| mul_le_of_le_one_left hf.nonneg
    (A.opNorm_le_bound zero_le_one (fun y => (hA y).trans_eq (one_mul _).symm))

theorem fst {f : E → F × G} (hf : CScaled k r f x M) :
    CScaled k r (fun y => (f y).1) x M :=
  hf.clm_le (.fst ..) (fun _ => le_max_left _ _)

theorem snd {f : E → F × G} (hf : CScaled k r f x M) :
    CScaled k r (fun y => (f y).2) x M :=
  hf.clm_le (.snd ..) (fun _ => le_max_right _ _)

theorem apply {F : ι → Type*} [Fintype ι] [∀ i, NormedAddCommGroup (F i)]
    [∀ i, NormedSpace ℝ (F i)] {f : E → Π i, F i}
    (hf : CScaled k r f x M) (i : ι) :
    CScaled k r (fun y => f y i) x M :=
  hf.clm_le (.proj i) (fun y => norm_le_pi_norm y i)

private theorem norm_smul_id_le (c : ℝ) :
    ‖c • ContinuousLinearMap.id ℝ E‖ ≤ |c| := by
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg c) ContinuousLinearMap.norm_id_le

theorem const_smul (c : ℝ) (hf : CScaled k r f x M) :
    CScaled k r (fun y => c • f y) x (|c| * M) :=
  (hf.clm (c • ContinuousLinearMap.id ℝ F)).mono
    (mul_le_mul_of_nonneg_right (norm_smul_id_le (E := F) c) hf.nonneg)

theorem comp_clm {A : G →L[ℝ] E} {z : G} (hf : CScaled k r f (A z) M)
    {s : ℝ} (ha : ‖A‖ * |s| ≤ |r|) :
    CScaled k s (fun y => f (A y)) z M := by
  refine ⟨hf.contDiffAt.comp z A.contDiff.contDiffAt, fun j hj => ?_⟩
  change ‖iteratedFDeriv ℝ j (f ∘ A) z‖ * _ ≤ _
  rw [iteratedFDeriv_comp_clm A (hf.of_le hj).contDiffAt]
  apply le_trans (mul_le_mul_of_nonneg_right
    (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _)
    (pow_nonneg (abs_nonneg _) _))
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_assoc, ← mul_pow]
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (abs_nonneg _)) ha _) (norm_nonneg _)).trans
      (hf.bound _ hj)

theorem translate {c : E} (hf : CScaled k r f (c + x) M) :
    CScaled k r (fun y => f (c + y)) x M := by
  refine ⟨hf.contDiffAt.comp x (contDiffAt_const.add contDiffAt_id), fun j hj => ?_⟩
  rw [iteratedFDeriv_comp_add_left]
  exact hf.bound j hj

private theorem comp_smul {s c : ℝ} (hf : CScaled k r f (c • x) M)
    (h : |c| * |s| ≤ |r|) : CScaled k s (fun y => f (c • y)) x M :=
  comp_clm (f := f) (z := x) (A := c • ContinuousLinearMap.id ℝ E) hf
    ((mul_le_mul_of_nonneg_right (norm_smul_id_le (E := E) c) (abs_nonneg _)).trans h)

theorem rescale (h : CScaled k r f x M) : CBound k (fun y => f (x + r • y)) 0 M := by
  apply ofOne (comp_smul (f := fun y => f (x + y)) (r := r) _ (by rw [abs_one, mul_one]))
  exact translate (by rw [smul_zero, add_zero]; exact h)

theorem of_rescale (hr : r ≠ 0) (h : CBound k (fun y => f (x + r • y)) 0 M) :
    CScaled k r f x M := by
  have hh := comp_smul (s := r) (c := r⁻¹) (x := (0 : E)) (f := fun y => f (x + r • y))
    (r := 1) (k := k) (M := M) (by rw [smul_zero]; exact h.toOne)
    (by rw [abs_inv, inv_mul_cancel₀ (abs_ne_zero.mpr hr), abs_one])
  simp only [smul_inv_smul₀ hr] at hh
  have ht := translate (c := -x) (x := x) (by rw [neg_add_cancel]; exact hh :
    CScaled k r (fun y => f (x + y)) (-x + x) M)
  simpa only [← add_assoc, add_neg_cancel, zero_add] using ht

theorem of_rescale' (hd : ContDiffAt ℝ k f x)
    (h : CBound k (fun y => f (x + r • y)) 0 M) :
    CScaled k r f x M := by
  rcases ne_or_eq r 0 with hr | rfl
  · exact of_rescale hr h
  refine ⟨hd, fun j _ => ?_⟩
  rcases eq_or_ne j 0 with rfl | hj
  · rw [norm_iteratedFDeriv_zero, pow_zero, mul_one]
    simpa only [zero_smul, add_zero] using h.toOne.norm_le
  · rw [abs_zero, zero_pow hj, mul_zero]
    exact h.toOne.nonneg

end CScaled

/-! ### Target products -/

namespace CBound

theorem prodMk {g : E → G} (hf : CBound k f x M) (hg : CBound k g x N) :
    CBound k (fun y => (f y, g y)) x (max M N) := by
  refine ⟨hf.contDiffAt.prodMk hg.contDiffAt, fun j hj => ?_⟩
  rw [iteratedFDeriv_prodMk hf.contDiffAt hg.contDiffAt (Nat.cast_le.mpr hj)]
  apply ContinuousMultilinearMap.opNorm_le_bound (le_max_of_le_left hf.toOne.nonneg)
  intro m
  have hm : 0 ≤ ∏ i, ‖m i‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  exact max_le (((iteratedFDeriv ℝ j f x).le_opNorm m).trans
    (mul_le_mul_of_nonneg_right (le_max_of_le_left (hf.bound j hj)) hm))
    (((iteratedFDeriv ℝ j g x).le_opNorm m).trans
    (mul_le_mul_of_nonneg_right (le_max_of_le_right (hg.bound j hj)) hm))

theorem pi {F : ι → Type*} [Fintype ι] [∀ i, NormedAddCommGroup (F i)]
    [∀ i, NormedSpace ℝ (F i)] {f : E → Π i, F i}
    (hM : 0 ≤ M) (hf : ∀ i, CBound k (fun y => f y i) x M) :
    CBound k f x M := by
  have hd := contDiffAt_pi.mpr fun i => (hf i).contDiffAt
  refine ⟨hd, fun j hj => ContinuousMultilinearMap.opNorm_le_bound hM fun m => ?_⟩
  have hm : 0 ≤ ∏ i, ‖m i‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hM hm)).mpr fun i => ?_
  let A : (Π i, F i) →L[ℝ] F i := .proj i
  change ‖A.compContinuousMultilinearMap (iteratedFDeriv ℝ j f x) m‖ ≤ _
  rw [← A.iteratedFDeriv_comp_left hd (Nat.cast_le.mpr hj)]
  exact (ContinuousMultilinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right ((hf i).bound j hj) hm)

end CBound

namespace CScaled

theorem prodMk {g : E → G} (hf : CScaled k r f x M) (hg : CScaled k r g x N) :
    CScaled k r (fun y => (f y, g y)) x (max M N) :=
  of_rescale' (hf.contDiffAt.prodMk hg.contDiffAt) (hf.rescale.prodMk hg.rescale)

theorem pi {F : ι → Type*} [Fintype ι] [∀ i, NormedAddCommGroup (F i)]
    [∀ i, NormedSpace ℝ (F i)] {f : E → Π i, F i}
    (hM : 0 ≤ M) (hf : ∀ i, CScaled k r (fun y => f y i) x M) :
    CScaled k r f x M :=
  of_rescale' (contDiffAt_pi.mpr fun i => (hf i).contDiffAt)
    (.pi hM fun i => (hf i).rescale)

end CScaled

/-! ### Derivatives -/

-- Keep the isometric identification abstract during typeclass inference.
private theorem norm_uncurry {u : E → G} (j : ℕ) (A : F ≃ₗᵢ[ℝ] G) (hu : u = A ∘ f) :
    ‖iteratedFDeriv ℝ j u x‖ = ‖iteratedFDeriv ℝ j f x‖ := by
  rw [hu]
  exact A.norm_iteratedFDeriv_comp_left f x j

theorem norm_iteratedFDeriv_iterated (j n : ℕ) :
    ‖iteratedFDeriv ℝ j (iteratedFDeriv ℝ n f) x‖ = ‖iteratedFDeriv ℝ (j+n) f x‖ := by
  induction n generalizing j with
  | zero =>
    rw [iteratedFDeriv_zero_eq_comp, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left, add_zero]
  | succ n ih =>
    refine (norm_uncurry (f := fderiv ℝ (iteratedFDeriv ℝ n f)) j
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin n.succ => E) F).symm
      (u := iteratedFDeriv ℝ (n+1) f) rfl).trans ?_
    rw [norm_iteratedFDeriv_fderiv, ih, add_assoc, add_comm 1 n]

namespace CScaled

theorem norm_fderiv_le (h : CScaled k r f x M) (hk : 1 ≤ k) :
    ‖fderiv ℝ f x‖ * |r| ≤ M := by
  simpa only [norm_iteratedFDeriv_one, pow_one] using h.bound _ hk

protected theorem fderiv (hf : CScaled (k+1) r f x M) (hr : r ≠ 0) :
    CScaled k r (fderiv ℝ f) x (M / |r|) := by
  refine ⟨hf.contDiffAt.fderiv_right (by rw [Nat.cast_add, Nat.cast_one]), fun j hj => ?_⟩
  rw [le_div_iff₀ (abs_pos.mpr hr), mul_assoc, ← pow_succ, norm_iteratedFDeriv_fderiv]
  exact hf.bound _ (Nat.succ_le_succ hj)

protected theorem iteratedFDeriv (hf : CScaled k r f x M) (n : ℕ) (hk : k' + n ≤ k)
    (hr : r ≠ 0) :
    CScaled k' r (iteratedFDeriv ℝ n f) x (M / |r| ^ n) := by
  refine ⟨hf.contDiffAt.iteratedFDeriv_right (by rw [← Nat.cast_add, Nat.cast_le]; exact hk),
    fun j hj => ?_⟩
  rw [le_div_iff₀ (pow_pos (abs_pos.mpr hr) _), mul_assoc, ← pow_add, norm_iteratedFDeriv_iterated]
  exact hf.bound _ ((Nat.add_le_add_right hj _).trans hk)

theorem of_fderiv (h : CScaled k r (fderiv ℝ f) x N)
    (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) (hx : ‖f x‖ ≤ M) (hn : N * |r| ≤ M) :
    CScaled (k+1) r f x M := by
  refine ⟨?_, fun j hj => ?_⟩
  · rw [Nat.cast_add, Nat.cast_one]
    exact contDiffAt_succ_iff_hasFDerivAt.mpr
      ⟨_, ⟨_, hf, fun _ hy => hy.hasFDerivAt⟩, h.contDiffAt⟩
  · cases j with
    | zero => rwa [norm_iteratedFDeriv_zero, pow_zero, mul_one]
    | succ j =>
      rw [← norm_iteratedFDeriv_fderiv, pow_succ, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right (h.bound _ (Nat.le_of_succ_le_succ hj))
        (abs_nonneg _)).trans hn

theorem sub_id : CScaled k r (fun y => y - x) x |r| := by
  have hd : ∀ y, HasFDerivAt (fun z => z - x) (.id ℝ E) y :=
    fun y => (hasFDerivAt_id y).sub_const x
  suffices h : CScaled (k+1) r (fun y => y - x) x |r| from h.of_le (Nat.le_succ _)
  refine of_fderiv (N := 1) ?_ (.of_forall fun y => (hd y).differentiableAt)
    (by rw [sub_self, norm_zero]; exact abs_nonneg _) (by rw [one_mul])
  rw [show fderiv ℝ (fun z => z - x) = fun _ => .id ℝ E from funext fun y => (hd y).fderiv]
  exact (const _).mono ContinuousLinearMap.norm_id_le

protected theorem id : CScaled k r (fun y => y) x (max |r| ‖x‖) :=
  of_sub_center (sub_id.mono (le_max_left ..)) (le_max_right ..)

end CScaled

namespace CBound

/-! ### Unit-scale wrappers -/

theorem jNorm_le (h : CBound k f x M) : jNorm k f x ≤ M :=
  (cBound_iff.mp h).2

theorem norm_le (h : CBound k f x M) : ‖f x‖ ≤ M :=
  h.toOne.norm_le

theorem nonneg (h : CBound k f x M) : 0 ≤ M :=
  h.toOne.nonneg

theorem mono (h : CBound k f x M) (hm : M ≤ N) : CBound k f x N :=
  (h.toOne.mono hm).ofOne

theorem of_le (h : CBound k f x M) (hk : k' ≤ k) : CBound k' f x M :=
  (h.toOne.of_le hk).ofOne

theorem congr (h : CBound k f x M) (he : g =ᶠ[𝓝 x] f) : CBound k g x M :=
  (h.toOne.congr he).ofOne

theorem eventually (h : CBound k f x M) (hlt : M < N) : ∀ᶠ y in 𝓝 x, CBound k f y N :=
  (h.toOne.eventually hlt).mono fun _ hy => hy.ofOne

theorem const (c : F) : CBound k (fun _ => c) x ‖c‖ :=
  (CScaled.const c).ofOne

theorem zero : CBound k (fun _ => (0 : F)) x 0 :=
  CScaled.zero.ofOne

theorem add (hf : CBound k f x M) (hg : CBound k g x N) :
    CBound k (fun y => f y + g y) x (M + N) :=
  (hf.toOne.add hg.toOne).ofOne

theorem neg (hf : CBound k f x M) : CBound k (fun y => -f y) x M :=
  hf.toOne.neg.ofOne

theorem sub (hf : CBound k f x M) (hg : CBound k g x N) :
    CBound k (fun y => f y - g y) x (M + N) :=
  (hf.toOne.sub hg.toOne).ofOne

theorem sub_center (hf : CBound k f x M) :
    CBound k (fun y => f y - f x) x M :=
  hf.toOne.sub_center.ofOne

theorem of_sub_center (hf : CBound k (fun y => f y - f x) x M) (hx : ‖f x‖ ≤ M) :
    CBound k f x M :=
  (hf.toOne.of_sub_center hx).ofOne

theorem sub_const (hf : CBound k f x M) (c : F) :
    CBound k (fun y => f y - c) x (max M ‖f x - c‖) :=
  (hf.toOne.sub_const c).ofOne

theorem sum {S : Finset ι} {f : ι → E → F} {M : ι → ℝ}
    (hf : ∀ i ∈ S, CBound k (f i) x (M i)) :
    CBound k (fun y => ∑ i ∈ S, f i y) x (∑ i ∈ S, M i) :=
  (CScaled.sum fun i hi => (hf i hi).toOne).ofOne

theorem clm (A : F →L[ℝ] G) (hf : CBound k f x M) :
    CBound k (fun y => A (f y)) x (‖A‖ * M) :=
  (hf.toOne.clm A).ofOne

theorem const_smul (c : ℝ) (hf : CBound k f x M) :
    CBound k (fun y => c • f y) x (|c| * M) :=
  (hf.toOne.const_smul c).ofOne

theorem fst {f : E → F × G} (hf : CBound k f x M) :
    CBound k (fun y => (f y).1) x M :=
  hf.toOne.fst.ofOne

theorem snd {f : E → F × G} (hf : CBound k f x M) :
    CBound k (fun y => (f y).2) x M :=
  hf.toOne.snd.ofOne

theorem apply {F : ι → Type*} [Fintype ι] [∀ i, NormedAddCommGroup (F i)]
    [∀ i, NormedSpace ℝ (F i)] {f : E → Π i, F i}
    (hf : CBound k f x M) (i : ι) :
    CBound k (fun y => f y i) x M :=
  (hf.toOne.apply i).ofOne

theorem translate {c : E} (hf : CBound k f (c + x) M) :
    CBound k (fun y => f (c + y)) x M :=
  hf.toOne.translate.ofOne

protected theorem id : CBound k (fun y => y) x (max 1 ‖x‖) := by
  simpa only [abs_one] using (CScaled.id (k := k) (x := x)).ofOne

theorem sub_id : CBound k (fun y => y - x) x 1 := by
  simpa only [abs_one] using (CScaled.sub_id (k := k) (x := x)).ofOne

theorem norm_fderiv_le (h : CBound k f x M) (hk : 1 ≤ k) : ‖fderiv ℝ f x‖ ≤ M := by
  simpa only [norm_iteratedFDeriv_one] using h.bound _ hk

protected theorem fderiv (hf : CBound (k+1) f x M) : CBound k (fderiv ℝ f) x M := by
  simpa only [abs_one, div_one] using (hf.toOne.fderiv one_ne_zero).ofOne

protected theorem iteratedFDeriv (hf : CBound k f x M) (n : ℕ) (hk : k' + n ≤ k) :
    CBound k' (iteratedFDeriv ℝ n f) x M := by
  simpa only [abs_one, one_pow, div_one] using
    (hf.toOne.iteratedFDeriv n hk one_ne_zero).ofOne

theorem of_fderiv (h : CBound k (fderiv ℝ f) x M)
    (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) (hx : ‖f x‖ ≤ M) :
    CBound (k+1) f x M :=
  (h.toOne.of_fderiv hf hx (by rw [abs_one, mul_one])).ofOne

theorem comp_clm {A : G →L[ℝ] E} {z : G} (hf : CBound k f (A z) M) (ha : ‖A‖ ≤ 1) :
    CBound k (fun y => f (A y)) z M :=
  (hf.toOne.comp_clm (by rw [abs_one, mul_one]; exact ha)).ofOne

theorem scaled (hf : CBound k f x M) (hr : |r| ≤ 1) : CScaled k r f x M :=
  hf.toOne.shrink (by rwa [abs_one])

/-! ### Bilinear and chain rule -/

private theorem openSet (hf : CBound k f x M) :
    ∃ s, IsOpen s ∧ x ∈ s ∧ ContDiffOn ℝ k f s := by
  obtain ⟨s, hs, ho, hx⟩ := mem_nhds_iff.mp (hf.contDiffAt.eventually (by simp))
  exact ⟨s, ho, hx, fun y hy => (show ContDiffAt ℝ k f y from hs hy).contDiffWithinAt⟩

private theorem boundWithin (hf : CBound k f x M) {s : Set E} (hs : IsOpen s) (hx : x ∈ s)
    {j : ℕ} (hj : j ≤ k) : ‖iteratedFDerivWithin ℝ j f s x‖ ≤ M := by
  rw [iteratedFDerivWithin_of_isOpen j hs hx]
  exact hf.bound j hj

theorem bilin {g : E → G} (B : F →L[ℝ] G →L[ℝ] H)
    (hf : CBound k f x M) (hg : CBound k g x N) :
    CBound k (fun y => B (f y) (g y)) x (2 ^ k * ‖B‖ * M * N) := by
  obtain ⟨s, os, xs, hs⟩ := hf.openSet
  obtain ⟨t, ot, xt, ht⟩ := hg.openSet
  have o := os.inter ot
  have hx : x ∈ s ∩ t := ⟨xs, xt⟩
  refine ⟨(hf.clm B).contDiffAt.clm_apply hg.contDiffAt, fun j hj => ?_⟩
  rw [← iteratedFDerivWithin_of_isOpen j o hx, mul_comm _ ‖B‖, mul_assoc ‖B‖, mul_assoc ‖B‖]
  refine (B.norm_iteratedFDerivWithin_le_of_bilinear
    (hs.mono inter_subset_left) (ht.mono inter_subset_right) o.uniqueDiffOn hx
    (Nat.cast_le.mpr hj)).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg B))
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hj) hf.nonneg) hg.nonneg)
  have hsum : ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) = 2 ^ j := by
    rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
  rw [← hsum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hj
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hf.boundWithin o hx hi') (Nat.cast_nonneg _))
    (hg.boundWithin o hx ((Nat.sub_le _ _).trans hj)) (norm_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) hf.nonneg)

theorem comp {g : F → G} (hg : CBound k g (f x) N) (hf : CBound k f x M) :
    CBound k (fun y => g (f y)) x (k.factorial * N * (max 1 M) ^ k) := by
  obtain ⟨t, ot, xt, ht⟩ := hg.openSet
  obtain ⟨s, os, xs, hs⟩ := hf.openSet
  obtain ⟨u, hu, ou, xu⟩ := mem_nhds_iff.mp <| inter_mem (os.mem_nhds xs)
    (hf.contDiffAt.continuousAt.preimage_mem_nhds (ot.mem_nhds xt))
  have hm := le_max_left (1 : ℝ) M
  refine ⟨hg.contDiffAt.comp x hf.contDiffAt, fun j hj => ?_⟩
  rw [← iteratedFDerivWithin_of_isOpen j ou xu]
  refine (norm_iteratedFDerivWithin_comp_le ht (hs.mono fun _ h => (hu h).1)
    (Nat.cast_le.mpr hj) ot.uniqueDiffOn ou.uniqueDiffOn
    (fun _ h => (hu h).2) xu (fun i hi => hg.boundWithin ot xt (hi.trans hj))
    (D := max 1 M) ?_).trans ?_
  · intro i hi hij
    exact (hf.boundWithin ou xu (hij.trans hj)).trans <| (le_max_right ..).trans
      ((pow_one _).symm.trans_le (pow_le_pow_right₀ hm hi))
  · exact mul_le_mul
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.factorial_le hj)) hg.nonneg)
      (pow_le_pow_right₀ hm hj) (pow_nonneg (zero_le_one.trans hm) _)
      (mul_nonneg (Nat.cast_nonneg _) hg.nonneg)

end CBound

namespace CScaled

theorem bilin {g : E → G} (B : F →L[ℝ] G →L[ℝ] H)
    (hf : CScaled k r f x M) (hg : CScaled k r g x N) :
    CScaled k r (fun y => B (f y) (g y)) x (2 ^ k * ‖B‖ * M * N) :=
  of_rescale' ((hf.clm B).contDiffAt.clm_apply hg.contDiffAt)
    (hf.rescale.bilin B hg.rescale)

theorem bilin_le_one {g : E → G} (B : F →L[ℝ] G →L[ℝ] H) (hB : ‖B‖ ≤ 1)
    (hf : CScaled k r f x M) (hg : CScaled k r g x N) :
    CScaled k r (fun y => B (f y) (g y)) x (2 ^ k * M * N) :=
  (hf.bilin B hg).mono (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (pow_nonneg zero_le_two k) hB) hf.nonneg) hg.nonneg)

theorem clm_apply {g : E → F →L[ℝ] G}
    (hg : CScaled k r g x N) (hf : CScaled k r f x M) :
    CScaled k r (fun y => g y (f y)) x (2 ^ k * N * M) :=
  hg.bilin_le_one (ContinuousLinearMap.id ℝ (F →L[ℝ] G)) ContinuousLinearMap.norm_id_le hf

theorem smul {g : E → ℝ} (hg : CScaled k r g x N) (hf : CScaled k r f x M) :
    CScaled k r (fun y => g y • f y) x (2 ^ k * N * M) := by
  refine hg.bilin_le_one (ContinuousLinearMap.lsmul (E := F) ℝ ℝ) ?_ hf
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
  rw [one_mul]
  exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg y) (fun z => (norm_smul y z).le)

private theorem post_cBound {g : F → G} (hg : CBound k g (f x) N)
    (hf : CScaled k r f x M) :
    CScaled k r (fun y => g (f y)) x (k.factorial * N * (max 1 M)^k) := by
  apply of_rescale' (hg.contDiffAt.comp x hf.contDiffAt)
  exact CBound.comp (g := g) (by rw [smul_zero, add_zero]; exact hg) hf.rescale

theorem comp_factor {g : F → G} {s : ℝ} (hg : CScaled k s g (f x) N)
    (hf : CScaled k r (fun y => f y - f x) x (M * s)) (hs : 0 < s) :
    CScaled k r (fun y => g (f y)) x (k.factorial * N * (max 1 M)^k) := by
  have h := hf.const_smul s⁻¹
  rw [abs_inv, abs_of_pos hs, mul_comm M s, inv_mul_cancel_left₀ hs.ne'] at h
  have h' : CBound k (fun y => g (f x + s • y)) (s⁻¹ • (f x - f x)) N := by
    rw [sub_self, smul_zero]
    exact hg.rescale
  simpa only [smul_inv_smul₀ hs.ne', add_sub_cancel] using
    h.post_cBound (f := fun y => s⁻¹ • (f y - f x)) h'

theorem comp' {g : F → G} (hg : CScaled k M g (f x) N)
    (hf : CScaled k r (fun y => f y - f x) x M) (hm : 0 < M) :
    CScaled k r (fun y => g (f y)) x (k.factorial * N) := by
  simpa only [max_self, one_pow, mul_one] using
    hg.comp_factor (M := 1) (r := r) (by rw [one_mul]; exact hf) hm

theorem comp {g : F → G} (hg : CScaled k M g (f x) N)
    (hf : CScaled k r f x M) (hm : 0 < M) :
    CScaled k r (fun y => g (f y)) x (k.factorial * N) :=
  hg.comp' hf.sub_center hm

end CScaled

namespace CBound

theorem clm_apply {g : E → F →L[ℝ] G}
    (hg : CBound k g x N) (hf : CBound k f x M) :
    CBound k (fun y => g y (f y)) x (2 ^ k * N * M) :=
  (hg.toOne.clm_apply hf.toOne).ofOne

theorem smul {g : E → ℝ} (hg : CBound k g x N) (hf : CBound k f x M) :
    CBound k (fun y => g y • f y) x (2 ^ k * N * M) :=
  (hg.toOne.smul hf.toOne).ofOne

theorem comp' {g : F → G} (hg : CBound k g (f x) N)
    (hf : CBound k (fun y => f y - f x) x M) :
    CBound k (fun y => g (f y)) x (k.factorial * N * (max 1 M) ^ k) :=
  (hg.toOne.comp_factor (r := 1) (M := M)
    (by rw [mul_one]; exact hf.toOne) one_pos).ofOne

end CBound

/-- Convenience filter version of `IsCompact.eventually_forall_of_forall_eventually`. -/
theorem _root_.OAI.MathematicalPhysics.NewtonianGravity.IsCompact.ng_eventually_forall {X : Type*}
    [TopologicalSpace X] {s : Set X}
    {l : Filter ι} {P : ι → X → Prop} (hs : IsCompact s)
    (h : ∀ x ∈ s, ∀ᶠ z in l ×ˢ 𝓝 x, P z.1 z.2) :
    ∀ᶠ i in l, ∀ x ∈ s, P i x := by
  have h' : ∀ᶠ z in l ×ˢ 𝓝ˢ s, P z.1 z.2 := hs.mem_prod_nhdsSet_of_forall h
  obtain ⟨_, ha, _, hb, hab⟩ := eventually_prod_iff.mp h'
  exact ha.mono fun _ hi _ hx => hab hi (subset_of_mem_nhdsSet hb hx)

theorem eventually_cBound_compact {s : Set E} (hs : IsCompact s)
    (hf : ∀ x ∈ s, ContDiffAt ℝ k f x) :
    ∀ᶠ M in atTop, ∀ x ∈ s, CBound k f x M := by
  refine IsCompact.ng_eventually_forall hs fun x hx => ?_
  obtain ⟨M, hM⟩ := exists_gt (jNorm k f x)
  have hb := (cBound_jNorm (hf x hx)).eventually hM
  exact ((eventually_ge_atTop M).prod_mk hb).mono fun _ h => h.2.mono h.1

end

end

end

end OAI.MathematicalPhysics.NewtonianGravity
