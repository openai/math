module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CBd
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Core
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.RawSpace.SobIntRaw
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobPeriodicPhys -- internal
import Mathlib.Analysis.Complex.OperatorNorm -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFiniteDifference -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher -- internal
import Mathlib.Analysis.Calculus.ContDiff.Bounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierRoll -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobIntTorusPull -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobIntTorusEmb -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobProductsFields -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierSmoothMul -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDivide

-- internal

/-!
# Estimates on dyadic fields

Localization and gluing, derivatives, embedding, products and superposition,
interpolation, topology of bounded sets. All implicit constants uniform in
period length.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS

open scoped Accelerate FastAdditive

open Set Filter
open scoped ContDiff Topology
set_option autoImplicit false

public section
noncomputable section

variable {d : ℕ} {E : Type} {k : ℕ}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {s t r q : ℝ} {φ : X d → ℝ} {f g : X d → E} {x : X d}

/-- Scale-normalized partial derivative. -/
@[expose] def rpd (j : Fin d) (f : X d → E) (x : X d) : E :=
  len x • pd j f x

/-- Norm in a window. -/
@[expose] def stripNorm (φ : X d → ℝ) (i : ℤ) (s : ℝ) (f : X d → E) : ℝ :=
  Torus.hnorm s (loc φ i f)

/-- Cⁿ norm bound in normalized derivatives. -/
structure JetBd (n : ℕ) (f : X d → E) (r : ℝ) : Prop where
  nonneg : 0 ≤ r
  reg : COn n f {0}ᶜ
  bound (m : ℕ) (x : X d) : m ≤ n → x ≠ 0 →
    len x ^ m * ‖iteratedFDeriv ℝ m f x‖ ≤ r

/-- Raw space; force value at zero to zero for separation (`0 < k`).
Complete for finite-dimensional target at high regularity
and positive period: see `raw_sep`, `raw_complete`. -/
@[expose] def raw (d : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (s : ℝ) : RawSpace (X d → E) where
  Has u := u 0 = 0 ∧ Has k s u
  size := hnorm k s
  zero := ⟨rfl, has_zero ..⟩
  add h g := ⟨by rw [Pi.add_apply, h.1, g.1, add_zero], h.2.add g.2⟩
  smul a _ h := ⟨by rw [Pi.smul_apply, h.1, smul_zero], h.2.smul a⟩
  nonneg _ := hnorm_nonneg ..
  add_le h g := h.2.hnorm_add_le g.2
  size_smul a _ h := h.2.hnorm_smul a

/-! ## Localization and gluing -/

lemma stripNorm_nonneg (φ : X d → ℝ) (s : ℝ) (i : ℤ) (f : X d → E) :
    0 ≤ stripNorm φ i s f := /-impl-/ by
  exact Torus.hnorm_nonneg ..

lemma Per.stripNorm_periodic (hf : Per k f) (φ : X d → ℝ) (s : ℝ) :
    Function.Periodic (fun i => stripNorm φ i s f) (k : ℤ) := /-impl-/ by
  exact (hf.loc_periodic φ).comp _

lemma exists_larger_window {K : Set (X d)} (hK : IsCompact K)
    (h : K ⊆ {x | ‖x‖ < Real.pi ∧ x ≠ 0}) :
    ∃ φ, Window φ ∧ ∀ x ∈ K, ∀ᶠ y in 𝓝 x, φ y = 1 := /-impl-/
  let ⟨φ, hφ, _, hs, h1⟩ := exists_window_bump hK
    ((isOpen_lt continuous_norm continuous_const).inter isClosed_singleton.isOpen_compl) h
  ⟨φ, ⟨hφ, hs⟩, h1⟩

lemma Window.loc_eq_patch (hw : Window φ) (i : ℤ) (f : X d → E)
    (h : ∀ᶠ y in 𝓝 x, φ y = 1) :
    loc φ i f =ᶠ[𝓝 x] patch i f := /-impl-/ by
  filter_upwards [h] with y hy
  have hm : y ∈ tsupport φ := subset_tsupport _ (by simp [hy])
  rw [hw.loc_apply i f (hw.in_cube hm), hy, one_smul]

-- begin internal

private lemma loc_of_large {i : ℤ} {u : X d → E}
    (h : ∀ x ∈ tsupport φ, u x = patch i f x) :
    loc φ i f = Torus.roll (fun x => φ x • u x) := by
  apply congrArg Torus.roll; funext x
  by_cases hx : φ x = 0
  · simp [hx]
  · rw [h x (subset_tsupport _ hx)]

-- end internal

lemma cOn_patch (i : ℤ) {n : ℕ∞} (hf : COn n f {0}ᶜ) : COn n (patch i f) {0}ᶜ := /-impl-/
  fun x hx => ContDiffAt.comp x (hf _ (smul_ne_zero (by positivity) hx)) (by fun_prop)

lemma Window.crop (hw : Window φ) {n : ℕ∞} (hf : COn n f {0}ᶜ) :
    ContDiff ℝ n (fun x => φ x • f x) := /-impl-/ by
  refine contDiff_iff_contDiffAt.mpr (fun x => ?_)
  by_cases hx : x = 0
  · subst x
    exact (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq
      (hw.eventually_zero.mono fun _ h => by simp [h])
  · exact (hw.smooth.of_le (by simp)).contDiffAt.smul (hf x hx)

lemma Window.contDiff_loc (hw : Window φ) {n : ℕ∞} (hf : COn n f {0}ᶜ)
    (i : ℤ) : ContDiff ℝ n (loc φ i f) := /-impl-/ by
  exact Torus.contDiff_roll hw.compact.smul_right (hw.crop (cOn_patch i hf))

lemma Window.cOn_glue (hw : Window φ) {n : ℕ∞} {u : ℤ → X d → E}
    (h : ∀ i, ContDiff ℝ n (u i)) : COn n (glue φ u) {0}ᶜ := /-impl-/ by
  intro x hx
  obtain ⟨_, hs⟩ := hw.glue_local (E := E) hx
  have hp := hw.smooth.of_le (show (n : ℕ∞ω) ≤ ∞ by simp)
  apply ContDiffAt.congr_of_eventuallyEq _ (hs.mono (fun _ hh => hh u))
  unfold patch
  fun_prop

variable (E) in
/-- Glue then localize costs a fixed finite sum of neighboring inputs.
Indeed `patch_glue` shifts indices; only a fixed finite set `S` then
contributes on `tsupport ψ`. Pay also for smooth cutoffs and dilation
(for finitely many, possibly non-integral, dilation factors). -/
lemma Window.glue_loc_bound (hw : Window φ) {ψ : X d → ℝ} (hw' : Window ψ) (s : ℝ) :
    ∃ C > (0 : ℝ), ∃ S : Finset ℤ, ∀ ⦃u : ℤ → X d → E⦄,
      (∀ i, Torus.Has s (u i)) → ∀ i, Torus.Bd s (loc ψ i (glue φ u))
        (C * ∑ j ∈ S, Torus.hnorm s (u (i + j))) := /-impl-/ by
  obtain ⟨S, -, hS⟩ := hw.glue_compact (E := E) hw'.compact (fun h => (hw'.supp h).2 rfl)
  have hI := ((Finset.finite_toSet S).image (fun j => (2 : ℝ) ^ (-j))).isCompact
  have hc : ContDiff ℝ ∞ (fun p : ℝ × X d => ψ p.2 * φ (p.1 • p.2)) :=
    (hw'.smooth.comp contDiff_snd).mul (hw.smooth.comp (contDiff_fst.smul contDiff_snd))
  obtain ⟨C, hC, H⟩ := Torus.roll_dilate_bound E s hI (by rintro _ ⟨j, -, rfl⟩; positivity)
    (fun _ _ => hc.contDiffAt) hw'.compact
    (fun t _ _ h => subset_tsupport _ (mul_ne_zero_iff.mp h).1)
  refine ⟨C, hC, S, fun u hu i => ?_⟩
  have eq : loc ψ i (glue φ u) = ∑ j ∈ S, loc ψ 0
      (fun x => patch (-j) φ x • patch (-j) (u (i + j)) x) := by
    funext x; obtain ⟨y, ey⟩ := hw'.loc_eval x
    simp only [ey, Finset.sum_apply, patch_zero_index, ← Finset.smul_sum, patch_glue]
    by_cases hy : ψ y = 0
    · simp [hy]
    · rw [hS y (subset_tsupport _ hy)]; simp [add_comm]
  rw [eq, Finset.mul_sum]
  exact Torus.bd_sum (fun j hj => by
    simpa [loc, mul_smul, patch] using H _ ⟨j, hj, rfl⟩ (hu (i + j)).bd)

variable (E) in
/-- A window costs a fixed sum of neighboring annuli. -/
lemma Window.loc_bound (hw : Window φ) (s : ℝ) :
    ∃ C > (0 : ℝ), ∃ S : Finset ℤ, ∀ ⦃k f⦄, Has k s f →
      ∀ i : ℤ, Torus.Bd s (loc φ i (f : X d → E))
        (C * ∑ j ∈ S, stripNorm χ (i + j) s f) := /-impl-/ by
  obtain ⟨C, hC, S, H⟩ := window_χ.glue_loc_bound E hw s
  refine ⟨_, hC, S, fun k f hf i => ?_⟩
  simpa only [stripNorm, hw.loc_congr i (fun _ => glue_loc f)] using H hf.has i

lemma Has.loc (hf : Has k s f) (hw : Window φ) (i : ℤ) :
    Torus.Has s (loc φ i f) := /-impl-/ by
  obtain ⟨_, _, _, H⟩ := hw.loc_bound E s
  exact (H hf i).has

lemma periodNorm_mul' (k : ℕ) {C : ℝ} (hC : 0 ≤ C) (a : ℤ → ℝ) :
    periodNorm k (fun i => C * a i) = C * periodNorm k a := /-impl-/ by
  rw [periodNorm_mul, abs_of_nonneg hC]

-- begin internal

private lemma near_l2 {C : ℝ} (hC : 0 ≤ C) (S : Finset ℤ) {a : ℤ → ℝ}
    (ha : Function.Periodic a (k : ℤ)) {r : ℝ} (hr : periodNorm k a ≤ r) :
    periodNorm k (fun i => C * ∑ j ∈ S, a (i + j)) ≤ C * (S.card + 1) * r := by
  rw [periodNorm_mul' k hC, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((periodNorm_sum_le ..).trans ?_) hC
  simp_rw [periodNorm_shift ha, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul (le_add_of_nonneg_right zero_le_one) hr (periodNorm_nonneg ..) (by positivity)

private lemma near_sup {C : ℝ} (hC : 0 ≤ C) (S : Finset ℤ) {a : ℤ → ℝ}
    (ha : ∀ j, a j ≤ r) (hr : 0 ≤ r) (i : ℤ) :
    C * ∑ j ∈ S, a (i + j) ≤ C * (S.card + 1) * r := by
  rw [mul_assoc]; gcongr
  refine (Finset.sum_le_card_nsmul _ _ _ (fun _ _ => ha _)).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hr

-- end internal

section
variable (E)

lemma Window.stripNorm_bound (hw : Window φ) (s : ℝ) :
    ∃ C > (0 : ℝ), ∀ ⦃k⦄ ⦃f : X d → E⦄ ⦃r⦄, Bd k s f r →
      periodNorm k (fun i => stripNorm φ i s f) ≤ C * r := /-impl-/ by
  obtain ⟨C, hC, S, H⟩ := hw.loc_bound E s
  refine ⟨C * (S.card + 1), by positivity, fun k f r hf => ?_⟩
  exact (periodNorm_mono k (fun _ => stripNorm_nonneg ..) (fun i => (H hf.has i).le)).trans
    (near_l2 hC.le S (hf.has.per.stripNorm_periodic χ s) hf.le)

lemma Window.loc_ub (hw : Window φ) (s : ℝ) :
    ∃ C > (0 : ℝ), ∀ ⦃f : X d → E⦄ ⦃r⦄, Ub s f r →
      ∀ i : ℤ, Torus.Bd s (loc φ i f) (C * r) := /-impl-/ by
  obtain ⟨C, hC, S, H⟩ := hw.loc_bound E s
  exact ⟨C * (S.card + 1), by positivity, fun _ _ hf i =>
    (H (hf.has (per_zero_length _)) i).mono (near_sup hC.le S (fun j => (hf j).le) hf.nonneg i)⟩

lemma Window.bd_glue (hw : Window φ) (s : ℝ) :
    ∃ C > (0 : ℝ), ∀ ⦃k : ℕ⦄ ⦃u : ℤ → X d → E⦄,
      Function.Periodic u (k : ℤ) → (∀ i, Torus.Has s (u i)) →
      Bd k s (glue φ u) (C * periodNorm k (fun i => Torus.hnorm s (u i))) := /-impl-/ by
  obtain ⟨C, hC, S, H⟩ := hw.glue_loc_bound E window_χ s
  exact ⟨C * (S.card + 1), by positivity, fun _ _ hp hu =>
    (bd_of_loc (per_glue φ hp) (H hu)).mono (near_l2 hC.le S (hp.comp (Torus.hnorm s)) le_rfl)⟩

lemma Window.ub_glue (hw : Window φ) (s : ℝ) :
    ∃ C > (0 : ℝ), ∀ ⦃u : ℤ → X d → E⦄ ⦃r⦄,
      (∀ i, Torus.Bd s (u i) r) → Ub s (glue φ u) (C * r) := /-impl-/ by
  obtain ⟨C, hC, S, H⟩ := hw.glue_loc_bound E window_χ s
  exact ⟨C * (S.card + 1), by positivity, fun _ _ hu i => (H (fun j => (hu j).has) i).mono
    (near_sup hC.le S (fun j => (hu j).le) (hu 0).nonneg i)⟩

lemma Window.dilate_roll_bound (hw : Window φ) (s : ℝ) :
    ∃ C > (0 : ℝ), ∀ ⦃a⦄, a ∈ Icc ((1 : ℝ) / 2) 1 →
      ∀ ⦃f : X d → E⦄ ⦃r⦄, Torus.Bd s f r →
        Torus.Bd s (Torus.roll fun x => φ x • f (a • x)) (C * r) := /-impl-/ by
  obtain ⟨C, hC, H⟩ := Torus.roll_dilate_bound E s
    (isCompact_Icc (a := (1 : ℝ) / 2) (b := 1)) (fun _ h => lt_of_lt_of_le (by positivity) h.1)
    (fun _ _ => (hw.smooth.comp contDiff_snd).contDiffAt)
    hw.compact (fun _ _ => subset_tsupport _)
  exact ⟨C, hC, fun a => H a⟩

lemma Window.roll_bound (hw : Window φ) (s : ℝ) :
    ∃ C > (0 : ℝ), ∀ ⦃f : X d → E⦄ ⦃r⦄, Torus.Bd s f r →
      Torus.Bd s (Torus.roll fun x => φ x • f x) (C * r) := /-impl-/ by
  obtain ⟨C, hC, H⟩ := hw.dilate_roll_bound E s
  exact ⟨C, hC, fun _ _ h => by simpa using H (a := 1) (by norm_num) h⟩

-- begin internal
-- Write a = b * 2^l with 1/2 ≤ b ≤ 1; the only dilation cost is that for b,
-- applied in a window ψ = 1 on all these b-dilations of tsupport φ.

private lemma Window.dilate_loc (hw : Window φ) (s : ℝ) :
    ∃ (C : ℝ) (ψ : X d → ℝ), 0 < C ∧ Window ψ ∧ ∀ ⦃a : ℝ⦄, 0 < a → ∃ j, ∀ i ⦃f : X d → E⦄ ⦃r⦄,
      Torus.Bd s (loc ψ (i + j) f) r → Torus.Bd s (loc φ i fun x => f (a • x)) (C * r) := by
  let K := (fun p : ℝ × X d => p.1 • p.2) '' (Icc ((1 : ℝ) / 2) 1 ×ˢ tsupport φ)
  have hc : IsCompact K := (isCompact_Icc.prod hw.compact).image (by fun_prop)
  have hs : K ⊆ {x : X d | ‖x‖ < Real.pi} ∩ {0}ᶜ := by
    rintro _ ⟨⟨a, x⟩, ⟨ha, hx⟩, rfl⟩
    have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) ha.1
    refine ⟨?_, smul_ne_zero ha0.ne' (hw.supp hx).2⟩
    change ‖a • x‖ < _
    rw [norm_smul, Real.norm_of_nonneg ha0.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha.2).trans_lt (hw.supp hx).1
  obtain ⟨ψ, ww, one⟩ := exists_larger_window hc hs
  obtain ⟨C, hC, H⟩ := hw.dilate_roll_bound E s
  refine ⟨C, ψ, hC, ww, fun a ha => ?_⟩
  obtain ⟨j, l, u⟩ := exists_mem_Ico_zpow ha (by norm_num : (1 : ℝ) < 2)
  let b := a / 2 ^ (j + 1)
  have hb : b ∈ Icc (1 / 2) 1 := by
    refine ⟨(le_div_iff₀ (by positivity)).mpr ?_, (div_le_one (by positivity)).mpr u.le⟩
    rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; linarith only [l]
  refine ⟨j + 1, fun i f _ h => ?_⟩
  have eq : loc φ i (fun x => f (a • x)) =
      Torus.roll fun x => φ x • loc ψ (i + (j + 1)) f (b • x) := by
    apply loc_of_large; intro x hx
    have hz : b • x ∈ K := ⟨⟨_, _⟩, ⟨hb, hx⟩, rfl⟩
    rw [(ww.loc_eq_patch _ f (one _ hz)).eq_of_nhds]
    have he : (2 : ℝ) ^ (i + (j + 1)) * b = a * 2 ^ i := by
      unfold b; rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      field_simp
    simp [patch, smul_smul, he]
  exact eq.symm ▸ H hb h

-- end internal

variable (d) in
/-- Dilation is bounded uniformly in both scale and period. -/
lemma bd_dilate (s : ℝ) :
    ∃ C > (0 : ℝ), ∀ ⦃k⦄ ⦃f : X d → E⦄ ⦃r⦄ ⦃a : ℝ⦄, Bd k s f r → 0 < a →
      Bd k s (fun x => f (a • x)) (C * r) := /-impl-/ by
  obtain ⟨C, ψ, hC, w, H⟩ := (window_χ (d := d)).dilate_loc E s
  obtain ⟨B, hB, G⟩ := w.stripNorm_bound E s
  refine ⟨C * B, by positivity, fun k f r a hf ha => ?_⟩
  obtain ⟨j, hj⟩ := H ha
  refine (bd_of_loc (a := fun i => C * stripNorm ψ (i + j) s f) ?_
    (fun i => hj i (hf.has.loc w _).bd)).mono ?_
  · intro x; dsimp; rw [smul_comm, hf.has.per]
  · rw [periodNorm_mul' k hC.le, periodNorm_shift (hf.has.per.stripNorm_periodic ψ s), mul_assoc]
    gcongr; exact G hf

variable (d) in
lemma ub_dilate (s : ℝ) :
    ∃ C > (0 : ℝ), ∀ ⦃f : X d → E⦄ ⦃r⦄ ⦃a : ℝ⦄, Ub s f r → 0 < a →
      Ub s (fun x => f (a • x)) (C * r) := /-impl-/ by
  obtain ⟨C, ψ, hC, w, H⟩ := (window_χ (d := d)).dilate_loc E s
  obtain ⟨B, hB, G⟩ := w.loc_ub E s
  refine ⟨C * B, by positivity, fun f r a hf ha i => ?_⟩
  obtain ⟨j, hj⟩ := H ha
  rw [mul_assoc]; exact hj i (G hf _)

end

lemma Window.has_glue (hw : Window φ) {u : ℤ → X d → E}
    (hu : Function.Periodic u (k : ℤ)) (h : ∀ i, Torus.Has s (u i)) :
    Has k s (glue φ u) := /-impl-/ by
  obtain ⟨_, _, H⟩ := hw.bd_glue E s
  exact (H hu h).has

lemma Has.dilate (hf : Has k s f) {a : ℝ} (ha : 0 < a) :
    Has k s (fun x => f (a • x)) := /-impl-/ by
  obtain ⟨_, _, H⟩ := bd_dilate d E s
  exact (H hf.bd ha).has

-- begin internal

private lemma periodNorm_interp {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (k : ℕ) {a b : ℤ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    periodNorm k (fun i => a i ^ (1 - θ) * b i ^ θ) ≤
      periodNorm k a ^ (1 - θ) * periodNorm k b ^ θ := by
  rcases h0.eq_or_lt with rfl | h0
  · simp
  rcases h1.eq_or_lt with rfl | h1
  · simp
  have h2 := sub_pos.mpr h1
  apply le_of_sq_le_sq _
    (mul_nonneg (Real.rpow_nonneg (periodNorm_nonneg ..) _)
      (Real.rpow_nonneg (periodNorm_nonneg ..) _))
  have hc := Real.HolderConjugate.one_sub_inv_inv h0 h1
  have sq (x : ℝ) (hx : 0 ≤ x) (p : ℝ) : (x ^ p) ^ 2 = (x ^ 2) ^ p := by
    rw [← Real.rpow_mul_natCast hx, mul_comm, Real.rpow_natCast_mul hx]
  rw [periodNorm_sq, mul_pow, sq _ (periodNorm_nonneg ..), sq _ (periodNorm_nonneg ..),
    periodNorm_sq, periodNorm_sq]
  simp_rw [mul_pow, sq _ (ha _), sq _ (hb _)]
  refine (Real.inner_le_Lp_mul_Lq_of_nonneg _ hc
    (fun _ _ => by positivity) (fun _ _ => by positivity)).trans ?_
  simp [← Real.rpow_mul (sq_nonneg _), h0.ne', h2.ne']

-- end internal

lemma Bd.interp {θ : ℝ} (hf : Bd k s f r) (hf' : Bd k t f q)
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    Bd k ((1 - θ) * s + θ * t) f (r ^ (1 - θ) * q ^ θ) := /-impl-/ by
  refine (bd_of_loc hf.has.per (fun i => (hf.has.base i).interp (hf'.has.base i) h0 h1)).mono ?_
  refine (periodNorm_interp h0 h1 k (fun i => (hf.has.base i).nonneg)
    (fun i => (hf'.has.base i).nonneg)).trans ?_
  exact mul_le_mul
    (Real.rpow_le_rpow (periodNorm_nonneg ..) hf.le (sub_nonneg.mpr h1))
    (Real.rpow_le_rpow (periodNorm_nonneg ..) hf'.le h0)
    (Real.rpow_nonneg (periodNorm_nonneg ..) _) (Real.rpow_nonneg hf.nonneg _)

lemma Ub.interp {θ : ℝ} (hf : Ub s f r) (hf' : Ub t f q)
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    Ub ((1 - θ) * s + θ * t) f (r ^ (1 - θ) * q ^ θ) := /-impl-/ by
  exact fun i => (hf i).interp (hf' i) h0 h1

/-! ## Derivatives -/

lemma rpd_zero (j : Fin d) (f : X d → E) : rpd j f 0 = 0 := /-impl-/ by
  simp [rpd]

/-- The weighted second-order derivative in terms of scale-normalized
partials. -/
lemma pds_two_eq {y : X d → E} (h : COn 2 y {0}ᶜ) (i j : Fin d) (x : X d) :
    len x ^ 2 • pds [i, j] y x =
      rpd i (rpd j y) x - (x i / len x) • rpd j y x := /-impl-/ by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [rpd_zero]
  have e : pd i len x = x i / len x := by simp [pd, fderiv_len hx, axis_pi]
  have l : CAt 1 len x := contDiffAt_len hx
  have p : CAt 1 (pd j y) x := (h x hx).pd j (by decide)
  unfold rpd
  rw [pds_cons, pds_cons, pds_nil, pd_smul i l.diff1 p.diff1, e, smul_add,
    smul_comm _ (x i / len x), add_sub_cancel_left, smul_smul, ← pow_two]

lemma rpd_dilate (hf : COn 1 f {0}ᶜ) (j : Fin d) {a : ℝ} (ha : 0 < a) :
    rpd j (fun x => f (a • x)) = fun x => rpd j f (a • x) := /-impl-/ by
  let L := a • ContinuousLinearMap.id ℝ (X d)
  funext x; by_cases hx : x = 0
  · simp [hx, rpd_zero]
  change rpd j (f ∘ L) x = _
  have hd : DifferentiableAt ℝ f (L x) := (hf _ (smul_ne_zero ha.ne' hx)).differentiableAt (by simp)
  rw [rpd, pd, fderiv_comp x hd L.differentiableAt, L.fderiv]
  simp [rpd, pd, L, smul_smul, abs_of_pos ha, mul_comm a]

lemma patch_rpd (hf : COn 1 f {0}ᶜ) (i : ℤ) (j : Fin d) :
    patch i (rpd j f) = rpd j (patch i f) := /-impl-/ by
  exact (rpd_dilate hf j (by positivity)).symm

lemma Per.rpd (hp : Per k f) (hf : COn 1 f {0}ᶜ) (j : Fin d) : Per k (rpd j f) := /-impl-/ by
  intro x; simpa only [hp _] using (congrFun (rpd_dilate hf j (a := 2 ^ k) (by positivity)) x).symm

lemma Window.mul_right (hw : Window φ) {ψ : X d → ℝ} (h : COn ⊤ ψ {0}ᶜ) :
    Window (fun x => φ x * ψ x) := /-impl-/
  ⟨hw.crop h, tsupport_mul_subset_left.trans hw.supp⟩

lemma Window.div_len (hw : Window φ) : Window (fun x => φ x / len x) := /-impl-/ by
  simp_rw [div_eq_mul_inv]
  exact hw.mul_right (fun _ hx => (contDiffAt_len hx).inv (len_ne_zero.mpr hx))

lemma Window.pd_field (hw : Window φ) (j : Fin d) : Window (pd j φ) := /-impl-/ by
  constructor
  · exact contDiff_iff_contDiffAt.mpr fun _ => CAt.pd hw.smooth.contDiffAt j le_top
  · refine (closure_minimal ?_ (isClosed_tsupport φ)).trans hw.supp
    intro x hx; by_contra hh
    exact hx ((pd_congr j (notMem_tsupport_iff_eventuallyEq.mp hh)).trans (pd_const ..))

lemma Window.len_mul (hw : Window φ) : Window (fun x => len x * φ x) := /-impl-/ by
  simp_rw [mul_comm _ (φ _)]
  exact hw.mul_right fun _ hx => contDiffAt_len hx

lemma Window.rpd (hw : Window φ) (j : Fin d) : Window (rpd j φ) := /-impl-/ by
  exact (hw.pd_field j).len_mul

-- begin internal

private lemma Window.glue_large (hw : Window φ) (hx : x ≠ 0) (u : ℤ → X d → E) :
    ∀ᶠ s : Finset ℤ in atTop, glue φ u =ᶠ[𝓝 x]
      fun y => ∑ i ∈ s, patch (-i) φ y • patch (-i) (u i) y := by
  obtain ⟨K, hc, hxK, hK⟩ :=
    exists_compact_subset isClosed_singleton.isOpen_compl (show x ∈ {0}ᶜ from hx)
  obtain ⟨s, h0, -⟩ := hw.glue_compact (E := E) hc (fun h => hK h rfl)
  filter_upwards [eventually_ge_atTop s] with t ht
  filter_upwards [mem_interior_iff_mem_nhds.mp hxK] with y hy
  exact tsum_eq_sum (fun i hi => by rw [h0 y hy i (fun h => hi (ht h)), zero_smul])

-- end internal

lemma Window.rpd_glue (hw : Window φ) {u : ℤ → X d → E}
    (h : ∀ i, ContDiff ℝ 1 (u i)) (j : Fin d) :
    DSS.rpd j (glue φ u) =
      glue (DSS.rpd j φ) u + glue (fun x => len x * φ x) (fun i => pd j (u i)) := /-impl-/ by
  funext x; rw [Pi.add_apply]
  by_cases hx : x = 0
  · simp [hx, rpd_zero, (hw.rpd j).glue_zero, hw.len_mul.glue_zero]
  obtain ⟨s, e, l, r⟩ := ((hw.glue_large hx u).and (((hw.rpd j).glue_large hx u).and
    (hw.len_mul.glue_large hx (fun i => pd j (u i))))).exists
  have hφ : COn 1 φ {0}ᶜ := fun _ _ => (hw.smooth.of_le (by simp)).contDiffAt
  have hu i : COn 1 (u i) {0}ᶜ := fun _ _ => (h i).contDiffAt
  have A i := (cOn_patch (-i) hφ x hx).diff le_rfl
  have B i := (cOn_patch (-i) (hu i) x hx).diff le_rfl
  rw [DSS.rpd, pd_congr j e, pd_sum, l.eq_of_nhds, r.eq_of_nhds, ← Finset.sum_add_distrib,
    Finset.smul_sum]
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [pd_smul _ (A i) (B i), smul_add, smul_smul, patch_rpd hφ, DSS.rpd, smul_eq_mul]
    congr 1
    rw [smul_comm (len x)]
    change _ • DSS.rpd _ _ _ = _
    rw [←patch_rpd (hu i)]
    simp only [patch, DSS.rpd, smul_smul]
    rw [mul_comm]
  · exact fun i _ => (A i).smul (B i)

-- begin internal

omit [NormedSpace ℝ E] in
private lemma roll_add {u v : X d → E} (hu : HasCompactSupport u) (hv : HasCompactSupport v) :
    Torus.roll (fun x => u x + v x) = Torus.roll u + Torus.roll v := by
  funext x
  exact Summable.tsum_add (summable_of_hasFiniteSupport (Torus.finite_roll hu x))
    (summable_of_hasFiniteSupport (Torus.finite_roll hv x))

-- end internal

lemma Window.pd_loc (hw : Window φ) (hf : COn 1 f {0}ᶜ) (i : ℤ) (j : Fin d) :
    pd j (loc φ i f) =
      loc (pd j φ) i f + loc (fun x => φ x / len x) i (DSS.rpd j f) := /-impl-/ by
  unfold loc
  rw [Torus.pd_roll, ← roll_add]
  rotate_left
  · exact (hw.pd_field j).compact.smul_right
  · exact hw.div_len.compact.smul_right
  · exact hw.compact.smul_right
  · exact (hw.crop (cOn_patch i hf)).differentiable (by simp)
  apply congrArg Torus.roll; funext x
  by_cases hx : x = 0
  · subst x
    have e : (fun x => φ x • patch i f x) =ᶠ[𝓝 0] (fun _ => 0) :=
      hw.eventually_zero.mono (fun x h => by simp [h])
    simp [pd_congr j e, (hw.pd_field j).zero]
  · rw [pd_smul j (hw.smooth.differentiable (by simp) x) ((cOn_patch i hf x hx).diff le_rfl),
      patch_rpd hf, DSS.rpd, smul_smul, div_mul_cancel₀ _ (len_ne_zero.mpr hx)]

lemma Window.loc_rpd (hw : Window φ) (hf : COn 1 f {0}ᶜ) (i : ℤ) (j : Fin d) :
    loc φ i (DSS.rpd j f) =
      pd j (loc (fun x => len x * φ x) i f) - loc (pd j (fun x => len x * φ x)) i f := /-impl-/ by
  rw [hw.len_mul.pd_loc hf, add_sub_cancel_left]
  have e : (fun x => len x * φ x / len x) = φ := by
    funext x; by_cases hx : x = 0
    · simp [hx, hw.zero]
    rw [mul_div_cancel_left₀ _ (len_ne_zero.mpr hx)]
  rw [e]

lemma Has.stripBd (hf : Has k s f) (hw : Window φ) (i : ℤ) :
    Torus.Bd s (DSS.loc φ i f) (stripNorm φ i s f) := /-impl-/ (hf.loc hw i).bd

variable [FiniteDimensional ℝ E]

-- Keep the finite-dimensional assumption throughout the API.

set_option linter.unusedSectionVars false

section
variable (d E)

lemma bd_rpd (s : ℝ) :
    ∃ C > (0 : ℝ), ∀ ⦃k⦄ ⦃f : X d → E⦄ ⦃r⦄, Bd k s f r → COn 1 f {0}ᶜ →
      ∀ j, Bd k (s - 1) (rpd j f) (C * r) := /-impl-/ by
  have w := (window_χ (d := d)).len_mul
  obtain ⟨B, hB, H⟩ := w.stripNorm_bound E s
  choose C hC G using fun j => (w.pd_field j).stripNorm_bound E s
  refine ⟨B + ∑ j, C j, add_pos_of_pos_of_nonneg hB (Finset.sum_nonneg fun i _ => (hC i).le),
    fun k f r hf hc j => ?_⟩
  refine (bd_of_loc (hf.has.per.rpd hc j) (fun i => (window_χ.loc_rpd hc i j).symm ▸
    ((hf.has.stripBd w i).pd_of_c1 (w.contDiff_loc hc i) j).sub
      ((hf.has.stripBd (w.pd_field j) i).lower (sub_le_self _ zero_le_one)))).mono ?_
  rw [add_mul]
  refine (periodNorm_add_le ..).trans (add_le_add (H hf) ((G j hf).trans ?_))
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun i _ => (hC i).le) (Finset.mem_univ j)) hf.nonneg

lemma bd_of_rpd (s : ℝ) :
    ∃ C > (0 : ℝ), ∀ ⦃k⦄ ⦃f : X d → E⦄ ⦃r⦄, Bd k s f r → COn 1 f {0}ᶜ →
      (∀ j, Bd k s (rpd j f) r) → Bd k (s + 1) f (C * r) := /-impl-/ by
  have w := (window_χ (d := d)).div_len
  obtain ⟨B, hB, H⟩ := w.stripNorm_bound E s
  choose C hC G using fun j : Fin d => (window_χ.pd_field j).stripNorm_bound E s
  refine ⟨1 + ∑ j, (C j + B), add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun j _ => (add_pos (hC j) hB).le), fun k f r hf hc hd => ?_⟩
  refine (bd_of_loc hf.has.per (fun i => (hf.has.base i).of_pd (window_χ.contDiff_loc hc i)
    (fun j => (window_χ.pd_loc hc i j).symm ▸ (hf.has.stripBd (window_χ.pd_field j) i).add
      ((hd j).has.stripBd w i)))).mono ?_
  rw [add_mul, one_mul, Finset.sum_mul]
  refine (periodNorm_add_le ..).trans (add_le_add hf.le ((periodNorm_sum_le ..).trans
    (Finset.sum_le_sum (fun j _ => ?_))))
  rw [add_mul]
  exact (periodNorm_add_le ..).trans (add_le_add (G j hf) (H (hd j)))

lemma ub_rpd (s : ℝ) :
    ∃ C > (0 : ℝ), ∀ ⦃f : X d → E⦄ ⦃r⦄, Ub s f r → COn 1 f {0}ᶜ →
      ∀ j, Ub (s - 1) (rpd j f) (C * r) := /-impl-/ by
  have w := (window_χ (d := d)).len_mul
  obtain ⟨B, hB, H⟩ := w.loc_ub E s
  choose C hC G using fun j => (w.pd_field j).loc_ub E s
  refine ⟨B + ∑ j, C j, add_pos_of_pos_of_nonneg hB (Finset.sum_nonneg fun i _ => (hC i).le),
    fun f r hf hc j i => ?_⟩
  rw [window_χ.loc_rpd hc, add_mul]
  refine (((H hf i).pd_of_c1 (w.contDiff_loc hc i) j).sub
    ((G j hf i).lower (sub_le_self _ zero_le_one))).mono ?_
  gcongr
  · exact hf.nonneg
  · exact Finset.single_le_sum (fun i _ => (hC i).le) (Finset.mem_univ j)

lemma ub_of_rpd (s : ℝ) :
    ∃ C > (0 : ℝ), ∀ ⦃f : X d → E⦄ ⦃r⦄, Ub s f r → COn 1 f {0}ᶜ →
      (∀ j, Ub s (rpd j f) r) → Ub (s + 1) f (C * r) := /-impl-/ by
  obtain ⟨B, hB, H⟩ := (window_χ (d := d)).div_len.loc_ub E s
  choose C hC G using fun j : Fin d => (window_χ.pd_field j).loc_ub E s
  refine ⟨1 + ∑ j, (C j + B), add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun j _ => (add_pos (hC j) hB).le), fun f r hf hc hd i => ?_⟩
  rw [add_mul, one_mul, Finset.sum_mul]
  apply (hf i).of_pd (window_χ.contDiff_loc hc i)
  intro j; rw [window_χ.pd_loc hc, add_mul]
  exact (G j hf i).add (H (hd j) i)

end

lemma Has.rpd (hf : Has k s f) (hc : COn 1 f {0}ᶜ) (j : Fin d) :
    Has k (s - 1) (rpd j f) := /-impl-/ by
  obtain ⟨_, _, H⟩ := bd_rpd d E s
  exact (H hf.bd hc j).has

lemma Has.of_rpd (hf : Has k s f) (hc : COn 1 f {0}ᶜ)
    (h : ∀ j, Has k s (DSS.rpd j f)) : Has k (s + 1) f := /-impl-/ by
  obtain ⟨r, hr⟩ := (finite_range (fun j => hnorm k s (DSS.rpd j f))).bddAbove
  obtain ⟨_, _, H⟩ := bd_of_rpd d E s
  exact (H (hf.bd.mono (le_max_left _ r)) hc
    (fun j => (h j).bd.mono (le_max_of_le_right (hr (mem_range_self j))))).has

/-! ## Embedding -/

variable {n : ℕ}

lemma Has.cOn (hf : Has k s f) (hs : (d : ℝ) / 2 + n < s) :
    COn n f {0}ᶜ := /-impl-/ by
  exact fun x hx =>
    (window_χ.cOn_glue (fun i => (hf.has i).contDiff hs) x hx).congr
      ((eventually_ne_nhds hx).mono (fun _ hy => (glue_loc f hy).symm))

lemma torus_cb (hp : Torus.Per f) (hf : CBd n f r) :
    Torus.Bd n f (((d : ℝ) + 1) ^ n * r) := /-impl-/ by
  refine Torus.bd_of_proj hp hf.continuous (fun L hL => ?_)
  have hc := (hf.clm L).mono (mul_le_of_le_one_left hf.nonneg hL)
  have hc' := hc.clm Complex.ofRealCLM
  rw [Complex.ofRealCLM_norm, one_mul] at hc'
  exact (Torus.CBdD.of_fc (fun x k => by simp [hp x k]) hc').bd

lemma has_of_cOn (hp : Per k f) (hc : COn n f {0}ᶜ) : Has k n f := /-impl-/ by
  apply has_of_loc hp
  intro i
  obtain ⟨_, H⟩ := (per_loc χ i f).cBd (window_χ.contDiff_loc hc i)
  exact (torus_cb (per_loc χ i f) H).has

lemma has_of_smooth (hp : Per k f) (hc : COn ⊤ f {0}ᶜ) (s : ℝ) : Has k s f := /-impl-/ by
  exact has_of_loc hp (fun i => Torus.has_of_smooth s (per_loc χ i f) (window_χ.contDiff_loc hc i))

lemma cOn_top_iff (hp : Per k f) : COn ⊤ f {0}ᶜ ↔ ∀ s, Has k s f := /-impl-/ by
  refine ⟨has_of_smooth hp, fun h x hx => contDiffAt_infty.mpr (fun n => ?_)⟩
  exact (h ((d : ℝ) / 2 + n + 1)).cOn (n := n) (by linarith) x hx

lemma big_eventually (hx : x ∈ tsupport χ) (i : ℤ) (f : X d → E) :
    loc χBig i f =ᶠ[𝓝 x] patch i f := /-impl-/ by
  obtain ⟨_, _⟩ := tsupport_χ hx
  exact window_χBig.loc_eq_patch i f (χBig_one ⟨by linarith, by linarith⟩)

-- begin internal
-- The scale-normalized jet at scale i can be computed from the
-- corresponding jet of a localization in a sufficiently large window.

private lemma jet_big (i : ℤ) (hu : loc φ i f =ᶠ[𝓝 x] patch i f)
    (hc : ContDiff ℝ n (loc φ i f)) :
    len ((2 : ℝ) ^ i • x) ^ n * ‖iteratedFDeriv ℝ n f ((2 : ℝ) ^ i • x)‖ =
      len x ^ n * ‖iteratedFDeriv ℝ n (loc φ i f) x‖ := by
  have hb : 0 < (2 : ℝ) ^ i := by positivity
  have e : f =ᶠ[𝓝 ((2 : ℝ) ^ i • x)] (fun z => loc φ i f (((2 : ℝ) ^ i)⁻¹ • z)) := by
    have h : Tendsto (fun z => ((2 : ℝ) ^ i)⁻¹ • z) (𝓝 ((2 : ℝ) ^ i • x)) (𝓝 x) := by
      simpa only [inv_smul_smul₀ hb.ne'] using
        (continuous_const_smul (((2 : ℝ) ^ i)⁻¹)).tendsto ((2 : ℝ) ^ i • x)
    filter_upwards [h.eventually hu] with z hz
    rw [hz, patch, smul_inv_smul₀ hb.ne']
  rw [(e.iteratedFDeriv ℝ n).eq_of_nhds, iteratedFDeriv_comp_const_smul _ hc,
    norm_smul, inv_smul_smul₀ hb.ne', Real.norm_of_nonneg (by positivity), len_smul, abs_of_pos hb]
  rw [mul_pow, inv_pow]; field_simp

private lemma cb_iter {m : ℕ} (h : CBd n f r) (hm : m ≤ n) (x : X d) :
    ‖iteratedFDeriv ℝ m f x‖ ≤ (FiniteDifference.factor (X d)) ^ n * r := by
  have hb : 1 ≤ FiniteDifference.factor (X d) := le_max_left ..
  exact (FiniteDifference.iter_bound ((h.lower hm).cAt x) h.nonneg (fun w hw =>
    h.bound w (hw.trans_le hm) x)).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hb hm) h.nonneg)

-- end internal

variable (d E) in
/-- Uniform pointwise bounds for scale-normalized derivatives by
torus embedding applied in a big window. -/
lemma ub_embed (s : ℝ) (n : ℕ) (hs : (d : ℝ) / 2 + n < s) :
    ∃ C > (0 : ℝ), ∀ ⦃f : X d → E⦄ ⦃r⦄, Ub s f r → JetBd n f (C * r) := /-impl-/ by
  obtain ⟨C, _hC, H⟩ := (window_χBig (d := d)).loc_ub E s
  let D := Torus.embedCost d n s
  let L := (2 : ℝ) ^ n * ((FiniteDifference.factor (X d)) ^ n * (D * C))
  refine ⟨max 1 L, by positivity, fun f r hf =>
    ⟨mul_nonneg (by positivity) hf.nonneg, (hf.has (per_zero_length _)).cOn hs,
      fun m x hm hx => ?_⟩⟩
  obtain ⟨i, hi⟩ := exists_patch_χ hx
  let y := (2 : ℝ) ^ i • x
  have hy : y ∈ tsupport χ := subset_tsupport _ (lt_of_lt_of_le (by norm_num) hi).ne'
  have h : CBd n (loc χBig (-i) f) (D * (C * r)) := (H hf (-i)).embed hs
  have e : x = (2 : ℝ) ^ (-i) • y := by rw [zpow_neg, inv_smul_smul₀ (by positivity)]
  rw [e, jet_big (-i) (big_eventually hy _ _) (h.lower hm).reg]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) hf.nonneg)
  unfold L; simp_rw [mul_assoc]
  exact mul_le_mul ((pow_le_pow_left₀ (len_nonneg _) (tsupport_χ hy).2.le _).trans
    (pow_le_pow_right₀ (by norm_num) hm))
    (cb_iter h hm y) (norm_nonneg _) (by positivity)

-- begin internal

private lemma JetBd.big (hf : JetBd n f r) {m : ℕ} (hm : m ≤ n)
    (hw : Window φ) (i : ℤ) (hx : x ≠ 0)
    (hu : loc φ i f =ᶠ[𝓝 x] patch i f)
    {R : ℝ} (hR : 1 ≤ R) (hl : (len x)⁻¹ ≤ R) :
    ‖iteratedFDeriv ℝ m (loc φ i f) x‖ ≤ R ^ n * r := by
  have h := hf.bound m ((2 : ℝ) ^ i • x) hm (smul_ne_zero (by positivity) hx)
  rw [jet_big i hu ((hw.contDiff_loc hf.reg i).of_le (by exact_mod_cast hm)),
    ← le_inv_mul_iff₀ (pow_pos (len_pos.mpr hx) m), ← inv_pow] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    ((pow_le_pow_left₀ (inv_nonneg.mpr (len_nonneg _)) hl _).trans
      (pow_le_pow_right₀ hR hm)) hf.nonneg)

-- Quantitative cut-off: need the input bounds only on the support.

private lemma cb_crop (hφ : ContDiff ℝ n φ) (hc : ContDiff ℝ n f)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (bφ : ∀ m ≤ n, ∀ x, ‖iteratedFDeriv ℝ m φ x‖ ≤ A)
    (bf : ∀ m ≤ n, ∀ x ∈ tsupport φ, ‖iteratedFDeriv ℝ m f x‖ ≤ B) :
    CBd n (fun x => φ x • f x) (2 ^ n * A * B) := by
  have hp : ContDiff ℝ n (fun x => φ x • f x) := hφ.smul hc
  refine ⟨hp, fun w hw x => ?_⟩
  rw [pds_eq_iter w ((hp.of_le (by exact_mod_cast hw)).contDiffAt)]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  simp only [show ∀ i, axis (X d) i = Pi.single i 1 from fun _ => rfl,
    Pi.norm_single, norm_one, Finset.prod_const_one, mul_one]
  by_cases hx : x ∈ tsupport φ
  · refine (norm_iteratedFDeriv_smul_le hφ hc x (by exact_mod_cast hw)).trans ?_
    calc
      _ ≤ ∑ j ∈ Finset.range (w.length + 1), (w.length.choose j : ℝ) * A * B := by
        refine Finset.sum_le_sum (fun j hj => ?_)
        rw [Finset.mem_range] at hj
        gcongr
        · exact bφ _ (by omega) x
        · exact bf _ (by omega) x hx
      _ ≤ _ := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
        push_cast; gcongr
        norm_num
  · have e : (fun y => φ y • f y) =ᶠ[𝓝 x] 0 :=
      (notMem_tsupport_iff_eventuallyEq.mp hx).mono (fun y h => by simp [h])
    rw [(e.iteratedFDeriv ℝ _).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
    positivity

-- end internal

lemma loc_of_big {i : ℤ} {u : X d → E}
    (h : ∀ x ∈ tsupport χ, u x = patch i f x) :
    loc χ i f = Torus.roll (fun x => χ x • u x) := /-impl-/ by
  exact loc_of_large h

variable (E) in
/-- Scale-normalized jet bounds give classical bounds on localizations.
Pass to an auxiliary larger window to do the calculus with global Cⁿ functions. -/
lemma Window.jet_to_loc (hw : Window φ) (n : ℕ) :
    ∃ C > (0 : ℝ), ∀ ⦃f : X d → E⦄ ⦃r⦄, JetBd n f r →
      ∀ i, CBd n (loc φ i f) (C * r) := /-impl-/ by
  obtain ⟨C, hC, H⟩ := Torus.cBd_roll (E := E) d hw.compact.isBounded
  obtain ⟨A, hA⟩ := CBd.exists_of_compact hw.compact (k := n)
    (hw.smooth.of_le (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤)))
  obtain ⟨R, hR⟩ := hw.compact.bddAbove_image
    (continuous_len.continuousOn.inv₀ fun _ hx => len_ne_zero.mpr (hw.supp hx).2)
  obtain ⟨ψ, hw', one⟩ := exists_larger_window hw.compact hw.supp
  have hb : 1 ≤ FiniteDifference.factor (X d) := le_max_left ..
  have ha := hA.nonneg
  refine ⟨1 + C * (2 ^ n * ((FiniteDifference.factor (X d)) ^ n * A)) * max 1 R ^ n,
    by positivity, fun f r hf i => ?_⟩
  have eq x hx := hw'.loc_eq_patch i f (one x hx)
  rw [loc_of_large (fun x hx => (eq x hx).eq_of_nhds)]
  have b := cb_crop hA.reg (hw'.contDiff_loc hf.reg i)
    (by positivity) (mul_nonneg (by positivity) hf.nonneg)
    (fun _ hm => cb_iter hA hm) (fun _ hm x hx =>
      hf.big hm hw' i (hw.supp hx).2 (eq x hx)
        (le_max_left 1 R) (le_max_of_le_right (hR (mem_image_of_mem _ hx))))
  refine (H ?_ b).mono ?_
  · exact fun _ h => subset_tsupport _ (smul_ne_zero_iff.mp h).1
  · rw [add_mul, one_mul]; simp_rw [mul_assoc]; exact le_add_of_nonneg_left hf.nonneg

variable (d E) in
/-- Uniform jet bounds control the annular Sobolev norms
(no loss of derivatives). -/
lemma ub_of_jetBd (n : ℕ) :
    ∃ C > (0 : ℝ), ∀ ⦃f : X d → E⦄ ⦃r⦄, JetBd n f r → Ub n f (C * r) := /-impl-/ by
  obtain ⟨C, hC, H⟩ := (window_χ (d := d)).jet_to_loc E n
  refine ⟨((d : ℝ) + 1) ^ n * C, by positivity, fun f _ hf i => ?_⟩
  rw [mul_assoc]
  exact torus_cb (per_loc χ i f) (H hf i)

lemma JetBd.eval (hf : JetBd n f r) (hx : x ≠ 0) : ‖f x‖ ≤ r := /-impl-/ by
  simpa using hf.bound 0 x (by omega) hx

variable (d E) in
lemma ub_eval (s : ℝ) (hs : (d : ℝ) / 2 < s) :
    ∃ C > (0 : ℝ), ∀ ⦃f : X d → E⦄ ⦃r⦄, Ub s f r → ∀ ⦃x⦄, x ≠ 0 → ‖f x‖ ≤ C * r := /-impl-/ by
  obtain ⟨_, hc, H⟩ := ub_embed d E s 0 (by simpa)
  exact ⟨_, hc, fun _ _ hf _ => (H hf).eval⟩

/-! ## Products and superposition -/

variable [FiniteDimensional ℝ F]
  {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

/-- The window trick: localization of a product factors through
localization of the first input and *big-window* localization of the second.
Indeed `χBig = 1` on `tsupport χ`. -/
lemma loc_bilin (B : E →L[ℝ] F →L[ℝ] G) (f : X d → E) (g : X d → F) (i : ℤ) :
    loc χ i (fun x => B (f x) (g x)) = fun x => B (loc χ i f x) (loc χBig i g x) := /-impl-/ by
  funext x
  obtain ⟨m, hm, -⟩ := Torus.existsUnique_cube x
  rw [←per_loc χ i _ x m, ←per_loc χ i f x m, ←per_loc χBig i g x m,
    window_χ.loc_apply _ _ hm, window_χ.loc_apply _ _ hm]
  by_cases hy : χ (x + Torus.step m) = 0
  · simp [hy]
  · rw [(big_eventually (subset_tsupport _ hy) i g).eq_of_nhds]
    simp [patch]

lemma Window.loc_le (hw : Window φ) (hφ : ∀ x, φ x ∈ Icc 0 1) (hr : 0 ≤ r)
    (hf : ∀ x, x ≠ 0 → ‖f x‖ ≤ r) (i : ℤ) (x : X d) :
    ‖loc φ i f x‖ ≤ r := /-impl-/ by
  obtain ⟨y, ey⟩ := hw.loc_eval x
  rw [ey]
  by_cases hy : y = 0
  · simpa [hy, hw.zero]
  rw [norm_smul, Real.norm_of_nonneg (hφ y).1]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hφ y).2).trans
    (hf _ (smul_ne_zero (by positivity) hy))

lemma periodNorm_mul_right (k : ℕ) {C : ℝ} (hC : 0 ≤ C) (a : ℤ → ℝ) :
    periodNorm k (fun i => a i * C) = periodNorm k a * C := /-impl-/ by
  simp_rw [mul_comm _ C]
  exact periodNorm_mul' k hC a

-- begin internal

private lemma Per.bilin (hp : Per k f) {g : X d → F} (hg : Per k g)
    (B : E →L[ℝ] F →L[ℝ] G) : Per k (fun x => B (f x) (g x)) :=
  fun _ => congrArg₂ (fun x y => B x y) (hp _) (hg _)

-- end internal

section
variable (d)

/-! The mixed estimates put the second factor in a uniformly local norm,
and still give a global output. -/

-- begin internal

private lemma loc_gain (a b s : ℝ) (ha : s ≤ a) (hb : s ≤ b)
    (hab : 0 ≤ a + b) (hs : (d : ℝ) / 2 < a + b - s) (B : E →L[ℝ] F →L[ℝ] G) :
    ∃ C > (0 : ℝ), ∀ ⦃i : ℤ⦄ ⦃f : X d → E⦄ ⦃g u v⦄,
      Torus.Bd a (loc χ i f) u → Ub b g v →
      Torus.Bd s (loc χ i fun x => B (f x) (g x)) (C * u * v) := by
  obtain ⟨C, hC, H⟩ := Torus.bd_bilin (E := E) (F := F) (G := G) d a b s ha hb hab hs
  obtain ⟨L, hL, P⟩ := (window_χBig (d := d)).loc_ub F b
  refine ⟨C * ‖B‖ * L + 1, by positivity, fun i f g u v hf hg => ?_⟩
  rw [loc_bilin]
  refine (H B hf (P hg i)).mono ?_
  rw [← mul_assoc, mul_right_comm _ u]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hf.nonneg) hg.nonneg

-- end internal

/-- Sobolev product estimate (mixed). -/
lemma bd_bilin (a b s : ℝ) (ha : s ≤ a) (hb : s ≤ b)
    (hab : 0 ≤ a + b) (hs : (d : ℝ) / 2 < a + b - s) (B : E →L[ℝ] F →L[ℝ] G) :
    ∃ C > (0 : ℝ), ∀ ⦃k⦄ ⦃f : X d → E⦄ ⦃g u v⦄,
      Bd k a f u → Per k g → Ub b g v →
      Bd k s (fun x => B (f x) (g x)) (C * u * v) := /-impl-/ by
  obtain ⟨C, hC, H⟩ := loc_gain d a b s ha hb hab hs B
  refine ⟨_, hC, fun k f g u v hf hp hg =>
    (bd_of_loc (hf.has.per.bilin hp B) (fun i => H (hf.has.base i) hg)).mono ?_⟩
  rw [periodNorm_mul_right _ hg.nonneg, periodNorm_mul' _ hC.le]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf.le hC.le) hg.nonneg

lemma ub_bilin (a b s : ℝ) (ha : s ≤ a) (hb : s ≤ b)
    (hab : 0 ≤ a + b) (hs : (d : ℝ) / 2 < a + b - s) (B : E →L[ℝ] F →L[ℝ] G) :
    ∃ C > (0 : ℝ), ∀ ⦃f : X d → E⦄ ⦃g u v⦄,
      Ub a f u → Ub b g v →
      Ub s (fun x => B (f x) (g x)) (C * u * v) := /-impl-/ by
  obtain ⟨_, hC, H⟩ := loc_gain d a b s ha hb hab hs B
  exact ⟨_, hC, fun _ _ _ _ hf hg i => H (hf i) hg⟩

-- begin internal

private lemma loc_tame (s : ℝ) (hs : 0 < s) (B : E →L[ℝ] F →L[ℝ] G) :
    ∃ C > (0 : ℝ), ∀ ⦃i : ℤ⦄ ⦃f : X d → E⦄ ⦃g u v U V⦄,
      Torus.Bd s (loc χ i f) u → Torus.Bd s (loc χBig i g) v →
      (∀ x, ‖loc χ i f x‖ ≤ U) → (∀ x, ‖loc χBig i g x‖ ≤ V) →
      Torus.Bd s (loc χ i fun x => B (f x) (g x)) (C * (U * v + V * u)) := by
  obtain ⟨C, hC, H⟩ := Torus.bd_bilin_tame (E := E) (F := F) (G := G) d s hs
  refine ⟨C * ‖B‖ + 1, by positivity, fun i f g u v U V hf hg hu hv => ?_⟩
  rw [loc_bilin]
  exact (H B hf hg hu hv).mono (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (add_nonneg (mul_nonneg ((norm_nonneg _).trans (hu 0)) hg.nonneg)
      (mul_nonneg ((norm_nonneg _).trans (hv 0)) hf.nonneg)))

private lemma tame_absorb {A U V u v : ℝ} (hA : 0 ≤ A) (L : ℝ)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    A * (U * (L * v) + V * u) ≤ (A * max L 1) * (U * v + V * u) := by
  calc
    _ ≤ A * (U * (max L 1 * v) + max L 1 * (V * u)) := by
      gcongr A * (U * (?_ * v) + ?_)
      · exact le_max_left ..
      · exact le_mul_of_one_le_left (by positivity) (le_max_right ..)
    _ = A * max L 1 * (U * v + V * u) := by ring

-- end internal

/-- Tame estimate with sup bounds `U,V`. -/
lemma bd_bilin_tame (s : ℝ) (hs : 0 < s) (B : E →L[ℝ] F →L[ℝ] G) :
    ∃ C > (0 : ℝ), ∀ ⦃k⦄ ⦃f : X d → E⦄ ⦃g u v U V⦄,
      Bd k s f u → Bd k s g v →
      0 ≤ U → 0 ≤ V → (∀ x, x ≠ 0 → ‖f x‖ ≤ U) → (∀ x, x ≠ 0 → ‖g x‖ ≤ V) →
      Bd k s (fun x => B (f x) (g x)) (C * (U * v + V * u)) := /-impl-/ by
  obtain ⟨C, hC, H⟩ := loc_tame d s hs B
  obtain ⟨L, hL, P⟩ := (window_χBig (d := d)).stripNorm_bound F s
  refine ⟨C * max L 1, by positivity, fun k f g u v U V hf hg hU hV F0 G0 => ?_⟩
  refine (bd_of_loc (hf.has.per.bilin hg.has.per B)
    (fun i => H (hf.has.base i) (hg.has.stripBd window_χBig i)
      (window_χ.loc_le χ_mem hU F0 i) (window_χBig.loc_le χBig_mem hV G0 i))).mono ?_
  rw [periodNorm_mul' _ hC.le]
  refine le_trans ?_ (tame_absorb hC.le L hU hV hf.nonneg hg.nonneg)
  gcongr
  refine (periodNorm_add_le ..).trans ?_
  rw [periodNorm_mul' _ hU, periodNorm_mul' _ hV]
  gcongr
  · exact P hg
  · exact hf.le

lemma ub_bilin_tame (s : ℝ) (hs : 0 < s) (B : E →L[ℝ] F →L[ℝ] G) :
    ∃ C > (0 : ℝ), ∀ ⦃f : X d → E⦄ ⦃g u v U V⦄,
      Ub s f u → Ub s g v →
      0 ≤ U → 0 ≤ V → (∀ x, x ≠ 0 → ‖f x‖ ≤ U) → (∀ x, x ≠ 0 → ‖g x‖ ≤ V) →
      Ub s (fun x => B (f x) (g x)) (C * (U * v + V * u)) := /-impl-/ by
  obtain ⟨C, hC, H⟩ := loc_tame d s hs B
  obtain ⟨L, hL, P⟩ := (window_χBig (d := d)).loc_ub F s
  refine ⟨C * max L 1, by positivity, fun f g u v U V hf hg hU hV F0 G0 i => ?_⟩
  exact (H (hf i) (P hg i) (window_χ.loc_le χ_mem hU F0 i)
    (window_χBig.loc_le χBig_mem hV G0 i)).mono (tame_absorb hC.le L hU hV hf.nonneg hg.nonneg)

/-- Tame estimate (mixed). Use order-`t` `Bd` for the first input to
get a sequence of localized sup bounds controlled in `periodNorm`
(a single global sup bound would lose a factor like `√k`). -/
lemma bd_bilin_mixed (s t : ℝ) (hs : 0 < s) (ht : (d : ℝ) / 2 < t)
    (B : E →L[ℝ] F →L[ℝ] G) :
    ∃ C > (0 : ℝ), ∀ ⦃k⦄ ⦃f : X d → E⦄ ⦃g u v U V⦄,
      Bd k s f u → Bd k t f U →
      Per k g → Ub s g v → 0 ≤ V → (∀ x, x ≠ 0 → ‖g x‖ ≤ V) →
      Bd k s (fun x => B (f x) (g x)) (C * (U * v + V * u)) := /-impl-/ by
  obtain ⟨C, hC, H⟩ := loc_tame d s hs B
  obtain ⟨L, hL, P⟩ := (window_χBig (d := d)).loc_ub F s
  let A := Torus.embedCost d 0 t
  have hA : 0 ≤ A := Torus.embedCost_nonneg ..
  refine ⟨C * max (A * L) 1, by positivity, fun k f g u v U V hf hft hp hg hV G0 => ?_⟩
  refine (bd_of_loc (hf.has.per.bilin hp B)
    (fun i => H (hf.has.base i) (P hg i) ((hft.has.base i).eval ht)
      (window_χBig.loc_le χBig_mem hV G0 i))).mono ?_
  rw [periodNorm_mul' _ hC.le]
  refine le_trans ?_ (tame_absorb hC.le (A * L) hft.nonneg hV hf.nonneg hg.nonneg)
  gcongr
  have hv := hg.nonneg
  refine (periodNorm_add_le ..).trans ?_
  rw [periodNorm_mul_right _ (mul_nonneg hL.le hv), periodNorm_mul' _ hV, periodNorm_mul' _ hA,
    show U * (A * L * v) = A * U * (L * v) by ring]
  gcongr
  · exact hft.le
  · exact hf.le

variable {K : Set E} {P : E → F}

-- begin internal
-- Tame torus estimate for a fixed post-composition map P on a compactum:
-- cut off to get a global map Q which can be applied to loc χBig;
-- read through the small window to recover P where needed.

private lemma loc_post (s : ℝ) (hs : 0 < s) (m : ℕ) (hm : s + 1 < m)
    (hK : IsCompact K) (hP : COn m P K) :
    ∃ C > (0 : ℝ), ∀ ⦃f : X d → E⦄, (∀ x, x ≠ 0 → f x ∈ K) →
      ∀ i ⦃A⦄, Torus.Bd s (loc χBig i f) A →
        Torus.Bd s (loc χ i (P ∘ f)) (C * (1 + A)) ∧
        (0 ∈ K → Torus.Bd s (loc χ i fun x => P (f x) - P 0) (C * A)) := by
  obtain ⟨Q, hQ, δ, hδ, e⟩ := Torus.field_cutoff hK hP
  obtain ⟨U, hU, bU⟩ := hK.isBounded.subset_closedBall_lt 0 0
  obtain ⟨N, C, hC, H⟩ := Torus.bd_postX_tame (E := E) (F := F) d s hs m hm
  obtain ⟨L, hL, hQ'⟩ := Torus.exists_fiberBd (f := fun p : X d × E => Q p.2)
    (fun _ _ _ => rfl) (hQ.comp contDiff_snd) (C * U)
  obtain ⟨B, hB, Z⟩ := (window_χ (d := d)).roll_bound F s
  refine ⟨B * (C * L * (1 + U) ^ N), by positivity, fun f hf i A ha => ?_⟩
  have he : EqOn P Q K := e.mono (Metric.self_subset_thickening hδ _)
  obtain ⟨h1, h2⟩ := H hQ' ha (window_χBig.loc_le χBig_mem hU.le
    (fun x hx => mem_closedBall_zero_iff.mp (bU (hf x hx))) i)
  have hxQ x (hx : x ∈ tsupport χ) : Q (loc χBig i f x) = P (patch i f x) := by
    rw [(big_eventually hx i f).eq_of_nhds]
    exact (he (hf _ (smul_ne_zero (by positivity) (window_χ.supp hx).2))).symm
  constructor
  · rw [loc_of_big (f := P ∘ f) (i := i) (u := fun x => Q (loc χBig i f x)) (fun _ hx => hxQ _ hx)]
    refine (Z h2).mono ?_
    simp_rw [mul_assoc]
    rw [mul_add _ 1 A, mul_one]
    gcongr
    exact one_le_pow₀ (le_add_of_nonneg_right hU.le)
  · intro hz
    rw [loc_of_big (f := fun x => P (f x) - P 0) (i := i) (u := fun x => Q (loc χBig i f x) - Q 0)
      (fun _ hx => congrArg₂ (· - ·) (hxQ _ hx) (he hz).symm), mul_assoc]
    exact Z h1

-- end internal

/-- Tame superposition. Pay for constants (`√k`) unless subtracting
the value at zero. -/
lemma bd_post (s : ℝ) (hs : 0 < s) (m : ℕ) (hm : s + 1 < m)
    (hK : IsCompact K) (hP : COn m P K) :
    ∃ C > (0 : ℝ), ∀ ⦃k⦄ ⦃f : X d → E⦄ ⦃r⦄, Bd k s f r → (∀ x, x ≠ 0 → f x ∈ K) →
      Bd k s (P ∘ f) (C * (√k + r)) ∧
      (0 ∈ K → Bd k s (fun x => P (f x) - P 0) (C * r)) := /-impl-/ by
  obtain ⟨C, hC, H⟩ := loc_post d s hs m hm hK hP
  obtain ⟨B, hB, Z⟩ := (window_χBig (d := d)).stripNorm_bound E s
  refine ⟨C * (B + 1), by positivity, fun k f r hf h => ?_⟩
  have hz := (Z hf).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hf.nonneg)
  have hi i := H h i (hf.has.stripBd window_χBig i)
  constructor
  · refine (bd_of_loc (fun x => congrArg P (hf.has.per x)) (fun i => (hi i).1)).mono ?_
    rw [periodNorm_mul' _ hC.le, mul_assoc, mul_add (B + 1)]
    gcongr
    refine (periodNorm_add_le ..).trans (add_le_add ?_ hz)
    rw [periodNorm_const, abs_one, mul_one]
    exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_left hB.le)
  · exact fun h0 =>
      (bd_of_loc (fun x => by simp [hf.has.per x]) (fun i => (hi i).2 h0)).mono (by
        rw [periodNorm_mul' _ hC.le, mul_assoc]; gcongr)

lemma ub_post (s : ℝ) (hs : 0 < s) (m : ℕ) (hm : s + 1 < m)
    (hK : IsCompact K) (hP : COn m P K) :
    ∃ C > (0 : ℝ), ∀ ⦃f : X d → E⦄ ⦃r⦄, Ub s f r → (∀ x, x ≠ 0 → f x ∈ K) →
      Ub s (P ∘ f) (C * (1 + r)) := /-impl-/ by
  obtain ⟨C, hC, H⟩ := loc_post d s hs m hm hK hP
  obtain ⟨B, hB, Z⟩ := (window_χBig (d := d)).loc_ub E s
  refine ⟨C * (B + 1), by positivity, fun f r hf h i => (H h i (Z hf i)).1.mono ?_⟩
  rw [mul_assoc]; gcongr; linarith only [hf.nonneg, hB]

/-- Difference estimates by factoring with a regular divided difference. -/
lemma divided_difference (m : ℕ) (hK : IsCompact K) (hP : COn (m + 1) P K) :
    ∃ Q : E × E → E →L[ℝ] F,
      ContDiff ℝ m Q ∧
      (∀ x ∈ K, Q (x, x) = fderiv ℝ P x) ∧
      (∀ x ∈ K, ∀ y ∈ K, P x - P y = Q (x, y) (x - y)) := /-impl-/ by
  obtain ⟨G, hG, r, hr, e⟩ := Torus.field_cutoff (f := P) (m := m + 1) hK (by simpa)
  have he x (hx : x ∈ K) : P =ᶠ[𝓝 x] G :=
    e.eventuallyEq_of_mem
      (Metric.isOpen_thickening.mem_nhds (Metric.self_subset_thickening hr _ hx))
  have hc := contDiff_slopeMap (k := m) (f := G) (by simpa)
  refine ⟨fun p => slopeMap G (p.2, p.1 - p.2), hc.comp (by fun_prop),
    fun x hx => ?_, fun x hx y hy => ?_⟩
  · dsimp; rw [sub_self, slopeMap_zero, (he x hx).fderiv_eq]
  · rw [slopeMap_apply (fun _ _ => (hG.of_le (by norm_cast; omega)).contDiffAt),
      add_sub_cancel, (he x hx).eq_of_nhds, (he y hy).eq_of_nhds]

-- begin internal

private lemma ub_prod {g : X d → F} (hf : Ub s f r) (hg : Ub s g q) :
    Ub s (fun x => (f x, g x)) (r + q) := by
  have hl := (hf.clm (.inl ℝ E F)).mono
    (mul_le_of_le_one_left hf.nonneg (ContinuousLinearMap.norm_inl_le_one ..))
  have hr := (hg.clm (.inr ℝ E F)).mono
    (mul_le_of_le_one_left hg.nonneg (ContinuousLinearMap.norm_inr_le_one ..))
  exact (hl.add hr).congr (fun x _ => by simp)

-- end internal

/-- Superposition difference. Put the smoothness cost of the divided
difference (`O(1+U)`) in the uniformly local factor. -/
lemma bd_post_sub (s t : ℝ) (hst : |s| ≤ t) (ht : (d : ℝ) / 2 < t)
    (m : ℕ) (hm : t + 1 < m)
    (hK : IsCompact K) (hP : COn (m + 1) P K) :
    ∃ C > (0 : ℝ), ∀ ⦃k⦄ ⦃f g : X d → E⦄ ⦃U r⦄,
      Per k f → Ub t f U → Ub t g U →
      (∀ x, x ≠ 0 → f x ∈ K) → (∀ x, x ≠ 0 → g x ∈ K) →
      Bd k s (f - g) r → Bd k s (P ∘ f - P ∘ g) (C * (1 + U) * r) := /-impl-/ by
  obtain ⟨Q, hQ, -, e⟩ := divided_difference m hK hP
  obtain ⟨C, hC, H⟩ := ub_post d t (lt_of_le_of_lt (by positivity) ht) m hm
    (hK.prod hK) (fun _ _ => hQ.contDiffAt)
  obtain ⟨B, hB, Z⟩ := bd_bilin d s t s le_rfl (le_trans (le_abs_self _) hst)
    (by linarith only [(abs_le.mp hst).1]) (by linarith only [ht])
    (ContinuousLinearMap.apply ℝ (E := E) F)
  refine ⟨B * C * 2, by positivity, fun k f g U r hp hf hg hfk hgk h => ?_⟩
  have hp' : Per k g := by
    intro x
    have := h.has.per x
    simpa [hp x] using this
  refine ((Z h ?_ (H (ub_prod d hf hg) (fun x hx => ⟨hfk x hx, hgk x hx⟩))).congr
    (fun x hx => (e _ (hfk x hx) _ (hgk x hx)).symm)).mono ?_
  · intro x; simp [hp x, hp' x]
  · calc
      _ ≤ B * r * (C * (2 * (1 + U))) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (by linarith only) hC.le) (mul_nonneg hB.le h.nonneg)
      _ = _ := by ring

end

lemma Has.post (hf : Has k s f) (hs : 0 < s) (m : ℕ) (hm : s + 1 < m)
    {P : E → F} (hP : ∀ x, x ≠ 0 → CAt m P (f x)) :
    Has k s (P ∘ f) := /-impl-/ by
  apply has_of_loc (fun x => congrArg P (hf.per x))
  intro i
  have hK : IsCompact (DSS.patch i f '' tsupport χ) :=
    window_χ.compact.image_of_continuousOn (fun x hx =>
      ((hf.cont _ (smul_ne_zero (by positivity) (window_χ.supp hx).2)).comp
        (by fun_prop)).continuousWithinAt)
  obtain ⟨G, hG, δ, hδ, e⟩ := Torus.field_cutoff (f := P) (m := m) hK (by
    rintro _ ⟨x, hx, rfl⟩; exact hP _ (smul_ne_zero (by positivity) (window_χ.supp hx).2))
  have h := (hf.loc window_χBig i).post hs hm (fun _ => hG.contDiffAt)
  obtain ⟨_, _, H⟩ := (window_χ (d := d)).roll_bound F s
  rw [loc_of_big (u := G ∘ DSS.loc χBig i f)]
  · exact (H h.bd).has
  · intro x hx; rw [Function.comp_apply, (big_eventually hx i f).eq_of_nhds]
    exact (e (Metric.self_subset_thickening hδ _ ⟨x, hx, rfl⟩)).symm

lemma Has.bilin {a b : ℝ} {g : X d → F}
    (hf : Has k a f) (hg : Has k b g)
    (ha : s ≤ a) (hb : s ≤ b) (hab : 0 ≤ a + b) (hs : (d : ℝ) / 2 < a + b - s)
    (B : E →L[ℝ] F →L[ℝ] G) :
    Has k s (fun x => B (f x) (g x)) := /-impl-/ by
  obtain ⟨_, _, H⟩ := Torus.bd_bilin (E := E) (F := F) (G := G) d a b s ha hb hab hs
  apply has_of_loc (hf.per.bilin hg.per B)
  intro i; rw [loc_bilin]
  exact (H B (hf.base i) (hg.stripBd window_χBig i)).has

/-! ## Topology -/

lemma Bd.eq_zero (hf : Bd k s f 0) (hk : 0 < k) (hx : x ≠ 0) : f x = 0 := /-impl-/ by
  obtain ⟨i, y, _, _, e⟩ := exists_loc_eval (E := E) hx
  rw [e f, (hf.ub hk i).eq_zero, Pi.zero_apply, smul_zero]

lemma Has.hnorm_eq_zero (hf : Has k s f) (hk : 0 < k) (hf0 : f 0 = 0) :
    hnorm k s f = 0 ↔ f = 0 := /-impl-/ by
  constructor
  · intro e; funext y
    by_cases hy : y = 0
    · simp [hy, hf0]
    exact (hf.bd.mono e.le).eq_zero hk hy
  · rintro rfl; exact hnorm_zero k s

lemma raw_sep (d : ℕ) (s : ℝ) (hk : 0 < k) : (raw d E k s).Sep := /-impl-/ by
  exact ⟨fun h => (h.2.hnorm_eq_zero hk h.1).mp⟩

lemma Has.parallelogram {f g : X d → ℝ} (hf : Has k s f) (hg : Has k s g) :
    hnorm k s (f + g) ^ 2 + hnorm k s (f - g) ^ 2 =
      2 * (hnorm k s f ^ 2 + hnorm k s g ^ 2) := /-impl-/ by
  simp only [hnorm, periodNorm_sq, window_χ.loc_add, window_χ.loc_sub]
  rw [←Finset.sum_add_distrib, ←Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  let u : Torus.Fld d s ℝ := ⟨_, hf.has i⟩
  let v : Torus.Fld d s ℝ := ⟨_, hg.has i⟩
  have e (w : Torus.Fld d s ℝ) : ‖Torus.fcrCLM w‖ = Torus.hnorm s w.val := w.has.hnorm_real.symm
  have h := parallelogram_law_with_norm ℂ (Torus.fcrCLM u) (Torus.fcrCLM v)
  rw [←map_add, ←map_sub] at h
  simp only [e] at h
  exact h

variable {ι : Type*} {l : Filter ι} {u : ι → X d → E}

lemma Window.tendsto_loc (hw : Window φ)
    (hf : ∀ x, x ≠ 0 → Tendsto (fun i => u i x) l (𝓝 (f x))) (j : ℤ) (x : X d) :
    Tendsto (fun i => loc φ j (u i) x) l (𝓝 (loc φ j f x)) := /-impl-/ by
  obtain ⟨y, ey⟩ := hw.loc_eval x
  simp only [ey]
  by_cases hy : y = 0
  · simp [hy, hw.zero, tendsto_const_nhds]
  · exact tendsto_const_nhds.smul (hf _ (smul_ne_zero (by positivity) hy))

lemma tendsto_periodNorm (k : ℕ) {a : ι → ℤ → ℝ} {b : ℤ → ℝ}
    (h : ∀ j, Tendsto (fun i => a i j) l (𝓝 (b j))) :
    Tendsto (fun i => periodNorm k (a i)) l (𝓝 (periodNorm k b)) := /-impl-/
  (tendsto_finsetSum (Finset.range k) (fun j _ => (h j).pow 2)).sqrt

/-- Fatou property. To pass the sharp bound, refine to an ultrafilter:
each window norm now has a limit, giving the needed square-sum bound. -/
lemma bd_of_pointwise [NeBot l] (hk : 0 < k) (hs : (d : ℝ) / 2 < s) {b : ι → ℝ}
    (hu : ∀ᶠ i in l, Bd k s (u i) (b i)) (hb : Tendsto b l (𝓝 r))
    (hf : ∀ x, x ≠ 0 → Tendsto (fun i => u i x) l (𝓝 (f x))) :
    Bd k s f r := /-impl-/ by
  have hp : Per k f := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    exact tendsto_nhds_unique (hf _ (smul_ne_zero (by positivity) hx))
      ((hf x hx).congr' (hu.mono (fun i hi => (hi.has.per x).symm)))
  let p := Ultrafilter.of l
  have pl : p.toFilter ≤ l := Ultrafilter.of_le l
  have ex (j : ℤ) : ∃ a, Tendsto (fun i => locEnv s (u i) j) p.toFilter (𝓝 a) := by
    have he : ∀ᶠ i in p.toFilter, locEnv s (u i) j ∈ Icc 0 (r + 1) := by
      apply pl
      filter_upwards [hu, hb.eventually (ge_mem_nhds (lt_add_one r))] with i hi hib
      exact ⟨(hi.has.base j).nonneg, (hi.ub hk j).le.trans hib⟩
    obtain ⟨a, -, ha⟩ := isCompact_Icc.ultrafilter_le_nhds (p.map (fun i => locEnv s (u i) j))
      (le_principal_iff.mpr he)
    exact ⟨a, ha⟩
  choose a ha using ex
  refine (bd_of_loc hp (a := a) (fun j => Torus.bd_of_pointwise hs
    ((hu.mono (fun _ hi => hi.has.base j)).filter_mono pl) (ha j)
    (fun x => (window_χ.tendsto_loc hf j x).mono_left pl))).mono ?_
  exact le_of_tendsto_of_tendsto (tendsto_periodNorm k ha) (hb.mono_left pl)
    ((hu.mono (fun _ hi => hi.le)).filter_mono pl)

lemma ub_of_pointwise [NeBot l] (hs : (d : ℝ) / 2 < s) {b : ι → ℝ}
    (hu : ∀ᶠ i in l, Ub s (u i) (b i)) (hb : Tendsto b l (𝓝 r))
    (hf : ∀ x, x ≠ 0 → Tendsto (fun i => u i x) l (𝓝 (f x))) :
    Ub s f r := /-impl-/ by
  exact fun j => Torus.bd_of_pointwise hs (hu.mono fun _ h => h j) hb (window_χ.tendsto_loc hf j)

lemma tendsto_of_pointwise (hk : 0 < k) (hs : (d : ℝ) / 2 < s) (ht : t < s)
    (hu : ∀ᶠ i in l, Bd k s (u i) r)
    (hf : ∀ x, x ≠ 0 → Tendsto (fun i => u i x) l (𝓝 (f x))) :
    Tendsto (fun i => hnorm k t (u i - f)) l (𝓝 0) := /-impl-/ by
  have H j : Tendsto (fun i => locEnv t (u i - f) j) l (𝓝 0) := by
    simp only [locEnv, window_χ.loc_sub]
    exact Torus.tendsto_of_pointwise hs ht (hu.mono (fun _ hi => hi.ub hk j))
      (window_χ.tendsto_loc hf j)
  change Tendsto (fun i => periodNorm k (locEnv t (u i - f))) l (𝓝 0)
  simpa only [periodNorm_const, abs_zero, mul_zero] using tendsto_periodNorm k H

-- begin internal

private lemma compact_common (hs : (d : ℝ) / 2 < s) (r : ℝ) (P : (X d → E) → Prop)
    (h : ∀ f, P f → Ub s f r)
    (hclosed : IsClosed {f | P f}) :
    IsCompact {f | f 0 = 0 ∧ P f} := by
  obtain ⟨C, hC, H⟩ := ub_eval d E s hs
  apply (isCompact_pi_infinite (fun _ => isCompact_closedBall 0 (C * r))).of_isClosed_subset
  · exact (isClosed_eq (continuous_apply _) continuous_const).inter hclosed
  · rintro f ⟨hf0, hf⟩ x
    rw [mem_closedBall_zero_iff]
    by_cases hx : x = 0
    · rw [hx, hf0, norm_zero]; exact mul_nonneg hC.le (h f hf).nonneg
    · exact H (h f hf) hx

-- end internal

lemma isCompact_bd (hk : 0 < k) (hs : (d : ℝ) / 2 < s) (r : ℝ) :
    IsCompact {f : X d → E | f 0 = 0 ∧ Bd k s f r} := /-impl-/ by
  refine compact_common hs r _ (fun _ h => h.ub hk) (isClosed_iff_clusterPt.mpr (fun f hc => ?_))
  let l := 𝓝 f ⊓ 𝓟 {f | Bd k s f r}
  have : l.NeBot := hc
  exact bd_of_pointwise (l := l) (u := id) hk hs (mem_inf_of_right (mem_principal_self _))
    tendsto_const_nhds (fun x _ => ((continuous_apply x).tendsto f).mono_left inf_le_left)

lemma isCompact_ub (hs : (d : ℝ) / 2 < s) (r : ℝ) :
    IsCompact {f : X d → E | f 0 = 0 ∧ Ub s f r} := /-impl-/ by
  refine compact_common hs r _ (fun _ h => h) (isClosed_iff_clusterPt.mpr (fun f hc => ?_))
  let l := 𝓝 f ⊓ 𝓟 {f | Ub s f r}
  have : l.NeBot := hc
  exact ub_of_pointwise (l := l) (u := id) hs (mem_inf_of_right (mem_principal_self _))
    tendsto_const_nhds (fun x _ => ((continuous_apply x).tendsto f).mono_left inf_le_left)

lemma metrizable_bd (hk : 0 < k) (hs : (d : ℝ) / 2 < s) (r : ℝ) :
    TopologicalSpace.MetrizableSpace {f : X d → E | f 0 = 0 ∧ Bd k s f r} := /-impl-/ by
  let K := {f : X d → E | f 0 = 0 ∧ Bd k s f r}
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_bd hk hs r)
  obtain ⟨A, ha, hA⟩ := TopologicalSpace.exists_countable_dense (X d)
  have := ha.to_subtype
  have hc : Continuous (fun f : K => fun x : A => f.val x) :=
    continuous_pi (fun _ => (continuous_apply _).comp continuous_subtype_val)
  apply (hc.isClosedEmbedding ?_).isEmbedding.metrizableSpace
  intro f g he; apply Subtype.ext; funext x
  by_cases hx : x = 0
  · rw [hx, f.property.1, g.property.1]
  have : (𝓝[A] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hA x)
  exact tendsto_nhds_unique (f.property.2.has.cont x hx).continuousWithinAt
    ((g.property.2.has.cont x hx).continuousWithinAt.congr'
      (eventually_mem_nhdsWithin.mono (fun y hy => (congrFun he ⟨y, hy⟩).symm)))

/-- Subsequential compactness: pointwise off zero and in all strictly
lower orders; limit still has the original bound. -/
lemma seq_compact (hk : 0 < k) (hs : (d : ℝ) / 2 < s)
    {u : ℕ → X d → E} (hu : ∀ i, Bd k s (u i) r) :
    ∃ f, ∃ φ : ℕ → ℕ, Bd k s f r ∧ f 0 = 0 ∧ StrictMono φ ∧
      (∀ x, x ≠ 0 → Tendsto (fun i => u (φ i) x) atTop (𝓝 (f x))) ∧
      ∀ t < s, Tendsto (fun i => hnorm k t (u (φ i) - f)) atTop (𝓝 0) := /-impl-/ by
  classical
  let K := {f : X d → E | f 0 = 0 ∧ Bd k s f r}
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_bd hk hs r)
  have : TopologicalSpace.MetrizableSpace K := metrizable_bd hk hs r
  let v (i : ℕ) : K :=
    ⟨fun x => if x = 0 then 0 else u i x, by simp, (hu i).congr (fun _ hx => by simp [hx])⟩
  obtain ⟨f, φ, hφ, hv⟩ := CompactSpace.tendsto_subseq v
  have h x (hx : x ≠ 0) : Tendsto (fun i => u (φ i) x) atTop (𝓝 (f.val x)) := by
    simpa [v, Function.comp_def, hx] using tendsto_pi_nhds.mp
      (continuous_subtype_val.continuousAt.tendsto.comp hv) x
  exact ⟨f.val, φ, f.property.2, f.property.1, hφ, h, fun t ht =>
    tendsto_of_pointwise hk hs ht (Eventually.of_forall fun i => hu (φ i)) h⟩

lemma raw_complete (hk : 0 < k) (hs : (d : ℝ) / 2 < s) : (raw d E k s).Complete := /-impl-/ by
  obtain ⟨C, hC, H⟩ := ub_eval d E s hs
  constructor; intro u hu hc
  have c (x : X d) : CauchySeq (fun i => u i x) := by
    by_cases hx : x = 0
    · simp only [hx, (hu _).1]; exact cauchySeq_const _
    refine Metric.cauchySeq_iff.mpr (fun ε he => ?_)
    obtain ⟨N, hN⟩ := hc (ε / C) (by positivity)
    refine ⟨N, fun i hi j hj => ?_⟩
    rw [dist_eq_norm]
    exact (H (((hu i).2.sub (hu j).2).bd.ub hk) hx).trans_lt
      ((lt_div_iff₀' hC).mp (hN i hi j hj))
  choose f hf using fun x => cauchySeq_tendsto_of_complete (c x)
  have h ε (he : 0 < ε) : ∀ᶠ i in atTop, Bd k s (u i - f) ε := by
    obtain ⟨N, hN⟩ := hc ε he
    exact (eventually_ge_atTop N).mono fun i hi =>
      bd_of_pointwise hk hs ((eventually_ge_atTop N).mono fun j hj =>
        ((hu i).2.sub (hu j).2).bd.mono (hN i hi j hj).le) tendsto_const_nhds
        (fun x _ => tendsto_const_nhds.sub (hf x))
  obtain ⟨i, hi⟩ := (h 1 zero_lt_one).exists
  refine ⟨f, ⟨?_, by simpa using (hu i).2.sub hi.has⟩, ?_⟩
  · exact tendsto_nhds_unique (hf 0) (by simp only [(hu _).1]; exact tendsto_const_nhds)
  exact tendsto_order.2 ⟨fun _ ha => Eventually.of_forall (fun _ => ha.trans_le (hnorm_nonneg ..)),
    fun _ ha => (h _ (half_pos ha)).mono fun _ h => h.le.trans_lt (half_lt_self ha)⟩

/-- Density of smooth fields, for arbitrary real `s`, by approximating
the packets in one period then gluing. -/
lemma Has.approx (hf : Has k s f) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : X d → E, g 0 = 0 ∧ Per k g ∧ COn ⊤ g {0}ᶜ ∧ Bd k s (g - f) ε := /-impl-/ by
  obtain ⟨C, hC, H⟩ := (window_χ (d := d)).bd_glue E s
  let u i := DSS.loc χ i f
  let δ := ε / C / (√k + 1)
  have hd : 0 < δ := by unfold δ; positivity
  let v i := ((hf.has i).exists_smooth_sub_le hd).choose
  have hp : Function.Periodic v (k : ℤ) := by
    intro i
    unfold v; congr 1
    simp only [hf.per.loc_periodic χ i]
  have hr i := ((hf.has i).exists_smooth_sub_le hd).choose_spec
  refine ⟨_, window_χ.glue_zero v, per_glue χ hp, window_χ.cOn_glue (fun i => (hr i).2.1), ?_⟩
  have he : Bd k s (glue χ (u - v)) ε := by
    refine (H ((hf.per.loc_periodic χ).sub hp) (fun i => (hr i).2.2.has)).mono ?_
    rw [← le_div_iff₀' hC]
    refine (periodNorm_mono k (fun _ => Torus.hnorm_nonneg ..) (fun i => (hr i).2.2.le)).trans ?_
    rw [periodNorm_const, abs_of_pos hd]
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hd.le).trans
      (mul_div_cancel₀ _ (by positivity)).le
  rw [window_χ.glue_sub] at he
  refine he.neg.congr (fun x hx => ?_)
  simp [u, glue_loc _ hx]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS
