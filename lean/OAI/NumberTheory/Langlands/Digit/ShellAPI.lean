module

public import OAI.NumberTheory.Langlands.Digit.Shell
public import OAI.NumberTheory.Langlands.Digit.FiberAPI

/-!
# Shell bounds and shell theory API
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Digit

open ArithmeticGeometry.Langlands

/-! ## Bounds on shells -/

section

open Filter MeasureTheory Real Set
open scoped Topology

variable {p : ℕ} [Fact p.Prime]
variable {M : Type} [AddCommGroup M] [Module (AinfC p) M]
variable {N : Type} [AddCommGroup N] [Module (AinfC p) N]
variable {P : Type} [AddCommGroup P] [Module (AinfC p) P]

variable {a b c d h k h' k' u : ℝ} {U V : Shell p M}

/-- Between fixed depth bounds (instead of temperature bounds). -/
def BDepth (h k : ℝ) (U : Shell p M) (a b : ℝ) : Prop :=
  ∀ ⦃u⦄, u ∈ Ioc a b → Between h k (U u)

/-- Finitely generated step representative. -/
structure FGOn (U : Shell p M) (a b : ℝ) : Prop where
  step : StepOn U (Ioc a b)
  isLat : ∀ ⦃u⦄, u ∈ Ioc a b → IsLat (U u)
  fg : ∀ ⦃u⦄, u ∈ Ioc a b → (U u).FG

lemma IsShellOn.isLat (hU : IsShellOn U a b) (hu : u ∈ Ioc a b) : IsLat (U u) := by
  obtain ⟨_, _, h⟩ := hU.bounded
  exact (h hu).isLat

lemma BetweenOn.mono (hU : BetweenOn h k U a b) (hh : h' ≤ h) (hk : k ≤ k') :
    BetweenOn h' k' U a b :=
  fun _ hu => (hU hu).mono (by gcongr) (by gcongr)

lemma BetweenOn.delta {t : ℝ} (hU : BetweenOn h k U a b)
    (hh : h' ≤ t+h) (hk : t+k < k') :
    BetweenOn h' k' (delta t U) a b :=
  fun _ hu => (hU hu).shift (by rw [← add_mul]; gcongr) (by rw [← add_mul]; gcongr)

lemma BetweenOn.sup (hU : BetweenOn h k U a b) (hV : BetweenOn h k V a b) :
    BetweenOn h k (U ⊔ V) a b :=
  fun _ hu => (hU hu).sup (hV hu)

lemma BetweenOn.inf (hU : BetweenOn h k U a b) (hV : BetweenOn h k V a b) :
    BetweenOn h k (U ⊓ V) a b :=
  fun _ hu => (hU hu).inf (hV hu)

lemma betweenOn_zero :
    BetweenOn 0 k U a b ↔
      ∀ ⦃u⦄, u ∈ Ioc a b →
        shift (k * exp (-u)) (std p M) ≤ U u ∧ U u ≤ std p M := by
  simp only [BetweenOn, Between, zero_mul, shift_zero]

lemma betweenOn_std (hh : h ≤ 0) (hk : 0 ≤ k) :
    BetweenOn h k (fun _ => std p M) a b :=
  fun _ _ => between_std (mul_nonpos_of_nonpos_of_nonneg hh (exp_pos _).le)
    (mul_nonneg hk (exp_pos _).le)

lemma BDepth.mono (hU : BDepth h k U a b) (hh : h' ≤ h) (hk : k ≤ k') :
    BDepth h' k' U a b :=
  fun _ hu => (hU hu).mono hh hk

lemma BetweenOn.bDepth (hU : BetweenOn h k U a b) (hh : h ≤ 0) (hk : 0 ≤ k) :
    BDepth (h * exp (-a)) (k * exp (-a)) U a b := by
  intro u hu
  have he := exp_le_exp.mpr (neg_le_neg hu.1.le)
  exact (hU hu).mono (mul_le_mul_of_nonpos_left he hh)
    (mul_le_mul_of_nonneg_left he hk)

lemma BDepth.betweenOn (hU : BDepth h k U a b) (hh : h ≤ 0) (hk : 0 ≤ k) :
    BetweenOn (h * exp b) (k * exp b) U a b := by
  intro u hu
  rw [mul_assoc, mul_assoc]
  have he : 1 ≤ exp b * exp (-u) := by
    rw [← exp_add, ← sub_eq_add_neg]
    exact one_le_exp_iff.mpr (sub_nonneg.mpr hu.2)
  exact (hU hu).mono
    ((mul_le_mul_of_nonpos_left he hh).trans_eq (mul_one _))
    ((mul_one k).symm.trans_le (mul_le_mul_of_nonneg_left he hk))

lemma bounded_iff_bDepth :
    (∃ h k, BetweenOn h k U a b) ↔ ∃ h k, BDepth h k U a b := by
  constructor
  · rintro ⟨_, _, H⟩
    exact ⟨_, _, (H.mono (min_le_left ..) (le_max_left ..)).bDepth
      (min_le_right ..) (le_max_right ..)⟩
  · rintro ⟨_, _, H⟩
    exact ⟨_, _, (H.mono (min_le_left ..) (le_max_left ..)).betweenOn
      (min_le_right ..) (le_max_right ..)⟩

lemma BetweenOn.congr (hU : BetweenOn h k U a b) (e : EqOn U V (Ioc a b)) :
    BetweenOn h k V a b := by
  intro u hu
  rw [← e hu]
  exact hU hu

lemma IsShellOn.congr (hU : IsShellOn U a b) (e : EqOn U V (Ioc a b)) :
    IsShellOn V a b := by
  obtain ⟨_, _, hb⟩ := hU.bounded
  obtain ⟨W, hs, hl, hae⟩ := hU.approx
  refine ⟨⟨_, _, hb.congr e⟩, W, hs, hl, ?_⟩
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioc] with u ht hu
  rwa [← e hu]

lemma BetweenOn.subset (hU : BetweenOn h k U a b) (hsub : Ioc c d ⊆ Ioc a b) :
    BetweenOn h k U c d :=
  fun _ hu => hU (hsub hu)

lemma IsShellOn.subset (hU : IsShellOn U a b) (hsub : Ioc c d ⊆ Ioc a b) :
    IsShellOn U c d := by
  obtain ⟨_, _, hb⟩ := hU.bounded
  obtain ⟨W, hs, hl, hae⟩ := hU.approx
  exact ⟨⟨_, _, hb.subset hsub⟩, W, fun n => (hs n).mono hsub,
    fun n _ hu => hl n _ (hsub hu), ae_restrict_of_ae_restrict_of_subset hsub hae⟩

lemma gapOn_congr {U' V' : Shell p M}
    (e : EqOn U U' (Ioc a b)) (e' : EqOn V V' (Ioc a b)) :
    gapOn U V a b = gapOn U' V' a b := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  rw [e hu, e' hu]

end

/-! ## Shell theory API -/

section

open Filter MeasureTheory Real Set
open scoped Topology

/-- Geometry on a shell. -/
class ShellFacts (p : ℕ) [Fact p.Prime] (M : Type) [AddCommGroup M] [Module (AinfC p) M]
    (a b : ℝ) : Prop where
  laws : (shellOn p M a b).Laws
  complete : (shellOn p M a b).Complete
  step {U : Shell p M} :
    StepOn U (Ioc a b) → (∀ u ∈ Ioc a b, IsLat (U u)) → IsShellOn U a b
  concat {U : Shell p M} {c : ℝ} :
    IsShellOn U a c → IsShellOn U c b → IsShellOn U a b
  of_ae_limit {U : Shell p M} (V : ℕ → Shell p M) {h k : ℝ} :
    BetweenOn h k U a b → (∀ n, IsShellOn (V n) a b) →
      (∀ᵐ u ∂volume.restrict (Ioc a b),
        Tendsto (fun n => (fiber p M).rank (V n u) (U u)) atTop (𝓝 0)) →
          IsShellOn U a b
  shift_var {U : Shell p M} {f : ℝ → ℝ} {B : ℝ} :
    IsShellOn U a b → AEMeasurable f (volume.restrict (Ioc a b)) →
      (∀ u ∈ Ioc a b, |f u| ≤ B) → IsShellOn (fun u => shift (f u) (U u)) a b
  tendsto_rank {U : Shell p M} {V : ℕ → Shell p M} {h k : ℝ} :
    IsShellOn U a b → (∀ n, IsShellOn (V n) a b) → (∀ n, BetweenOn h k (V n) a b) →
      (∀ᵐ u ∂volume.restrict (Ioc a b),
        Tendsto (fun n => (fiber p M).rank (V n u) (U u)) atTop (𝓝 0)) →
          Tendsto (fun n => (shellOn p M a b).rank (V n) U) atTop (𝓝 0)
  approx_fg {U : Shell p M} {q r : ℚ} :
    IsShellOn U a b → q ≤ r → BDepth (q * logP p) (r * logP p) U a b →
      ∀ ε > (0 : ℝ), ∃ V, FGOn V a b ∧ BDepth (q * logP p) (r * logP p) V a b ∧
        (shellOn p M a b).rank V U < ε
  integrable_gap {U V : Shell p M} :
    IsShellOn U a b → IsShellOn V a b →
      IntegrableOn (fun u => exp u * boxGap p (U u) (V u)) (Ioc a b)
  gap_zero {U V : Shell p M} :
    IsShellOn U a b → IsShellOn V a b →
      (gapOn U V a b = 0 ↔ ∀ᵐ u ∂volume.restrict (Ioc a b), boxGap p (U u) (V u) = 0)
  integrable_dSq {U V : Shell p M} :
    IsShellOn U a b → IsShellOn V a b →
      IntegrableOn (fun u => (exp u)^2 * (fiber p M).dSq (U u) (V u)) (Ioc a b)
  dSq {U V : Shell p M} :
    IsShellOn U a b → IsShellOn V a b →
      (shellOn p M a b).dSq U V =
        ∫ u in Ioc a b, (exp u)^2 * (fiber p M).dSq (U u) (V u)

class ShellAPI : Prop extends FiberAPI where
  shellFacts (p : ℕ) [Fact p.Prime] (M : Type) [AddCommGroup M] [Module (AinfC p) M]
    [Module.Finite (AinfC p) M] [PPower p M] (a b : ℝ) : ShellFacts p M a b

attribute [instance] ShellFacts.laws ShellAPI.shellFacts


variable {p : ℕ} [Fact p.Prime]
variable {M : Type} [AddCommGroup M] [Module (AinfC p) M]
variable {N : Type} [AddCommGroup N] [Module (AinfC p) N]
variable {P : Type} [AddCommGroup P] [Module (AinfC p) P]

variable {a b h k : ℝ} {U V : Shell p M}

section

variable [ShellFacts p M a b]

lemma FGOn.isShellOn (hU : FGOn U a b) : IsShellOn U a b :=
  ShellFacts.step hU.step (fun _ h => hU.isLat h)

lemma IsShellOn.sup (hU : IsShellOn U a b) (hV : IsShellOn V a b) :
    IsShellOn (U ⊔ V) a b :=
  (shellOn p M a b).valid_sup hU hV

lemma IsShellOn.inf (hU : IsShellOn U a b) (hV : IsShellOn V a b) :
    IsShellOn (U ⊓ V) a b :=
  (shellOn p M a b).valid_inf hU hV

lemma IsShellOn.delta (hU : IsShellOn U a b) (t : ℝ) : IsShellOn (delta t U) a b :=
  (shellOn p M a b).valid_delta t hU

lemma isShellOn_std : IsShellOn (fun _ => std p M) a b :=
  (shellOn p M a b).valid_std

lemma integrable_cost (hU : IsShellOn U a b) :
    IntegrableOn (fun u => exp u * (fiber p M).cost (U u)) (Ioc a b) := by
  simp only [Geometry.cost, mul_sub]
  exact (ShellFacts.integrable_gap isShellOn_std hU).sub
    (ShellFacts.integrable_gap hU isShellOn_std)

lemma cost_shellOn (hU : IsShellOn U a b) :
    (shellOn p M a b).cost U = ∫ u in Ioc a b, exp u * (fiber p M).cost (U u) := by
  simp only [Geometry.cost, mul_sub]
  exact (integral_sub (ShellFacts.integrable_gap isShellOn_std hU)
    (ShellFacts.integrable_gap hU isShellOn_std)).symm

lemma rank_shellOn (hU : IsShellOn U a b) (hV : IsShellOn V a b) :
    (shellOn p M a b).rank U V = ∫ u in Ioc a b, exp u * (fiber p M).rank (U u) (V u) := by
  simp only [Geometry.rank, mul_add]
  exact (integral_add (ShellFacts.integrable_gap hU hV)
    (ShellFacts.integrable_gap hV hU)).symm

variable [FiberFacts p M]

lemma gapOn_of_le (hU : IsShellOn U a b) (hV : IsShellOn V a b)
    (h : ∀ u ∈ Ioc a b, U u ≤ V u) : gapOn U V a b = 0 := by
  rw [ShellFacts.gap_zero hU hV]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  exact (fiber p M).gap_of_le (hU.isLat hu) (hV.isLat hu) (h u hu)

lemma BetweenOn.window (hb : BetweenOn h k U a b) (hU : IsShellOn U a b) :
    (shellOn p M a b).Window h k U :=
  ⟨hU, gapOn_of_le hU (isShellOn_std.delta _) (fun _ hu => (hb hu).2),
    gapOn_of_le (isShellOn_std.delta _) hU (fun _ hu => (hb hu).1)⟩

end

lemma clip_betweenOn (hk : h ≤ k) :
    BetweenOn h k ((shellOn p M a b).clip h k U) a b := by
  intro u _
  change Between _ _ ((U u ⊔ shift _ _) ⊓ shift _ _)
  exact ⟨le_inf le_sup_right (shift_anti (by gcongr)), inf_le_right⟩

end

end OAI.NumberTheory.Langlands.Digit
