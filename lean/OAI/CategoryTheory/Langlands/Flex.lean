module
public import OAI.NumberTheory.Langlands.WindowLemmas
public import OAI.NumberTheory.Langlands.DepthFlat
import OAI.NumberTheory.Langlands.CoreBasic
import OAI.NumberTheory.Langlands.Length.Integral
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! # Flatness, defect bound and exactness -/

public section
namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands

open scoped Ac
open Depths

variable {C : Ac} [Abel C] [TauDepth C] [Measured C] [LocalCore C]

/-- Flat in a given width. -/
def WinFlat (d : ℝ) (X : C) : Prop :=
  Killed d X ∧ ∀ v : Eval C, (evlen v).Flat d X

variable [SemTensor C] [TailTensor C] [StarTensor C] [WindowTensor C]
  {d : ℝ} {X Y Z : C}

open MeasureTheory

open intervalIntegral

private theorem fold_le {f g : ℝ → ℝ} (hf : Antitone f) (hg : Antitone g)
    (pf : ∀ t, 0 ≤ f t) (pg : ∀ t, 0 ≤ g t) (hd : 0 ≤ d) :
    (∫ t in (0:ℝ)..d, f t * g t) - (∫ t in (0:ℝ)..d, f (d-t) * g t) ≤
      ((∫ t in (0:ℝ)..d/2, f t) - (∫ t in d/2..d, f t)) * g 0 := by
  have h₁ := div_nonneg hd (show (0:ℝ) ≤ 2 by norm_num)
  have h₂ := half_le_self hd
  have m : Monotone fun t => f (d-t) := fun _ _ e => hf (sub_le_sub_left e _)
  have ma : Antitone fun t => f t * g t := fun _ _ e =>
    mul_le_mul (hf e) (hg e) (pg _) (pf _)
  have i {a b : ℝ} (e : a ≤ b) : IntervalIntegrable (fun t => f (d-t) * g t) volume a b := by
    refine ((hg.intervalIntegrable).const_mul (f (d-b))).mono_fun
      (m.measurable.mul hg.measurable).aestronglyMeasurable ?_
    rw [Set.uIoc_of_le e]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (pf _) (pg _)),
      Real.norm_of_nonneg (mul_nonneg (pf _) (pg _))]
    exact mul_le_mul_of_nonneg_right (m ht.2) (pg _)
  rw [← integral_add_adjacent_intervals ma.intervalIntegrable
      (ma.intervalIntegrable (a := d/2)), ← integral_add_adjacent_intervals (i h₁) (i h₂),
    add_sub_add_comm]
  refine (add_le_add ?_ ?_).trans (le_of_eq (add_zero _))
  · have h : (∫ t in d/2..d, f t) = (∫ t in (0:ℝ)..d/2, f (d-t)) := by
      rw [integral_comp_sub_left,sub_zero, sub_half]
    rw [h, ← integral_sub ma.intervalIntegrable (i h₁), ← integral_sub hf.intervalIntegrable
      m.intervalIntegrable, ← intervalIntegral.integral_mul_const]
    apply integral_mono_on h₁ (ma.intervalIntegrable.sub (i h₁))
      ((hf.intervalIntegrable.sub m.intervalIntegrable).mul_const _)
    rintro t ⟨ht,ht'⟩
    rw [← sub_mul]
    exact mul_le_mul_of_nonneg_left (hg ht) (sub_nonneg.mpr (hf (by linarith)))
  · refine sub_nonpos.mpr (integral_mono_on h₂ ma.intervalIntegrable (i h₂) ?_)
    rintro t ⟨ht,_⟩
    exact mul_le_mul_of_nonneg_right (hf (by linarith)) (pg _)

/-- Almost-flat bound (one step). Defect of comparison controlled by non-flatness of X. -/
theorem winComp_loss_le (v : Eval C) (hd : 0 ≤ d) (hx : Killed d X) (hy : Killed d Y) :
    (evlen v).sb (winComp d X Y).ker ≤
      (evlen v).crooked d X (d/2) * (evlen v).profile Y 0 := by
  rw [eq_sub_iff_add_eq.mpr ((evlen v).ker_add_rk (winComp d X Y))]
  rw [← (evlen v).h_killed (hx.tensor_right Y),
    ← (evlen v).integral_profile_zero _ hd, Length.rk, winComp_image _ hd hx hy]
  simp only [profile_tensor]
  refine (fold_le ((evlen v).profile_anti X) ((evlen v).profile_anti Y)
    ((evlen v).profile_nonneg _) ((evlen v).profile_nonneg _) hd).trans ?_
  have h : 0 ≤ d/2 := by linarith
  rw [(evlen v).integral_profile_zero _ h,(evlen v).integral_profile _ h hd,
    (evlen v).h_killed hx, Length.crooked, sub_half,sub_sub_eq_add_sub]

theorem winComp_loss_symm (v : Eval C) (hx : Killed d X) (hy : Killed d Y) :
    (evlen v).sb (winComp d X Y).ker = (evlen v).sb (winComp d Y X).ker := by
  rw [← (sBraid X Y).hom_monic.ker_seq, winComp_braid hx hy]
  let ℓ := evlen v
  rw [eq_sub_iff_add_eq.mpr (ℓ.ker_add_rk _),
    eq_sub_iff_add_eq.mpr (ℓ.ker_add_rk (winComp d Y X)), Length.rk,
    (tBraid _ _).hom_epic.range_seq,ℓ.iso (tBraid _ _)]
  rfl

theorem WinFlat.winComp_iso (hx : WinFlat d X) (hy : Killed d Y) :
    (winComp d X Y).IsIso := by
  rw [(len_faithful C).isIso_iff,len_star,and_self]
  rcases le_total d 0 with hd|hd
  · rw [← (len C).h_killed (hy.tensor_left X),(len C).h_nonpos hd]
    refine le_antisymm ?_ ((len C).nonneg _)
    have h := (len C).rk_le_src (winComp d X Y)
    rwa [← (len C).h_killed (hy.tensor_left X), (len C).h_nonpos hd] at h
  rw [Length.rk,Length.sb,← integral_evlen,← integral_evlen]
  congr 1
  funext v
  have h := winComp_loss_le v hd hx.1 hy
  rw [(hx.2 v).crooked_zero, zero_mul] at h
  have e := (evlen v).ker_add_rk (winComp d X Y)
  rw [le_antisymm h ((evlen v).nonneg _),zero_add] at e
  exact e

theorem WinFlat.winComp_iso' (hy : WinFlat d Y) (hx : Killed d X) :
    (winComp d X Y).IsIso := by
  rw [← Mor.seq_aid (winComp ..), ← (sBraid X Y).hom_inv, ← Mor.seq_assoc,
    winComp_braid hx hy.1]
  exact (((tBraid ..).trans (hy.winComp_iso hx).iso).trans (sBraid _ _).symm).hom_isIso

/-- Exactness of tensor by a flat; and tensor by anything on a sequence of flats.
In the latter assertion, flatness of the kernel alone suffices for tensor exactness.
-/
theorem short_tensor_of_flat {W : C} {f : Mor Y Z} {g : Mor Z W} (h : ShortExactA f g)
    (hx : Killed d X) (hy : Killed d Y) (hz : Killed d Z)
    (flat : WinFlat d X ∨ WinFlat d Y) : ShortExactA (X ◁ₐ f) (X ◁ₐ g) := by
  obtain ⟨e,q⟩ := TailTensor.rightExact X h.exact h.epic
  refine ⟨Mor.Monic.of_seq (g := winComp d X Z) ?_,e,q⟩
  rw [← winComp_nat hx hy hx hz]
  have u : (winComp d X Y).IsIso := flat.elim (·.winComp_iso hy) (·.winComp_iso' hx)
  exact u.monic.seq (WindowTensor.leftExact X h.exact h.monic).2


theorem short_star_of_flat {W : C} {f : Mor Y Z} {g : Mor Z W} (h : ShortExactA f g)
    (hx : Killed d X) (hz : Killed d Z) (hw : Killed d W)
    (flat : WinFlat d X ∨ WinFlat d W) : ShortExactA (X ◁ₛ f) (X ◁ₛ g) := by
  obtain ⟨e,q⟩ := WindowTensor.leftExact X h.exact h.monic
  refine ⟨q,e,Mor.Epic.of_seq (f := winComp d X Z) ?_⟩
  rw [winComp_nat hx hz hx hw]
  have u : (winComp d X W).IsIso := flat.elim (·.winComp_iso hw) (·.winComp_iso' hx)
  exact (TailTensor.rightExact X h.exact h.epic).2.seq u.epic

end OAI.CategoryTheory.Langlands
