module

public import OAI.CategoryTheory.Langlands.Skew.Batch.Plan
import OAI.NumberTheory.Langlands.Length.Integral
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# The tensor descends (as in `OAI.NumberTheory.Langlands.LocalRecipe.Tensor`)
-/

@[expose] public section
noncomputable section

namespace OAI.CategoryTheory.Langlands.Skew.Batch

open NumberTheory.Langlands

open Depths _root_.MeasureTheory Filter
open scoped Ac Topology

section

variable {C D : Ac} [Abel C] [Abel D] [Measured D] (S : Serre C)

private theorem inverts {F : AF C D} (e : F.RightExact)
    (n : ∀ X, S.null X → IsZeroA (F X))
    (m : ∀ ⦃X Y : C⦄ ⦃f : Mor X Y⦄, f.Monic → len D (F X) ≤ len D (F Y)) :
    F.Inverts S.Weak := by
  intro X Y f hf
  have epi : (F.map f).Epic :=
    (e f.exact_range f.range.proj_epic).1.epic_iff.mpr ((n _ hf.2).eq_to _)
  have mono : (F.map f.factor).Monic :=
    (e f.short_factor.exact f.factor_epic).1.monic_iff.mpr ((n _ hf.1).eq_from _)
  have h : len D (F X) = len D (F Y) :=
    le_antisymm (((len D).monic_le mono).trans (m f.range.incl_monic))
      ((len D).epic_le epi)
  rw [(len_faithful D).isIso_iff, h, (len D).rk_epic epi]
  exact ⟨rfl,rfl⟩

end

private theorem ev_le_mul {N : Model} (e : N.w.Ω) (X Y : N.C) (b : ℝ)
    (h : ∀ t, (N.w.ev e).profile X t ≤ b * (N.w.ev e).profile Y t) :
    N.w.ev e X ≤ b * N.w.ev e Y := by
  obtain ⟨_, x⟩ := N.w.torsion X
  obtain ⟨_, y⟩ := N.w.torsion Y
  rw [← (N.w.ev e).integral_profile_total x, ← (N.w.ev e).integral_profile_total y,
    ← integral_const_mul]
  exact integral_mono ((N.w.ev e).integrableOn_profile x)
    (((N.w.ev e).integrableOn_profile y).integrable.const_mul b) h

variable {I : Type} {J : I → Type} [∀ i, Fintype (J i)]
variable {M : ∀ i, J i → Model} {B : Batch M} {U : UFrame I}
variable [Serre.Available.{0}]

theorem len_le_mul (X Y : B.cat U) (b : ℝ)
    (h : ∀ᶠ i in U.f, ∀ᵐ e ∂B.μ i, ∀ t, pf (X.rep i) e t ≤ b * pf (Y.rep i) e t) :
    len _ X ≤ b * len _ Y := by
  refine le_of_tendsto_of_tendsto (B.tendsto_mean U X) ((B.tendsto_mean U Y).const_mul b) ?_
  filter_upwards [h] with i k
  change (∫ e, size (X.rep i) e ∂B.μ i) ≤ b * (∫ e, size (Y.rep i) e ∂B.μ i)
  rw [← integral_const_mul]
  exact integral_mono_ae (B.integrable_size _) ((B.integrable_size _).const_mul b)
    (k.mono fun e l => ev_le_mul e.2 _ _ b l)

instance : (B.plan U).Monoidal := by
  constructor
  intro X _ _ _ w
  let P := B.plan U
  rw [← (B.plan U).quo.map_isIso_iff]
  refine inverts P.negligible ((tLeft_rightExact X).seq P.q_exact.rightExact) ?_ ?_ w
  · intro Y h
    obtain ⟨b, hb⟩ := (B.moderate U (P.q X)).2
    apply len_faithful
    apply le_antisymm _ (Length.nonneg ..)
    rw [← mul_zero b, ← (len P.cat).isZero ((P.quo.null_iff_isZero _).mp h)]
    apply len_le_mul
    filter_upwards [hb] with i hi
    filter_upwards [hi] with e he
    intro t
    let ℓ := (M i e.1).w.ev e.2
    exact ((M i e.1).w.product e.2 _ _ _).trans_le (mul_le_mul_of_nonneg_right
      ((ℓ.profile_le_initial _ _).trans he) (ℓ.profile_nonneg _ _))
  · intro Y Z f h
    rw [← one_mul (len _ ((tLeft X).seq P.q Z))]
    apply len_le_mul
    refine Eventually.of_forall fun i => Eventually.of_forall fun e t => ?_
    change ((M i e.1).w.ev e.2).profile (P.eval i X e.1 ⊗ₒ P.eval i Y e.1) t ≤
      1 * ((M i e.1).w.ev e.2).profile (P.eval i X e.1 ⊗ₒ P.eval i Z e.1) t
    rw [one_mul, (M i e.1).w.product, (M i e.1).w.product]
    exact mul_le_mul_of_nonneg_left (Length.profile_monic _
      ((Mor.monic_pi_iff _).mp ((P.eval_exact i).map_monic h) e.1) t)
      (Length.profile_nonneg ..)

end OAI.CategoryTheory.Langlands.Skew.Batch
