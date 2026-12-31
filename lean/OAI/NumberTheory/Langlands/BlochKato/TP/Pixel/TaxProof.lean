module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Taxed
public import OAI.NumberTheory.Langlands.PrimeLie
import OAI.NumberTheory.Langlands.PlacesBasic

/-!
# Pixel: tax proof

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pixel


open _root_.Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [PrimeDistribution K]

private lemma grows : Tendsto (fun v : FinPlace ℚ => logPrime v.p) cofinite atTop := by
  have i : Function.Injective (fun v : FinPlace ℚ => (v.p : ℕ)) :=
    Subtype.val_injective.comp FinPlace.ratEquiv.injective
  have h := i.tendsto_cofinite
  rw [Nat.cofinite_eq_atTop] at h
  exact Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp h)

lemma good_cofinite (l : LieQuotient K) : ∀ᶠ v : FinPlace ℚ in cofinite, Good l v.p := by
  filter_upwards [grows.eventually (eventually_gt_atTop 4),eventually_goodPrime_ker l.proj]
    with v t u
  exact ⟨t,fun x e => u x (e.trans
    (congrArg _ (FinPlace.ratEquiv.symm_apply_apply v)))⟩

theorem taxAPI : TaxAPI K where
  exists_taxed l := by
    have h : ∀ᶠ v : Place ℚ in cofinite, ∃ w : FinPlace ℚ, v = w.toPlace ∧ Good l w.p :=
      Place.eventually_iff_finite.mpr ((good_cofinite l).mono fun _ t => ⟨_,rfl,t⟩)
    rw [eventually_cofinite] at h
    exact ⟨h.toFinset,fun v t => not_not.mp (fun n => t (h.mem_toFinset.mpr n))⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Pixel
