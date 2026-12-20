module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.PowerResolution
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.SurjSections

/-!
# Stepping surjectivity

If `L` polarizes `X`, `K` globally generated, and `M` has small
(very negative) regularity bound, then

* `M ⊗ Γ(K) → M(K)` surjects on sections (also for a chosen
  generating family); see `regular_multiply` for a finite version,
  tensoring a chosen presentation map.
* for `u : E → M` surjective on sections, `u(K)` is surjective
  on sections.

The latter iterates along powers of `L`.
-/

public section

open _root_.AlgebraicGeometry Function

namespace OAI.NumberTheory.Transcendence
open ModSh

variable {X : Scheme.{0}} {L K : X.Line} {M N : X.Mod}

namespace LineBundle.Polarized

lemma regular_multiply (pol : L.Polarized) (hm : M.VB) (hn : N.VB)
    (v : M.Hom N) (hv : ∀ x, Surjective (v x)) :
    ∃ C : ℤ, 0 ≤ C ∧ ∀ {P : X.Mod}, P.QC → P.Regular L (-C) →
      Surjective ((Hom.id P).tensor v).sections := by
  have s := v.shortExact_ker hv
  obtain ⟨C,hC⟩ := (s.vb_left hm hn).regular_tensor_fixed pol
  refine ⟨max 0 C, by omega, ?_⟩
  intro P q r
  apply (s.lTensor P (.inr hn)).surjective_sections
  exact ((hC q r).acyclic (by omega)).of_equiv (tensorComm ..)

lemma regular_step (pol : L.Polarized) (g : K.GloballyGenerated) :
    ∃ C : ℤ, 0 ≤ C ∧ ∀ {M E : X.Mod}, M.QC → M.Regular L (-C) →
      ∀ u : E.Hom M, Surjective u.sections → Surjective (u.twist K).sections := by
  have := pol.noetherian
  obtain ⟨n,v,hv⟩ := g.generated.exists_surjection K.fp.ft
  obtain ⟨C,hC,mul⟩ := pol.regular_multiply
    (X.𝒪.vbOfRank_free rfl).vb K.vb v hv
  refine ⟨C,hC, ?_⟩
  intro M E q r u hu
  let e := fun (P : X.Mod) => (tensorComm P _).trans (P.tensorTwist K)
  refine Hom.surjective_sections_square
    (Hom.surjective_sections_tensor_free hu (Fin n)) _
    ((e E).toHom.comp ((Hom.id E).tensor v))
    ((e M).toHom.comp ((Hom.id M).tensor v))
    ((e M).sections.surjective.comp (mul q r)) ?_
  intro x w
  induction w using TensorProduct.inductionOn with
  | add => simp only [map_add, *]
  | tmul m p => exact (u x).map_smul (v x p) m

open Filter

lemma regular_propagate (pol : L.Polarized) :
    ∃ C : ℤ, 0 ≤ C ∧ ∀ {M E : X.Mod}, M.QC → M.Regular L (-C) →
      ∀ u : E.Hom M, Surjective u.sections →
        ∀ n ≥ C, Surjective (u.twist (L^n)).sections := by
  have := pol.noetherian
  obtain ⟨d,hd⟩ := eventually_atTop.mp
    (pol.ample.eventually_globallyGenerated.and (eventually_gt_atTop 0))
  have pos := (hd d le_rfl).2
  have aux : ∀ᶠ C : ℤ in atTop, ∀ n ∈ Set.Ico d (2*d),
      ∀ {M E : X.Mod}, M.QC → M.Regular L (-C) →
        ∀ u : E.Hom M, Surjective u.sections → Surjective (u.twist (L^n)).sections := by
    rw [eventually_all_finite (Set.finite_Ico ..)]
    intro n hn
    obtain ⟨c,-,hc⟩ := pol.regular_step (hd n hn.1).1
    filter_upwards [eventually_ge_atTop c] with C le
    exact fun q r => hc q (r.mono (by omega))
  obtain ⟨C,step,hC⟩ := (aux.and (eventually_ge_atTop (d:ℤ))).exists
  refine ⟨C, by omega, ?_⟩
  intro M E q r u hu n hn
  lift n to ℕ using by omega
  rw [zpow_natCast]
  replace hn : d ≤ n := by omega
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 2*d
    · exact step n ⟨hn,h⟩ q r u hu
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [pow_add]
    have r' : (M.twist (L^m)).Regular L (-C) := by
      rw [← zpow_natCast]
      exact (r.twist _).mono (by omega)
    exact (Hom.surjective_sections_equiv _ _
      (E.twistTwist ..) (M.twistTwist ..) (fun _ _ => rfl)).mp
        (step d ⟨le_rfl,by omega⟩ (q.twist _) r' (u.twist (L^m))
          (ih m (by omega) (by omega)))

end LineBundle.Polarized
end OAI.NumberTheory.Transcendence
