module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Following finite orbits

A compact group acting smoothly on a field gives a Galois extension.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Recognition.Lantern

open Polynomial MulAction

variable (G : Type*) [Group G] [TopologicalSpace G] [CompactSpace G]

section
variable {F : Type*} [Field F] [MulSemiringAction G F]
  (h : ∀ x : F, IsLocallyConstant (fun g : G => g • x))

include h

lemma galois_of_smooth : IsGalois (FixedPoints.subfield G F) F := by
  let K := FixedPoints.subfield G F
  let ι := algebraMap K F
  suffices s : ∀ x : F, IsSeparable K x ∧ ((minpoly K x).map ι).Splits by
    have : Algebra.IsSeparable K F := ⟨fun x => (s x).1⟩
    have : Normal K F := ⟨fun x => (s x).2⟩
    exact IsGalois.mk
  intro x
  let : Fintype (orbit G x) := (h x).range_finite.fintype
  let q : F[X] := ∏ y : orbit G x, (X - C y.val)
  have fix (g : G) : g • q = q := by
    dsimp only [q]
    rw [← MulDistribMulAction.toMonoidHom_apply, map_prod]
    apply Fintype.prod_equiv (toPerm g)
    intro y
    rw [MulDistribMulAction.toMonoidHom_apply, smul_sub, smul_X, smul_C]
    rfl
  obtain ⟨r,hr⟩ : ∃ r, map ι r = q := by
    rw [← mem_lifts,lifts_iff_coeff_lifts]
    exact fun n => ⟨⟨q.coeff n,fun g => by rw [← coeff_smul,fix]⟩,rfl⟩
  have he : aeval x r = 0 := by
    rw [← eval_map_algebraMap,hr,eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ ⟨x,mem_orbit_self _⟩)
    simp
  have d : (minpoly K x).map ι ∣ q := hr ▸ Polynomial.map_dvd _ (minpoly.dvd K x he)
  have sep : q.Separable := separable_prod_X_sub_C_iff.mpr Subtype.val_injective
  have split : q.Splits := Splits.prod fun _ _ => .X_sub_C _
  exact ⟨(separable_map ι).mp (sep.of_dvd d),split.of_dvd sep.ne_zero d⟩

end

lemma large_fixed {F : Type*} [NormedField F] [MulSemiringAction G F]
    (h : ∀ x : F, IsLocallyConstant (fun g : G => g • x))
    (iso : ∀ (g : G) (x : F), ‖g • x‖ = ‖x‖) {x : F} (hx : 1 < ‖x‖) :
    ∃ y : FixedPoints.subfield G F, 1 < ‖y.val‖ := by
  let : Fintype (orbit G x) := (h x).range_finite.fintype
  refine ⟨⟨∏ y : orbit G x, y.val,fun g => ?_⟩,?_⟩
  · rw [← MulDistribMulAction.toMonoidHom_apply,map_prod]
    exact Fintype.prod_equiv (toPerm g) _ _ fun _ => rfl
  · dsimp
    rw [norm_prod]
    have val (y : orbit G x) : ‖y.val‖ = ‖x‖ := by
      obtain ⟨_,g,rfl⟩ := y
      exact iso g x
    have : Nonempty (orbit G x) := ⟨x,mem_orbit_self _⟩
    simp only [val, Finset.prod_const, Finset.card_univ]
    exact one_lt_pow₀ hx Fintype.card_pos.ne'

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Recognition.Lantern
