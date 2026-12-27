module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Label
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Privacy.Capacity

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

/-!
# Lengths of labels

Also faithfulness at positive volume, and exact characteristic.

-/

namespace BSD.P2.Realization
open P3.CoeffMod
open scoped ENNReal

variable (R : Realization)

lemma entropy_label (D : R.Rect) (M : ModuleCat ℤ) [Finite M] :
    ((R.label D).obj M).entropy = ENNReal.ofReal (R.vol D * Real.log (Nat.card M)) :=
  (R.field_width D).esize_group _

lemma entropy_coeff (M : ModuleCat ℤ) [Finite M] :
    (R.coeff.obj M).entropy = ENNReal.ofReal (Real.log (Nat.card M)) := by
  rw [coeff, entropy_label, R.vol_base, one_mul]

lemma entropy_Wmod (m : ℕ) [NeZero m] : (R.Wmod m).entropy = ENNReal.ofReal (Real.log m) := by
  have h : Nat.card (cyc m) = m := Nat.card_zmod m
  rw [Wmod, entropy_coeff, h]

open Probe.Stone

lemma labels_bot (D : R.Rect) (M : Type) [AddCommGroup M] [Nontrivial M] :
    R.labels D M = ⊥ ↔ R.vol D = 0 := by
  rw [labels, (R.field_width D).eq_zero_iff,
    ← Privacy.group_le_group (M := M) (le_refl R.q.up), Privacy.group_self, le_bot_iff]

lemma isZero_label (D : R.Rect) (M : ModuleCat ℤ) :
    IsZero ((R.label D).obj M) ↔ R.vol D = 0 ∨ IsZero M := by
  rcases subsingleton_or_nontrivial (M : Type) with h|h
  · have z := ModuleCat.isZero_iff_subsingleton.mpr h
    exact iff_of_true ((R.label D).map_isZero z) (.inr z)
  · have nz : ¬ IsZero M := fun e =>
      not_subsingleton M (ModuleCat.isZero_iff_subsingleton.mp e)
    rw [label_obj, or_iff_left nz, ← R.labels_bot D M]
    constructor
    · intro hz
      rw [← Subobject.mk_arrow (R.labels D M), Subobject.mk_eq_bot_iff_zero]
      exact hz.eq_of_src _ _
    · intro eqn
      rw [eqn]
      exact IsZero.of_mono_eq_zero _ Subobject.bot_arrow

lemma faithful_label (D : R.Rect) (h : R.vol D ≠ 0) : (R.label D).Faithful where
  map_injective {X Y f g} he := by
    rw [← sub_eq_zero, ← (R.label D).map_sub] at he
    rw [← sub_eq_zero]
    generalize f - g = k at *
    have hz : IsZero (image k) := ((R.isZero_label D _).mp
      (IsZero.of_mono_eq_zero ((R.label D).map (image.ι k)) (by
        rw [← cancel_epi ((R.label D).map (factorThruImage k)), ← Functor.map_comp,
          image.fac, he, comp_zero]))).resolve_left h
    rw [← image.fac k, hz.eq_of_src (image.ι k) 0, comp_zero]

instance : R.coeff.Faithful := R.faithful_label .base (by simp)

attribute [-simp] End.one_def End.mul_def

lemma charP_Wmod (m : ℕ) : CharP (End (R.Wmod m)) m where
  cast_eq_zero_iff n := by
    constructor
    · intro he
      rw [← nsmul_one] at he
      have h : n • 𝟙 (cyc m) = 0 :=
        R.coeff.map_injective (by rw [R.coeff.map_nsmul,R.coeff.map_id,R.coeff.map_zero]; exact he)
      have he' := congrArg (fun f : cyc m ⟶ cyc m => f (1 : ZMod m)) h
      rw [nsmul_apply, mul_one] at he'
      exact (ZMod.natCast_eq_zero_iff _ _).mp he'
    · rintro ⟨k,rfl⟩
      rw [Nat.cast_mul,R.Wmod_end_char,zero_mul]

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
