module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LCQBasic

/-!
# Change of algebra for locally constant scalars
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open PrimeSpectrum

variable {R S : Type} [CommRing R] [CommRing S]

theorem Reals.norm_map_of_injective {f : R →+* S} (hf : Function.Injective f)
    (a : Reals R) : ‖map f a‖ = ‖a‖ := by
  refine le_antisymm (norm_map_le f a) ((a.norm_le (norm_nonneg _)).mpr fun x => ?_)
  have hd : DenseRange (comap f) := by
    rw [denseRange_comap_iff_ker_le_nilRadical, (RingHom.injective_iff_ker_eq_bot _).mp hf]
    exact bot_le
  exact hd.induction_on x (isClosed_le a.continuous.norm continuous_const)
    (fun y => (map f a).norm_coe_le_norm y)

theorem Reals.map_injective {f : R →+* S} (hf : Function.Injective f) :
    Function.Injective (map f) := by
  intro a b h
  rw [← sub_eq_zero, ← norm_eq_zero, ← norm_map_of_injective hf, map_sub, h, sub_self, norm_zero]

namespace LCQ

theorem norm_map_of_injective {f : R →+* S} (hf : Function.Injective f)
    (a : LCQ R) : ‖map f a‖ = ‖a‖ :=
  Reals.norm_map_of_injective hf (toReal a)

theorem map_injective {f : R →+* S} (hf : Function.Injective f) :
    Function.Injective (map f) := by
  intro a b h
  exact toReal_injective (Reals.map_injective hf (congrArg toReal h))

theorem finite_supp (a : LCQ R) :
    ∃ s : Set R, s.Finite ∧ ∀ {S : Type} [CommRing S] (f : S →+* R),
      Function.Injective f → s ⊆ Set.range f → ∃ b, map f b = a := by
  classical
  let := a.range_finite.fintype
  choose e he hue using fun i : Set.range a =>
    PrimeSpectrum.isClopen_iff.mp (a.isLocallyConstant.isClopen_fiber i)
  refine ⟨_, Set.finite_range e, ?_⟩
  intro S _ f hf hf'
  choose d hd using fun i => hf' (Set.mem_range_self (f := e) i)
  have cl (i) : IsClopen (basicOpen (d i) : Set (PrimeSpectrum S)) :=
    PrimeSpectrum.isClopen_iff.mpr ⟨_, hf (by rw [map_mul, hd]; exact he i), rfl⟩
  let b (i : Set.range a) : LCQ S := (LocallyConstant.const _ (i : ℚ)).indicator (cl i)
  refine ⟨∑ i, b i, ?_⟩
  ext x
  rw [map_apply, sum_apply]
  let j : Set.range a := ⟨a x, Set.mem_range_self x⟩
  have eq (i) : comap f x ∈ basicOpen (d i) ↔ i = j := by
    change x ∈ (basicOpen (f (d i)) : Set (PrimeSpectrum R)) ↔ _
    rw [hd, ← hue]
    change j.val = i.val ↔ _
    exact eq_comm.trans Subtype.val_inj
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · exact LocallyConstant.indicator_of_mem _ _ ((eq _).mpr rfl)
  · intro i _ h
    exact LocallyConstant.indicator_of_notMem _ _ ((eq _).not.mpr h)

end LCQ

end OAI.NumberTheory.Langlands.FundamentalCurve
