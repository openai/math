module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Simultaneous.Simultaneous
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.ComparatorDensity
public import OAI.NumberTheory.BirchSwinnertonDyer.Frobenius

/-!
# Progression/splitting and conditional densities
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Simultaneous
open Common Filter BSDSpec.P8.Simultaneous
open Nat (Primes)
open BSDSpec MeasureTheory

abbrev Gal := GalAbs ℚ

abbrev cyclo (p : Primes) : Subgroup Gal := (cycMod ℚ p.val).ker

theorem fr (q : Primes) : ArithFrob q (ratPlace q).arithFrob :=
  (arithFrob_iff ..).mpr ⟨1, 1, Subgroup.one_mem _, by simp⟩

structure Reads (S : Set Gal) (s : Set Primes) : Prop where
  cl : IsClopen S
  conj : ∀ g, ∀ f ∈ S, g * f * g⁻¹ ∈ S
  oft : ∀ᶠ q in cofinite, (ratPlace q).arithFrob ∈ S ↔ q ∈ s

namespace Reads

variable {S T : Set Gal} {s t : Set Primes}

theorem inter (h : Reads S s) (h' : Reads T t) : Reads (S ∩ T) (s ∩ t) :=
  ⟨h.cl.inter h'.cl, fun g f hf => ⟨h.conj g f hf.1, h'.conj g f hf.2⟩,
    (h.oft.and h'.oft).mono fun _ hp => and_congr hp.1 hp.2⟩

theorem all_conj (h : Reads S s) :
    ∀ᶠ q in cofinite, ∀ g, g * (ratPlace q).arithFrob * g⁻¹ ∈ S ↔ q ∈ s := by
  filter_upwards [h.oft] with q hq g
  rw [← hq]
  exact ⟨fun hg => by simpa [mul_assoc] using h.conj g⁻¹ _ hg, h.conj g _⟩

theorem cheb (h : Reads S s) : IsChebotarev s :=
  isChebotarev_of_clopen h.cl h.all_conj

theorem density (h : Reads S s) [MeasurableSpace Gal] [BorelSpace Gal]
    (μ : Measure Gal) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] :
    HasPrimeDensity s (μ.real S) := hasPrimeDensity_of_clopen μ h.cl h.all_conj

theorem estimate (h : Reads S s) (h' : Reads T t) (hne : S.Nonempty) {c : ℝ}
    (he : ∀ [MeasurableSpace Gal] [BorelSpace Gal] (μ : Measure Gal)
      [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant],
      c * μ.real S ≤ μ.real (S ∩ T)) :
    ∃ d, HasConditionalDensity s t d ∧ c ≤ d ∧ d ≤ 1 := by
  borelize Gal
  let μ : Measure Gal := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  have hp : 0 < μ.real S := ENNReal.toReal_pos (h.cl.isOpen.measure_pos μ hne).ne' (by finiteness)
  refine ⟨μ.real (S ∩ T) / μ.real S, ⟨_, hp, h.density μ, ?_⟩, (le_div_iff₀ hp).mpr (he μ),
    (div_le_one hp).mpr (measureReal_mono Set.inter_subset_left)⟩
  rw [mul_div_cancel₀ _ hp.ne']
  exact (h.inter h').density μ

theorem subgroup (U : Subgroup Gal) (ho : IsOpen (U : Set Gal)) (hn : U.Normal)
    (he : ∀ᶠ q in cofinite, (ratPlace q).arithFrob ∈ U ↔ q ∈ s) :
    Reads U s :=
  ⟨⟨U.isClosed_of_isOpen ho, ho⟩, fun g f hf => hn.conj_mem f hf g, he⟩

end Reads

theorem primes_large (n : ℕ) : ∀ᶠ p : Primes in cofinite, n < p.val :=
  Subtype.val_injective.tendsto_cofinite.eventually
    (by rw [Nat.cofinite_eq_atTop]; exact eventually_gt_atTop _)

theorem reads_progression (p : Primes) : Reads (cyclo p) (progression p) := by
  refine Reads.subgroup _ (cycMod_open_ker _ _) inferInstance ?_
  filter_upwards [primes_large p.val] with q hq
  change cycMod ℚ p.val (ratPlace q).arithFrob = 1 ↔ p.val ∣ q.val - 1
  have hn : ¬(ratPlace q).p.val ∣ p.val := fun hd => hq.not_ge (Nat.le_of_dvd p.prop.pos hd)
  rw [Units.ext_iff, Units.val_one, cycMod_arithFrob (ratPlace q) hn,
    ← ZMod.natCast_eq_zero_iff, Nat.cast_sub q.prop.one_lt.le, Nat.cast_one, sub_eq_zero]
  rfl

open IntermediateField

theorem choose_normal (J : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ J] :
    ∃ U : Subgroup Gal, U ≤ J.fixingSubgroup ∧ IsOpen (U : Set Gal) ∧ U.Normal :=
  ⟨(normalClosure ℚ J _).fixingSubgroup, fixingSubgroup_le J.le_normalClosure,
    fixingSubgroup_isOpen _, inferInstance⟩

theorem splitting (J : IntermediateField ℚ (AlgebraicClosure ℚ))
    (U : Subgroup Gal) (h : U ≤ J.fixingSubgroup) (ho : IsOpen (U : Set Gal)) (hn : U.Normal) :
    ∃ H ≥ J, FiniteDimensional ℚ H ∧ IsGalois ℚ H ∧ Reads U (split H) := by
  let H := fixedField U
  have hu : H.fixingSubgroup = U :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨U, U.isClosed_of_isOpen ho⟩
  have hg := InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois H
  rw [hu] at hg
  refine ⟨H, (le_iff_le U J).mpr h, (hg.mp ⟨ho, hn⟩).1, (hg.mp ⟨ho, hn⟩).2, ?_⟩
  have hr : Reads U {q | (ratPlace q).arithFrob ∈ U} :=
    Reads.subgroup U ho hn (Eventually.of_forall fun _ => Iff.rfl)
  refine Reads.subgroup U ho hn ?_
  filter_upwards [arithFrob_of_clopen hr.cl hr.all_conj] with q hq
  constructor
  · intro hf σ hσ
    have hσ' : σ ∈ H.fixingSubgroup := hu.symm ▸ (hq σ hσ).mpr hf
    exact (H.mem_fixingSubgroup_iff σ).mp hσ'
  · intro hs
    rw [← hu, H.mem_fixingSubgroup_iff]
    exact hs _ (fr q)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Simultaneous
