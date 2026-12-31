module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TransferAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.ContactPrice
import OAI.NumberTheory.Langlands.ArithmeticIntersections.EnergyProfile
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Focus
import OAI.NumberTheory.Langlands.ArithmeticIntersections.FullBox

/-!
# Consequences of a height law in a phase

The energy of such a law can be taken to be canonical. Focus
profiles from separation supply tiny bumps, hence interpolation.
The regular profiles are exactly the finite-energy ones (tested
after weighting as usual).
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

open scoped ENNReal Topology
open TimeGroup Filter _root_.MeasureTheory
open Arith Profile Set
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {l : t.Label G} {m : PrimeMotion P G}


variable [LengthComplete R.G] [T2Space G] [SecondCountableTopology G]
variable [HaveTapeRank] (v : l.Phase m)
include v

variable {E : (TimeGroup G → ℝ) → ℝ≥0∞}

lemma finite_iff (aff : HasAffineHeight l.source.height E) (f : Profile G) :
    E f.signal ≠ ∞ ↔ l.Regular f := by
  obtain ⟨w,hw⟩ := exists_gt f.mass
  rw [← aff.ne_top_iff hw,v.interpolates.height_ne_top_iff v.label v.tape hw]

lemma tiny_of_affine (aff : HasAffineHeight l.source.height E) :
    HasTinyBumps E := by
  intro U hu
  obtain ⟨D,hd,sub⟩ := exists_mem_nhds_isClosed_subset hu
  obtain ⟨f,r,p⟩ := v.separation.exists_focus v.label v.tape v.interpolates hd zero_lt_one
  refine ⟨f.signal, ?_, ?_, (finite_iff v aff _).mpr r⟩
  · refine (closure_minimal ?_ sub.1).trans sub.2
    intro z hz
    apply (p 1).support
    intro hz'
    exact hz (by rw [signal_apply,hz',mul_zero])
  · refine lt_of_le_of_ne (mass_nonneg _) (fun eq => (p 1).mass_pos.ne ?_)
    have ae := (mass_eq_zero_iff _).mp eq.symm
    symm
    apply (mass_eq_zero_iff _).mpr
    filter_upwards [ae] with z hz
    rwa [signal_apply,Pi.zero_apply,mul_eq_zero,or_iff_right (Real.exp_pos _).ne'] at hz

set_option backward.isDefEq.respectTransparency.types false in
lemma cap_of_affine (aff : HasAffineHeight l.source.height E) :
    HasEnergyCap E := by
  classical
  intro u _
  let S : Set (TimeGroup G) := {z | z.1.toAdd ∈ Icc 0 u}
  have k : IsCompact S := by
    let S' : Set (Multiplicative ℝ) := Multiplicative.ofAdd '' Icc 0 u
    have eq : S = S' ×ˢ univ := by
      ext z
      exact ⟨fun hz => ⟨⟨_,hz,rfl⟩,mem_univ _⟩, fun hz =>
        let ⟨x,hx,h⟩ := hz.1
        show z.1.toAdd ∈ Icc 0 u by rw [← h]; exact hx⟩
    rw [eq]
    exact (isCompact_Icc.image (by fun_prop)).prod isCompact_univ
  let f : Profile G := Profile.strip k.measurableSet k.closure 1
  suffices r : l.Regular f by
    refine lt_of_eq_of_lt (congrArg E (show _ = f.signal.toFun from ?_))
      (lt_top_iff_ne_top.mpr ((finite_iff v aff f).mpr r))
    funext z
    rw [signal_apply]
    simp only [f,coe_strip,indicator,S,mem_ofPred_eq]
    split <;> simp
  refine (v.label.regular_slab v.tape 0 u 1).congr v.label v.tape ?_
  have mp : MeasurePreserving (fun z => z.1.toAdd) (kappa G) volume :=
    preserving_toAdd.comp measurePreserving_fst
  filter_upwards [mp.quasiMeasurePreserving.ae
    (Ioc_ae_eq_Icc (a := 0) (b := u))] with z hz
  change (z.1.toAdd ∈ Ioc 0 u) = (z ∈ S) at hz
  simp only [f,coe_strip,slab,coe_bar,indicator,NNReal.coe_one,max_eq_left zero_le_one]
  exact if_congr ((and_iff_left (mem_univ z.2)).trans (iff_of_eq hz)) rfl rfl

public lemma canonical (law : HasHeightLaw l.source.height E) :
    HasHeightLaw l.source.height l.energy := by
  have he := law.isEnergy (tiny_of_affine v law.affine)
  have h : IsEnergy l.energy ∧ HasAffineHeight l.source.height l.energy :=
    Classical.epsilon_spec (p := fun E => IsEnergy E ∧ HasAffineHeight l.source.height E)
      ⟨E,he,law.affine⟩
  exact ⟨law.lsc,law.recover,h.2,h.1.toSemienergy,fun _ => h.1⟩

public lemma finalize_phase [HaveTapeRow] [R.Excess]
    (h : HasHeightLaw l.source.height l.energy) :
    HasHeightLaw l.source.height l.energy ∧
    IsSpectralEnergy l.energy m.retainedᶜ m.law ∧
    ∀ f : Profile G, l.energy f.signal ≠ ∞ ↔ l.Regular f := by
  have he := h.isEnergy (tiny_of_affine v h.affine)
  refine ⟨h,⟨he,v.motion.sparse,?_,v.mixed_of_energy he h.affine,cap_of_affine v h.affine⟩,
    finite_iff v h.affine⟩
  intro p
  rw [PrimeMotion.law_eq_map _ p (v.motion.measurable p).aemeasurable]
  exact (Measure.isProbabilityMeasure_map_iff
      (v.motion.measurable p).aemeasurable).mpr inferInstance

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label
