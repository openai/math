module

public import OAI.NumberTheory.BSD.C07.Separator.TrialSpec
public import OAI.NumberTheory.BSD.C07.Separator.Spec
public import OAI.NumberTheory.BSD.C07.Profile.Generic
public import OAI.NumberTheory.BSD.C04.Slot.API
import OAI.NumberTheory.BSD.C07.Separator.Capture
import OAI.NumberTheory.BSD.C07.Profile.Rename
import OAI.NumberTheory.BSD.C14.Dual.Sat

/-!
# Separators after demotion

Demotion removes a left coset representative from the phase, also allowing
global conjugation. Gates for the coset variable ensure the covector
events have cost controlled by total mass.
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Separator
open scoped Quaternion RealInnerProductSpace HeckeWeil.AR.DualLen

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes}
    {x : RDiag A pr} {V : PlaceEnv A pr} {M : Masks x ⊤}

private theorem raw [SlotAPI] (hx : x.Pre V) (hf : M.Feeds) :
    Receives M := by
  obtain ⟨K,hK,hf⟩ := hf
  refine ⟨K,hK,fun B => ?_⟩
  obtain ⟨C,O,hu,hb,hs,hi⟩ := hf B
  refine ⟨C,O,fun p => (O.z p).g,hb,hs,hi,
    fun v hv => ⟨fun _ => v,measurable_const,fun _ => hv,
      hu.coe_z.mono (fun _ he => by rw [he]),fun s _ => ?_⟩⟩
  by_cases h : v ∈ s
  · rw [Set.preimage_const_of_mem h]
    exact ⟨⊤, O.D.represents_top, by simp⟩
  · rw [Set.preimage_const_of_notMem h]
    refine ⟨⊥, O.D.represents_bot, ?_⟩
    simpa using hx.slot_cost_nonneg (le_refl B.m) ⊤

private def cov (q : UQuat) (v : ℍ) (a : UQuat) : ℍ :=
  star ((q : ℍ) * a) * (v * q)

private theorem dot (q : UQuat) (v : ℍ) (a γ : UQuat) :
    ⟪cov q v a, (γ : ℍ)⟫ = ⟪v, ((q * (a * γ) * q⁻¹ : UQuat) : ℍ)⟫ := by
  have comm (x y : ℍ) : (x * y).re = (y * x).re := by simp [mul_comm]
  rw [Quaternion.inner_def, Quaternion.inner_def, cov, mul_assoc, comm]
  simp only [UQuat.coe_mul, UQuat.coe_inv, UQuat.inv_eq_star, star_mul, star_star,
    mul_assoc]

private theorem demoted [A.Ambient] [SlotAPI] [Masks.CosetAPI]
    (hx : x.Full V) {R : Rot V ⊤} (hm : M.Candidate R) (hfeed : M.Feeds)
    (H : PhaseGroup) (hmem : ∀ p e, (R.h p e : UQuat) ∈ H)
    (q : UQuat) (G : PhaseGroup) (f : (⊤ : PhaseGroup) → G) (hf : Measurable f)
    (he : ∀ γ, (f γ : UQuat) = q * (H.demote γ : UQuat) * q⁻¹) :
    Receives (M.map f hf) := by
  obtain ⟨K,hK,hfeed⟩ := hfeed
  refine ⟨K,hK,fun B => ?_⟩
  obtain ⟨C,O,hu,hb,hs,hi⟩ := hfeed B
  refine ⟨C,O,fun p => f (O.z p).g,hb,?_,hi,?_⟩
  · intro s h
    rw [Masks.mask_map _ _ _ _ _ h]
    exact hs _ (h.preimage (Z.measurable_remap hf))
  intro v hv
  have mc : Continuous (cov q v) := by unfold cov; fun_prop
  refine ⟨fun p => cov q v (H.factor (O.z p).g),
    mc.measurable.comp (H.measurable_factor.comp (by fun_prop)),
    fun p => by simpa [cov] using hv, ?_, ?_⟩
  · filter_upwards [hu.coe_z] with p hp
    rw [← hp, he, dot, PhaseGroup.coe_demote]
  · intro s h
    have h' := h.preimage mc.measurable
    obtain ⟨g,hg⟩ := hm.gate hx H hmem h'
    refine ⟨_, hs _ ((h'.preimage H.measurable_factor).preimage Z.continuous_g.measurable), ?_⟩
    have hc := hm.pre.cost_ker_le_mass hm.pre B g
    rw [hg, Label.proj, Cell.ker_proj] at hc
    exact hc

public theorem separatorAPI [SlotAPI] [Masks.GenericAPI] [Masks.CosetAPI] :
    Masks.SeparatorAPI where
  separator h hx hr hfeed := by
    have hc : _ := (raw h.pre hfeed).sep h.toBase hr
    have hc := (⟨h,hc⟩ : Masks.Candidate _ _)
    exact ⟨hc,fun H hmem q G f hf he =>
      (demoted hx hc hfeed H hmem q G f hf he).sep (h.toBase.map f hf) hr⟩

end OAI.NumberTheory.BSD.C07.Separator
