module

public import OAI.NumberTheory.BSD.C07.Payload.Trace
public import OAI.NumberTheory.BSD.C07.Separator.Spec
public import OAI.NumberTheory.BSD.C07.Separator.Hereditary
public import OAI.NumberTheory.BSD.C07.Profile.Generic
import OAI.NumberTheory.BSD.C07.Profile.Rename
import OAI.NumberTheory.BSD.C07.Profile.Rigidity

/-!
# Demoting phases to the standard subgroup

Starting with quaternion-valued masks from trials, apply the propagation
theorem and Haar argument. Produces a new rotation and good masks.

This step does not use calibration nor preserve it (yet).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 2

namespace OAI.NumberTheory.BSD.C07

open RankCircuits.EC (Geo)
open scoped Quaternion

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes} {V : PlaceEnv A pr}

/-- A demotion consists of new orientation and subgroup containing
rotations after conjugation. -/
structure Demotion (R : Rot V ⊤) where
  q : UQuat
  G : PhaseGroup
  mem (p e) : q * (R.h p e : UQuat) * q⁻¹ ∈ G

namespace Demotion

variable {R : Rot V ⊤} (d : Demotion R)

def H : PhaseGroup :=
  ⟨d.G.toSubgroup.comap (MulAut.conj d.q).toMonoidHom,
   d.G.isClosed'.preimage ((continuous_const.mul continuous_id).mul continuous_const)⟩

theorem mem_H (p e) : (R.h p e : UQuat) ∈ d.H := d.mem p e

def r : Rot V d.G where
  h p e := ⟨_, d.mem p e⟩
  meas p := ((measurable_const.mul ((R.meas p).subtype_val)).mul measurable_const).subtype_mk

/-- Relabel phase by removing the coset and conjugating. -/
def phase (g : (⊤ : PhaseGroup)) : d.G :=
  ⟨d.q * (d.H.demote g : UQuat) * d.q⁻¹, (d.H.demote g).2⟩

theorem meas : Measurable d.phase :=
  ((measurable_const.mul d.H.measurable_demote.subtype_val).mul measurable_const).subtype_mk

theorem equivariance (p e g) : d.phase (g * R.h p e) = d.phase g * d.r.h p e := by
  apply Subtype.ext
  change (MulAut.conj d.q) _ = (MulAut.conj d.q) _ * (MulAut.conj d.q) _
  rw [← map_mul, d.H.coe_demote_mul g _ (d.mem_H p e)]

variable {E : Geo}

theorem trace (h : R.Trace E) : d.r.Trace E := by
  intro p e
  rw [← h p e]
  exact congrArg (_ * ·) (UQuat.re_conj d.q _)

variable {x : RDiag A pr} {M : Masks x ⊤}

theorem candidate (hc : M.Candidate R) (hs : M.HereditarySep R) :
    (M.map d.phase d.meas).Candidate d.r :=
  ⟨hc.toRaw.map _ _ d.equivariance,
    hs d.H d.mem_H d.q d.G d.phase d.meas (fun _ => rfl)⟩

variable [_root_.OAI.NumberTheory.BSD.C07.Haar] [_root_.OAI.NumberTheory.BSD.Masks.CosetAPI]
  [_root_.OAI.NumberTheory.BSD.Masks.PropagationAPI]
  [_root_.OAI.NumberTheory.BSD.Masks.GenericAPI]

/-- Obtain demotion to standard phase group. -/
theorem exists_standard [A.Ambient] {a : ℕ} (ha : AnalyticInput E a)
    (hx : x.Full V) (hr : 0 < x.rho) (ht : R.Trace E)
    (hc : M.Candidate R) (hs : M.HereditarySep R) :
    ∃ d : Demotion R, d.G.Standard ∧ d.r.EqDist := by
  obtain ⟨q,G,hG,hmem,hgen⟩ := Haar.prepare
    {u : UQuat | ∃ p e, (R.h p e : UQuat) = u}
  let d : Demotion R := ⟨q, G, fun p e => hmem _ ⟨p,e,rfl⟩⟩
  have h := d.candidate hc hs
  have hd : d.r.law.DenseRotation := by
    intro l hl H hH
    apply hgen H
    rintro _ ⟨p,e,rfl⟩
    exact ⟨d.r.h p e, rfl, h.mem_of_cosetPNT hx hr l hl H hH p e⟩
  obtain ⟨hstd,hed⟩ := Haar.classify V.cofinite d.r.law hG hd
    _ ha.second (d.trace ht).ae _ (h.kernelLaw hr) h.propagation
  exact ⟨d,hstd,⟨hed⟩⟩

end Demotion
end OAI.NumberTheory.BSD.C07
