module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.Probe
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentSeries.Local
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentSeries.Basic

/-!
# The probes on global and boundary section rings
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.La

open Crystal

variable (p : ℕ) [Fact p.Prime]

abbrev baseProbe : Probe p (rGW p) where
  T := GW p
  S := G p
  s := .id _
  r := .id _
  ρ := rGW p
  σ := σGW p
  δ := δGW p
  good := ⟨GW.wc p, GW.regular p⟩
  reduction := reduction_rGW p
  comm := rfl
  frob := frob_σGW p
  rel := δGW_σ p

abbrev globalProbe : Probe p (rGW p) where
  T := Gc p
  S := Gg p
  s := cGW p
  r := cG p
  ρ := rGc p
  σ := σGc p
  δ := δGc p
  good := ⟨.of_adicComplete _ _, regular_Gc p⟩
  reduction := reduction_rGc p
  comm := RingHom.ext (rGc_cGW p)
  frob := frob_σGc p
  rel := δGc_σ p

abbrev localProbe (v : Bool) : Probe p (rGW p) where
  T := Lc p
  S := Lg p
  s := (ιc p v).comp (cGW p)
  r := (cL p).comp (ι v)
  ρ := rLc p
  σ := σLc p
  δ := δLc p v
  good := ⟨.of_adicComplete _ _, regular_Lc p⟩
  reduction := reduction_rLc p
  comm := RingHom.ext (by
    intro x
    simp only [RingHom.comp_apply, rLc_ιc, rGc_cGW, cL_ι])
  frob := frob_σLc p
  rel := δLc_σ p v

abbrev baseToGlobal : (baseProbe p).Map (globalProbe p) where
  φ := cGW p
  ψ := cG p
  s := rfl
  r := rfl
  ρ := (globalProbe p).comm.symm
  σ := RingHom.ext (cGW_σ p)
  δ := cGW_δ p

abbrev ιProbe (v : Bool) : (globalProbe p).Map (localProbe p v) where
  φ := ιc p v
  ψ := ιg v
  s := rfl
  r := RingHom.ext fun x => (cL_ι p v x).symm
  ρ := RingHom.ext fun x => (rLc_ιc p v x).symm
  σ := RingHom.ext (ιc_σ p v)
  δ := ιc_δ p v

abbrev baseToLocal (v : Bool) : (baseProbe p).Map (localProbe p v) :=
  (ιProbe p v).comp (baseToGlobal p)

abbrev globalφ : (globalProbe p).Map (globalProbe p) where
  φ := φGc p
  ψ := φG p
  s := RingHom.ext (φGc_cGW p)
  r := RingHom.ext (φG_cG p)
  ρ := RingHom.ext fun x => (rGc_φ p x).symm
  σ := RingHom.ext (φGc_σ p)
  δ := φGc_δ p

abbrev localφ (v : Bool) : (localProbe p v).Map (localProbe p v) where
  φ := φLc p
  ψ := φL p
  s := RingHom.ext (by
    intro x
    change φLc p (ιc p v (cGW p x)) = ιc p v (cGW p x)
    rw [← ιc_φ, φGc_cGW])
  r := RingHom.ext fun x => φL_cL p (ι v x)
  ρ := RingHom.ext fun x => (rLc_φ p x).symm
  σ := RingHom.ext (φLc_σ p)
  δ := φLc_δ p v

lemma ι_φ (v : Bool) :
    (ιProbe p v).comp (globalφ p) = (localφ p v).comp (ιProbe p v) :=
  Probe.Map.ext (RingHom.ext (ιc_φ p v))

end OAI.AlgebraicGeometry.FunctionFieldBSD.La
