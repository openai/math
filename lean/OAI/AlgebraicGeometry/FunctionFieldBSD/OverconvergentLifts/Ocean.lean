module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.Probes
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerFiltrations.Defs

/-!
# Probe of the full disk
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Tail

open La Depth Crystal

variable (p : ℕ) [Fact p.Prime] (v : Bool)

abbrev sea : Probe p (rGW p) where
  T := Lf p
  S := K (k p)
  s := (ιf p v).comp (cGW p)
  r := (geo p v).r
  ρ := rLf p
  σ := σLf p
  δ := δLf p v
  good := ⟨.of_adicComplete _ _, regular_Lf p⟩
  reduction := reduction_rLf p
  comm := RingHom.ext fun x => congrArg Subtype.val (DFunLike.congr_fun (localProbe p v).comm x)
  frob := frob_σLf p
  rel := δLf_σ p v

abbrev ocean : (localProbe p v).Map (sea p v) where
  φ := full p
  ψ := (lg p).subtype
  s := rfl
  r := rfl
  ρ := rfl
  σ := rfl
  δ _ := rfl

abbrev raw : (baseProbe p).Map (sea p v) :=
  (ocean p v).comp (baseToLocal p v)

abbrev turn : (sea p v).Map (sea p v) where
  φ := φLf p
  ψ := Lmap (φk p)
  s := RingHom.ext fun x => congrArg (full p) (DFunLike.congr_fun (localφ p v).s x)
  r := (geo_φ p v).r
  ρ := RingHom.ext fun x => (semiconj_symm _ (rLf_a p) x).symm
  σ := RingHom.ext (φLf_σ p)
  δ := φLf_δ p v

lemma turn_ocean : (turn p v).comp (ocean p v) = (ocean p v).comp (localφ p v) :=
  Probe.Map.ext rfl

def twist (b : Bool) : (sea p v).Map (sea p v) :=
  Bool.rec (.id _) (turn p v) b

end OAI.AlgebraicGeometry.FunctionFieldBSD.Tail
