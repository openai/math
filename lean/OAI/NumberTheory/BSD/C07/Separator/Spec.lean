module

public import OAI.NumberTheory.BSD.C07.Profile.Raw
public import OAI.NumberTheory.BSD.C07.Haar.Spec
public import OAI.NumberTheory.BSD.C07.Separator.Factor
public import OAI.NumberTheory.BSD.Prob.Label.Proj
public import OAI.NumberTheory.BSD.C03.Slope.Conv

/-!
# Propagation and coset rigidity for phase masks
-/

public section

namespace OAI.NumberTheory.BSD.Masks
open HeckeWeil.AR Filter

class PropagationAPI : Prop where
  propagation {A : AC} [A.Tensor] [A.Ambient] {pr : Set Nat.Primes}
    {x : RDiag A pr} {V : PlaceEnv A pr}
    {G : PhaseGroup} {M : Masks x G} {R : Rot V G}
    (h : M.Candidate R) :
    R.law.Propagation (fun w P => len (M.tapeKer w P))

class CosetAPI : Prop where
  gate {A : AC} [A.Tensor] [A.Ambient] {pr : Set Nat.Primes}
    {x : RDiag A pr} {V : PlaceEnv A pr}
    {M : Masks x ⊤} {R : Rot V ⊤}
    (h : M.Candidate R) (hx : x.Full V)
    (H : PhaseGroup) (hmem : ∀ p e, (R.h p e : UQuat) ∈ H)
    {s} (hs : MeasurableSet s) :
    ∃ f : x ⟶ᴰ x, ∀ B w, (f.slot B w).fiber =
      (M.label B w).proj (Z.g ⁻¹' (H.factor ⁻¹' s))
  mem_of_cosetPNT {A : AC} [A.Tensor] [A.Ambient] {pr : Set Nat.Primes}
    {x : RDiag A pr} {V : PlaceEnv A pr}
    {G : PhaseGroup} {M : Masks x G} {R : Rot V G}
    (h : M.Candidate R) (hx : x.Full V) (hr : 0 < x.rho)
    (l : Ultrafilter ℝ) (hl : (l : Filter ℝ) ≤ atTop)
    (H : ClosedSubgroup G) (hpnt : R.law.CosetPNT l H) :
    ∀ p e, R.h p e ∈ H

namespace Candidate
export PropagationAPI (propagation)
export CosetAPI (gate mem_of_cosetPNT)
end Candidate
end OAI.NumberTheory.BSD.Masks
