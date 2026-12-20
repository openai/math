module

public import OAI.NumberTheory.BSD.C07.Profile.Raw
public import OAI.NumberTheory.BSD.C08.Kernel
public import OAI.NumberTheory.BSD.C03.Slope.Conv

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BSD

class RawCrossing : Prop where
  /-- Vanishing at low band implies vanishing at high band (at an evaluation,
  with alignment), on a short duration. -/
  low_high {A : AC} [A.Tensor] [A.Ambient] {pr : Set Nat.Primes}
      {V : PlaceEnv A pr} {x : RDiag A pr} {G : PhaseGroup} {R : Rot V G} {M : Masks x G}
      (h : M.Raw R) (p : pr) (e : (V.place p).Eval) (D w : ℝ)
      (I : Band) (U : Set (Z G)) (hm : MeasurableSet U) (hU : U ⊆ I.zone G)
      {a t : ℝ} (ht : 0 < t) (ha : 0 < a)
      (hD : 0 ≤ D) (hd : D ≤ primeMass p * I.lower * (t - a)) :
      e.slice.gap
        (M.actualKer (V.place p) D w ((Profile.box U t).tr (R.α p e)⁻¹))
        (M.actualKer (V.place p) D w (Profile.box U a)) = 0

class RawApprox : Prop where
  /-- Uniform shaving approximation with good kernel. -/
  cheap_shave {A : AC} [A.Tensor] [A.Ambient] {pr : Set Nat.Primes}
      {V : PlaceEnv A pr} {x : RDiag A pr} {G : PhaseGroup} {R : Rot V G} {M : Masks x G}
      (h : M.Candidate R) {P : Profile G} (hc : Continuous P)
      {w ε : ℝ} (hw : 0 < w) (hε : 0 < ε) :
      ∃ Q : Profile G, Q ≤ P ∧ (∀ z, P z ≤ Q z + ε) ∧ (x.tape w).Good (M.tapeKer w Q)

class ActualCrossing : Prop where
  actual_cross {A : AC} [A.Tensor] [A.Ambient] {pr : Set Nat.Primes}
      {V : PlaceEnv A pr} {x : RDiag A pr} {G : PhaseGroup} {R : Rot V G} {M : Masks x G}
      (h : M.Good R)
      (p : pr) (e : (V.place p).Eval) (w : ℝ) (P Q S : Profile G)
      {B D : ℝ} (hD : 0 ≤ D) (hDB : D ≤ B)
      (hc : ∀ z, 0 < S z →
        primeMass p * z.freq * (P z + Q z) ≤ B ∧
        D ≤ primeMass p * z.freq * (P z + Q z - S z)) :
      e.slice.gap
        (((V.place p).shorter hDB (x.tape w).obj).map
          (M.actualKer (V.place p) B w P ⊓ M.actualKer (V.place p) B w (Q.tr (R.α p e)⁻¹)))
        (M.actualKer (V.place p) D w S ⊓ M.actualKer (V.place p) D w (S.tr (R.α p e)⁻¹)) = 0

namespace Masks

variable {A : AC} {pr : Set Nat.Primes} {x : RDiag A pr} {G : PhaseGroup}

/-- Kernel associated to masks. -/
@[implicit_reducible]
def kernel (M : Masks x G) : Kernel A G := ⟨x.tape, M.tapeKer, x.rho⟩

theorem kernel_tape (M : Masks x G) : M.kernel.tape = x.tape := rfl
theorem kernel_K (M : Masks x G) (w : ℝ) (P : Profile G) :
    M.kernel.K w P = M.tapeKer w P := rfl
theorem kernel_rho (M : Masks x G) : M.kernel.rho = x.rho := rfl

end Masks

class MasksKernel : Prop where
  /-- Masks satisfying alignment, separation, etc., with equidistribution
  and positive multiplier, give an input to the kernel theorem. -/
  kernel {A : AC} [A.Tensor] [A.Ambient] {pr : Set Nat.Primes}
      {V : PlaceEnv A pr} {x : RDiag A pr} {G : PhaseGroup} {R : Rot V G} {M : Masks x G}
      (h : M.Good R) (hp : 0 < x.rho) : M.kernel.Good R

namespace Masks.Raw
export RawCrossing (low_high)
end Masks.Raw

namespace Masks.Candidate
export RawApprox (cheap_shave)
end Masks.Candidate

namespace Masks.Good
export ActualCrossing (actual_cross)
export MasksKernel (kernel)
end Masks.Good

end OAI.NumberTheory.BSD
