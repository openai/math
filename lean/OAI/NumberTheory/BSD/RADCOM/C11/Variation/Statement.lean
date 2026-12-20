module
public import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Display
public import OAI.NumberTheory.BSD.RADCOM.C05.FrameBridge.Lane

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Variation
open C11

variable {Λ : Type} {r : ℕ}

def Match.laneData (M : Match (Fin r) Λ) : LaneData Λ r :=
  ⟨M.wt, M.π, true⟩

abbrev PairData.off {β : ℝ} (P : PairData β) : ℝ := ‖P.q false true‖

local notation "ProbeMap" r:arg =>
  ((Fin r → ℝ) × (Fin r → ℝ) →ₗ[ℝ] QCol (Fin r × Bool))

variable (C : Sheet) [C.Tensor] [C.Length] [C.Complete]
  (β : Beta) (P : PairData β.val)

/-- The pair data are realized at one lane of one pair with small variance. -/
def Audit : Prop :=
  ∃ (M : Match Unit Unit) (W : C.Ob) (w : Quat W (Unit × Bool)) (d : w.Display),
    M.Valid ∧ d.Good β P M ∧ ∀ x,
      (∫ z, z^2 ∂((d.one Unit).h x).slope.μ) ≤ P.err * ‖x‖^4

variable {C} {W : C.Ob} {w : Quat W (Fin r × Bool)}

structure Certified [Fintype Λ] (M : Match (Fin r) Λ)
    (d : w.Display) (e : QEuler (Fin r × Bool)) (T : ProbeMap r) : Prop where
  success : d.Success β e
  trace :
    (∑ i, (T (Pi.single i 1, 0)).cov) +
      (∑ i, (T (0, Pi.single i 1)).cov) =
    (2 * P.off * Real.sqrt r)⁻¹ • (1 : HMat (Fin r × Bool))
  lane (l z) : (P.centered M l).quad (T z) = M.laneData.c z l
  error (z u) :
    |e (T z).cov (T u).cov - M.laneData.model β.val z u|
      ≤ (2^18 * P.err / P.off^2) * M.laneData.errorScale z u

/-- Main variation service. -/
def Matcher : Prop :=
  ∀ {C : Sheet} [C.Tensor] [C.Length] [C.Complete]
    {β : Beta} {P : PairData β.val},
    P.Laws → Audit C β P → 0 < P.off →
    ∀ {Λ : Type} [Fintype Λ] {r : ℕ} [Nonempty (Fin r)] {M : Match (Fin r) Λ}
      {W : C.Ob} {w : Quat W (Fin r × Bool)} {d : w.Display},
      M.Valid → d.Good β P M →
      ∃ e T, Certified β P M d e T

end OAI.NumberTheory.BSD.RADCOM.Variation
