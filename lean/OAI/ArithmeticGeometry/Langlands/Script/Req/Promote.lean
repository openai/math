module

public import OAI.ArithmeticGeometry.Langlands.Script.Request
public import OAI.ArithmeticGeometry.Langlands.Script.Generic.TPAPI

/-!
# Promotion to finite witness via generic displacement
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Script

open NumberTheory.Langlands

open ED ED.Torsion ED.Code Generic Filter
open scoped Ac Scalar

variable [Division] [TorsionData] {d : Type} [Fintype d]
variable {C : Ac.{0}} [Abel C] [Scalar C] [Measured C] [Tensor C]
variable {L : Type} {ar : L → Type} [∀ l, Finite (ar l)]
variable {J : Type} [Fintype J] {T : Type} {Y : C}
variable (R : Req ar J) (g : Param d → Pal ar Y)
variable (p : J → Sb Y) (u : T → Sb Y) (q : T → J → Sb Y)

def Req.dem : Demand d Y J T where
  support := p
  sol c := R.sol (g c) p
  carried _ j _v h := Mor.mem_pull.mpr ((R.mem_sol.mp h).1 j)
  input := u
  dst := q
  goal t c := R.sol (g c) (q t)

theorem Req.eventually_ok [TensorMeasured C] [TensorScalar C] [AllLengths C]
    [Finite T] [Phases] (results : Generic.Results) (pos : 0 < len C Y)
    {l : Ultrafilter (Param d)} (uni : Uni l)
    (cut : Cut (fun c => R.sol (g c) p))
    (samples : (R.dem g p u q).Samples) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ c in (l : Filter _), R.Ok (g c) p u q ε := by
  let A := R.dem g p u q
  have h : ∀ᶠ c in (l : Filter _), ∀ j, ε ≤ R.score (g c) p j → A.Live l j := by
    rw [eventually_all]
    intro j
    by_cases t : ∀ᶠ c in (l : Filter _), ε ≤ R.score (g c) p j
    · exact Eventually.of_forall fun _ _ => ⟨ε,hε,t⟩
    · rw [← Ultrafilter.eventually_not] at t
      exact t.mono fun _ h h' => False.elim (h h')
  filter_upwards [results.witness pos A l uni cut samples ε hε,h] with c hc hc'
  obtain ⟨Z,M,m,comm,k,w⟩ := hc
  exact ⟨Z,M,m,comm,fun j h => k j (hc' j h),w⟩

end OAI.ArithmeticGeometry.Langlands.Script
