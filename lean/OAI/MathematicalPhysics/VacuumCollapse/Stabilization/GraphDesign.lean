module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Network
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.HbDesign
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced

/-!
# Optical prescriptions

We use a plain design for the network circuit and also for the empty
circuit in the reversed pass. No writes. Link mismatch jets are zero;
gate normals are distinct octahedral directions with unit spatial
magnitude.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Code SmoothBranching.Hb Set

def emptyCircuit : Circuit where
  gates := ∅
  wires := ∅
  bodyLen _ := 0
  tailLen _ := 0
  shortcuts := 0

namespace Plain
open SmoothBranching

def assign : Option (Fin 4) ↪ Fin 3 × Bool :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by simp))

def normal (i : Fin 3 × Bool) : V 4 :=
  tx 1 (Pi.single i.1 (if i.2 then 1 else -1))

theorem null (i) : PastNull (normal i) := by
  refine ⟨show (0:ℝ) < 1 from zero_lt_one, ?_⟩
  rw [normal, bil_eta_tx, single_dotProduct, Pi.single_eq_same]
  split <;> norm_num

theorem sep {i j} (h : i ≠ j) : bil (eta 4) (normal i) (normal j) < 0 := by
  rw [normal, normal, bil_eta_tx, single_dotProduct]
  by_cases e : i.1 = j.1
  · have e' : i.2 ≠ j.2 := fun h' => h (Prod.ext e h')
    rw [e, Pi.single_eq_same]
    cases hi : i.2 <;> cases hj : j.2 <;>
      first | exact (e' (hi.trans hj.symm)).elim | norm_num
  · rw [Pi.single_eq_of_ne e, mul_zero]; norm_num

end Plain

def plainDesign (Λ : ℝ) (J : ℕ) : Design where
  J := J
  rate _ := Λ
  gap := Λ / 200
  phase _ i := Plain.normal (Plain.assign i)
  order _ := 0
  target _ := 0

variable {Λ : ℝ} {J : ℕ}

private theorem plainGood {c : Circuit} (hΛ : 0 < Λ) (hJ : 2 ≤ J) (hc : c.Valid)
    (hg : (c.gates : Set Gate).Subsingleton) (hw : c.writes = ∅) :
    (plainDesign Λ J).Good c Λ where
  valid := hc
  J := hJ
  rate _ _ := ⟨le_rfl, le_mul_of_one_le_left hΛ.le (by norm_num)⟩
  gap := ⟨div_pos hΛ (by norm_num), div_lt_div_of_pos_left hΛ (by norm_num) (by norm_num)⟩
  order := hg.injOn _
  null _ _ i _ := Plain.null (Plain.assign i)
  sep _ _ _ _ _ _ h := Plain.sep (Plain.assign.injective.ne h)
  write := by rw [hw]; simp
  target _ _ := ⟨contDiff_const, rfl, congrFun fderiv_zero _⟩

theorem Network.no_writes (G : Network) : G.circuit.writes = ∅ := by
  simp [Circuit.writes, Network.circuit, Network.gate]

theorem Network.circuit_good (G : Network) (hΛ : 0 < Λ) (hJ : 2 ≤ J) :
    (plainDesign Λ J).Good G.circuit Λ :=
  plainGood hΛ hJ G.valid (by simp [Network.circuit]) G.no_writes

theorem emptyCircuit_good (hΛ : 0 < Λ) (hJ : 2 ≤ J) :
    (plainDesign Λ J).Good emptyCircuit Λ :=
  plainGood hΛ hJ
    (by constructor <;> simp [emptyCircuit, Circuit.emitters, Circuit.terms])
    (by simp [emptyCircuit])
    (by simp [emptyCircuit, Circuit.writes])

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization
