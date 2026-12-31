module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Battery
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Echo

/-!
# Tensor power batteries
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters


open Measurements Epoch Cuts
namespace Battery

variable {p : ℕ} [Fact p.Prime] {X : Type} [Finite X]
variable (I : Type) [Finite I] (b : Battery p X)

def chorus : Battery p (I → X) where
  I := I × b.I
  test a := (b.test a.2).pull (fun x => x a.1)
  valid _ := (b.valid _).pull _

lemma holds_chorus (z d) :
    (chorus I b).Holds z d ↔ ∀ i, b.Holds (Measurements.Reading.gather p (fun x => x i) z) d :=
  ⟨fun h i a => h (i,a), fun h a => h a.1 a.2⟩

variable {N : Type} [Nontrivial N] [VerticalSystem] [TestAPI]
variable (c : LocalScene p N) (ap : Apt N)

omit [VerticalSystem] [TestAPI] in
private lemma absorb_family {S : Type} {C : Type*} [CompleteLattice C] (x : C) (a b : S → C)
    (h : ∀ i, x ⊔ a i = x ⊔ b i) : x ⊔ (⨆ i, a i) = x ⊔ ⨆ i, b i := by
  cases isEmpty_or_nonempty S
  · simp
  simpa [iSup_sup_eq] using iSup_congr h

lemma chorus_run (m s w) :
    run c ap m s w (chorus I b) = ⨆ i, (run c ap m s w b).pull (fun x => x i) := by
  have h : run c ap m s w (chorus I b) =
      putHeat c ap (I → X) 0 m ⊔
        ⨆ i, assays c ap m s w (b.pull (fun x => x i)) := by
    rw [run,assays]
    congr 1
    unfold chorus
    exact iSup_prod

  rw [h]
  refine Eq.trans (absorb_family (putHeat c ap (I → X) 0 m)
    (fun i => assays c ap m s w (b.pull (fun x => x i)))  (fun i => (assays c ap m s w b).pull (fun x => x i))
    (fun i => by
      have k := run_pull_aux c ap m s w b (fun x : I → X => x i)
      unfold run at k; exact k)) ?_
  simp only [run,putHeat,State.pull_sup,Scene.pull_record,id_eq,iSup_sup_eq, ← Scene.record_pi_id]


end Battery
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
