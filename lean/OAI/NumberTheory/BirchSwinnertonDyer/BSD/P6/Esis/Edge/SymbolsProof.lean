module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.Audio
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.Family.Mirror
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Bridge

/-!
# Lifting coins to symbols
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge

open CategoryTheory BSD.Common BSD.Plate
open scoped BSD.Common.Analytic Real
open Polar Filter _root_.Topology Topology
open Complex (I)

variable {D t : ℕ} [NeZero D]

lemma Store.wedge (A : Store) {X : QP ℚ} {n : ℕ} {α : Fin n → (X.scene here).Form}
    (h : ∀ i, α i ∈ A.ok X 1) :
    (List.ofFn α).prod ∈ A.ok X n := by
  induction n with
  | zero => simpa using A.one X
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons]
    simpa only [Nat.add_comm 1] using A.mul (h 0) (ih (fun i => h i.succ))

namespace Family

variable {X : QP ℚ} {b : Book D t (X.scene here)}
variable (fam : Family X b) (a : Token D t)

lemma lift_coin (A : Store) :
    ∃ α ∈ A.ok X (t+1), α ∈ fam.minted ∧ aPull fam.enter α = fam.coin a := by
  have ha : fam.stripe a ∈ A.ok fam.mint (t+1) :=
    A.wedge (fun _ => A.unit _ _)
  obtain ⟨β,hβ,he⟩ := A.lift _ _ _ _ fam.hinge ha
  change aPull fam.enter β = fam.coin a at he
  let α := tilt Swirl.sign (fun g => aPull (fam.spin g) β)
  have key : aPull fam.enter α = fam.coin a := by
    unfold α
    rw [map_tilt]
    refine Eq.trans (tilt_congr _ ?_) (tilt_signed _ _)
    intro g
    rw [←aPull_comp, ←twirl_enter, aPull_comp, he, aPull_coin]
  refine ⟨α,tilt_mem _ _ (fun _ => A.pull _ hβ),⟨fun g => ?_,?_⟩,key⟩
  · exact acts_tilt _ (fun g => aPull (fam.spin g)) (fun _ => map_add _)
      (fun g h x => by rw [←aPull_comp, spin_mul]) g β
  · rw [key]
    exact Submodule.subset_span ⟨a,rfl⟩

end Family

theorem symbolsTheorem {X : QP ℚ} {b : Book D t (X.scene here)}
    (A : Store) (hD : 4 ≤ D) (fam : Family X b) :
    HasSymbols b (A.ok X (t+1) ⊓ fam.minted) := by
  intro k R hR
  let a : Token D t := ⟨hD,k,R,hR⟩
  obtain ⟨α,hα,hα',hc⟩ := fam.lift_coin a A
  exact ⟨_, Submodule.smul_mem _ _ ⟨hα,hα'⟩,
    fun M x hx => fam.pull_symbol a A M hx hα hc x.2⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge
