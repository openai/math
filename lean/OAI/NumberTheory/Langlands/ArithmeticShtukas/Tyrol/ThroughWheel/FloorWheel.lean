module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bay
import OAI.NumberTheory.Langlands.Buy

/-!
# Minimal criterion

One way to pay through a journey is simply to pay at each step.
So if we can already collect wages for forward movements between
certified stalls, we get a wheel (even the backwards comparisons).
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol

open LatticeModifications Lab Venue Teller Wall
open _root_.CategoryTheory DG

variable {R : Roster} {D : Wall.Shape R} {σ : Type} [Finite σ]

namespace ThroughWheel

variable [OfficeLaw] [BookLaw]
  {Q : Counter D σ}
  {A B : Venue (orthant σ)}
  {X : Stall Q A} {Y : Stall Q B}
  {f : A.C ⟶ B.C} {n : ℕ}

def minimal (Q : Counter D σ) (n : ℕ) : ThroughWheel Q n where
  rel X Y f := ∀ s, Q.dir.Eligible s → f.collect 1 (Y.wage s) = X.wage s
  comp _ _ u r t s h := by rw [(u.charge h).collect_comp_one,t s h,r s h]
  collect _ _ r := r _

lemma inverse (v : Y.Certified n) [IsIso f] (r : (minimal Q n).rel X Y f) :
    (minimal Q n).rel Y X (inv f) := by
  intro s h
  have e := r s h
  rw [← e]
  simpa using (v.charge h).inv_collect f (r := 1) one_ne_zero

lemma spoke [Price.InitialAPI] [SealLaw] (u : X.Certified n) (v : Y.Certified n)
    (e : X.Spoke Y f) : (minimal Q n).rel X Y f :=
  fun _ h => e.collect u v h

lemma height [Price.InitialAPI] [SealLaw] {Z : Stall Q A}
    (u : X.Certified n) (v : Z.Certified n) (e : Z.Spoke X (𝟙 _)) :
    (minimal Q n).rel X Z (𝟙 _) ∧ (minimal Q n).rel Z X (𝟙 _) := by
  have r := spoke v u e
  exact ⟨by simpa using inverse u r, r⟩

lemma step [Price.InitialAPI] [SealLaw] {P : Prop}
    (u : X.Certified n) (v : Y.Certified n) (e : X.Spoke Y f) :
    (minimal Q n).rel X Y f ∧ (P → ∀ [IsIso f], (minimal Q n).rel Y X (inv f)) :=
  let r := spoke u v e
  ⟨r,fun _ _ => inverse v r⟩

end ThroughWheel
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol
