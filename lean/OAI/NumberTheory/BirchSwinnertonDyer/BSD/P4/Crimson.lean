module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.HodgeJet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.JetGal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Springlet.Rays
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Filling.Trace

/-!
# The scalar trace target

Our column test uses the jet of a **full** de Rham vector, over
the thickened residue.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open Common Hodge Disk
open scoped _root_.Matrix

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Column x has jet −p^P b in the upper frame on all intervening legs. -/
def MatRep.Crimson (X : LocalRep p ι) (τ q : ℕ) (b : DR (base p) X.V)
    (P : ℕ) (x : ι → AInf p) : Prop :=
  ∀ i : ℤ, 1 ≤ i → i < q+1 →
    algebraMap (BDRPlus p) (Jet p τ) ∘ legPlus p i ∘ x =
      algebraMap (BDRPlus p) (Jet p τ) ∘ X.jet i (X.frame (q+1)) (-(p.val^P • b))

/-- Column multiplication by a power of z. -/
def Filling.roll (p : Nat.Primes) {ι : Type} (n : ℕ) : (ι → AInf p) →+ (ι → AInf p) :=
  DistribSMul.toAddMonoidHom _ (AInf.z p ^ n)

/-- Probe scalar trace conclusion. -/
def Springlet.Traces {X : LocalRep p ι} (s : Springlet X) (τ q : ℕ) (b : DR (base p) X.V) : Prop :=
  Filling.Trace p (Filling.roll p) (p.val^(q+1)-1)
    (X.tau 1 (q+1)).mulVec (s.Hit (q+1)) (X.Crimson τ q b)

-- Specialization to ordinary residue.
lemma MatRep.Crimson.low {X : LocalRep p ι} {τ q P : ℕ} {b : DR (base p) X.V} {x : ι → AInf p}
    (h : X.Crimson τ q b P x) (pos : 1 ≤ τ) :
    ∀ i : ℤ, 1 ≤ i → i < q+1 →
      legCp p i ∘ x = θCp p ∘ X.jet i (X.frame (q+1)) (-(p.val^P • b)) := by
  intro i lo hi
  funext k
  have : NeZero τ := ⟨by omega⟩
  have e := congrArg Jet.θ (congrFun (h i lo hi) k)
  simp only [Function.comp_apply, Jet.θ_algebraMap] at e
  exact e

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
