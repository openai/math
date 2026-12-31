module

public import OAI.NumberTheory.Langlands.DelayDef
public import OAI.NumberTheory.Langlands.UFrame.NSABasic

/-!
# A family of delayed prices

Data for forming bounded ultraproducts, with ordinary prices as
an important special case. The two boundedness conditions are
asymmetric: phase bounds must already hold in the base prices,
but masses need only be bounded at the delayed level.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Filter Topology

@[ext] structure DSeries {I : Type*} (U : UFrame I) (C : I → TriCat.{0}) where
  d : ∀ i, DelayedPrice (C i)
  bddK : ∃ k, ∀ᶠ i in U.f, (d i).K ≤ k

namespace DSeries

variable {I : Type*} {U : UFrame I} {C : I → TriCat.{0}} (s : DSeries U C)

def now (U : UFrame I) (C : I → TriCat.{0}) (P : ∀ i, Price (C i)) : DSeries U C where
  d i := (P i).delay
  bddK := ⟨0, Eventually.of_forall fun _ => le_rfl⟩

@[simp] lemma now_d (P : ∀ i, Price (C i)) (i) : (now U C P).d i = (P i).delay := rfl

structure Bulk (X : ∀ i, C i) : Prop where
  band : ∃ a b, ∀ᶠ i in U.f, (s.d i).base.Ioc a b (X i)
  mass : ∃ k, ∀ᶠ i in U.f, (s.d i).mass (X i) ≤ k

def Neg (X : ∀ i, C i) : Prop :=
  Tendsto (fun i => (s.d i).mass (X i)) U.f (𝓝 0)

def mass (X : ∀ i, C i) : ℝ :=
  limUnder U.f fun i => (s.d i).mass (X i)

def Z (X : ∀ i, C i) : ℂ :=
  limUnder U.f fun i => (s.d i).Z (X i)

def r (p : ℝ) (X : ∀ i, C i) : ℝ :=
  limUnder U.f fun i => (s.d i).r p (X i)

end DSeries
end OAI.NumberTheory.Langlands
