module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Quote
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Spot
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Compass

/-!
# High offers via packing
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier

open NumberTheory.Langlands

open ArithmeticIntersections Arith Filter
open scoped Ac _root_.Topology

variable {R : Arith} {V T : R.Bundle}


variable {k : ℕ}

lemma Trip.limit_size (tr : Trip) (y : ℕ → V.Cut) :
    ∃ t, Tendsto (fun i => rk (y i)) tr.u.f (𝓝 t) :=
  ⟨_, put_limit tendsto_const_nhds tendsto_const_nhds
    (.of_forall fun _ => rk_nn _) (.of_forall fun _ => rk_le _)⟩

variable [R.Coherent]

/-- Offer declines against any cheap bidder. -/
def Fair (tr : Trip) (P : PrimePlaces R) (f : Stair V.Cut k) : Prop :=
  ∀ y : ℕ → V.Cut, Cheap tr.u.f y →
    Falling tr.u.f tr.w (fun i => (tr.w i).offer P f (y i))

/-- Uniformly tiny durations. -/
def Trip.Tiny (tr : Trip) : Prop :=
  ∃ a : ℕ → ℝ, (∀ i, 0 < a i) ∧ Tendsto a tr.u.f (𝓝 0) ∧
    ∀ i p, p ∈ (tr.w i).s → (tr.w i).d p ≤ a i

end OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier
