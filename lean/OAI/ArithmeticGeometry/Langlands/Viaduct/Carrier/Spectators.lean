module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Locker
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Spot

/-!
# Universal spectator transverse estimate
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier

open NumberTheory.Langlands

open ArithmeticIntersections Arith Filter
open scoped Ac _root_.Topology

variable {R : Arith} {V T : R.Bundle}


class Spectators (R : Arith) : Prop where
  through {V : R.Bundle} : V.Neutral →
    ∀ t : ℝ, 0 ≤ t → t ≤ V.rank →
    ∃ (T : R.Bundle) (c : (V.tensor T).Cut),
      T.Neutral ∧ T.rank = 1 ∧ (V.tensor T).Clear c ∧ slack c = t ∧
      ∀ x, slack (c ⊔ east T x) = t - min (rk x) t

def Manifest.Wise [R.Coherent] (S : Scalar R) (F : Manifest V) : Prop :=
  ∀ T : R.Bundle, T.Neutral → (F.lift T).Permit S

lemma Spectators.load [R.NeutralTensor] [Spectators R]
    (tr : Trip) (hv : V.Neutral) {y : ℕ → V.Cut} (hy : Cheap tr.u.f y)
    {t : ℝ} (ht : Tendsto (fun i => rk (y i)) tr.u.f (𝓝 t)) :
    ∃ (T : R.Bundle) (c : Cargo tr (V.tensor T)),
      T.Neutral ∧ T.rank = 1 ∧ slack c.c = t ∧ c.y = fun i => east T (y i) := by
  obtain ⟨T, c, hn, one, cl, ec, eq⟩ := Spectators.through hv t
    (ge_of_tendsto' ht fun i => rk_nn _) (le_of_tendsto' ht fun i => rk_le _)
  refine ⟨T, ⟨hv.tensor hn, _, hy.east hn, c, cl, ?_, ?_⟩, hn, one, ec, rfl⟩
  · simpa [east_rank, one, ec] using ht
  · simpa [eq] using (ht.min (tendsto_const_nhds (x := t))).const_sub t

end OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier
