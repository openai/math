module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.BiAPI
import OAI.NumberTheory.Transcendence.MixedTate.AV.BaseChange

/-!
# Spreading duality in equal positive characteristic
-/

public section

open CategoryTheory _root_.AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

lemma DualPair.base {S T : Scheme.{0}} {A D : AGp S} {P : Bi A D}
    (h : DualPair A D P)
    {u : T ⟶ S} {A' D' : AGp T} (a : Cart u A' A) (d : Cart u D' D) :
    DualPair A' D' (P.base a d) where
  left := h.left.of_cart a
  right := h.right.of_cart d
  bi := h.bi.base a d
  fiber b c := by
    rw [← Bi.base_comp]
    exact h.fiber _ _

/-- A pair that's dual on one fiber is dual near it. -/
class PairSpreadTheory : Prop where
  spread {S : Scheme.{0}} [IsLocallyNoetherian S]
    (p : ℕ) (hp : p.Prime) (hz : (p : Γ(S, ⊤)) = 0)
    {A D : AGp S} {P : Bi A D} (hA : A.AbVar) (hD : D.AbVar) (h : IsBi A D P)
    {k : Type} [Field k] {u : Sp k ⟶ S}
    {A' D' : AGp (Sp k)} (a : Cart u A' A) (d : Cart u D' D)
    (h' : IsDual A' D' (P.base a d)) :
    ∃ U : S.Opens, (∀ x, u x ∈ U) ∧
      ∀ {T : Scheme} (v : T ⟶ S), (∀ x, v x ∈ U) →
        ∀ {A'' D'' : AGp T} (b : Cart v A'' A) (c : Cart v D'' D),
          DualPair A'' D'' (P.base b c)

end OAI.NumberTheory.Transcendence.AGp
