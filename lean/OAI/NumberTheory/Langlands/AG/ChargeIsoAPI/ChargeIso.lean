module

public import OAI.NumberTheory.Langlands.AG.ChowCharge
public import OAI.NumberTheory.Langlands.AG.SmoothModel
public import OAI.NumberTheory.Langlands.AG.InvSystem.AffineLimitDefs

/-!
# Charge isomorphism over smooth spaces
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

open Space

variable (k : Type) [Field k] [ChowBM k] [Biv (Space k)] [ChowCharge k]

/-- The charge map with support over a smooth pure-dimensional
quasi-projective scheme is an isomorphism to bivariant operations.
Similarly for perfections of such schemes.

In the latter statement we assume `PerfectLocal` of the space,
so any smooth model of it induces an isomorphism from the perfection. -/
class ChargeIsoAPI : Prop where
  iso {X Z : Space k} [QP X] {d : ℕ}
      (h : Smooth (toPt X)) (hd : PureDim X d) {i : Z ⟶ X} {s : Set X.Pt}
      (hi : Carries i s) : Function.Bijective (charge i s)
  iso_perf {p : ℕ} [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
      {X Z : Space k} [PerfectLocal p X] {d : ℕ}
      (h : SmoothModel p X d) {i : Z ⟶ X} {s : Set X.Pt}
      (hi : Carries i s) : Function.Bijective (charge i s)
  iso_limit {p : ℕ} [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
      {ι : Type} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
      {S : InvSystem k ι} {X Z : Space k} {π : (i : ι) → X ⟶ S.obj i}
      (h : S.IsAffineLimit π) (pe : ∀ j, PerfectEquiv p (π j))
      (qp : ∀ j, QP (S.obj j)) (sm : ∀ j, Smooth (toPt (S.obj j)))
      {d : ℕ} (hd : ∀ j, PureDim (S.obj j) d)
      {i : Z ⟶ X} {s : Set X.Pt} (hi : Carries i s) :
      Function.Bijective (charge i s)

end OAI.NumberTheory.Langlands.AG
