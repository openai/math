module

public import OAI.AlgebraicGeometry.ZilberPink.Jet.Field.Error
public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.LocalSteps
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.TierScales
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Field

/-!
# PacketSteps and pricing at fine returns
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jet

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Grid
open Nonstandard Period Matrix
open scoped Matrix.Norms.Elementwise
namespace FieldMotion
open Availability IntermediateField
open MumfordTate HodgeBounds

/-- Price at the coordinates of a fulfilled small request. -/
lemma stamp {i I : Type} [Finite i] {H : Hall} {cc : i → H.A} {R : Set H.Mark}
    {k η : ℝ} (hk : 0 < k) {o : Request H I}
    (small : ↑(Nat.card o.dart.I) ≤ k ^ (η / 2))
    {b : SchwarzBounds.MarkedOrbitBranch H I}
    (t : ReturnEstimates.Fulfill cc R (ReturnEstimates.finePrice k η) o.dart o.tag o.home b) :
    b.leaf.δ⁻¹ ≤ k ^ (1 - η / 2) ∧ ∀ j,
      H.loc b.x (cc j) ∈ qbar ∧
      b.leaf.δ⁻¹ * Arith.height (H.loc b.x (cc j)) ≤ k ^ (1 - η / 2) := by
  -- descend-height move as in ReturnEstimates.Projection and MumfordTate (Lake)
  let y (j : i) : b.leaf.D := ⟨_,b.mem (cc j)⟩
  let incl := algebraMap b.leaf.D ℂ
  have p := b.leaf.pos
  have c : 1 + Arith.affineHeight y ≤ b.leaf.δ * k ^ (1 - η / 2) := by
    rw [← Arith.affineHeight_map incl,
      show 1 - η / 2 = η / 2 + (1 - η) by ring, Real.rpow_add hk,
      ← _root_.mul_assoc, mul_comm b.leaf.δ]
    exact le_trans t.cost (by gcongr)
  refine ⟨?_,?_⟩
  · rw [inv_eq_one_div,div_le_iff₀ p,mul_comm]
    exact (le_add_of_nonneg_right (Arith.affineHeight_nonneg _)).trans c
  · intro j
    rw [b.loc_x,inv_mul_le_iff₀ p]
    refine ⟨b.mem_closure _, le_trans ?_ c⟩
    change Arith.height (incl (y j)) ≤ _
    rw [Arith.height_map]
    exact (Arith.height_le_affineHeight (Set.finite_range y) j).trans
      (le_add_of_nonneg_left zero_le_one)

section
variable [M : World] [Arith M] {i I : Ix} {H : Hall'}

abbrev stop (b : PacketSteps H I) : Mark H :=
  ☆b.x
abbrev play (b : PacketSteps H I) (j) (p : CardAt (register b) j) : Mark H :=
  ☆(b.plays p)

abbrev ReturnPath (k η : ★ ℝ) (cc : Chart i H) (R : Part H)
    (o : Ask H I) (b : PacketSteps H I) :=
  ☆(ReturnEstimates.Fulfill cc R (ReturnEstimates.finePrice k η) o.dart o.tag o.home b)

abbrev fee (η : ★ ℝ) := st (1 - η / 2)

end

lemma fee_ok [M : World] [Arith M] {η : ★ ℝ} (l : Limited η) (p : 0 < st η) :
    0 < st (η/2) ∧ Limited (1-η/2) ∧ fee η < 1 := by
  have two : ¬ Tiny (2 : ★ ℝ) := not_tiny_of_st_ne_zero (by rw [st_ofNat]; norm_num)
  have d : 0 < st (η/2) := by rw [l.st_div two,st_ofNat]; positivity
  exact ⟨d, Limited.one.sub (l.div two), by
    rw [fee,Limited.one.st_sub (l.div two),st_one]; exact sub_lt_self _ d⟩

lemma purse : ∀ᵂ M, ∀ {X : InternalSystem} {H : Hall'} {F} {f : Pass' H X} {u k y P} {i : Ix}
    {x : ReturnEstimates.Space i} {η ε cc R}, SeedControl F f u k y P x η ε cc R →
    ∀ {I : Ix} {o : Ask H I} {b}, Allows k (η/2) o → ReturnPath k η cc R o b →
    ∀ {A : Set (★ ℂ)},
      A ⊆ (ReturnEstimates.tinyField u : Set (★ ℂ)) ∪ Set.range (ReturnEstimates.atIdx (read cc (stop b))) →
      FieldBounds (register b) k (fee η) A := by
  eventually M =>
  intro X H F f u k y P i x η ε cc R s I o b small tour A sub
  have hx := s.huge.pos
  have w := (fee_ok s.fraction.1 s.fraction.2.1).2.1.cost_rpow s.huge
  have inv : Cost k (fee η) (☆((⬡(register b)).δ))⁻¹ := by
    apply w.of_le
    transfer [hx,small,tour]
    exact (stamp hx small tour).1
  refine ⟨?_,inv,?_⟩
  · have a := s.complex
    transfer [a]
    exact fun i p => b.fixes p.has ⟨_,a⟩
  intro z hz
  rcases sub hz with r | ⟨j,rfl⟩
  · have := ‡ReturnEstimates.book
    have low := ReturnEstimates.TinyCost.low ((‡ReturnEstimates.tinyField_mem s.scale).mp r) s.scale
    have t := Subpower.trans low.height (Poly.self.of_le s.large) s.scale.nonneg s.huge
    have bill := inv.mul t.cost (by transfer; exact inv_nonneg.mpr b.leaf.pos.le) s.huge
    rw [add_zero] at bill
    exact ⟨low.alg,bill⟩
  · constructor
    · transfer
      change (H.loc b.x) (cc j) ∈ qbar
      rw [b.loc_x]
      exact b.mem_closure _
    apply w.of_le
    transfer [hx,small,tour]
    exact ((stamp hx small tour).2 j).2

lemma ride_routes : ∀ᵂ M, ∀ [TwoAdic M]
    {i : Ix} {H : Hall'} {cc : Chart i H} {k η R} {I : Ix} {o : Ask H I} {b},
    ReturnPath k η cc R o b →
    ∀ {X : InternalSystem}, ☆(X.X.Good) →
    ∀ (f : Pass' H X) (e : ★ TensorExpr) [Finite (IxOf X e)]
      j (p : CardAt (register b) j), ∃ g, Routes o j g ∧
        jumpMove X e (MumfordTate.ride X f b j p) = rider f g e := by
  eventually M =>
  intro _ i H cc k η R I o b t X good f e _ j p
  refine ⟨☆(b.jump p), ?_,?_⟩
  · transfer [t]; exact t.hits p
  unfold jumpMove rider
  congr 1
  transfer [good]
  exact toHop_move good f e b p

end FieldMotion
end OAI.AlgebraicGeometry.ZilberPink.Jet
