module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.DifferentialBounds

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# Period costs on a party
-/
open scoped unitInterval
open _root_.Topology Filter Matrix
open OAI.NumberTheory.Transcendence Geo PeriodBounds MarkedSystems
open Transport
open OAI.NumberTheory.Transcendence.Groups (FI)
open HodgeMetric GrowthBounds

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι} {G : Geometry B}

section

local notation "ιQ" => algebraMap ℚ ℂ

variable {q s : GrowthTerm}

-- Copied from Metric.Condition, private
private lemma price_inv : BoundExists fun u => ∀ {r} {n : Type} [DecidableEq n] [Fintype n]
    (A : Matrix n n ℚ), WithinBound r (Fintype.card n) q → WithinBound r A s →
      WithinBound r (A.map ιQ)⁻¹ u := by
  start_ticket
  intro r n _ _ A hc hA
  rw [Matrix.inv_def, Ring.inverse_eq_inv',
    ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← map_inv₀]
  apply WithinBound.mat
  intro i j
  rw [Matrix.smul_apply, smul_eq_mul]
  apply WithinBound.mul (BoundedScalars.rat.run ((WithinBound.det hc hA).inv))
  exact (WithinBound.adjugate hc (WithinBound.mat (A := A.map ιQ)
    (fun i j => BoundedScalars.rat.run (hA.entry i j)))).entry i j

end

namespace FamilyBounds
open Line
variable {n : ℕ → FI} {L : ∀ m, Line G (n m)} {M : G.Choice}
  (h : FamilyBounds M L) {C : Cart G} (P : LoopFamily C)
include h

lemma extensionRankBound : BoundExists fun u => ∀ m,
    WithinBound (bank m) (Fintype.card (n m ⊕ G.Index (n m))) u := by
  start_ticket; intro m
  rw [Fintype.card_sum]
  exact (h.card.pay m).add (h.slots.pay m)

lemma fare_axle_fixed (r : C.MarkedLoop) : BoundExists fun u => ∀ m,
    WithinBound (bank m) ((L m).axle r) u := by
  let s i := h.ext_shifts _ _ (r.arrive i)
  start_ticket; intro m
  have k i := WithinBound.gather (fun j => (s j).bill) i ((s i).pay m)
  apply WithinBound.mat; intro i j
  rw [axle,LoopEquations.matrix,of_apply,Matrix.sub_apply,one_apply]
  exact ((k _).entry _ _).sub (.ite _ .fixed .fixed)

lemma fare_inv : BoundExists fun u => ∀ m x,
    WithinBound (bank m) ((L m).wheel (P.r x))⁻¹ u := by
  let z : P.X := Classical.ofNonempty
  start_ticket; intro m x
  apply price_inv.pay ((L m).axle (P.r x)) (h.extensionRankBound.pay m)
  rw [(L m).axle_const P.travels x z]
  exact (h.fare_axle_fixed (P.r z)).pay m

omit h in
lemma power_tip (t : GrowthTerm) (m x) :
    WithinBound (P.pocket m x) (tip (P.r x) ^ t.eval m) t := by
  change |_| ≤ _
  exact (abs_of_nonneg (pow_nonneg (P.loopScale x).nonneg _)).le

lemma fare_center : BoundExists fun u => ∀ m x (j : G.Index (n m)),
    WithinBound (P.pocket m x) ((h.pages m).center (P.r x) (low j)) u := by
  start_ticket; intro m x j
  have w := (isUnit_iff_isUnit_det _).mp ((h.pages m).wheel_unit (P.controlledGateLaws x))
  rw [← one_mulVec ((h.pages m).center _ _), ← nonsing_inv_mul _ w, ← mulVec_mulVec]
  apply WithinBound.mulVec (P.raise x (h.extensionRankBound.pay m)) (P.raise x ((h.fare_inv P).pay m x))
  apply WithinBound.pi; intro k
  have b : WithinBound (P.pocket m x) (tip (P.r x) ^ P.N) (.const P.N) := by
    simpa only [GrowthTerm.eval] using power_tip P (.const P.N) m x
  exact ((power_tip P (h.fare_diff P).bill m x).mul b).of_norm_le
    ((h.pages m).jingle_bound _ _ (P.modest x) (pow_nonneg (P.loopScale x).nonneg _)
      (fun i t k => ((h.fare_diff P).pay m x j i t k).norm_le) k)

lemma fare : BoundExists fun u => ∀ m x,
    WithinBound (P.pocket m x) ((h.rise m).P ((P.r x).point M)).val u := by
  start_ticket; intro m x
  apply WithinBound.mat; intro i j
  change WithinBound _ (((h.pages m).light ((P.r x).point M)).val.col j i) _
  rw [(h.pages m).light_col,
    ← (h.pages m).spark_base ((h.pages m).track (P.r x) none 0)]
  exact ((h.fare_center P).pay m x j).ap (.inr i)
