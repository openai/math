module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Numeric
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Auction
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CopiesTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotMDS
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Placement

/-!
# Pair data on the raw station
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Bundle

open Set
open scoped Classical Pointwise

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {κ ι : Type} [LinearOrder ι] {K : WordKit}
variable (B : Station G ι K) (σ : κ → ι)
variable (p q : Station.Slice G κ)
local notation "Pot" => Corner.P K (p.w.pair q.w)

def west (x : MP G κ) : Pot :=
  K.cyl (p.w.inl q.w) (B.slot p.level ((p.base + x).mapDomain σ))

def east (y : MP G κ) : Pot :=
  K.cyl (p.w.inr q.w) (B.slot q.level ((q.base + y).mapDomain σ))

def base : Pot := west B σ p q 0 ⊔ east B σ p q 0

/-- Raw numerator after cuts: rectangles, dual rectangles (walls). -/
def calcPoly : CellPair.Poly (MP G κ) → Pot
  | .rect x y => west B σ p q x ⊓ east B σ p q y ⊔ base B σ p q
  | .dual x y => west B σ p q x ⊔ east B σ p q y
  | .sup a b => calcPoly a ⊔ calcPoly b
  | .inf a b => calcPoly a ⊓ calcPoly b

/-- Evaluate a lattice polynomial in the raw station on a pair, using
profiles on κ (mapped along σ). Rank in residual of full box:
subtract base and unnormalize. -/
def law (t : CellPair.Poly (MP G κ)) : ℝ :=
  stationSize p.level * stationSize q.level *
    ((K.sys _).len (calcPoly B σ p q t) - (K.sys _).len (base B σ p q))

/-! Agreement after full stabilization, by amplifying `put`
(cf. `Station.Auction`, here also using meets). -/

private theorem meet {S : RankPP Mat} (L : Finset Key) (x y : S.pred Mat.one) :
    Cut.copies L (x ⊓ y) = Cut.copies L x ⊓ Cut.copies L y := by
  have mono : Monotone (Cut.copies (S := S.toPP) L) := by
    intro _ _ h
    rw [← sup_eq_right, ← Cut.copies_sup, sup_eq_right.mpr h]
  refine Cut.eq_of_le_of_rk_ge (le_inf (mono inf_le_left) (mono inf_le_right)) ?_
  apply le_of_eq
  refine add_left_cancel ((Cut.rk_sup_add_rk_inf ..).trans ?_)
  rw [← Cut.copies_sup]
  simp only [Cut.rk_copies, ← mul_add]
  exact congrArg (_ * ·) (Ranked.rk_sup_add_rk_inf x y).symm

variable (T : K.Stabilization) (A : Slots G ι T.space)
local notation "P" => p.chart ∅
local notation "Q" => q.chart univ
local notation "A'" => A.reindex σ

theorem law_eq
    (hi : ∀ (r : Pack), 2 ≤ r.level → ∀ x, A.core r x = B.placed T r x) :
    law B σ p q = (A').pairLaw P Q := by
  let e : (p.w.pair q.w).Placement :=
    Word.Placement.pair (P).wire.place (Q).wire.place <| by
      rw [disjoint_left]
      rintro _ ⟨_, rfl⟩ ⟨_, eq⟩
      exact Station.wire_ne p q eq.symm
  let lift (x : Pot) := Cut.copies ((P).pack.keys + (Q).pack.keys) (T.put e x)
  have scale (x) : (lift x).rk =
      stationSize p.level * stationSize q.level * (K.sys _).len x := by
    unfold lift
    rw [Cut.rk_copies, Pack.card_add_keys (Station.wire_ne p q), T.len_put, Nat.cast_mul]
    exact congrArg₂ (fun a b => a * b * _) (Station.size_high (P).pack p.high)
      (Station.size_high (Q).pack q.high)
  have join (x y) : lift (x ⊔ y) = lift x ⊔ lift y := by
    unfold lift; rw [RawPP.Hom.app_sup, Cut.copies_sup]
  have lw (x) : (A').slot P x =
      Cut.copies (P).pack.keys (T.put e (west B σ p q x)) := by
    rw [Slots.slot_eq, Slots.atPack, Slots.core_reindex, hi _ p.high, west, T.put_cyl]
    rfl
  have le (y) : (A').slot Q y =
      Cut.copies (Q).pack.keys (T.put e (east B σ p q y)) := by
    rw [Slots.slot_eq, Slots.atPack, Slots.core_reindex, hi _ q.high, east, T.put_cyl]
    rfl
  have dual (x y) :
      lift (west B σ p q x ⊔ east B σ p q y) =
        ((A').obj P).corect ((A').obj Q) ((A').slot P x) ((A').slot Q y) := by
    rw [join, lw, le, Ivl.corect, Slots.obj_hi, Slots.obj_hi,
      Cut.axis_copies, Cut.axis_copies, Cut.tensor_copies, Cut.tensor_copies,
      inf_top_eq, top_inf_eq]
  have lo : lift (base B σ p q) = ((A').box P Q).lo := by
    rw [base, dual, Slots.slot_zero, Slots.slot_zero]
    rfl
  funext t
  have ev : lift (calcPoly B σ p q t) = CellPair.eval ((A').slice P) ((A').slice Q) t := by
    induction t with
    | rect x y =>
      rw [calcPoly, CellPair.eval, join, lo]
      simp only [Slots.slice, Ivl.rect, lw, le, Cut.tensor_copies, lift, RawPP.Hom.app_inf]
      rfl
    | dual x y =>
      rw [calcPoly, CellPair.eval]
      exact dual x y
    | sup _ _ h k => rw [calcPoly, CellPair.eval, join, h, k]
    | inf _ _ h k =>
      rw [calcPoly, CellPair.eval, ← h, ← k]
      unfold lift
      rw [RawPP.Hom.app_inf, meet]
  rw [law, mul_sub, ← scale, ← scale, lo, ev]
  rfl

end Bundle
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
