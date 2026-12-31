module

public import OAI.NumberTheory.Langlands.BlochKato.World.TipNeutral
public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.SailFee
import OAI.NumberTheory.Langlands.BlochKato.Convolution.Price.Adjust
import OAI.NumberTheory.Langlands.BlochKato.Convolution.Price.PriceLemma
import OAI.NumberTheory.Langlands.SlotPeriod
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ChartSupport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutSupports

/-!
# Horizontal invariance of adjusted prices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace World.Booth

open scoped Pointwise
open Descent Section Fam

open ArithmeticIntersections Packet Mark Section

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} {W : World C k B E r s} [HaveMarker]
  {T : Surface (C.G k)}

local notation "G" => C.G k
local notation "A" => W.stage.slots
local notation "J" => Chart G Early

namespace Sail

variable {b : W.Booth T} {i : Bool} {S : b.Sail i}
  {P Q : Chart (C.G k) Early}

open Convolution Price

variable [W.slots.DetectionLaws] [W.stage.slots.DetectionLaws]

theorem same_price {f : Cut W.mega.space → EReal} {u D}
    (h : Price.Sound f (W.stage.gauge 0) u D) (s : S.u ⊆ u)
    (p : Sky u S.d P) (q : Sky u S.d Q) (w : P.width = Q.width) :
    f (S.sail P) = f (S.sail Q) := by
  obtain ⟨R,r,g,a,e⟩ := agree h.local_set s p q w
  have d := W.stage.mobile.apart_obj (apart_dawn h.local_set p.1)
  have d' := W.stage.mobile.apart_obj (apart_dawn h.local_set q.1)
  have n := (W.stage.period 0).flat_obj P.fresh_dawn
  have n' := (W.stage.period 0).flat_obj Q.fresh_dawn
  rw [← e]
  exact (h.image r (has (FilmPath.restrict s le_rfl p)) (h.neutral a g)
    (h.neutral d.loK n.1) (h.neutral d.hiK n.2)
    (h.neutral d'.loK n'.1) (h.neutral d'.hiK n'.2)).symm
variable (law : Motif.Law W.stage 0)
include law

omit [W.slots.DetectionLaws] [W.stage.slots.DetectionLaws] in
theorem adjust_sail (f : Cut W.mega.space → ℝ) (p : S.Ok P) :
    adjust (W.stage.gauge 0) f (S.sail P) = ((S.fee P - f (S.sail P) : ℝ) : EReal) := by
  rw [adjust, EReal.coe_sub]
  congr 1
  exact (EReal.coe_ennreal_toReal (finite law p).ne).symm

variable [LMS.CompletionTheory.{0}] [LMS.JTheory.{0}] [Mega.HaveCross] [E.Regular]
  {j : Nat.Primes} {z : W.Visit j}

theorem same_tip {u} (l : Local u) (s : S.u ⊆ u) (v : Supports u z)
    (bd : IsScalarBound 0 z)
    (p : Sky u S.d P) (q : Sky u S.d Q) (w : P.width = Q.width) :
    W.tip j z (S.sail P) = W.tip j z (S.sail Q) := by
  obtain ⟨_,h⟩ := tip_correct l v bd
  have e := same_price h.sound s p q w
  have p' := FilmPath.restrict s le_rfl p
  have q' := FilmPath.restrict s le_rfl q
  rwa [adjust_sail law _ p', adjust_sail law _ q', same_fee p' q' w,
    EReal.coe_eq_coe_iff, sub_right_inj] at e

end Sail
end World.Booth
end OAI.NumberTheory.Langlands.BlochKato
