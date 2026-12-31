module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Frame.FrameIso
import OAI.NumberTheory.Langlands.TensorFunctorComposition
import OAI.NumberTheory.Langlands.AcBasic

/-! # Transporting frames -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Frame

open scoped Ac

variable {I : Type} {c : Clock I} {K L : Ac} [Tensor K] [Tensor L]
variable {F : Frame c K}

theorem push_move (P : TFun K L) (X Y : PureWire c) (f) :
    (F.push P).move X Y f = P.map (F.move X Y f) := rfl

-- Coherence proof like OAI.NumberTheory.Langlands.TensorFunctorComposition
theorem Law.push (h : F.Law) (P : TFun K L) : (F.push P).Law where
  map_congr e := congrArg P.map (h.map_congr e)
  map_off he f := (congrArg P.map (h.map_off he f)).trans (P.map_zero _ _)
  map_id X := (congrArg P.map (h.map_id X)).trans (P.map_aid _)
  map_seq he he' f g := (congrArg P.map (h.map_seq he he' f g)).trans (P.map_seq ..)
  map_add f g := (congrArg P.map (h.map_add f g)).trans (P.map_add ..)
  mul_nat he he' f g := by
    dsimp only [Frame.push, IsoA.trans, AF.iso]
    rw [Mor.seq_assoc, raₐ% P.mul_nat, ← P.map_seq, h.mul_nat he he', P.map_seq]
  assoc X Y Z := by
    erw [push_move]
    simp only [Frame.push, IsoA.trans, AF.iso, wr_seq, wl_seq, Mor.seq_assoc]
    rw [raₐ% P.mul_nat_right, raₐ% P.mul_nat_left]
    simp only [← P.map_seq]
    rw [h.assoc, P.map_seq, raₐ% P.assoc]
  braid X Y := by
    erw [push_move]
    simp only [Frame.push, IsoA.trans, AF.iso, Mor.seq_assoc]
    rw [← P.map_seq, h.braid, P.map_seq, raₐ% P.braid]
  lunit X := by
    erw [push_move]
    simp only [Frame.push, IsoA.trans, AF.iso, wr_seq, Mor.seq_assoc]
    rw [raₐ% P.mul_nat_right]
    simp only [← P.map_seq]
    rw [h.lunit, P.lunit]
  runit X := by
    erw [push_move]
    simp only [Frame.push, IsoA.trans, AF.iso, wl_seq, Mor.seq_assoc]
    rw [raₐ% P.mul_nat_left]
    simp only [← P.map_seq]
    rw [h.runit, P.runit]

variable {X Y : PureWire c}

theorem Has.push (P : TFun K L) {f} (h : F.Has X Y f) :
    (F.push P).Has X Y (P.map f) := by
  rcases h with ⟨he, m, rfl⟩
  exact has_map (F := F.push P) he m

def Iso.push (P : TFun K L) (e : F.Iso X Y) : (F.push P).Iso X Y :=
  ⟨P.iso e.toIsoA, e.has_hom.push P, e.has_inv.push P⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Frame
